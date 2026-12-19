# ShakeITS installer for Windows (PowerShell 5.1+).
#   irm https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.ps1 | iex
# Environment:
#   SHAKEITS_VERSION  release tag to install (default: latest), e.g. v0.1.0
#   SHAKEITS_WITH_TSC=1  also install the optional shakeits-tsc helper
#   SHAKEITS_NO_MODIFY_PATH=1  leave the user PATH unchanged
#   SHAKEITS_HOME     install root (default: $HOME\.shakeits); binaries go in bin\
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'

$repo = 'mateustozoni/shakeits'
$root = if ($env:SHAKEITS_HOME) { $env:SHAKEITS_HOME } else { Join-Path $HOME '.shakeits' }
$bin = Join-Path $root 'bin'

if ($env:PROCESSOR_ARCHITECTURE -ne 'AMD64') {
    throw "Only x86_64 Windows has a prebuilt release (found $($env:PROCESSOR_ARCHITECTURE)). Build from source: cargo install --git https://github.com/$repo shakeits_cli"
}
$asset = 'shakeits-x86_64-pc-windows-msvc.zip'
if ($env:SHAKEITS_VERSION) {
    $tag = if ($env:SHAKEITS_VERSION.StartsWith('v')) { $env:SHAKEITS_VERSION } else { "v$($env:SHAKEITS_VERSION)" }
    $url = "https://github.com/$repo/releases/download/$tag/$asset"
} else {
    $url = "https://github.com/$repo/releases/latest/download/$asset"
}

function Get-ShakeitsArchive($Uri, $Directory) {
    $name = $Uri.Substring($Uri.LastIndexOf('/') + 1)
    $archive = Join-Path $Directory $name
    Write-Host "Downloading $name ..."
    Invoke-WebRequest -UseBasicParsing -Uri $Uri -OutFile $archive
    Invoke-WebRequest -UseBasicParsing -Uri "$Uri.sha256" -OutFile "$archive.sha256"
    # GNU checksum records use either a space (text) or '*' (binary).
    $record = [IO.File]::ReadAllText("$archive.sha256")
    $pattern = '\A([a-fA-F0-9]{64}) [ *]' + [regex]::Escape($name) + '(\r?\n)?\z'
    if ($record -cnotmatch $pattern) { throw "Malformed checksum or wrong filename in $name.sha256" }
    $want = $Matches[1]
    $got = (Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash
    if ($want -ne $got) { throw "Checksum mismatch for $name (expected $want, got $got)" }

    Expand-Archive -LiteralPath $archive -DestinationPath $Directory
    return Join-Path $Directory ([IO.Path]::GetFileNameWithoutExtension($name))
}

function Install-ShakeitsFiles($Files, $Destination) {
    # Stage both archives on the destination volume before replacing anything.
    $stage = Join-Path $Destination ('.shakeits-' + [guid]::NewGuid())
    $backup = Join-Path $stage 'previous'
    New-Item -ItemType Directory -Path $backup -Force | Out-Null
    $changed = @()
    $keepBackup = $false
    try {
        foreach ($file in $Files) {
            $dest = Join-Path $Destination $file.Name
            if ((Test-Path -LiteralPath $dest) -and -not (Test-Path -LiteralPath $dest -PathType Leaf)) {
                throw "Expected a file at $dest"
            }
            Copy-Item -LiteralPath $file.FullName -Destination $stage
        }
        foreach ($file in $Files) {
            $dest = Join-Path $Destination $file.Name
            if (Test-Path -LiteralPath $dest) {
                [IO.File]::Move($dest, (Join-Path $backup $file.Name))
            }
            $changed += $file.Name
            [IO.File]::Move((Join-Path $stage $file.Name), $dest)
        }
        & (Join-Path $Destination 'shakeits.exe') --version
        if ($LASTEXITCODE -ne 0) { throw 'The installed CLI failed its version check' }
    } catch {
        foreach ($name in $changed) {
            $dest = Join-Path $Destination $name
            $old = Join-Path $backup $name
            try {
                [IO.File]::Delete($dest)
                if (Test-Path -LiteralPath $old) { [IO.File]::Move($old, $dest) }
            } catch {
                $keepBackup = $true
                Write-Warning "Could not restore $dest. Check $backup"
            }
        }
        throw
    } finally {
        if (-not $keepBackup) { Remove-Item -Recurse -Force -LiteralPath $stage -ErrorAction SilentlyContinue }
    }
}

$tmp = Join-Path ([System.IO.Path]::GetTempPath()) ("shakeits-" + [guid]::NewGuid())
New-Item -ItemType Directory -Path $tmp | Out-Null
try {
    $src = Get-ShakeitsArchive $url $tmp
    foreach ($name in 'shakeits.exe', 'shakeits-mcp.exe', 'z3.exe', 'libz3.dll', 'LICENSE', 'LICENSE-z3.txt') {
        if (-not (Test-Path -LiteralPath (Join-Path $src $name) -PathType Leaf)) {
            throw "$asset does not contain $name"
        }
    }
    $files = @(Get-ChildItem -LiteralPath $src -File)
    if ($env:SHAKEITS_WITH_TSC -eq '1') {
        $tscUrl = $url.Substring(0, $url.LastIndexOf('/') + 1) + 'shakeits-tsc-x86_64-pc-windows-msvc.zip'
        $helper = Get-ShakeitsArchive $tscUrl $tmp
        foreach ($name in 'shakeits-tsc.exe', 'LICENSE-tsc-rs.txt', 'NOTICE-tsc-rs.txt') {
            $path = Join-Path $helper $name
            # The consolidated notice was added after v0.4.0.
            if ($name -eq 'NOTICE-tsc-rs.txt' -and -not (Test-Path -LiteralPath $path)) { continue }
            if (-not (Test-Path -LiteralPath $path -PathType Leaf)) { throw "Helper does not contain $name" }
            $files += Get-Item -LiteralPath $path
        }
    }
    New-Item -ItemType Directory -Path $bin -Force | Out-Null
    Install-ShakeitsFiles $files (Get-Item -LiteralPath $bin).FullName
} finally {
    Remove-Item -Recurse -Force -LiteralPath $tmp -ErrorAction SilentlyContinue
}

Write-Host "Installed to $bin (shakeits, shakeits-mcp, z3)."

$userPath = [Environment]::GetEnvironmentVariable('Path', 'User')
if ($env:SHAKEITS_NO_MODIFY_PATH -ne '1' -and ($userPath -split ';') -notcontains $bin) {
    [Environment]::SetEnvironmentVariable('Path', "$bin;$userPath", 'User')
    Write-Host "Added $bin to your user PATH. Open a new terminal to use it."
}
Write-Host ''
Write-Host 'Next: shakeits doctor    then    shakeits init my-project'
Write-Host 'Update later with: shakeits update'
