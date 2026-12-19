# ShakeITS installer for Windows (PowerShell 5.1+).
#   irm https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.ps1 | iex
# Environment:
#   SHAKEITS_VERSION  release tag to install (default: latest), e.g. v0.1.0
#   SHAKEITS_WITH_TSC=1  also install the optional shakeits-tsc helper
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

$tmp = Join-Path ([System.IO.Path]::GetTempPath()) ("shakeits-" + [guid]::NewGuid())
New-Item -ItemType Directory -Path $tmp | Out-Null
try {
    $zip = Join-Path $tmp $asset
    Write-Host "Downloading $asset ..."
    try { Invoke-WebRequest -Uri $url -OutFile $zip }
    catch { throw "Could not download $url`nThere may be no release yet. See https://github.com/$repo/releases" }

    try {
        $sumFile = "$zip.sha256"
        Invoke-WebRequest -Uri "$url.sha256" -OutFile $sumFile
        $want = (Get-Content $sumFile -Raw).Trim().Split(' ')[0].ToLower()
        $got = (Get-FileHash $zip -Algorithm SHA256).Hash.ToLower()
        if ($want -ne $got) { throw "Checksum mismatch for $asset (expected $want, got $got)" }
    } catch [System.Net.WebException] { }

    Expand-Archive -Path $zip -DestinationPath $tmp -Force
    $src = Get-ChildItem -Path $tmp -Directory -Filter 'shakeits-*' | Select-Object -First 1
    if (-not $src) { throw 'Archive does not contain the expected folder' }
    New-Item -ItemType Directory -Path $bin -Force | Out-Null
    foreach ($f in Get-ChildItem -Path $src.FullName -File) {
        $dest = Join-Path $bin $f.Name
        if (Test-Path $dest) { Move-Item $dest "$dest.old" -Force -ErrorAction SilentlyContinue }
        Copy-Item $f.FullName $dest -Force
    }

    if ($env:SHAKEITS_WITH_TSC -eq '1') {
        $tscAsset = 'shakeits-tsc-x86_64-pc-windows-msvc.zip'
        $tscUrl = $url.Substring(0, $url.LastIndexOf('/') + 1) + $tscAsset
        try {
            $tscZip = Join-Path $tmp $tscAsset
            Invoke-WebRequest -Uri $tscUrl -OutFile $tscZip
            $tscDir = Join-Path $tmp 'tsc'
            Expand-Archive -Path $tscZip -DestinationPath $tscDir -Force
            $exe = Get-ChildItem -Path $tscDir -Recurse -Filter 'shakeits-tsc.exe' | Select-Object -First 1
            if (-not $exe) { throw 'no shakeits-tsc.exe in the archive' }
            $dest = Join-Path $bin 'shakeits-tsc.exe'
            if (Test-Path $dest) { Move-Item $dest "$dest.old" -Force -ErrorAction SilentlyContinue }
            Copy-Item $exe.FullName $dest -Force
            Write-Host 'Installed the shakeits-tsc helper.'
        } catch {
            Write-Warning "Could not install shakeits-tsc ($($_.Exception.Message)); it is optional, continuing."
        }
    }
} finally {
    Remove-Item -Recurse -Force $tmp -ErrorAction SilentlyContinue
}

& (Join-Path $bin 'shakeits.exe') --version
Write-Host "Installed to $bin (shakeits, shakeits-mcp, z3)."

$userPath = [Environment]::GetEnvironmentVariable('Path', 'User')
if (($userPath -split ';') -notcontains $bin) {
    [Environment]::SetEnvironmentVariable('Path', "$bin;$userPath", 'User')
    Write-Host "Added $bin to your user PATH. Open a new terminal to use it."
}
Write-Host ''
Write-Host 'Next: shakeits doctor    then    shakeits init my-project'
Write-Host 'Update later with: shakeits update'
