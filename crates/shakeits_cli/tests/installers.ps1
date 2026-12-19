# Run at repository root. All releases and installs are local fixtures.
$ErrorActionPreference = 'Stop'
$fixture = Join-Path ([IO.Path]::GetTempPath()) ('shakeits-test-' + [guid]::NewGuid())
$env:SHAKEITS_HOME = Join-Path $fixture 'test install'
$env:SHAKEITS_VERSION = '0.4.0'
$env:SHAKEITS_WITH_TSC = '1'
$env:SHAKEITS_NO_MODIFY_PATH = '1'
$testBin = Join-Path $env:SHAKEITS_HOME 'bin'
$original = Join-Path $testBin 'shakeits.exe'
$main = 'shakeits-x86_64-pc-windows-msvc'
$tsc = 'shakeits-tsc-x86_64-pc-windows-msvc'
function Invoke-WebRequest([string]$Uri, [string]$OutFile, [switch]$UseBasicParsing) {
    Copy-Item -LiteralPath (Join-Path $fixture ([IO.Path]::GetFileName($Uri))) -Destination $OutFile
}
New-Item -ItemType Directory -Path $testBin -Force | Out-Null
try {
    [IO.File]::WriteAllText($original, 'old')
    foreach ($package in $main, $tsc) {
        $source = Join-Path $fixture $package
        New-Item -ItemType Directory -Path $source | Out-Null
        if ($package -eq $main) {
            Copy-Item -LiteralPath $env:SHAKEITS_TEST_EXE -Destination (Join-Path $source 'shakeits.exe')
            $names = 'shakeits-mcp.exe', 'z3.exe', 'libz3.dll', 'LICENSE', 'LICENSE-z3.txt'
        } else {
            $names = 'shakeits-tsc.exe', 'LICENSE-tsc-rs.txt', 'NOTICE-tsc-rs.txt'
        }
        foreach ($f in $names) { [IO.File]::WriteAllText((Join-Path $source $f), $f) }
        $zip = "$source.zip"
        Compress-Archive -LiteralPath $source -DestinationPath $zip
        $hash = (Get-FileHash -LiteralPath $zip -Algorithm SHA256).Hash
        foreach ($bad in '', 'malformed', (('0' * 64) + " *$package.zip"), "$hash *other.zip") {
            if ($bad) { [IO.File]::WriteAllText("$zip.sha256", $bad) }
            $rejected = $false
            try { & .\install.ps1 } catch { $rejected = $true }
            if (-not $rejected) { throw "Bad checksum accepted for $package" }
            if ([IO.File]::ReadAllText($original) -ne 'old' -or (Test-Path -LiteralPath (Join-Path $testBin 'z3.exe'))) {
                throw 'Partial installation after validation failed'
            }
        }
        [IO.File]::WriteAllText("$zip.sha256", "$hash *$package.zip")
    }
    & .\install.ps1
    foreach ($f in 'shakeits-tsc.exe', 'LICENSE-tsc-rs.txt', 'NOTICE-tsc-rs.txt') {
        if ([IO.File]::ReadAllText((Join-Path $testBin $f)) -ne $f) { throw "Incorrect $f" }
    }
} finally {
    Remove-Item -LiteralPath $fixture -Recurse -Force
}
