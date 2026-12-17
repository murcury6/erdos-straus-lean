[CmdletBinding()]
param(
    [Parameter(Position=0)]
    [ValidateSet("status", "verify")]
    [string]$Action = "status",
    [Parameter(Position=1)]
    [string]$Check
)

$ErrorActionPreference = "Stop"
$runner = Join-Path $PSScriptRoot "tools/modules.py"
$bundled = Join-Path $env:USERPROFILE ".cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
$arguments = @($runner, $Action)
if ($Check) { $arguments += $Check }
if (Test-Path -LiteralPath $bundled -PathType Leaf) {
    & $bundled @arguments
} elseif (Get-Command py -ErrorAction SilentlyContinue) {
    & py -3 @arguments
} else {
    & python @arguments
}
exit $LASTEXITCODE
