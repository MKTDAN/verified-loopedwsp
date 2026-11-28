# Rebuilds every artifact: numerical evidence, Lean proofs, paper.
param([switch]$SkipMathlibCache)

$ErrorActionPreference = "Stop"
$root = Split-Path -Parent $PSScriptRoot
$weights = Join-Path $root "..\vendor\LoopedWSP\weights\networks"
$archive = Join-Path $weights "maze.npz"
$config = Join-Path $weights "maze.json"
if (-not (Test-Path -LiteralPath $archive)) { throw "Clone https://github.com/mbzuai-oryx/LoopedWSP into ..\vendor\LoopedWSP first." }
if ((Get-FileHash -LiteralPath $archive).Hash -ne "0655B9A5209C52ADE6B287CE3051FA0E8DE076741C5F4E7CFDD53961319C77AE") {
  throw "maze.npz differs from the archive used in the proof. Use LoopedWSP commit 2752cd9f2d2e1e3e30e6686b3dbc23d8bcab875c."
}
if ((Get-FileHash -LiteralPath $config).Hash -ne "164FEAD14D182D6ED9B51948BEADF27F1032C9033E83BBA540C47F9E44520295") {
  throw "maze.json differs from the runner configuration used in the proof."
}

function Invoke-Checked([string]$Executable, [string[]]$Arguments) {
  & $Executable @Arguments
  if ($LASTEXITCODE -ne 0) { throw "$Executable exited with code $LASTEXITCODE." }
}

$committed = Join-Path $root "lean\VerifiedLoopedWSP\Weights.lean"
$export = New-TemporaryFile
Push-Location (Join-Path $root "python")
try {
  Invoke-Checked python @("check_exactness.py", $weights, "7", "9", "11", "15") |
    Tee-Object (Join-Path $root "paper\exactness.jsonl")
  Invoke-Checked python @("refinement_check.py", $weights)
  Invoke-Checked python @("boundary_check.py", $weights)
  Invoke-Checked python @("score_roundoff.py", $weights)
  Invoke-Checked python @("upstream_crosscheck.py", $weights)
  Invoke-Checked python @("float_mechanism_check.py", $weights)
  Invoke-Checked python @("export_lean.py", $weights, $export.FullName)
  if ((Get-Content -Raw -LiteralPath $export.FullName).Replace("`r`n", "`n") -cne
      (Get-Content -Raw -LiteralPath $committed).Replace("`r`n", "`n")) {
    throw "Weights.lean differs from the generated source."
  }
} finally {
  Pop-Location
  Remove-Item -LiteralPath $export.FullName
}

Push-Location (Join-Path $root "lean")
try {
  if (-not $SkipMathlibCache) {
    Invoke-Checked lake @("exe", "cache", "get", "Mathlib.Data.Fintype.Prod",
      "Mathlib.Tactic.SplitIfs", "Mathlib.Analysis.SpecialFunctions.Exp")
  }
  Invoke-Checked lake @("build")
} finally {
  Pop-Location
}

if (Get-Command latexmk -ErrorAction SilentlyContinue) {
  Push-Location (Join-Path $root "paper")
  try {
    Invoke-Checked latexmk @("-pdf", "-halt-on-error", "main.tex")
  } finally {
    Pop-Location
  }
} else {
  Write-Host "Skipping PDF build because latexmk is unavailable."
}
