param([Parameter(Mandatory=$true)][string]$Mathlib,[Parameter(Mandatory=$true)][string]$LeanBin)
$ErrorActionPreference='Stop'
$root=$PSScriptRoot
$mathlib=(Resolve-Path $Mathlib).Path
$lean=Join-Path (Resolve-Path $LeanBin).Path 'lean.exe'
if ((& git -C $mathlib rev-parse HEAD).Trim() -ne 'c44e0c8ee63ca166450922a373c7409c5d26b00b') { throw 'Wrong mathlib checkout' }
if ((& $lean --version) -notmatch 'version 4.19.0,.*6caaee842e94') { throw 'Wrong Lean runtime' }
Get-Content (Join-Path $root 'SOURCE-SHA256.txt') | ForEach-Object {
  if ($_ -notmatch '^([a-f0-9]{64})  (.+)$') { throw 'Bad hash manifest' }
  $expected=$matches[1]; $name=$matches[2]
  if ((Get-FileHash (Join-Path $root $name) -Algorithm SHA256).Hash.ToLower() -ne $expected) { throw "Changed source: $name" }
}
$build=Join-Path $root 'replay-build'; New-Item -ItemType Directory -Force $build | Out-Null
$paths=@($build,(Join-Path $mathlib '.lake\build\lib\lean'))
Get-ChildItem (Join-Path $mathlib '.lake\packages') -Directory | ForEach-Object { $p=Join-Path $_.FullName '.lake\build\lib\lean'; if(Test-Path $p){$paths+=$p} }
$env:LEAN_PATH=$paths -join ';'
$log=Join-Path $root 'direct-replay.log'; Set-Content $log 'R73 private direct compiler replay'
Push-Location $root
try {
  foreach($m in (Get-Content 'module-order.txt')) {
    & $lean -s 65536 -o (Join-Path $build "$m.olean") "$m.lean" 2>&1 | Tee-Object -FilePath $log -Append
    if ($LASTEXITCODE -ne 0) { throw "Compile failed: $m" }
  }
  $reports=Select-String -Path $log -Pattern 'depends on axioms:'
  if ($reports.Count -ne 186) { throw "Expected 186 axiom reports, got $($reports.Count)" }
  if (Select-String -Path $log -Pattern 'warning:|error:|sorryAx') { throw 'Unexpected diagnostic' }
  if ($reports | Where-Object { $_.Line -notmatch 'depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$' }) { throw 'Unexpected axiom dependency' }
  Write-Host 'PASS: 34 modules; 186 standard axiom reports.'
} finally { Pop-Location }
