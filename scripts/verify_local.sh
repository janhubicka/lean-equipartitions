#!/usr/bin/env bash
# The release gate works both locally and in GitHub Actions.
set -euo pipefail
cd "$(dirname "$0")/.."
logdir="${EQUIPARTITIONS_VALIDATION_DIR:-.lake/validation}"
mkdir -p "$logdir"
lean --version | tee "$logdir/toolchain.log"
python3 scripts/check_source.py | tee "$logdir/source.log"
lake --wfail build 2>&1 | tee "$logdir/build.log"
lake env lean -DwarningAsError=true scripts/CheckStatements.lean 2>&1 | tee "$logdir/statements.log"
for file in examples/downstream/Example/*.lean; do
  echo "CHECK $file"
  lake env lean -DwarningAsError=true "$file"
done 2>&1 | tee "$logdir/clients.log"
lake env lean scripts/CheckAllProjectAxioms.lean > "$logdir/project-axioms.tsv"
grep '^PROJECT_AXIOMS_DONE' "$logdir/project-axioms.tsv"
lake env leanchecker --fresh --verbose Equipartitions 2>&1 | tee "$logdir/kernel-replay.log"
echo 'PASS fresh kernel replay' | tee -a "$logdir/kernel-replay.log"
# Check the private parts of each component as well, one module at a time
# to avoid importing all of mathlib into many simultaneous replay tasks.
: > "$logdir/module-replay.log"
while IFS= read -r file; do
  module="${file%.lean}"
  module="${module//\//.}"
  echo "CHECK $module" | tee -a "$logdir/module-replay.log"
  lake env leanchecker --verbose "$module" 2>&1 | tee -a "$logdir/module-replay.log"
  echo "PASS $module" | tee -a "$logdir/module-replay.log"
done < <(find Equipartitions -name '*.lean' | LC_ALL=C sort)
echo 'PASS all component modules' | tee -a "$logdir/module-replay.log"
