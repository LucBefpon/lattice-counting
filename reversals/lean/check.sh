#!/bin/sh
# Run under "lake env" or with LEAN_PATH set to the compiled Mathlib dependencies.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Threshold" "$out/Reversal"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Threshold/Statement Threshold/Block Reversal/Statement Reversal/Bound \
              Reversal/Descent Reversal/Formula Reversal/Check Reversal/Finite Reversal/Result
do
    echo "Checking $module"
    lean -j1 -DwarningAsError=true -R . -o "$out/$module.olean" "$module.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import Reversal.Result
example : Reversal.statement := Reversal.solution
#print axioms Reversal.solution
LEAN
lean -j1 -DwarningAsError=true "$out/Audit.lean"
