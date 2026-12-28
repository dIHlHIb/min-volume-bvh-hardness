#!/bin/sh
set -eu
export LC_ALL=C CC=cc
cd "$(dirname "$0")"
run_lean() {
    lean "$@"
}
work=".verify-$$"
mkdir "$work"
cleanup() {
    rm -f "$work"/*.lean "$work"/*.olean "$work"/log "$work"/out "$work"/bad
    rmdir "$work"
}
trap cleanup 0
trap 'exit 2' HUP INT TERM
cp lean/*.lean "$work/"
cd "$work"
trap 'cd ..; cleanup' 0
export LEAN_PATH=.
run_lean --version >out
grep -E 'version 4\.19\.0([, )]|$)' out
# Scan all modules, including any unlisted addition.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|axioms_decl|unsafe|implemented_by|native_decide|notation|macro|elab|syntax|opaque|extern|partial|postulate|sorryAx|run_tac|infix|prefix|postfix)([^[:alnum:]_]|$)|#eval' ./*.lean; then
    echo 'Forbidden source token' >&2
    exit 1
fi
set -- Fan Gap Grid Cells Rays Statement Continuous Mesh Faces Reduction Verifier Example
expected=$#
files=$(find . -type f -name '*.lean' | wc -l)
test "$files" -eq "$expected"
: >log
for mod do
    if ! run_lean -j1 -o "$mod.olean" "$mod.lean" >out 2>&1; then
        cat out
        exit 1
    fi
    cat out
    cat out >>log
done
awk '
/ does not depend on any axioms$/ { next }
/ depends on axioms: \[/ {
  sub(/^.* depends on axioms: \[/, "")
  if (!sub(/\]$/, "")) exit 1
  n=split($0, names, ", ")
  for (i=1; i<=n; i++)
    if (names[i]!="propext" && names[i]!="Classical.choice" && names[i]!="Quot.sound") exit 1
  next
}
NF {exit 1}
' log
for name in Fan.project Fan.expand_cost Fan.lattice Fan.identity Fan.residualBound Fan.threshold Fan.decoder Fan.reduction Fan.scaled_score Fan.integerReduction Fan.valid Fan.sampleOptimal Fan.sampleBoundary Fan.sampleScore Fan.distinctRays Fan.separate Fan.latticeEmbedded Fan.buildFan_valid Fan.faces Fan.intersections Fan.quantitativeReduction Fan.witnessSize Fan.encodedReduction; do
    grep -F "'$name' " log >/dev/null
done
mutate() {
    sed "$2" "$1.lean" >Mutant.lean
    if cmp -s "$1.lean" Mutant.lean; then echo "No change for $3"; exit 1; fi
    if run_lean -j1 Mutant.lean >bad 2>&1; then echo "Unexpected success for $3"; exit 1; fi
    grep -E '^Mutant.lean:[0-9]+:[0-9]+: error:' bad >/dev/null || { cat bad; exit 1; }
    if grep -Ei 'timeout|memory|stack overflow|unknown module|unknown package|object file|interrupted' bad; then exit 1; fi
    echo "Rejected $3"
}
mutate Example 's/leastRoute sample 5/leastRoute sample 4/' 'length 4'
mutate Example 's/¬ withinBudget sample 2 4/¬ withinBudget sample 2 5/' 'negative answer at 5'
mutate Example 's/= 4135553424720/= 4135553424719/' 'volume one smaller'
echo PASS
