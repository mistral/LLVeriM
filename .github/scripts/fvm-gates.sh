#!/bin/sh
# FVM's gates for a language package, from the copy of FVM that the package builds with, so those
# of the release it requires (fvm/CONTRIBUTING.md, "Language packages"): the layer gate on its row,
# layers.toml, then the axiom gate on the modules of that row, which first runs hygiene.py's check
# of the same modules for proof escapes (a `native_decide` in an `example`), then the citation
# gate: every citation of a manual, the package's own or that of a package it requires, such as
# `(fvm docs: <chapter>, "<heading>")`, names a chapter and a heading that exist. All three run,
# and any fails the check. A release before fvm-v0.3.0 has no axiom gate for a language: a package
# that requires fvm-v0.1.* or fvm-v0.2.* (the manifest's `inputRev`, which lakefile.py checks
# equals the require's `rev`) has no axiom gate run, with a warning. Every other pin, a later tag
# or a commit's hash, runs the axiom gate, and fails if that FVM has none.
#
#   sh .github/scripts/fvm-gates.sh PACKAGE    (from the package's folder, after its build)
#   sh .github/scripts/fvm-gates.sh --self-test
#
# package.yml runs it in a package's check job, or in the gate job `tests` of a package with a
# gate (packages.py, `gated`). Exits 1 if a gate fails. `--self-test` runs this script on packages
# in a temporary folder whose FVM's gates are stubs that record their run and pass or fail as
# told, and checks that each failing gate fails the check, that the axiom gate runs for every pin
# but fvm-v0.1.* and fvm-v0.2.*, and that a manifest without FVM fails; package.yml runs it.
set -u

self_test() {
  self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
  tmp=$(mktemp -d) || exit 1
  trap 'rm -rf "$tmp"' EXIT
  errors=0
  checks=0
  # case NAME REV FAILING WANT_STATUS WANT_RUNS: a package that requires FVM at REV (none: no
  # FVM in its manifest), whose gates named in FAILING fail; the check's status and the gates run.
  case_() {
    checks=$((checks + 1))
    dir=$tmp/$checks
    gates=$dir/.lake/packages/fvm/fvm/scripts
    mkdir -p "$gates"
    for gate in layers.py citations.py; do
      printf 'import os, sys
open(os.environ["FVM_GATES_RUNS"], "a").write("%s ")
sys.exit(int(os.environ.get("FVM_GATES_FAIL_%s", "0")))
' \
        "${gate%.py}" "${gate%.py}" > "$gates/$gate"
    done
    printf 'printf "axioms " >> "$FVM_GATES_RUNS"
exit "${FVM_GATES_FAIL_axioms:-0}"
' \
      > "$gates/axioms.sh"
    if [ "$2" = none ]; then
      echo '{"packages": [{"name": "other", "inputRev": "main"}]}' > "$dir/lake-manifest.json"
    else
      echo "{\"packages\": [{\"name\": \"fvm\", \"inputRev\": \"$2\"}]}" \
        > "$dir/lake-manifest.json"
    fi
    : > "$dir/runs"
    fail_layers=0 fail_axioms=0 fail_citations=0
    for gate in $3; do eval "fail_$gate=1"; done
    status=0
    (cd "$dir" && FVM_GATES_RUNS="$dir/runs" FVM_GATES_FAIL_layers=$fail_layers \
      FVM_GATES_FAIL_axioms=$fail_axioms FVM_GATES_FAIL_citations=$fail_citations \
      sh "$self" toy > "$dir/out" 2>&1) || status=$?
    runs=$(cat "$dir/runs")
    if [ "$status" != "$4" ] || [ "$runs" != "$5" ]; then
      echo "FAIL $1: status $status, ran '$runs'; expected $4, '$5'"
      errors=$((errors + 1))
    fi
  }
  all='layers axioms citations '
  case_ "all pass at a tag" fvm-v0.9.0 "" 0 "$all"
  case_ "all pass at a commit" 4b00c0cdc8f1 "" 0 "$all"
  case_ "the layer gate fails" fvm-v0.9.0 layers 1 "$all"
  case_ "the axiom gate fails" fvm-v0.9.0 axioms 1 "$all"
  case_ "the citation gate fails" fvm-v0.9.0 citations 1 "$all"
  case_ "every gate fails" fvm-v0.9.0 "layers axioms citations" 1 "$all"
  case_ "fvm-v0.3.0 has the axiom gate" fvm-v0.3.0 axioms 1 "$all"
  case_ "fvm-v0.10.0 has the axiom gate" fvm-v0.10.0 axioms 1 "$all"
  case_ "fvm-v0.1.* has no axiom gate" fvm-v0.1.2 axioms 0 "layers citations "
  case_ "fvm-v0.2.* has no axiom gate" fvm-v0.2.0 axioms 0 "layers citations "
  case_ "fvm-v0.2.* still fails on citations" fvm-v0.2.0 citations 1 "layers citations "
  case_ "a manifest without FVM" none "" 1 "layers "
  if [ "$errors" -eq 0 ]; then
    echo "fvm-gates self-test: ok (0 errors, $checks cases)"
  else
    echo "fvm-gates self-test: FAILED ($errors errors, $checks cases)"
    exit 1
  fi
}

if [ "${1:-}" = --self-test ]; then
  self_test
  exit 0
fi
package=$1
gates=.lake/packages/fvm/fvm/scripts
status=0
python3 -I "$gates/layers.py" --language layers.toml || status=1
rev=$(python3 -I -c 'import json; m = json.load(open("lake-manifest.json"))
print(next(p["inputRev"] for p in m["packages"] if p["name"] == "fvm"))') || {
  echo "::error::$package: lake-manifest.json records no FVM with an inputRev:" \
    "the axiom gate cannot tell which FVM it requires"
  exit 1
}
case "$rev" in
  fvm-v0.1.* | fvm-v0.2.*)
    echo "::warning::$package: FVM $rev has no axiom gate for a language" \
      "(fvm-v0.3.0 and later): its axioms are not checked" ;;
  *) sh "$gates/axioms.sh" --language . || status=1 ;;
esac
python3 -I "$gates/citations.py" --root . || status=1
exit "$status"
