#!/bin/sh
# Fault injection for the harness itself (the `faults` stage of scripts/check.sh, and the cases of
# the tools that run LLVM): run each check on a deliberately broken input and require it to FAIL,
# plus one clean control per check that must pass. A check that passes on a broken input reports
# success while checking nothing.
#
#   sh scripts/difftest/faults.sh [--only GROUP]...
#       GROUP: difftest, check, axioms, libcnames (scripts/check.sh's: no LLVM tool), roundtrip,
#       corpus (LLVM's tools: run by hand with them on PATH, AGENTS.md, "Validation")
#
# Cases (about 2 min; the roundtrip and corpus cases need llubi, LLVM and an up-to-date
# ll-roundtrip, the check cases an up-to-date llvm2lean-run; the stub check cases run the real
# Lake on testdata/checkall-pkg):
#   difftest  compare.py on an empty OURS.jsonl, on one with a file's records deleted, on a
#             truncated ORACLE.jsonl (`--files`), and on no records at all; `expect.py diff`
#             against stored expectations with entries deleted and with none, with agree
#             entries turned into skip-ours (LOST), with our UB outcomes changed under agree and
#             with an allowlisted entry that now agrees (CHANGED). On testdata/real/ (records of
#             a corpus run): our wf rejection of files llubi ran past its verifier and then timed
#             out on or did not support (rejected-valid), and our det crash on them. On
#             testdata/syn/:
#             llubi's --disable-verify spellings, our `unsupported` record without a stage and
#             the name dodges of the unsupported marker, `mycorpus/` keyed as `corpus/`, a
#             duplicate oracle record without --files and a list line with blanks
#   check     scripts/check.sh (self-tests and difftest only, no seeds) on a one-file corpus
#             whose path has a space, with llubi's stored records of the file it copies (must
#             pass, with one record per side: no word splitting); the same file with no record,
#             with its record in another shard, and changed after its record: the difftest's
#             records stage must fail; against stored expectations where it was allowlisted with
#             another outcome of ours (CHANGED): must fail, and pass with --allow-changed; the
#             one-file corpus with --update-expectations against the stored expectations (the
#             diff fails: every other entry is removed): must refuse and leave the expectations
#             file unchanged; with --force-update and no --workdir: must overwrite it, and
#             write to a fresh `mktemp -d` directory. In a stub package (testdata/checkall-pkg,
#             the real Lake, stub scripts): a `sorry` in Tests fails --build, also with
#             --no-wfail; a failed build or self-test refuses --update-expectations and runs no
#             stale llvm2lean-run, the difftest's or LLVM2Lean/Tests/InterpCli/{maxmem,exact}.sh's, while the
#             control runs both; --update-expectations --no-difftest is an error
#   axioms    `sh scripts/axioms.sh --self-test`, its cases (listed above its self_test): each
#             failing case must fail the gate for its planted reason. Its output must also show
#             the cases of a `sorry` in a module that the root does not import, of axioms
#             of `False` named and listed as `bv_decide` certificates (by `axiom`, by `addDecl`,
#             under the name of another module's real certificate), of a listed axiom of the
#             certificate's shape that does not check, of a theorem added with
#             `debug.skipKernelTC`, of names defined twice (a second `main`, a `sorry` copy of a
#             theorem), and of executable roots that use `sorry` (directly, by `admit`, by
#             `sorryAx`, by a macro, under each way of naming the root in lakefile.toml) or add a
#             theorem without the kernel's check
#   roundtrip LLVM2Lean/Tests/Frontend/roundtrip.sh: a missing -x executable in --negative mode, an `opt`
#             that dies, a front end that dies on a file, an `opt` that fails on one file;
#             a positive and a negative control
#   corpus    scripts/corpus/run.sh on a one-file stage whose comparison is degenerate (no
#             compared pair) must fail; a one-file stage that agrees must pass; reused
#             llubi records (ORACLE_JSONL) made with another det flag (--fuse-fmuladd=true) must
#             be refused, and records made with the current flags reused; a module that calls
#             strlen must agree through its ll/oracle/ twin (oracle.py --twin-dir) and give no
#             compared pair without it
#   libcnames scripts/gen-libc-names.py --check on a copy of the generator, its data, the
#             generated file and the Lean tables it checks: a dump row added, a name deleted from
#             the generated file, a hand-list row naming an exported function, and a misspelt
#             table name that a prefix covers must fail; the unchanged copy passes. The same for
#             scripts/gen-tli-protos.py --check: a prototype changed in its table and a function
#             deleted from the generated file must fail; the unchanged copy passes
# Exit status 1 if a broken case passes, a control fails, or no case ran; else 0.
set -u
cd "$(dirname "$0")/../.." || exit 2
pkg=$(pwd)
only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --only) only="$only $2"; shift 2 ;;
    *) echo "faults.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
want() { [ -z "$only" ] && return 0; case " $only " in *" $1 "*) return 0;; esac; return 1; }

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
bad=0; n=0
log="$tmp/log"
# expect NAME WANT REASON CMD...: run CMD; WANT is `fail` or `pass`. A failure must also print
# REASON (an extended regex), so that a case cannot fail for another reason than the planted one.
expect() {
  name=$1; w=$2; reason=$3; shift 3
  n=$((n + 1))
  "$@" > "$log" 2>&1; rc=$?
  if [ "$w" = pass ] && [ "$rc" -eq 0 ]; then
    echo "  ok      $name (status 0)"
  elif [ "$w" = fail ] && [ "$rc" -ne 0 ] && grep -q -E "$reason" "$log"; then
    echo "  ok      $name (status $rc: $(grep -m1 -o -E "$reason" "$log"))"
  else
    echo "  WRONG   $name (status $rc, $w expected; log: $(tail -2 "$log" | tr '\n' ' '))"
    bad=$((bad + 1))
  fi
}
py() { python3 -I "$@"; }
td=scripts/difftest/testdata

if want difftest; then
  echo "== faults: difftest"
  d="$tmp/difftest"; mkdir -p "$d"
  # A clean pair: llubi's det records as our records (only `ret`/`ub` files, which agree).
  grep '"mode": "det"' "$td/oracle-stage0.jsonl" | grep -E '"verdict": "(ret|ub)"' > "$d/orc.jsonl"
  sed 's/}$/, "stage": "run"}/' "$d/orc.jsonl" > "$d/ours.jsonl"
  sed -E 's/.*"file": "([^"]*)".*/\1/' "$d/orc.jsonl" > "$d/files.txt"
  expect "compare: control (clean pair)" pass "" py scripts/difftest/compare.py \
    "$d/orc.jsonl" "$d/ours.jsonl" --details none --files "$d/files.txt"
  : > "$d/empty.jsonl"
  expect "compare: empty ours.jsonl" fail "have no record of ours" py scripts/difftest/compare.py \
    "$d/orc.jsonl" "$d/empty.jsonl" --details none
  first=$(head -1 "$d/files.txt")
  grep -v "\"$first\"" "$d/ours.jsonl" > "$d/ours-lost.jsonl"
  expect "compare: one file's records deleted from ours" fail "have no record of ours" \
    py scripts/difftest/compare.py "$d/orc.jsonl" "$d/ours-lost.jsonl" --details none
  grep -v "\"$first\"" "$d/orc.jsonl" > "$d/orc-lost.jsonl"
  grep -v "\"$first\"" "$d/ours.jsonl" > "$d/ours-lost2.jsonl"
  expect "compare --files: one file's records deleted from both sides" fail "record gaps" \
    py scripts/difftest/compare.py "$d/orc-lost.jsonl" "$d/ours-lost2.jsonl" --details none \
    --files "$d/files.txt"
  expect "compare: no records at all" fail "no compared pair" py scripts/difftest/compare.py \
    "$d/empty.jsonl" "$d/empty.jsonl" --details none
  stored=corpus/expectations/expectations.tsv
  expect "expect diff: control (stored file against itself)" pass "" \
    py scripts/difftest/expect.py diff "$stored" "$stored"
  awk '/^#/ || NR % 2' "$stored" > "$d/half.tsv"
  expect "expect diff: half the results deleted" fail "entries are missing from actual" \
    py scripts/difftest/expect.py diff "$stored" "$d/half.tsv"
  grep '^#' "$stored" > "$d/none.tsv"
  expect "expect diff: every result deleted" fail "entries are missing from actual" \
    py scripts/difftest/expect.py diff "$stored" "$d/none.tsv"
  # A parser regression turns every compared entry into skip-ours; one agreeing pair left.
  awk -F '\t' 'BEGIN { OFS = "\t" }
    !/^#/ && ($5 == "agree" || $5 == "allowlisted") && k++ { $4 = "unsupported parse: x"; $5 = "skip-ours"; $6 = "-" }
    { print }' "$stored" > "$d/lost.tsv"
  expect "expect diff: compared entries now skip-ours (LOST)" fail \
    "were compared \(agree, allowlisted\) and are no longer compared" \
    py scripts/difftest/expect.py diff "$stored" "$d/lost.tsv"
  expect "expect diff: control (LOST with --allow-lost)" pass "" \
    py scripts/difftest/expect.py diff "$stored" "$d/lost.tsv" --allow-lost
  # A change that drops a check llubi does not make: each entry where both sides report UB and
  # agree keeps its verdict with our outcome changed; and an allowlisted entry now agrees.
  awk -F '\t' 'BEGIN { OFS = "\t" }
    !/^#/ && $5 == "agree" && $4 ~ /^ub / { $4 = $4 " (changed)" }
    { print }' "$stored" > "$d/changed.tsv"
  expect "expect diff: our UB outcomes changed under agree (CHANGED)" fail \
    "entries changed our outcome, or are allowlisted and now agree" \
    py scripts/difftest/expect.py diff "$stored" "$d/changed.tsv"
  expect "expect diff: control (CHANGED with --allow-changed)" pass "" \
    py scripts/difftest/expect.py diff "$stored" "$d/changed.tsv" --allow-changed
  awk -F '\t' 'BEGIN { OFS = "\t" }
    !/^#/ && $5 == "allowlisted" && !k++ { $5 = "agree"; $6 = "-" }
    { print }' "$stored" > "$d/agrees.tsv"
  expect "expect diff: an allowlisted entry now agrees (CHANGED)" fail \
    "entries changed our outcome, or are allowlisted and now agree" \
    py scripts/difftest/expect.py diff "$stored" "$d/agrees.tsv"
  # Rejected valid IR and our det crash, on records of a corpus run (testdata/real/).
  cmp_real() {
    py scripts/difftest/compare.py "$td/real/oracle.jsonl" "$td/real/$1.jsonl" \
      --allowlist corpus/allowlist.txt --files "$td/real/files.txt" --seeds 3 --oracle-seeds 3
  }
  expect "compare: control (real records)" pass "" cmp_real ours
  expect "compare: our wf rejection, llubi timed out or unsupported past its verifier" fail \
    "rejected-valid det +corpus/stage0/fidelity/infloop.ll: llubi timeout past its verifier" \
    cmp_real ours-wf-dodge
  expect "compare: our det crash, llubi timed out or unsupported" fail \
    "bug +det +corpus/stage0/fidelity/infloop.ll: our interpreter crashed" cmp_real ours-detcrash
  # On synthetic records (testdata/syn/).
  cmp_syn() {
    o=$1; u=$2; shift 2
    py scripts/difftest/compare.py "$td/syn/$o.jsonl" "$td/syn/$u.jsonl" "$@"
  }
  expect "compare: control (llubi ran with -disable-verify)" pass "" \
    cmp_syn oracle-dv-single ours-wf
  expect "compare: control (llubi ran with --disable-verify=true)" pass "" \
    cmp_syn oracle-dv-true ours-wf
  expect "compare: our wf rejection, llubi ran with --disable-verify=false" fail \
    "rejected-valid det +scripts/difftest/testdata/syn/x.ll" cmp_syn oracle-dv-false ours-wf
  expect "compare: our unsupported record without a stage" fail "stage None, expected one of" \
    cmp_syn oracle ours-no-stage
  expect "compare: control (an unsupported construct at elab)" pass "" \
    cmp_syn oracle ours-construct
  expect "compare: elab rejection, a quoted name containing ': unsupported'" fail \
    "rejected-valid det +scripts/difftest/testdata/syn/x.ll" cmp_syn oracle ours-quoted
  expect "compare: elab rejection, a name forging an unsupported segment" fail \
    "rejected-valid det +scripts/difftest/testdata/syn/x.ll" cmp_syn oracle ours-forged
  expect "compare: mycorpus/x.ll is not corpus/x.ll" fail "1 oracle records have no record of ours" \
    cmp_syn oracle-corpus ours-mycorpus
  expect "compare: a duplicate oracle record, no --files" fail "oracle: duplicate records" \
    cmp_syn oracle-dup ours-ret
  expect "compare: control (a --files line with blanks)" pass "" \
    py scripts/difftest/compare.py "$td/syn/oracle.jsonl" "$td/syn/ours-ret.jsonl" \
    --files "$td/syn/files-trailing.txt"
fi

if want check; then
  echo "== faults: check.sh"
  d="$tmp/check all"; mkdir -p "$d/dir with space"
  cp corpus/stage0/fidelity/ret.ll "$d/dir with space/ret.ll"
  printf '%s\n' "$d/dir with space/ret.ll" > "$d/list.txt"
  grep '^#' corpus/expectations/expectations.tsv > "$d/none.tsv"
  # llubi's records of the spaced copy: the stored ones of corpus/stage0/fidelity/ret.ll, under
  # the copy's path (same contents, so the same `sha`), in the copy's shard of a records
  # directory, with the stored metadata beside it; the same record in another shard; no shard.
  mkdir -p "$d/records" "$d/misplaced" "$d/empty"
  shard=$(py scripts/difftest/records.py shard "$d/dir with space/ret.ll")
  grep -h '"file": "corpus/stage0/fidelity/ret.ll"' corpus/expectations/llubi/*.jsonl \
    | sed "s#corpus/stage0/fidelity/ret.ll#$d/dir with space/ret.ll#g" > "$d/records/$shard"
  cp "$d/records/$shard" "$d/misplaced/elsewhere.a-h.jsonl"
  for r in records misplaced empty; do
    cp corpus/expectations/llubi.meta.json "$d/$r.meta.json"
  done
  ca() { sh scripts/check.sh --no-faults --no-neg --no-pbt --seeds 0 --oracle-seeds 0 "$@"; }
  # spaced: check.sh on the spaced path must pass, with one det record per side for it.
  spaced() {
    ca --files-from "$d/list.txt" --records "$d/records" --expectations "$d/none.tsv" \
      --workdir "$d/w1" || return 1
    # (not `n`: that is the case counter)
    for side in oracle ours; do
      k=$(grep -c "dir with space/ret.ll\", \"mode\": \"det\"" "$d/w1/$side.jsonl")
      echo "$side: $k det record(s) for the spaced path"; [ "$k" -eq 1 ] || return 1
    done
  }
  if lake build --no-build llvm2lean-run > /dev/null 2>&1; then
    expect "check: a corpus path with a space (recorded llubi results)" pass "" spaced
    expect "check: a listed file without a record of llubi's" fail \
      "FAILED  difftest records" ca --files-from "$d/list.txt" --records "$d/empty" \
      --expectations "$d/none.tsv" --workdir "$d/w3"
    expect "check: a record outside its shard" fail "belongs in" ca --files-from "$d/list.txt" \
      --records "$d/misplaced" --expectations "$d/none.tsv" --workdir "$d/w5"
    cp "$d/dir with space/ret.ll" "$d/ret.ll.keep"
    printf '; changed after its record\n' >> "$d/dir with space/ret.ll"
    expect "check: a record made from the file's earlier contents" fail \
      "recorded for contents [0-9a-f]+, the file is now" ca --files-from "$d/list.txt" \
      --records "$d/records" --expectations "$d/none.tsv" --workdir "$d/w4"
    cp "$d/ret.ll.keep" "$d/dir with space/ret.ll"
    # Stored expectations where the spaced copy was allowlisted with another outcome of ours: it
    # now agrees, CHANGED; --allow-changed must reach expect.py diff.
    { cat "$d/none.tsv"
      printf '%s\tdet\tret 42\tret 41\tallowlisted\t1\n' "$d/dir with space/ret.ll"
    } > "$d/changed.tsv"
    expect "check: an allowlisted entry now agrees (CHANGED)" fail \
      "entries changed our outcome, or are allowlisted and now agree" ca \
      --files-from "$d/list.txt" --records "$d/records" --expectations "$d/changed.tsv" \
      --workdir "$d/w6"
    expect "check: control (CHANGED with --allow-changed)" pass "" ca --files-from "$d/list.txt" \
      --records "$d/records" --expectations "$d/changed.tsv" --workdir "$d/w7" --allow-changed
  else
    echo "  WRONG   check: llvm2lean-run is not up to date (lake build llvm2lean-run)"
    bad=$((bad + 1))
  fi
  # guarded FLAGS...: check.sh with --update-expectations on the one-file corpus against a copy
  # of the stored expectations: only the diff fails (every other entry is removed); status 0 iff
  # it overwrote the expectations file.
  guarded() {
    cp corpus/expectations/expectations.tsv "$d/exp.tsv"
    ca --files-from "$d/list.txt" --records "$d/records" --expectations "$d/exp.tsv" \
      --update-expectations "$@"
    if cmp -s corpus/expectations/expectations.tsv "$d/exp.tsv"; then
      echo "expectations file unchanged"; return 1
    fi
    echo "expectations file overwritten"
  }
  expect "check: --update-expectations after a failed diff" fail "not updating" \
    guarded --workdir "$d/w2"
  expect "check: control (--force-update overwrites)" pass "" guarded --force-update
  # The run above had no --workdir: it must have used a fresh mktemp directory; remove it.
  w=$(sed -n 's/.*outputs in \(.*llvm2lean-check\.[A-Za-z0-9]\{6\}\)$/\1/p' "$log" | head -1)
  n=$((n + 1))
  if [ -n "$w" ] && [ -d "$w" ]; then
    echo "  ok      check: default --workdir is a fresh directory ($w)"; rm -rf "$w"
  else
    echo "  WRONG   check: default --workdir is not a fresh mktemp directory"; bad=$((bad + 1))
  fi
  # The stub package: testdata/checkall-pkg (the Lean libraries check.sh builds, a stub corpus)
  # with this check.sh and stub scripts. stub PLANT FLAGS...: a fresh copy (its .lake kept between
  # cases), PLANT run in it, then check.sh with FLAGS (and the environment of $stub_env); status
  # 0 iff it passed and it updated the stub expectations.
  sp="$tmp/stubpkg"; stub_env=""
  stub() {
    plant=$1; shift
    [ -d "$sp/.lake" ] && mv "$sp/.lake" "$tmp/stub.lake"
    rm -rf "$sp"; cp -R "$td/checkall-pkg" "$sp"; cp lean-toolchain "$sp/"
    [ -d "$tmp/stub.lake" ] && mv "$tmp/stub.lake" "$sp/.lake"
    mkdir -p "$sp/scripts/difftest" "$sp/scripts/neg"
    mkdir -p "$sp/scripts/sjlj"
    for s in difftest/compare difftest/expect difftest/runner difftest/records difftest/os neg/neg \
             layers vocab gen-libc-names gen-tli-protos coverage reference sjlj/manifest; do
      cp "$td/checkall-stub.py" "$sp/scripts/$s.py"
    done
    # check.sh's manual stage runs FVM's citations.py from FVM's copy, which the stub package
    # does not require: a stub in its place.
    mkdir -p "$sp/.lake/packages/fvm/fvm/scripts"
    cp "$td/checkall-stub.py" "$sp/.lake/packages/fvm/fvm/scripts/citations.py"
    cp "$td/checkall-stub.sh" "$sp/scripts/difftest/run_ours.sh"
    cp "$td/checkall-stub.sh" "$sp/scripts/axioms.sh"
    cp "$td/checkall-stub.sh" "$sp/scripts/fvm-layers.sh"
    # check.sh's self-tests stage runs the readings' and the C library's recheck self-tests, which
    # need the corpus they check: stubs in their place.
    mkdir -p "$sp/scripts/llvm"
    cp "$td/checkall-stub.sh" "$sp/scripts/llvm/recheck-readings.sh"
    cp "$td/checkall-stub.sh" "$sp/scripts/llvm/recheck-libc.sh"
    cp scripts/difftest/corpus-files.sh "$sp/scripts/difftest/corpus-files.sh"
    # check.sh runs LLVM2Lean/Tests/InterpCli/maxmem.sh and exact.sh from the package on a fresh
    # llvm2lean-run: stubs that leave a marker there.
    mkdir -p "$sp/LLVM2Lean/Tests/InterpCli"
    printf ': > maxmem.ran; echo "stub maxmem.sh: ok"\n' > "$sp/LLVM2Lean/Tests/InterpCli/maxmem.sh"
    printf ': > exact.ran; echo "stub exact.sh: ok"\n' > "$sp/LLVM2Lean/Tests/InterpCli/exact.sh"
    cp scripts/check.sh "$sp/scripts/check.sh"
    (cd "$sp" && eval "$plant")
    rm -rf "$sp/w"
    # shellcheck disable=SC2086  # NAME=VALUE words
    env $stub_env sh "$sp/scripts/check.sh" --no-faults --no-pbt --workdir "$sp/w" "$@" \
      || return 1
    grep -q '^new$' "$sp/corpus/expectations/expectations.tsv" || { echo "not updated"; return 1; }
  }
  # Each failing case must also leave the stub expectations alone and run no llvm2lean-run.
  stub_refused() {
    stub "$@"; rc=$?
    if grep -q '^new$' "$sp/corpus/expectations/expectations.tsv"; then
      echo "the stub expectations were overwritten"; return 0
    fi
    if { [ -f "$sp/w/ours.jsonl.ran" ] || [ -f "$sp/maxmem.ran" ] \
         || [ -f "$sp/exact.ran" ]; } \
       && grep -q "FAILED  build" "$log"; then
      echo "the stale llvm2lean-run ran after a failed build"; return 0
    fi
    return "$rc"
  }
  # The control must also run maxmem.sh and exact.sh: the build made llvm2lean-run fresh.
  stub_ran() {
    stub "$@" || return 1
    [ -f "$sp/maxmem.ran" ] || { echo "maxmem.sh did not run on a fresh llvm2lean-run"; return 1; }
    [ -f "$sp/exact.ran" ] || { echo "exact.sh did not run on a fresh llvm2lean-run"; return 1; }
  }
  expect "check stub: control (--build --update-expectations)" pass "" \
    stub_ran : --build --update-expectations
  expect "check stub: a sorry in Tests fails --build" fail "FAILED  build \(status 1\)" \
    stub_refused 'printf "theorem Tests.bad : 2 + 2 = 5 := by sorry\n" >> LLVM2Lean/Tests.lean' \
    --build --update-expectations
  expect "check stub: a sorry in Tests fails --build --no-wfail" fail \
    "the build log has a .sorry. declaration" \
    stub_refused 'printf "theorem Tests.bad : 2 + 2 = 5 := by sorry\n" >> LLVM2Lean/Tests.lean' \
    --build --no-wfail --update-expectations
  expect "check stub: a failed build runs no stale llvm2lean-run and refuses the update" fail \
    "not updating .*failed stages: build" \
    stub_refused 'printf "def LLVM2Lean.bad : Nat := \"x\"\n" >> LLVM2Lean.lean' \
    --build --update-expectations
  stub_env=FAIL_SELFTEST=compare.py
  expect "check stub: a failed self-test refuses the update" fail \
    "not updating .*failed stages: self-test difftest/compare.py" \
    stub_refused : --build --update-expectations
  stub_env=""
  expect "check stub: --update-expectations --no-difftest is an error" fail \
    "needs the difftest stage" stub_refused : --update-expectations --no-difftest
fi

if want axioms; then
  echo "== faults: axioms"
  expect "axioms.sh --self-test" pass "" sh scripts/axioms.sh --self-test
  if ! grep -q -E "^ok +AxOrphan: failed \(sorry: AxOrphan.B.cheat" "$log"; then
    echo "  WRONG   axioms.sh --self-test has no AxOrphan case"; bad=$((bad + 1))
  fi
  for c in AxForgedKw AxForgedAdd AxForgedShape AxCertZz AxKtc AxMemo AxMainSorry AxDupSame \
           RootSorry RootAdmit RootSorryAx RootMacro RootNoRoot RootIndented RootQuoted RootKtc; do
    if ! grep -q -E "^ok +$c: failed" "$log"; then
      echo "  WRONG   axioms.sh --self-test has no $c case"; bad=$((bad + 1))
    fi
  done
fi

if want roundtrip; then
  echo "== faults: roundtrip"
  llvm=${LLVM:-$(brew --prefix llvm 2>/dev/null)/bin}
  rt=.lake/build/bin/ll-roundtrip
  r="$tmp/rt"; mkdir -p "$r/llvm"
  printf 'define i32 @main() {\n  ret i32 %%\n}\n' > "$r/parse-error.ll"
  printf 'define i32 @opt_fail_marker() {\n  ret i32 0\n}\n' > "$r/marked.ll"
  # A front end that works on the self-check's files only.
  printf '#!/bin/sh\ncase "$1" in */selfcheck/*) exec "%s" "$@" ;; esac\necho "boom" >&2; exit 3\n' \
    "$pkg/$rt" > "$r/dies"
  # An LLVM directory whose opt dies (as with a missing libLLVM), and one whose opt fails on
  # input containing `opt_fail_marker` only.
  mkdir -p "$r/llvm-dead" "$r/llvm-marked"
  ln -s "$llvm/llvm-as" "$r/llvm-dead/llvm-as"; ln -s "$llvm/llvm-as" "$r/llvm-marked/llvm-as"
  printf '#!/bin/sh\necho "dyld[1]: Library not loaded: libLLVM.dylib" >&2\nexit 134\n' > "$r/llvm-dead/opt"
  printf '#!/bin/sh\nin=$(cat)\ncase "$in" in *opt_fail_marker*) echo "opt: injected" >&2; exit 1 ;; esac\nprintf "%%s\\n" "$in" | "%s/opt" "$@"\n' \
    "$llvm" > "$r/llvm-marked/opt"
  chmod +x "$r/dies" "$r/llvm-dead/opt" "$r/llvm-marked/opt"
  rtsh() { sh LLVM2Lean/Tests/Frontend/roundtrip.sh "$@"; }
  expect "roundtrip: control (a good file)" pass "" rtsh -x "$rt" corpus/stage0/fidelity/ret.ll
  expect "roundtrip: control (--negative, a parse error)" pass "" \
    rtsh -x "$rt" --negative "$r/parse-error.ll"
  expect "roundtrip: --negative with a missing executable" fail \
    "self-check failed: a known-good module does not round-trip" \
    rtsh -x /nonexistent/ll-roundtrip --negative "$r/parse-error.ll"
  expect "roundtrip: an opt that dies" fail "self-check failed: .*OPT-FAIL" \
    env LLVM="$r/llvm-dead" sh LLVM2Lean/Tests/Frontend/roundtrip.sh -x "$rt" corpus/stage0/fidelity/ret.ll
  expect "roundtrip: --negative, a front end that dies on the file" fail \
    "ERROR .*the front end failed \(status 3\) without a parse error" \
    rtsh -x "$r/dies" --negative "$r/parse-error.ll"
  expect "roundtrip: an opt that fails on one file" fail "OPT-FAIL .*marked.ll: opt failed" \
    env LLVM="$r/llvm-marked" sh LLVM2Lean/Tests/Frontend/roundtrip.sh -x "$rt" "$r/marked.ll"
fi

if want corpus; then
  echo "== faults: corpus"
  # stage NAME TEXT: a one-file stage directory; run.sh on it.
  stage() {
    s="$tmp/stage-$1"; mkdir -p "$s/ll"; printf '%b' "$2" > "$s/ll/a.ll"
    sh scripts/corpus/run.sh "$s"
  }
  expect "corpus run.sh: control (one agreeing file)" pass "" \
    stage agree 'define i32 @main() {\n  ret i32 0\n}\n'
  expect "corpus run.sh: no compared pair (no main on either side)" fail \
    "compare.py FAILED \(status 1\)" stage nomain 'define i32 @f() {\n  ret i32 0\n}\n'
  # reuse NAME SED: the agreeing stage's llubi records, edited by SED, reused through ORACLE_JSONL
  # by a copy of that stage.
  reuse() {
    s="$tmp/stage-reuse-$1"; mkdir -p "$s/ll"; cp "$tmp/stage-agree/ll/a.ll" "$s/ll/a.ll"
    sed "s#$tmp/stage-agree/#$s/#g" "$tmp/stage-agree/results/oracle.jsonl" | sed "$2" \
      > "$s/oracle.jsonl"
    ORACLE_JSONL="$s/oracle.jsonl" sh scripts/corpus/run.sh "$s"
  }
  expect "corpus run.sh: control (ORACLE_JSONL made with the current llubi flags)" pass "" \
    reuse same 's/^//'
  expect "corpus run.sh: ORACLE_JSONL made with another det flag" fail \
    "made with other llubi flags" reuse stale 's/--fuse-fmuladd=false/--fuse-fmuladd=true/'
  # twin NAME YES: a one-file stage whose module calls strlen, a built-in of ours that llubi lacks,
  # with (YES = yes) the twin scripts/corpus/build.py writes, ll/oracle/a.ll, which defines it.
  twin() {
    s="$tmp/stage-twin-$1"; mkdir -p "$s/ll/oracle"
    cat > "$s/ll/a.ll" <<'LL'
@s = constant [4 x i8] c"abc\00"
declare i64 @strlen(ptr)
define i32 @main() {
  %n = call i64 @strlen(ptr @s)
  %r = trunc i64 %n to i32
  ret i32 %r
}
LL
    if [ "$2" = yes ]; then
      sed 's/^declare i64 @strlen(ptr)$//' "$s/ll/a.ll" > "$s/ll/oracle/a.ll"
      cat >> "$s/ll/oracle/a.ll" <<'LL'
define i64 @strlen(ptr %p) {
entry:
  br label %loop
loop:
  %i = phi i64 [0, %entry], [%j, %loop]
  %q = getelementptr i8, ptr %p, i64 %i
  %c = load i8, ptr %q
  %j = add i64 %i, 1
  %z = icmp eq i8 %c, 0
  br i1 %z, label %done, label %loop
done:
  ret i64 %i
}
LL
    fi
    sh scripts/corpus/run.sh "$s"
  }
  expect "corpus run.sh: llubi runs the twin that defines strlen (oracle.py --twin-dir)" pass "" \
    twin with yes
  expect "corpus run.sh: without its twin llubi cannot run the module (no compared pair)" fail \
    "compare.py FAILED \(status 1\)" twin without no
fi

if want libcnames; then
  echo "== faults: libcnames"
  # gen DIR: a copy of the generator, its data, the generated file and the Lean tables it checks
  # under DIR (the generator finds them from its own path).
  gen() {
    rm -rf "$1"; mkdir -p "$1/scripts" "$1/LLVM2Lean/IR/Syntax/StdLib"
    cp scripts/gen-libc-names.py "$1/scripts/"; cp -R scripts/libc-names "$1/scripts/"
    cp LLVM2Lean/IR/Syntax/StdLib/Names.lean "$1/LLVM2Lean/IR/Syntax/StdLib/"
    for t in IR/Syntax/Builtin.lean IR/Sem/Eh.lean IR/Concurrency/ThreadLib.lean \
             IR/Value/Float/Ops.lean; do
      mkdir -p "$1/LLVM2Lean/$(dirname $t)"; cp "LLVM2Lean/$t" "$1/LLVM2Lean/$t"
    done
  }
  g="$tmp/libcnames"
  gen "$g"
  expect "libc-names: control (the committed file)" pass "" py "$g/scripts/gen-libc-names.py" --check
  gen "$g"; printf 'libc.so.6\tT\tnew_function\n' >> "$g/scripts/libc-names/glibc-2.39.tsv"
  expect "libc-names: a function added to a dump" fail "differs from the generator" \
    py "$g/scripts/gen-libc-names.py" --check
  gen "$g"; grep -v '^readlinkat$' LLVM2Lean/IR/Syntax/StdLib/Names.lean > "$g/LLVM2Lean/IR/Syntax/StdLib/Names.lean"
  expect "libc-names: a name deleted from the generated file" fail "differs from the generator" \
    py "$g/scripts/gen-libc-names.py" --check
  gen "$g"; printf 'readlinkat\texported\n' >> "$g/scripts/libc-names/hand.tsv"
  expect "libc-names: a hand-list row naming an exported function" fail "drop its row" \
    py "$g/scripts/gen-libc-names.py" --check
  gen "$g"; sed 's/"__cxa_get_exception_ptr"/"__cxa_get_exception_pt"/' LLVM2Lean/IR/Sem/Eh.lean \
    > "$g/LLVM2Lean/IR/Sem/Eh.lean"
  expect "libc-names: a misspelt runtime table name a prefix covers" fail "no dumped library exports" \
    py "$g/scripts/gen-libc-names.py" --check
  # tli DIR: a copy of gen-tli-protos.py, its table and the generated file under DIR.
  tli() {
    rm -rf "$1"; mkdir -p "$1/scripts/libc-names" "$1/LLVM2Lean/IR/Syntax/StdLib"
    cp scripts/gen-tli-protos.py "$1/scripts/"
    cp scripts/libc-names/tli.tsv "$1/scripts/libc-names/"
    cp LLVM2Lean/IR/Syntax/StdLib/Tli.lean "$1/LLVM2Lean/IR/Syntax/StdLib/"
  }
  g="$tmp/tli"
  tli "$g"
  expect "tli-protos: control (the committed file)" pass "" \
    py "$g/scripts/gen-tli-protos.py" --check
  tli "$g"; awk -F '\t' -v OFS='\t' '$1 == "qsort" { $3 = "Ptr SizeT Ptr" } 1' \
    scripts/libc-names/tli.tsv > "$g/scripts/libc-names/tli.tsv"
  expect "tli-protos: a prototype changed in the table" fail "differs from the generator" \
    py "$g/scripts/gen-tli-protos.py" --check
  tli "$g"
  grep -v '^qsort ' LLVM2Lean/IR/Syntax/StdLib/Tli.lean > "$g/LLVM2Lean/IR/Syntax/StdLib/Tli.lean"
  expect "tli-protos: a function deleted from the generated file" fail \
    "differs from the generator" py "$g/scripts/gen-tli-protos.py" --check
fi

echo "== faults: $n cases, $bad wrong"
# A run of no case checked nothing: it fails too.
[ "$n" -gt 0 ] && [ "$bad" -eq 0 ]
