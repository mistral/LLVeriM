#!/bin/sh
# The package's gate: every check that needs Lean, Lake and Python 3 only, and no LLVM tool, no
# tools cache and no network (but for Lake's own dependencies), so that CI can run it. The checks
# against LLVM's tools are experiments whose results are recorded in the package; they rerun
# through scripts/llvm/. Runs every selected stage, even after a failure, prints one line per
# stage, and exits 1 if any stage failed.
#
#   sh scripts/check.sh [--build [--no-wfail] [--half]] [--only STAGE[,STAGE...]] [--no-faults]
#                       [--no-difftest] [--no-neg] [--no-pbt] [--seeds K] [--oracle-seeds K]
#                       [--jobs N] [--workdir DIR] [--update-expectations [--force-update]]
#                       [--allow-removed] [--allow-lost] [--allow-changed]
#                       [--files-from LIST] [--expectations FILE] [--records DIR|FILE]
#
# Stages, in order (`--only` keeps the named ones: build, half, self-tests, layers, vocab,
# libc-names, tli-protos, manual, test-driver, faults, difftest, neg, pbt; `lake test` runs
# `--only difftest,neg`):
#   build        (--build; off by default: it compiles the whole library) `lake build --wfail
#                $targets`: the side libraries and their tests ($sides: the proof kit, ProofKit
#                ProofKitTests, and the staged libraries; FVM's core and libraries are package
#                fvm's), then LLVM2Lean Tests Validations
#                llvm2lean-run BenchProofs, the top library LLVMKit and its tests LLVMKitTests,
#                and CaseStudies (each library's modules are the folder of its root, lakefile.toml). A warning fails it, including one that Lake replays from a cached
#                module, so a test closed by `sorry` fails the build;
#                `--no-wfail` drops --wfail, but a "declaration uses `sorry`" line in the build
#                log still fails the stage. Then `sh scripts/axioms.sh $axlibs`, the same
#                libraries and Interp: the package's constants replayed through the kernel, and
#                every constant of the modules of the libraries (theorems, defs,
#                instances, private and internal names; every module under each library's
#                directory, imported by a root or not, and Interp) may use only propext,
#                Classical.choice and Quot.sound (BenchProofs and CaseStudies also their
#                reviewed `bv_decide` certificates; the kits ProofKit and LLVMKit are libraries,
#                not user proofs, and may use none)
#   half         (off by default: --half with --build, after the build passed; or --only half,
#                which builds the modules' imports first) `lake lean FILE -- -DmaxHeartbeats=100000`
#                on each module of $halfmods, the proofs split to pass at half the default
#                heartbeats (100000 of 200000; checked over every module): a proof
#                that grows back toward the limit fails here, before a Lean release or a slower
#                machine pushes it over. A `set_option maxHeartbeats` inside a module still
#                applies. About 2.5 minutes on 8 CPUs (Intrinsic 9 s, WfCall 27 s, LogShape 88 s,
#                TicksSem 13 s)
#   self-tests   compare.py, expect.py, runner.py, records.py and os.py --self-test (the compare.py
#                fixtures in scripts/difftest/testdata/, degenerate runs, rejected valid IR,
#                stale and missing records), scripts/neg/neg.py, scripts/layers.py and
#                scripts/vocab.py --self-test, scripts/llvm/recheck-readings.sh --self-test (the
#                readings' recheck on stub tools, and the ledger's cases and llubi.tsv in step);
#                scripts/llvm/recheck-libc.sh --self-test (the C library's recheck on a stub
#                compiler, and the second table's probes and outputs in step);
#                then LLVM2Lean/Tests/InterpCli/maxmem.sh, the command line's
#                heap cap (`--max-mem`) at each of llvm2lean-run's run sites, in the default run
#                and under --relaxed, and LLVM2Lean/Tests/InterpCli/exact.sh, the default run's verdicts on
#                the alias-metadata litmus files (no flag, --exact and --relaxed), on a fresh
#                llvm2lean-run only (both skipped when the executable is stale or the build failed:
#                a stale one must not be run)
#   layers       `python3 -I scripts/layers.py`: every import goes to the importer's layer or a
#                lower one (LLVM < top, FVM outside the layers and its tests imported by no
#                module; the LLVM instance's library a table of nodes, acyclic also by
#                directory, its semantics reaching no proof, each import across nodes one its row
#                reaches, the imports it rejects today listed in scripts/layers-allow.txt, a row
#                that matches none failing; the user proofs import no test;
#                the side libraries beside the layers, each importing what its row of SIDE_LIBS
#                allows: the kit ProofKit imported by the top only, a staged library by the
#                instance too, its tests by no other module, its review point not reached by the
#                package's version; the top library LLVMKit importing of the top only itself; LLVM2Lean's
#                tests and validations importing neither kit; only a validation importing a
#                validation), tests included, so that each layer can move to another repository
#                on its own. Then `sh scripts/fvm-layers.sh`: FVM's gate of a language
#                (`layers.py --language layers.toml`, in FVM's copy in .lake/packages/fvm) on the
#                package's own modules: the code imports no test or validation, the tests no
#                validation, only the FVM libraries of the row. Reads the import headers only,
#                about 1 s each
#   vocab        `python3 -I scripts/vocab.py`: the code (not the comments) of the language-free
#                libraries (ProofKit, and each staged library with its tests; FVM checks its own)
#                names no LLVM or C word (`poison`, `noalias`, `malloc`, attribute names, C
#                section numbers ...) outside scripts/vocab-allow.txt, each row of which carries
#                its reason and still matches a hit. About 1 s
#   libc-names   `python3 -I scripts/gen-libc-names.py --check`: the standard-library guard's
#                generated names (LLVM2Lean/IR/Syntax/StdLib/Names.lean) are the generator's output
#                over the pinned symbol dumps, hand list and prefixes in scripts/libc-names/.
#                Under 1 s
#   tli-protos   `python3 -I scripts/gen-tli-protos.py --check`: the table of library functions
#                LLVM recognises (LLVM2Lean/IR/Syntax/StdLib/Tli.lean) is the generator's output
#                over the pinned TargetLibraryInfo table, scripts/libc-names/tli.tsv. Under 1 s
#   manual       the manual's generated parts and the citations of it: `python3 -I
#                scripts/coverage.py --check`, the coverage table
#                (docs/LLVM2LeanManual/Semantics/CoverageTable.lean) is the generator's output over
#                the code and scripts/coverage/, and every refusal and `unsupported` site has its
#                row; `python3 -I scripts/reference.py --check`, the Reference's list of modules
#                (docs/LLVM2LeanManual/Reference/Modules.lean) is the generator's output over the
#                modules' docstrings and scripts/reference/homes.tsv, and every module has a
#                docstring and a home; then FVM's `citations.py --root .`, from FVM's copy in
#                .lake/packages/fvm: every citation of this manual or FVM's, in the code, the
#                scripts and the docs, names a chapter and a heading that exist (CONTRIBUTING.md,
#                "Citations"). About 3 s
#   test-driver  `lake check-test`: `lake test` has its driver (lakefile.toml, `llvm2lean_test`)
#   faults       (--no-faults skips it; about 2 min) `sh scripts/difftest/faults.sh --only
#                difftest --only check --only axioms --only libcnames`: every check on a
#                deliberately broken input must FAIL, for the planted reason (faults.sh's header
#                lists the cases: compare.py, expect.py, records.py, this script in a stub
#                package, axioms.sh, the generators' --check); the groups that need LLVM's tools,
#                roundtrip and corpus, run outside this gate
#   difftest     corpus stages S0-S2 (scripts/difftest/corpus-files.sh), listed one per line in
#                WORKDIR/files.txt and passed with --files-from (no word splitting): llubi's
#                recorded results (the shards of corpus/expectations/llubi/, or --records
#                DIR|FILE, with its .meta.json beside it; `records.py select`: a record outside
#                its shard, or a listed file without a record for one of its
#                modes, det and seed:0..K-1 with --seeds K, default 3, or with one made from other
#                contents or with other llubi flags fails the stage: rerun
#                scripts/llvm/llubi-records.sh on it), ours (run_ours.sh, -j N, --oracle-seeds
#                K, default 3; --jobs N, default 2; llvm2lean-run's default run, exact: alias
#                metadata judged, so a file whose metadata it cannot judge is ours `unsupported`,
#                where llubi ignores the metadata), compare.py with corpus/allowlist.txt and
#                `--files` (each side must have one record per listed file and mode; 0 compared
#                pairs or a file without our records fails; `rejected-valid` fails), then
#                `expect.py diff` against corpus/expectations/expectations.tsv (a NEW FAIL, a
#                failing entry, a LOST entry -- compared before, not compared now --, a removed
#                entry or a CHANGED entry -- our outcome changed (our own timeout counts),
#                other than to or from a resource death, or an allowlisted entry now
#                agrees -- fails;
#                --allow-lost, --allow-removed and --allow-changed accept those, for a deliberate
#                loss of coverage, corpus shrink or change of our results). Without --build, a
#                stale llvm2lean-run fails the stage rather than being rebuilt; with --build, so
#                does a failed build. Raw outputs go to --workdir (default: a new `mktemp -d`
#                directory).
#                --update-expectations copies the new expectations over the stored file once
#                every stage has run, and refuses if any stage failed unless --force-update; it is
#                a usage error with --no-difftest. `--files-from LIST` runs the files of LIST (one
#                path per line) instead of S0-S2, `--expectations FILE` diffs against (and
#                updates) FILE instead of the stored expectations, and `--records DIR|FILE` reads
#                llubi's records from DIR's shards or FILE: for tests of the harness
#                (scripts/difftest/faults.sh)
#   neg          (--no-neg skips it) the negative corpus (docs: fidelity, "The negative corpus"):
#                `python3 -I scripts/neg/neg.py run` over corpus/neg/manifest.tsv, whose LLVM
#                inputs are vendored under corpus/neg/llvm/ (its README), 2 runs at a time, 60 s
#                and 2048 MiB of RSS per run. Fails if llvm2lean-run accepts (or crashes on) an input
#                that LLVM rejects and that the reviewed corpus/neg/known.tsv does not list. About
#                5 s
#   pbt          (--build; --no-pbt skips it) `lake test` in scripts/pbt/, the property-based tests
#                (a package of its own over this one and Plausible; scripts/pbt/README.md): 12
#                properties, 40,000 cases
#
# Resource caps: ours 10^7 steps, 60 s and 2048 MiB of RSS per run, --jobs runs at a time
# (default 2); llubi's records were made under the same caps
# (llubi's --max-steps=10^7 and --max-mem=256 MiB; corpus/expectations/llubi.meta.json).
set -u
cd "$(dirname "$0")/.."
pkg=$(pwd)

build=0; wfail=--wfail; half=0; faults=1; difftest=1; neg=1; pbt=1; seeds=3; oseeds=3; jobs=2
update=0; force=0; allow_removed=""; allow_lost=""; allow_changed=""
files_from=""; only=""
expectations=corpus/expectations/expectations.tsv; records=corpus/expectations/llubi
work=""
while [ $# -gt 0 ]; do
  case "$1" in
    --build) build=1; shift ;;
    --wfail) wfail=--wfail; shift ;;  # the default; kept for older command lines
    --no-wfail) wfail=""; shift ;;
    --half) half=1; shift ;;
    --only) only="$only $(printf '%s' "$2" | tr ',' ' ')"; shift 2 ;;
    --no-faults) faults=0; shift ;;
    --no-difftest) difftest=0; shift ;;
    --no-neg) neg=0; shift ;;
    --no-pbt) pbt=0; shift ;;
    --seeds) seeds=$2; shift 2 ;;
    --oracle-seeds) oseeds=$2; shift 2 ;;
    --jobs) jobs=$2; shift 2 ;;
    --workdir) work=$2; shift 2 ;;
    --update-expectations) update=1; shift ;;
    --force-update) force=1; shift ;;
    --allow-removed) allow_removed=--allow-removed; shift ;;
    --allow-lost) allow_lost=--allow-lost; shift ;;
    --allow-changed) allow_changed=--allow-changed; shift ;;
    --files-from) files_from=$2; shift 2 ;;
    --expectations) expectations=$2; shift 2 ;;
    --records) records=$2; shift 2 ;;
    *) echo "check.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
# want STAGE: STAGE is selected (every stage without --only).
want() { [ -z "$only" ] && return 0; case " $only " in *" $1 "*) return 0 ;; esac; return 1; }
[ "$difftest" = 1 ] && want difftest || difftest=0
[ "$neg" = 1 ] && want neg || neg=0
[ "$faults" = 1 ] && want faults || faults=0
[ "$pbt" = 1 ] && want pbt || pbt=0
if [ "$update" = 1 ] && [ "$difftest" = 0 ]; then
  # The update needs the difftest's new expectations.
  echo "check.sh: --update-expectations needs the difftest stage (drop --no-difftest)" >&2
  exit 2
fi
if [ -z "$work" ]; then work=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-check.XXXXXX") || exit 2; fi
records=${records%/}; meta=${records%.jsonl}.meta.json  # beside the directory or the file

failed=""
report=""
stage() {  # stage NAME STATUS: record one stage's result
  if [ "$2" -eq 0 ]; then report="$report
  ok      $1"
  else report="$report
  FAILED  $1 (status $2)"; failed="$failed $1"; fi
}
skip() { report="$report
  skipped $1"; }

# The libraries of the build and of the axiom gate, in dependency order: the side libraries with
# their tests (over FVM: the proof kit, then the staged libraries, which LLVM2Lean imports), then
# LLVM2Lean, its tests and validations, the bench proofs,
# the top library LLVMKit (over LLVM2Lean and ProofKit) with its tests, and the case studies (over
# LLVMKit); the build adds the interpreter's executable, the gate its library. The kits are
# libraries, not user proofs: axioms.sh accepts no `bv_decide` certificate in them.
sides="ProofKit ProofKitTests FrameWrap FrameWrapTests"
targets="$sides LLVM2Lean Tests Validations llvm2lean-run BenchProofs LLVMKit LLVMKitTests CaseStudies"
axlibs="$sides LLVM2Lean Tests Validations BenchProofs LLVMKit LLVMKitTests CaseStudies Interp"

build_ok=0
if [ "$build" = 1 ] && want build; then
  echo "== build: lake build $wfail $targets"
  mkdir -p "$work"
  # Stream the log and keep it: a "declaration uses `sorry`" line fails the stage even without
  # --wfail. Lake replays the warnings of cached modules.
  { lake build $wfail $targets; echo "$?" > "$work/build.status"; } \
    2>&1 | tee "$work/build.log"
  rc=$(cat "$work/build.status" 2>/dev/null || echo 1)
  if [ "$rc" -eq 0 ] && grep -q 'declaration uses .sorry.' "$work/build.log"; then
    echo "check.sh: the build log has a \`sorry\` declaration" >&2; rc=1
  fi
  stage build "$rc"
  [ "$rc" -eq 0 ] && build_ok=1
  echo "== axioms: sh scripts/axioms.sh $axlibs"
  sh scripts/axioms.sh $axlibs; stage axioms $?
elif want build; then
  skip "build, axioms (pass --build)"
fi

# The modules whose proofs were split to pass at half the default heartbeats: the intrinsic step's
# kept state (`keeps_intrinsicExec_2`'s cases), the C library's frees and `printf`
# (`wfK_freeGuard`, `wfK_libcPrintf`), the log's suspensions (`leave_susp`), the ticks' reads
# (`TickReadAt.ite_of`) and the relocation walk (join points walked once, `walk_have`).
halfmods="LLVM2Lean/IR/CallKept/Intrinsic.lean LLVM2Lean/IR/CallKept/WfCall.lean
LLVM2Lean/IR/Concurrency/Bind/LogShape.lean LLVM2Lean/IR/Concurrency/Bind/TicksSem.lean
LLVM2Lean/IR/Refine/Reloc/Call.lean LLVM2Lean/IR/Refine/Reloc/Ops.lean
LLVM2Lean/IR/Refine/Reloc/Step.lean LLVM2Lean/IR/Refine/Reloc/Env.lean
LLVM2Lean/IR/Progress/Rule2.lean LLVM2Lean/IR/Spec/Run.lean LLVM2Lean/IR/Spec/KeepsOs/Fn.lean
LLVM2Lean/IR/Spec/KeepsSig/Fn.lean
LLVM2Lean/IR/Concurrency/Bind/RedrawSem.lean LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/CtlNoRoot.lean
LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/CtlAtexit.lean
LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/CtlInit.lean LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/Grp.lean
LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/CtlState.lean
LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/ViewsCtl.lean
LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/CtlLink.lean
LLVM2Lean/IR/Concurrency/Bind/ThreadWalk/ViewsLib.lean"
# Run by --only half, or by --half after a build that passed.
half_run=0
if [ -n "$only" ]; then half_run=1
elif [ "$build" = 1 ] && [ "$half" = 1 ] && [ "$build_ok" = 1 ]; then half_run=1; fi
if want half && [ "$half_run" = 1 ]; then
  rc=0
  for f in $halfmods; do
    echo "== half: lake lean $f -- -DmaxHeartbeats=100000"
    lake lean "$f" -- -DmaxHeartbeats=100000 || rc=1
  done
  stage half "$rc"
elif want half; then
  if [ "$build" = 0 ]; then skip "half (pass --build --half, or --only half)"
  elif [ "$half" = 0 ]; then skip "half (pass --half)"
  else skip "half (the build failed)"; fi
fi

# llvm2lean-run is fresh after a build stage that passed, or, without --build, if Lake finds it up
# to date. A failed build leaves the previous executable, which must not be run.
fresh=0
if [ "$build" = 1 ] && want build; then fresh=$build_ok
elif lake build --no-build llvm2lean-run > /dev/null 2>&1; then fresh=1; fi

if want self-tests; then
  for t in difftest/compare difftest/expect difftest/runner difftest/records difftest/os neg/neg layers vocab sjlj/manifest; do
    echo "== self-test: $t.py"
    python3 -I "scripts/$t.py" --self-test; stage "self-test $t.py" $?
  done
  echo "== corpus/sjlj: python3 -I scripts/sjlj/manifest.py check"
  python3 -I scripts/sjlj/manifest.py check; stage "sjlj manifest" $?
  echo "== self-test: sh scripts/llvm/recheck-readings.sh --self-test"
  sh scripts/llvm/recheck-readings.sh --self-test; stage "self-test recheck-readings.sh" $?
  echo "== self-test: sh scripts/llvm/recheck-libc.sh --self-test"
  sh scripts/llvm/recheck-libc.sh --self-test; stage "self-test recheck-libc.sh" $?
  # The command line's heap cap reaches each of llvm2lean-run's run sites (in the default run
  # `runFileExact`, `runLaunchExact` under `det` and under `--sched-seed`; under `--relaxed`
  # `runFile`, `runLaunchFile` under both): checked on the executable, since the Lean guards of
  # LLVM2Lean/Tests/InterpCli stop at those functions.
  if [ "$fresh" = 1 ]; then
    echo "== self-test: sh LLVM2Lean/Tests/InterpCli/maxmem.sh"
    sh LLVM2Lean/Tests/InterpCli/maxmem.sh; stage "self-test InterpCli/maxmem.sh" $?
    # The default run's verdicts on the alias-metadata litmus files, through the command line
    # (the Lean guards of LLVM2Lean/Tests/InterpCli/AliasMd.lean stop at runFileExact and runFile).
    echo "== self-test: sh LLVM2Lean/Tests/InterpCli/exact.sh"
    sh LLVM2Lean/Tests/InterpCli/exact.sh; stage "self-test InterpCli/exact.sh" $?
    # The non-local jump twins through the command line, against corpus/sjlj/interp.tsv.
    echo "== corpus/sjlj: python3 -I scripts/sjlj/manifest.py twins"
    python3 -I scripts/sjlj/manifest.py twins; stage "sjlj twins" $?
  else
    skip "self-test InterpCli/maxmem.sh (llvm2lean-run not up to date, or the build failed)"
    skip "self-test InterpCli/exact.sh (llvm2lean-run not up to date, or the build failed)"
    skip "sjlj twins (llvm2lean-run not up to date, or the build failed)"
  fi
fi

if want layers; then
  echo "== layers: python3 -I scripts/layers.py"
  python3 -I scripts/layers.py; stage "layers (imports follow the layers)" $?
  echo "== layers: sh scripts/fvm-layers.sh (FVM's row of the language, layers.toml)"
  sh scripts/fvm-layers.sh; stage "layers (FVM's gate of a language)" $?
fi

if want vocab; then
  echo "== vocab: python3 -I scripts/vocab.py"
  python3 -I scripts/vocab.py
  stage "vocab (no LLVM or C words in the language-free libraries)" $?
fi

if want libc-names; then
  echo "== libc-names: python3 -I scripts/gen-libc-names.py --check"
  python3 -I scripts/gen-libc-names.py --check
  stage "libc-names (the generated library names match their symbol dumps)" $?
fi

if want tli-protos; then
  echo "== tli-protos: python3 -I scripts/gen-tli-protos.py --check"
  python3 -I scripts/gen-tli-protos.py --check
  stage "tli-protos (the table of library functions LLVM recognises matches its pinned table)" $?
fi

if want manual; then
  echo "== manual: python3 -I scripts/coverage.py --check"
  python3 -I scripts/coverage.py --check
  stage "manual coverage (the coverage table matches the code)" $?
  echo "== manual: python3 -I scripts/reference.py --check"
  python3 -I scripts/reference.py --check
  stage "manual reference (the list of modules matches the code)" $?
  cit=.lake/packages/fvm/fvm/scripts/citations.py
  echo "== manual: python3 -I $cit --root ."
  if [ -f "$cit" ]; then
    python3 -I "$cit" --root .
    stage "manual citations (each cited chapter and heading exists)" $?
  else
    echo "check.sh: no $cit (lake build fetches FVM)" >&2
    stage "manual citations (no copy of FVM)" 2
  fi
fi

if want test-driver; then
  echo "== test-driver: lake check-test"
  lake check-test; stage "test-driver (lake check-test: \`lake test\` has its driver)" $?
fi

if [ "$faults" = 1 ]; then
  echo "== faults: sh scripts/difftest/faults.sh --only difftest --only check --only axioms --only libcnames"
  sh scripts/difftest/faults.sh --only difftest --only check --only axioms --only libcnames
  stage "faults (broken inputs must fail)" $?
elif want faults; then
  skip "faults (--no-faults)"
fi

if [ "$difftest" = 1 ]; then
  mkdir -p "$work"
  files="$work/files.txt"
  if [ -n "$files_from" ]; then
    grep -v '^[[:space:]]*$' "$files_from" > "$files"
  else
    sh scripts/difftest/corpus-files.sh > "$files"
  fi
  echo "== difftest: $(wc -l < "$files" | tr -d ' ') files ${files_from:-of corpus stages S0-S2}," \
    "llubi's records $records, outputs in $work"
  # A file left by an earlier run in the same --workdir must not stand in for a missing one.
  for f in oracle.jsonl ours.jsonl results.jsonl summary.json expectations.tsv; do
    rm -f "$work/$f"
  done
  if [ "$fresh" = 0 ]; then
    echo "check.sh: llvm2lean-run is not up to date (or the build failed); rerun with --build" >&2
    stage "difftest (stale llvm2lean-run)" 1
  else
    python3 -I scripts/difftest/records.py select "$records" --files "$files" --seeds "$seeds" \
      --max-steps 10000000 --max-mem 268435456 -o "$work/oracle.jsonl"
    rec=$?
    stage "difftest records (llubi's, recorded: a current record per file and mode)" "$rec"
    sh scripts/difftest/run_ours.sh --no-build -j "$jobs" --fuel 10000000 -t 60 --max-rss-mb 2048 \
      --oracle-seeds "$oseeds" -o "$work/ours.jsonl" --files-from "$files"
    stage "difftest ours (llvm2lean-run)" $?
    if [ "$rec" -ne 0 ]; then
      skip "difftest compare and expectations (no records for every listed file)"
    else
      python3 -I scripts/difftest/compare.py "$work/oracle.jsonl" "$work/ours.jsonl" \
        --allowlist corpus/allowlist.txt --jsonl "$work/results.jsonl" \
        --summary-json "$work/summary.json" \
        --files "$files" --seeds "$seeds" --oracle-seeds "$oseeds"
      stage "difftest compare (and one record per file and mode)" $?
      version=$(python3 -I scripts/difftest/records.py version "$meta")
      python3 -I scripts/difftest/expect.py build "$work/oracle.jsonl" "$work/ours.jsonl" \
        "$work/results.jsonl" -o "$work/expectations.tsv" --llubi-version "$version"
      stage "difftest expectations build" $?
      echo "== expectations: diff against $expectations"
      python3 -I scripts/difftest/expect.py diff "$expectations" "$work/expectations.tsv" \
        $allow_removed $allow_lost $allow_changed
      stage "difftest expectations diff" $?
    fi
  fi
elif want difftest; then
  skip "difftest (--no-difftest)"
fi

if [ "$neg" = 1 ]; then
  mkdir -p "$work"
  echo "== neg: corpus/neg/manifest.tsv against corpus/neg/known.tsv, outputs in $work"
  if [ "$fresh" = 0 ]; then
    echo "check.sh: llvm2lean-run is not up to date (or the build failed); rerun with --build" >&2
    stage "neg (stale llvm2lean-run)" 1
  else
    python3 -I scripts/neg/neg.py run -j "$jobs" --fuel 10000000 -t 60 --max-rss-mb 2048 \
      --jsonl "$work/neg.jsonl" --summary-json "$work/neg-summary.json"
    stage "neg (negative corpus)" $?
  fi
elif want neg; then
  skip "neg (--no-neg)"
fi

if [ "$pbt" = 1 ] && [ "$build" = 1 ]; then
  echo "== pbt: (cd scripts/pbt && lake test)"
  (cd scripts/pbt && lake test); stage "pbt (property-based tests)" $?
elif [ "$pbt" = 1 ]; then
  skip "pbt (pass --build)"
elif want pbt; then
  skip "pbt (--no-pbt)"
fi

# The update comes last, so that every stage can refuse it: a failed build
# ran no fresh executable, and a failed self-test, fault or neg stage means the harness or the
# semantics is broken (a failed layers stage, that the package's structure is).
if [ "$update" = 1 ]; then
  if [ -n "$failed" ] && [ "$force" = 0 ]; then
    echo "check.sh: not updating $expectations: failed stages:$failed" \
      "(pass --force-update to overwrite anyway)" >&2
    stage "update expectations (refused: a stage failed)" 1
  elif [ -f "$work/expectations.tsv" ]; then
    cp "$work/expectations.tsv" "$expectations"
    echo "updated $expectations"
  else
    echo "check.sh: no new expectations to copy" >&2
    stage "update expectations (nothing built)" 1
  fi
fi

echo "
== check:$report"
if [ -n "$failed" ]; then
  echo "FAILED:$failed"
  exit 1
fi
echo "all selected stages passed"
