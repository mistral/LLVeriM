#!/bin/sh
# Experiment: LLVM's readings rechecked against a release. Reruns the cases of corpus/llvm-readings/
# (whose README is the ledger of readings) with a release's tools and lists the ledger rows whose
# evidence changed.
#
#   sh scripts/llvm/recheck-readings.sh [--tools DIR] [--dir DIR] [--write] RELEASE [CASE...]
#   sh scripts/llvm/recheck-readings.sh --self-test
#
# CASE is a case id (`c49`), an input's name (`c49-zero-null-phi-load`) or a ledger row (`R10`: its
# cases); default every input (a `c*.ll` with no pass in its name). For each case:
#   - `llvm-as` and `opt -passes=verify` accept the input;
#   - `opt -O2 -S` and, for each pass of the input's `; PASSES:` line, `opt -passes=<pass> -S` print
#     the stored `<case>.O2.ll` and `<case>.<pass>.ll` byte for byte. opt runs in the directory of
#     the input on its bare file name, as the stored outputs were made, so their `ModuleID` and
#     `source_filename` lines name the input alone: nothing is normalised;
#   - with a `; CODEGEN: FLAGS` line, `clang FLAGS -S -o -` on the input, the same way, prints the
#     stored `<case>.codegen.s`: the back end's reading, for a row a pass alone does not settle;
#   - llubi (`--deterministic --max-steps=200000 --max-stack-depth=256 --max-mem=268435456`, the
#     README's caps) on the input and on each fresh output gives the outcome that `llubi.tsv`
#     records for that module (module TAB outcome; with the input's `; ENTRIES: F G ...` line, one
#     run per entry function, `--entry-function=F`, keyed `<module>@F`), the first that applies:
#     `timeout` (60 s);
#     `crash S TEXT` (llubi died of signal S, its status 128 + S, such as a segmentation fault,
#     `crash 11`); `ub TEXT` (llubi's line `Immediate UB detected: TEXT`); `error N TEXT` (llubi
#     failed with status N, 1 for each of llubi's own failures, or the program wrote to standard
#     error and exited with N); `exit N` (llubi's status N). TEXT is the first line of llubi's
#     standard error that is neither its stack trace nor LLVM's crash report (`PLEASE submit`,
#     `Stack dump`, numbered frames), without a leading `Error: ` or `error: `, and may be empty
#     for a crash; runs of blanks count as one. The program's own output is not compared.
# Also checked on every run, of one case or row too, over the whole directory: each stored output
# belongs to an input and a pass of its `; PASSES:` line, each llubi.tsv line names a stored module
# and no module has two, and each case a ledger row cites exists. Each tool run has 60 s and
# 2 GiB of address space. The script prints each difference (the text diffs are in the work
# directory it prints), then the ledger rows that cite a changed case and, after a run of every
# case, the rows with no case (`none`), whose source citations are re-read by hand at a new release.
# Exit 0: nothing changed; 1: an output or outcome changed or a file is missing; 2: usage, or a tool
# missing or not RELEASE's.
#
#   --tools DIR  the directory of opt, llvm-as, llubi and, for a CODEGEN line, clang (default
#                $LLVM2LEAN_TOOLS/llvm-RELEASE/bin,
#                the layout of scripts/llvm-release.sh, $LLVM2LEAN_TOOLS defaulting to
#                ~/.cache/llvm2lean-tools)
#   --dir DIR    the cases (default corpus/llvm-readings)
#   --write      after the comparison, store the fresh outputs and outcomes of the cases run: at an
#                LLVM bump, once each change is reviewed (scripts/llvm/README.md, "An LLVM bump")
#   --self-test  needs no LLVM tool: on copies of corpus/llvm-readings/ with stub tools that replay
#                the stored results, the copy as stored passes (every check above included), and an
#                edited output, an edited llubi.tsv line, a missing output and an edited line of an
#                entry function (`c70`) and an edited codegen output (`c107`) are each flagged
#                with the rows citing their case, as are an `error` outcome whose status alone
#                changed (`c92`) and, by a run of another case, a stored output with no input
#
# Run it where the release's tools are (Linux x86-64), never in the gate, which runs --self-test
# only. About a second per case on one CPU.
set -u
cd "$(dirname "$0")/../.." || exit 2
me=scripts/llvm/recheck-readings.sh
die() { echo "recheck-readings.sh: $*" >&2; exit 2; }
caps="--deterministic --max-steps=200000 --max-stack-depth=256 --max-mem=268435456"

# version TOOL: the LLVM version TOOL --version prints.
version() { "$1" --version 2>/dev/null | awk '$1 == "LLVM" && $2 == "version" { print $3; exit }'; }
# inputs: the cases' inputs, by name (no pass in the name).
inputs() {
  for f in "$dir"/c*.ll; do
    [ -f "$f" ] || continue
    b=${f##*/}; b=${b%.ll}
    case $b in *.*) ;; *) echo "$b" ;; esac
  done
}
# passes CASE: the passes the input's `; PASSES:` line names.
passes() { sed -n 's/^; PASSES: *//p' "$dir/$1.ll" | head -n 1; }
# entries CASE: the entry functions the input's `; ENTRIES:` line names (none: main alone).
entries() { sed -n 's/^; ENTRIES: *//p' "$dir/$1.ll" | head -n 1; }
# codegen CASE: the clang flags the input's `; CODEGEN:` line gives (none: no codegen output).
codegen() { sed -n 's/^; CODEGEN: *//p' "$dir/$1.ll" | head -n 1; }
# rows: the ledger's rows (`| R07 | ... |`), cells split on `|`: $2 row, $6 cases, $5 settled by.
rows() { [ -f "$dir/README.md" ] && grep -E '^\| R[0-9]+ \|' "$dir/README.md"; }
# rows_citing ID: the ids of the rows whose cases cell names `ID`.
rows_citing() { rows | awk -F '|' -v id="\`$1\`" 'index($6, id) { gsub(/ /, "", $2); print $2 }'; }
# row_cases ROW: the case ids of row ROW.
row_cases() {
  rows | awk -F '|' -v r="$1" '{ x = $2; gsub(/ /, "", x) } x == r { print $6 }' \
    | grep -o 'c[0-9][0-9][0-9]*[a-z]*'
}
# recorded MODULE: llubi.tsv's outcome for MODULE.
recorded() { awk -F '\t' -v m="$1" '!/^#/ && $1 == m { print $2 }' "$dir/llubi.tsv" 2>/dev/null; }
# bounded OUT ERR CMD...: CMD in the work directory, 60 s and 2 GiB; its status.
bounded() {
  o=$1 e=$2; shift 2
  # The tool's standard error goes to ERR; the subshell's own, where it reports a tool killed by a
  # signal (`Segmentation fault`), is dropped (`exit` keeps the shell from running the tool as its
  # last command, in its own place).
  ( cd "$work" || exit 2; ulimit -v 2097152 2>/dev/null; timeout 60 "$@" 2> "$e"; exit $? ) \
    > "$o" 2> /dev/null
}
# outcome STATUS ERR: llubi's outcome from its status and standard error.
outcome() {
  if [ "$1" = 124 ]; then echo timeout; return; fi
  # The first line that is neither the stack trace nor LLVM's crash report.
  skip='^(Stacktrace:|#[0-9]+ |[0-9]+[.[:space:]]|PLEASE submit |Stack dump|[[:space:]]*$)'
  t=$(grep -v -E "$skip" "$2" | head -n 1 | sed 's/^Error: //; s/^error: //')
  u=$(sed -n 's/^Immediate UB detected: //p' "$2" | head -n 1)
  if [ "$1" -gt 128 ]; then r="crash $(($1 - 128)) $t"
  elif [ -n "$u" ]; then r="ub $u"
  elif [ "$1" != 0 ] && [ -n "$t" ]; then r="error $1 $t"
  else r="exit $1"
  fi
  echo "$r" | sed 's/[[:space:]][[:space:]]*/ /g; s/ $//'
}
changed=""
# flag ID MSG: report a difference of case ID.
flag() { echo "CHANGED $1: $2"; note "$1"; }
# note ID: add case ID to the changed ones.
note() { case " $changed " in *" $1 "*) ;; *) changed="$changed $1" ;; esac; }

# check CASE: rerun one case into the work directory and compare.
check() {
  c=$1; id=${c%%-*}
  cp "$dir/$c.ll" "$work/$c.ll" || { flag "$id" "cannot copy $c.ll"; return; }
  if ! bounded /dev/null "$work/$c.as.err" "$tools/llvm-as" -o /dev/null "$c.ll"; then
    flag "$id" "llvm-as rejects $c.ll: $(head -n 1 "$work/$c.as.err")"
  fi
  if ! bounded /dev/null "$work/$c.verify.err" \
      "$tools/opt" -passes=verify -disable-output "$c.ll"; then
    flag "$id" "opt -passes=verify rejects $c.ll: $(head -n 1 "$work/$c.verify.err")"
  fi
  mods="$c.ll"
  for p in O2 $(passes "$c"); do
    m=$c.$p.ll; mods="$mods $m"
    if [ "$p" = O2 ]; then flagp=-O2; else flagp=-passes=$p; fi
    if ! bounded "$work/$m" "$work/$m.err" "$tools/opt" "$flagp" -S "$c.ll"; then
      flag "$id" "opt $flagp fails on $c.ll: $(head -n 1 "$work/$m.err")"
    elif [ ! -f "$dir/$m" ]; then
      flag "$id" "$m is not stored"
    elif ! cmp -s "$dir/$m" "$work/$m"; then
      diff -u "$dir/$m" "$work/$m" > "$work/$m.diff"
      flag "$id" "$m differs ($(grep -c '^[-+][^-+]' "$work/$m.diff") lines; $work/$m.diff)"
    fi
  done
  cg=$(codegen "$c")
  if [ -n "$cg" ]; then
    m=$c.codegen.s
    # shellcheck disable=SC2086 # the flags split into words
    if ! bounded "$work/$m" "$work/$m.err" "$tools/clang" $cg -S -o - "$c.ll"; then
      flag "$id" "clang $cg fails on $c.ll: $(head -n 1 "$work/$m.err")"
    elif [ ! -f "$dir/$m" ]; then
      flag "$id" "$m is not stored"
    elif ! cmp -s "$dir/$m" "$work/$m"; then
      diff -u "$dir/$m" "$work/$m" > "$work/$m.diff"
      flag "$id" "$m differs ($(grep -c '^[-+][^-+]' "$work/$m.diff") lines; $work/$m.diff)"
    fi
  fi
  ents=$(entries "$c")
  for m in $mods; do
    if [ -z "$ents" ]; then run_llubi "$m" ""
    else for e in $ents; do run_llubi "$m" "$e"; done
    fi
  done
}
# run_llubi MODULE ENTRY: llubi on MODULE from ENTRY (main if empty), compared with llubi.tsv's line
# `MODULE` or `MODULE@ENTRY`; in check's context (id).
run_llubi() {
  k=$1${2:+@$2}
  bounded /dev/null "$work/$k.llubi.err" "$tools/llubi" $caps ${2:+--entry-function=$2} "$1"
  new=$(outcome $? "$work/$k.llubi.err")
  printf '%s\t%s\n' "$k" "$new" >> "$work/llubi.tsv"
  old=$(recorded "$k")
  if [ -z "$old" ]; then flag "$id" "llubi on $k: no llubi.tsv line (now: $new)"
  elif [ "$old" != "$new" ]; then flag "$id" "llubi on $k: $old -> $new"
  fi
}

# structure: the stored files and the ledger agree with one another.
structure() {
  for f in "$dir"/c*.*.ll; do
    [ -f "$f" ] || continue
    b=${f##*/}; c=${b%%.*}; p=${b#*.}; p=${p%.ll}
    if [ ! -f "$dir/$c.ll" ]; then flag "${c%%-*}" "$b has no input $c.ll"
    elif [ "$p" != O2 ] && ! printf ' %s ' "$(passes "$c")" | grep -q " $p "; then
      flag "${c%%-*}" "$b: $p is not on the input's PASSES line"
    fi
  done
  for f in "$dir"/c*.codegen.s; do
    [ -f "$f" ] || continue
    b=${f##*/}; c=${b%%.*}
    if [ ! -f "$dir/$c.ll" ]; then flag "${c%%-*}" "$b has no input $c.ll"
    elif [ -z "$(codegen "$c")" ]; then flag "${c%%-*}" "$b: the input has no CODEGEN line"
    fi
  done
  if [ -f "$dir/llubi.tsv" ]; then
    awk -F '\t' '!/^#/ { print $1 }' "$dir/llubi.tsv" | sort | uniq -d | while read -r m; do
      echo "CHANGED ${m%%-*}: llubi.tsv has two lines for $m"
    done
    awk -F '\t' '!/^#/ { print $1 }' "$dir/llubi.tsv" | while read -r m; do
      [ -f "$dir/${m%@*}" ] || echo "CHANGED ${m%%-*}: llubi.tsv names $m, which is not stored"
    done
  fi
  for id in $(rows | awk -F '|' '{ print $6 }' | grep -o 'c[0-9][0-9][0-9]*[a-z]*' | sort -u); do
    [ -n "$(inputs | grep "^$id-")" ] \
      || echo "CHANGED $id: a ledger row cites $id, which is not stored"
  done
}

self_test() {
  st=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-recheck-st.XXXXXX") || return 2
  mkdir "$st/bin" && cp -R corpus/llvm-readings "$st/ref" || return 2
  # Stub tools: opt prints the stored output, llubi replays the recorded outcome (both from
  # $RECHECK_REF, the copy as stored), llvm-as accepts.
  cat > "$st/bin/opt" <<'EOF'
#!/bin/sh
f=""; p=""
for a; do
  case $a in
    --version) echo "LLVM version stub"; exit 0 ;;
    -passes=verify) exit 0 ;;
    -O2) p=O2 ;; -passes=*) p=${a#-passes=} ;; -*) ;; *) f=$a ;;
  esac
done
exec cat "$RECHECK_REF/${f%.ll}.$p.ll"
EOF
  printf '#!/bin/sh\nexit 0\n' > "$st/bin/llvm-as"
  cat > "$st/bin/clang" <<'EOF'
#!/bin/sh
f=""
for a; do
  case $a in
    --version) echo "clang version stub"; exit 0 ;;
    -o) ;; -*) ;; *.ll) f=$a ;;
  esac
done
exec cat "$RECHECK_REF/${f%.ll}.codegen.s"
EOF
  cat > "$st/bin/llubi" <<'EOF'
#!/bin/sh
e=""
for a; do
  case $a in
    --version) echo "LLVM version stub"; exit 0 ;;
    --entry-function=*) e=@${a#--entry-function=} ;; -*) ;; *) f=$a ;;
  esac
done
o=$(awk -F '\t' -v m="${f##*/}$e" '!/^#/ && $1 == m { print $2 }' "$RECHECK_REF/llubi.tsv")
case $o in
  "exit "*) exit "${o#exit }" ;;
  "ub "*) printf 'Stacktrace:\n#0   x\nImmediate UB detected: %s\n' "${o#ub }" >&2; exit 1 ;;
  "error "*) t=${o#error }
    printf 'Stacktrace:\n#0   x\nError: %s\n' "${t#* }" >&2; exit "${t%% *}" ;;
  "crash "*) t=${o#crash }; x=""; case $t in *" "*) x=${t#* } ;; esac
    printf '%s\nPLEASE submit a bug report\nStack dump:\n0  llubi 0x0\n' "$x" >&2
    exit $((128 + ${t%% *})) ;;
  timeout) exit 124 ;;
  *) echo "stub llubi: no outcome for $f" >&2; exit 3 ;;
esac
EOF
  chmod +x "$st/bin/opt" "$st/bin/llvm-as" "$st/bin/llubi" "$st/bin/clang"
  export RECHECK_REF="$st/ref"
  fails=0
  # expect NAME STATUS PATTERN DIR [CASE...]: the run on DIR exits STATUS and prints PATTERN.
  expect() {
    n=$1 s=$2 pat=$3 d=$4; shift 4
    TMPDIR=$st sh "$me" --tools "$st/bin" --dir "$d" stub "$@" > "$st/$n.out" 2>&1
    got=$?
    if [ "$got" = "$s" ] && grep -q -e "$pat" "$st/$n.out"; then echo "  ok   $n"
    else
      echo "  FAIL $n (exit $got, want $s and /$pat/):"
      sed 's/^/       /' "$st/$n.out" | tail -n 12
      fails=$((fails + 1))
    fi
  }
  echo "recheck-readings self-test (stub tools, $st)"
  cp -R "$st/ref" "$st/same"
  expect as-stored 0 'no change' "$st/same"
  cp -R "$st/ref" "$st/o2"
  echo '; edited' >> "$st/o2/c49-zero-null-phi-load.O2.ll"
  expect edited-output 1 'c49: R[0-9]' "$st/o2" c49
  cp -R "$st/ref" "$st/ub"
  awk -F '\t' 'BEGIN { OFS = "\t" } $1 == "c01-tail-hide.ll" { $2 = "exit 41" } { print }' \
    "$st/ref/llubi.tsv" > "$st/ub/llubi.tsv"
  expect edited-llubi 1 'exit 41 -> exit 42' "$st/ub" c01
  cp -R "$st/ref" "$st/gone"
  rm "$st/gone/c52-zero-freed.instcombine.ll"
  expect missing-output 1 'c52-zero-freed.instcombine.ll is not stored' "$st/gone" c52
  cp -R "$st/ref" "$st/entry"
  awk -F '\t' 'BEGIN { OFS = "\t" } $1 == "c70-zero-size-kinds.ll@lt_load" { $2 = "exit 9" }
    { print }' "$st/ref/llubi.tsv" > "$st/entry/llubi.tsv"
  expect edited-entry 1 'c70-zero-size-kinds.ll@lt_load: exit 9 -> exit 3' "$st/entry" c70
  cp -R "$st/ref" "$st/codegen"
  echo '# edited' >> "$st/codegen/c107-contract-cross.codegen.s"
  expect edited-codegen 1 'c107: R[0-9]' "$st/codegen" c107
  cp -R "$st/ref" "$st/stray"
  cp "$st/stray/c49-zero-null-phi-load.O2.ll" "$st/stray/c99-stray.O2.ll"
  expect stray-output 1 'c99-stray.O2.ll has no input c99-stray.ll' "$st/stray" c49
  cp -R "$st/ref" "$st/err"
  awk -F '\t' 'BEGIN { OFS = "\t" } $1 == "c92-initializes-memnone.ll" { sub(/^error 1 /, "error 2 ", $2) }
    { print }' "$st/ref/llubi.tsv" > "$st/err/llubi.tsv"
  expect error-status 1 'c92-initializes-memnone.ll: error 2 .* -> error 1 ' "$st/err" c92
  if [ "$fails" = 0 ]; then rm -rf "$st"; echo "recheck-readings self-test: ok"; return 0; fi
  echo "recheck-readings self-test: $fails failed (kept $st)"; return 1
}

tools=""; dir=corpus/llvm-readings; write=0
while [ $# -gt 0 ]; do
  case "$1" in
    --tools) [ $# -ge 2 ] || die "--tools needs DIR"; tools=$2; shift 2 ;;
    --dir) [ $# -ge 2 ] || die "--dir needs DIR"; dir=$2; shift 2 ;;
    --write) write=1; shift ;;
    --self-test) self_test; exit $? ;;
    -*) die "unknown option $1" ;;
    *) break ;;
  esac
done
[ $# -ge 1 ] || die "usage: $me [--tools DIR] [--dir DIR] [--write] RELEASE [CASE...] | --self-test"
release=$1; shift
[ -n "$tools" ] || tools=${LLVM2LEAN_TOOLS:-$HOME/.cache/llvm2lean-tools}/llvm-$release/bin
tools=$(cd "$tools" 2>/dev/null && pwd) || die "no directory $tools (--tools DIR)"
dir=$(cd "$dir" 2>/dev/null && pwd) || die "no directory $dir (--dir DIR)"
for t in opt llvm-as llubi; do [ -x "$tools/$t" ] || die "no $tools/$t (--tools DIR)"; done
for t in opt llubi; do
  v=$(version "$tools/$t"); [ "$v" = "$release" ] || die "$tools/$t is LLVM ${v:-?}, not $release"
done
# clang, for the cases with a CODEGEN line (`clang version X`; the stub's is `stub`).
cgv() { "$tools/clang" --version 2>/dev/null | awk '$2 == "version" { print $3; exit }'; }
work=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-recheck.XXXXXX") || exit 2

cases=""
if [ $# = 0 ]; then cases=$(inputs); all=1
else
  all=0
  for a in "$@"; do
    case $a in
      R[0-9]*) ids=$(row_cases "$a"); [ -n "$ids" ] || die "row $a cites no case" ;;
      *) ids=${a%%-*} ;;
    esac
    for id in $ids; do
      c=$(inputs | grep "^$id-") || die "no case $id in $dir"
      cases="$cases $c"
    done
  done
fi
for c in $cases; do
  [ -n "$(codegen "$c")" ] || continue
  [ -x "$tools/clang" ] || die "no $tools/clang for $c's CODEGEN line (--tools DIR)"
  v=$(cgv); [ "$v" = "$release" ] || die "$tools/clang is clang ${v:-?}, not $release"
  break
done
n=$(echo $cases | wc -w | tr -d ' ')
echo "recheck-readings: LLVM $release ($tools), $n cases in $dir, outputs in $work"
for c in $cases; do check "$c"; done
structure > "$work/structure.txt"
if [ -s "$work/structure.txt" ]; then
  cat "$work/structure.txt"
  for id in $(sed -n 's/^CHANGED \([^:]*\):.*/\1/p' "$work/structure.txt"); do note "$id"; done
fi

if [ "$write" = 1 ]; then
  for c in $cases; do
    for p in O2 $(passes "$c"); do
      [ -s "$work/$c.$p.ll" ] && cp "$work/$c.$p.ll" "$dir/$c.$p.ll"
    done
    if [ -n "$(codegen "$c")" ] && [ -s "$work/$c.codegen.s" ]; then
      cp "$work/$c.codegen.s" "$dir/$c.codegen.s"
    fi
  done
  {
    echo "# llubi $release ($caps) on each case's input and outputs: $me"
    awk -F '\t' 'NR == FNR { new[$1] = 1; next } !/^#/ && !($1 in new)' "$work/llubi.tsv" \
      "$dir/llubi.tsv" 2>/dev/null
    cat "$work/llubi.tsv"
  } > "$work/llubi.merged"
  { head -n 1 "$work/llubi.merged"; tail -n +2 "$work/llubi.merged" | sort; } > "$dir/llubi.tsv"
  echo "recheck-readings: wrote the outputs and llubi.tsv lines of the cases run"
fi

if [ -z "$changed" ]; then
  echo "recheck-readings: no change at LLVM $release"
else
  echo "recheck-readings: ledger rows citing a changed case:"
  for id in $changed; do
    r=$(rows_citing "$id" | tr '\n' ' ')
    echo "  $id: ${r:-no row}"
  done
fi
if [ "$all" = 1 ]; then
  echo "recheck-readings: rows with no case, re-read their sources at LLVM $release:"
  rows | awk -F '|' 'index($6, "none") {
    gsub(/^ +| +$/, "", $2); gsub(/^ +| +$/, "", $5); print "  " $2 ": " $5 }'
fi
[ -z "$changed" ]
