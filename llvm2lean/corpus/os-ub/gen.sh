#!/bin/sh
# Compile the POSIX-entry programs of corpus/os-ub/src/ with LLVM 23.1.6, run them natively, and
# record their outcomes:
#   ll/ID.O0.ll, ll/ID.O2.ll   the program's IR at -O0 and -O2, the module the interpreter runs;
#   manifest.tsv               one row per program and level: the native outcome.
#
# programs.tsv lists the programs, one per line, with tab-separated cells (`-` for none):
#   id      the program (src/ID.c);
#   kind    `ub` (a precondition of the POSIX entry broken), `defined`, or `unsupported` (outside
#           what the semantics models);
#   twin    for a `ub` program, the defined program that differs only by the broken precondition;
#   rule    the rule the UB message names (R2: a buffer valid for its full declared length);
#   expect  the semantics' outcome at the zero oracle, at both levels: `ub`, `ret N` (a return or
#           an exit with status N) or `unsupported` (LLVM2Lean/Tests/InterpCli/OsUb.lean checks it);
#   stdout  the semantics' standard output at the zero oracle (`\n` for a newline), `-` for none;
#   note    what the program does.
#
# Native runs (x86-64 Linux, glibc): each program runs twice, standard input from stdin.txt,
# standard output through a pipe (so that descriptor 1 is a pipe, as the semantics' outside
# stream: lseek answers ESPIPE and stdio buffers fully), standard error to a file, 10 s and 2 GiB of
# address space, no core file. The manifest's columns: id, kind, level; exit, the first run's
# status (128 + S for a signal S); stdout and stderr, the first run's output, with `\`, tab and
# newline written `\\`, `\t`, `\n`; stable, `yes` when the second run gave the same status and
# output. A UB program's native outcome documents what Linux does (success, EFAULT, a fault); it is
# not compared.
#
# Headers: as corpus/sjlj/gen.sh: the system's glibc headers, and the first directory with
# stddef.h among $CLANG_HEADERS, Clang's resource directory, Ubuntu's clang 14 and GCC's.
#
# Usage: sh corpus/os-ub/gen.sh
#   LLVM=<bindir> for clang (default $LLVM2LEAN_TOOLS/llvm-23.1.6/bin, $LLVM2LEAN_TOOLS defaulting
#   to ~/.cache/llvm2lean-tools).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
LLVM=$(cd "${LLVM:-${LLVM2LEAN_TOOLS:-$HOME/.cache/llvm2lean-tools}/llvm-23.1.6/bin}" && pwd)
HDR=
for d in "${CLANG_HEADERS:-}" "$("$LLVM/clang" -print-resource-dir)/include" \
    /usr/lib/llvm-14/lib/clang/14.0.0/include \
    "$(gcc -print-file-name=include 2>/dev/null || true)"; do
  if [ -n "$d" ] && [ -f "$d/stddef.h" ]; then HDR=$d; break; fi
done
[ -n "$HDR" ] || {
  echo "gen.sh: no directory with stddef.h for Clang (set CLANG_HEADERS)" >&2; exit 2; }
CC="timeout 120 $LLVM/clang -isystem $HDR"
echo "# clang: $("$LLVM/clang" --version | head -n 1)"
echo "# headers: $HDR"
echo "# host: $(uname -n) $(uname -m) $(uname -r); $(ldd --version 2>&1 | head -n 1)"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/os-ub-gen.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
TAB=$(printf '\t')
mkdir -p ll
rm -f ll/*.ll

# esc FILE: FILE's bytes on one line, `\`, tab and newline escaped.
esc() { sed -z 's/\\/\\\\/g; s/\t/\\t/g; s/\n/\\n/g' "$1" | tr -d '\000'; }
# run EXE N: run N of EXE, bounded, standard output through a pipe; prints the status.
run() {
  ( ( ulimit -c 0; ulimit -v 2097152; s=0
      timeout 10 "$1" < "$HERE/stdin.txt" 2> "$1.$2.err" || s=$?
      echo "$s" > "$1.$2.st" ) | cat > "$1.$2.out" )
  cat "$1.$2.st"
}

printf 'id\tkind\tlevel\texit\tstdout\tstderr\tstable\n' > "$WORK/manifest.tsv"
tail -n +2 programs.tsv > "$WORK/programs"
n=0
while IFS="$TAB" read -r id kind twin rule expect sout note; do
  B=$WORK/p/$id; mkdir -p "$B"
  for L in O0 O2; do
    $CC -$L -S -emit-llvm "src/$id.c" -o "ll/$id.$L.ll"
    $CC -$L "src/$id.c" -pthread -o "$B/$id.$L"
    s1=$(run "$B/$id.$L" 1); s2=$(run "$B/$id.$L" 2)
    out=$(esc "$B/$id.$L.1.out"); err=$(esc "$B/$id.$L.1.err")
    if [ "$s1" = "$s2" ] && cmp -s "$B/$id.$L.1.out" "$B/$id.$L.2.out" \
        && cmp -s "$B/$id.$L.1.err" "$B/$id.$L.2.err"; then stable=yes; else stable=no; fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$id" "$kind" "$L" "$s1" "$out" "$err" "$stable" \
      >> "$WORK/manifest.tsv"
    printf '%-18s %s exit=%s out=%s err=%s stable=%s\n' "$id" "$L" "$s1" "$out" "$err" "$stable"
  done
  n=$((n + 1))
done < "$WORK/programs"
mv "$WORK/manifest.tsv" manifest.tsv
echo "gen.sh: $n programs, $(($(wc -l < manifest.tsv) - 1)) rows in manifest.tsv"
echo "gen.sh: rows not stable over two runs:" \
  "$(awk -F '\t' '$7 == "no" { printf " %s.%s", $1, $3 }' manifest.tsv)"
