#!/bin/sh
# Compile the non-local jump programs of corpus/sjlj/src/ with LLVM 23.1.6, run them natively, and
# record their outcomes:
#   ll/ID.O0.ll, ll/ID.O1.ll, ll/ID.O2.ll   the program's IR at -O0 (with optnone), -O1 and -O2;
#   manifest.tsv                            one row per program and level: the native outcome.
#
# programs.tsv lists the programs, one per line, with tab-separated cells (`-` for none):
#   id     the program;
#   group  `frame` (the buffer and frame cases) or `shape` (the memory shapes of the landing rule);
#   vary   the units compiled at the level (comma-separated, in src/);
#   o0     the units always compiled at -O0 (a separate `main`);
#   o2     the units always compiled at -O2 (`g` and the helpers that jump or touch the object),
#          so that the jump leaves through a call to another unit, as in a separate build;
#   c17    the standard output C17 defines (`\n` for a newline), or `indet.` (the program reads an
#          indeterminate value, C17 7.13.2.1p3), `UB` (another undefined case) or `unclear`;
#   jmd    the native values recorded at -O0/-O1/-O2 when the landing rule was designed;
#   mark   the kind of departure from C17 that LLVM 23.1.6's code makes and the program shows
#          (docs: non-local jumps, "The native twins"), or `-`: D-1 heap writes removed at a
#          jumping call, D-2 a call-slot destination, D-3 a value sunk past the landing, D-4 a
#          store restored to the record's value, D-5 a C++ global made local by GlobalOpt;
#   row    the case of the design the program backs.
#
# A level's IR is its units' IR joined by llvm-link, which optimises nothing: the module the
# interpreter runs. A program of one unit keeps Clang's output as it is. The native program links
# the objects of the same units, each compiled from its C source with the same flags, in the order
# o0, vary, o2, so it runs the code generated from that IR.
#
# Native runs (x86-64 Linux, glibc): each program runs twice, with empty standard input, standard
# output to a file, 10 s and 2 GiB of address space, no core file. The manifest's columns:
#   id, group, level;
#   exit       the first run's status (128 + S for a signal S);
#   stdout, stderr   the first run's output, with `\`, tab and newline written `\\`, `\t`, `\n`;
#   stable     `yes` when the second run gave the same status and output;
#   c17, vs_c17      programs.tsv's c17, and `same` or `differs` when C17 defines the output;
#   mark, jmd, vs_jmd, row   programs.tsv's mark, the level's jmd value and `same` or `DIFFERS`
#                    (status 0 and that value on one line), and programs.tsv's row.
#
# Headers: the system's glibc headers. LLVM's release has no Clang resource headers (stddef.h,
# stdarg.h), so the first directory that has stddef.h among $CLANG_HEADERS, Clang's resource
# directory, Ubuntu's clang 14 and GCC's is added with -isystem; the run prints which. Include
# paths leave no trace in the IR.
#
# Usage: sh corpus/sjlj/gen.sh
#   LLVM=<bindir> for clang (default $LLVM2LEAN_TOOLS/llvm-23.1.6/bin, $LLVM2LEAN_TOOLS defaulting
#   to ~/.cache/llvm2lean-tools), LLVM_LINK=<path> for llvm-link (default: beside clang, then in
#   $LLVM2LEAN_TOOLS/llvm-23.1.6/bin).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
LLVM=$(cd "${LLVM:-${LLVM2LEAN_TOOLS:-$HOME/.cache/llvm2lean-tools}/llvm-23.1.6/bin}" && pwd)
LINK=${LLVM_LINK:-}
if [ -z "$LINK" ]; then
  for c in "$LLVM/llvm-link" "${LLVM2LEAN_TOOLS:-$HOME/.cache/llvm2lean-tools}/llvm-23.1.6/bin/llvm-link"; do
    if [ -x "$c" ]; then LINK=$c; break; fi
  done
fi
[ -n "$LINK" ] || { echo "gen.sh: no llvm-link (set LLVM_LINK)" >&2; exit 2; }
HDR=
for d in "${CLANG_HEADERS:-}" "$("$LLVM/clang" -print-resource-dir)/include" \
    /usr/lib/llvm-14/lib/clang/14.0.0/include "$(gcc -print-file-name=include 2>/dev/null || true)"; do
  if [ -n "$d" ] && [ -f "$d/stddef.h" ]; then HDR=$d; break; fi
done
[ -n "$HDR" ] || { echo "gen.sh: no directory with stddef.h for Clang (set CLANG_HEADERS)" >&2; exit 2; }
CC="timeout 120 $LLVM/clang -isystem $HDR"
echo "# clang: $("$LLVM/clang" --version | head -n 1)"
echo "# llvm-link: $LINK ($("$LINK" --version | grep -i version | head -n 1 | sed 's/^ *//'))"
echo "# headers: $HDR"
echo "# host: $(uname -n) $(uname -m); $(ldd --version 2>&1 | head -n 1)"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/sjlj-gen.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
TAB=$(printf '\t')
mkdir -p ll
rm -f ll/*.ll

# esc FILE: FILE's bytes on one line, `\`, tab and newline escaped.
esc() { sed -z 's/\\/\\\\/g; s/\t/\\t/g; s/\n/\\n/g' "$1" | tr -d '\000'; }
# units LIST: the comma-separated LIST, space-separated.
units() { echo "$1" | tr ',' ' '; }
# run EXE N: run N of EXE, bounded; output in EXE.N.out and EXE.N.err; prints the status.
run() {
  s=0
  ( ulimit -c 0; ulimit -v 2097152; exec timeout 10 "$1" ) < /dev/null > "$1.$2.out" 2> "$1.$2.err" || s=$?
  echo "$s"
}

printf 'id\tgroup\tlevel\texit\tstdout\tstderr\tstable\tc17\tvs_c17\tmark\tjmd\tvs_jmd\trow\n' > "$WORK/manifest.tsv"
tail -n +2 programs.tsv > "$WORK/programs"
n=0
while IFS="$TAB" read -r id group vary o0 o2 c17 jmd mark row; do
  B=$WORK/p/$id; mkdir -p "$B"
  # The fixed units: main at -O0, the others at -O2, compiled once per program.
  o0_o= o0_ll= o2_o= o2_ll=
  if [ "$o0" != - ]; then for u in $(units "$o0"); do
    $CC -O0 -c "src/$u" -o "$B/$u.o"; $CC -O0 -S -emit-llvm "src/$u" -o "$B/$u.ll"
    o0_o="$o0_o $B/$u.o"; o0_ll="$o0_ll $B/$u.ll"
  done; fi
  if [ "$o2" != - ]; then for u in $(units "$o2"); do
    $CC -O2 -c "src/$u" -o "$B/$u.o"; $CC -O2 -S -emit-llvm "src/$u" -o "$B/$u.ll"
    o2_o="$o2_o $B/$u.o"; o2_ll="$o2_ll $B/$u.ll"
  done; fi
  i=0
  for L in O0 O1 O2; do
    i=$((i + 1))
    v_o= v_ll=
    for u in $(units "$vary"); do
      $CC -$L -c "src/$u" -o "$B/$u.$L.o"; $CC -$L -S -emit-llvm "src/$u" -o "$B/$u.$L.ll"
      v_o="$v_o $B/$u.$L.o"; v_ll="$v_ll $B/$u.$L.ll"
    done
    # shellcheck disable=SC2086  # the lists are space-separated paths without spaces
    $CC $o0_o $v_o $o2_o -pthread -o "$B/$id.$L"
    # shellcheck disable=SC2086
    set -- $o0_ll $v_ll $o2_ll
    if [ $# = 1 ]; then cp "$1" "ll/$id.$L.ll"; else timeout 120 "$LINK" -S "$@" -o "ll/$id.$L.ll"; fi
    s1=$(run "$B/$id.$L" 1); s2=$(run "$B/$id.$L" 2)
    out=$(esc "$B/$id.$L.1.out"); err=$(esc "$B/$id.$L.1.err")
    if [ "$s1" = "$s2" ] && cmp -s "$B/$id.$L.1.out" "$B/$id.$L.2.out" \
        && cmp -s "$B/$id.$L.1.err" "$B/$id.$L.2.err"; then stable=yes; else stable=no; fi
    case $c17 in
      indet.|UB|unclear) vc=- ;;
      *) if [ "$s1" = 0 ] && [ "$out" = "$c17" ]; then vc=same; else vc=differs; fi ;;
    esac
    if [ "$jmd" = - ]; then jv=- vj=-; else
      jv=$(echo "$jmd" | cut -d / -f "$i")
      if [ "$s1" = 0 ] && [ "$out" = "$jv\\n" ]; then vj=same; else vj=DIFFERS; fi
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$id" "$group" "$L" "$s1" "$out" "$err" \
      "$stable" "$c17" "$vc" "$mark" "$jv" "$vj" "$row" >> "$WORK/manifest.tsv"
    printf '%-12s %s exit=%s out=%s err=%s stable=%s c17:%s jmd:%s(%s)\n' "$id" "$L" "$s1" "$out" "$err" \
      "$stable" "$vc" "$jv" "$vj"
  done
  n=$((n + 1))
done < "$WORK/programs"
mv "$WORK/manifest.tsv" manifest.tsv
echo "gen.sh: $n programs, $(($(wc -l < manifest.tsv) - 1)) rows in manifest.tsv, $(ls ll/*.ll | wc -l | tr -d ' ') files in ll/"
echo "gen.sh: rows that differ from jmd: $(awk -F '\t' '$12 == "DIFFERS" { printf " %s.%s", $1, $3 }' manifest.tsv)"
echo "gen.sh: rows not stable over two runs: $(awk -F '\t' '$7 == "no" { printf " %s.%s", $1, $3 }' manifest.tsv)"
