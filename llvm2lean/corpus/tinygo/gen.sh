#!/bin/sh
# Build TinyGo's non-local jump twins natively, run them, and record their outcomes in manifest.tsv.
#
# The twins (tinygo_defer.ll, tinygo_stale.ll, tinygo_deferrec.ll and tinygo_defer_rbp.ll) are IR
# written by hand in the shapes TinyGo's x86-64 back end emits (each file's header says which);
# tinygo_longjmp.s is TinyGo's x86-64 jump, and tinygo_longjmp_rbp.s the one of v0.45.0, which also
# restores rbp (the twins whose id ends in _rbp). The interpreter runs each .ll as it is. The native
# program is the same .ll compiled at -O0 and at -O2, linked with its jump.
#
# Native runs (x86-64 Linux): each program runs twice, with empty standard input, 10 s and 2 GiB of
# address space, no core file. The manifest's columns:
#   id, level        the twin and the native build's level;
#   exit             the first run's status (128 + S for a signal S);
#   stdout, stderr   the first run's output, with `\`, tab and newline written `\\`, `\t`, `\n`;
#   stable           `yes` when the second run gave the same status and output;
#   expected         the semantics' outcome for the .ll: `ret N` (with the native output), or `ub`
#                    after the output written (the native run is then one of the outcomes UB allows);
#   row              the case the twin backs.
#
# Usage: sh corpus/tinygo/gen.sh
#   CC=<clang with its flags> (default: clang), LDLIBS=<libraries after the inputs> (default: none).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
CC=${CC:-clang}
LDLIBS=${LDLIBS:-}
echo "# clang: $($CC --version | head -n 1)"
echo "# host: $(uname -n) $(uname -m)"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/tinygo-gen.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
TAB=$(printf '\t')

# esc FILE: FILE's bytes on one line, `\`, tab and newline escaped.
esc() { sed -z 's/\\/\\\\/g; s/\t/\\t/g; s/\n/\\n/g' "$1" | tr -d '\000'; }
# run EXE N: run N of EXE, bounded; output in EXE.N.out and EXE.N.err; prints the status.
run() {
  s=0
  ( ulimit -c 0; ulimit -v 2097152; exec timeout 10 "$1" ) < /dev/null > "$1.$2.out" 2> "$1.$2.err" || s=$?
  echo "$s"
}

{
  printf 'id\tlevel\texit\tstdout\tstderr\tstable\texpected\trow\n'
  while IFS="$TAB" read -r id expected row; do
    for O in O0 O2; do
      exe="$WORK/$id.$O"
      jmp=tinygo_longjmp.s
      case "$id" in *_rbp) jmp=tinygo_longjmp_rbp.s ;; esac
      # shellcheck disable=SC2086
      timeout 120 $CC -"$O" -o "$exe" "$id.ll" "$jmp" $LDLIBS
      s1=$(run "$exe" 1)
      s2=$(run "$exe" 2)
      stable=no
      if [ "$s1" = "$s2" ] && cmp -s "$exe.1.out" "$exe.2.out" && cmp -s "$exe.1.err" "$exe.2.err"; then
        stable=yes
      fi
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$id" "$O" "$s1" "$(esc "$exe.1.out")" \
        "$(esc "$exe.1.err")" "$stable" "$expected" "$row"
    done
  done <<EOF
tinygo_defer${TAB}ret 0${TAB}a panic two frames down lands at its deferring function, whose defer frame keeps the panic's fields (the frame is captured), and recovers
tinygo_stale${TAB}ub after set=0\\n${TAB}a jump to the defer frame of a deferring function that returned: no live activation holds the record
tinygo_deferrec${TAB}ret 0${TAB}a panic lands at its deferring function, whose defer record, stored into the captured defer frame, is captured and keeps its callback id
tinygo_defer_rbp${TAB}ret 0${TAB}a panic two frames down lands at its deferring function of TinyGo v0.45.0, whose setjmp also saves rbp in the defer frame (the frame is captured), and recovers
EOF
} > manifest.tsv
cat manifest.tsv
