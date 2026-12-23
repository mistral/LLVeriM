#!/bin/sh
# Build the raw system-call twins natively, run them, and record their outcomes in manifest.tsv.
#
# The twins are IR written by hand: sys_write, sys_write_mem, sys_getpid and sys_exit_group call
# TinyGo's syscall templates (compiler/syscall.go), with and without ~{memory}; sys_musl calls
# musl's __syscallN as Clang writes its constraints. sys_libc.ll is Clang's -O0 IR of sys_libc.c,
# which calls the C library's syscall() with an int, a pointer and a size_t, regenerated here. The
# interpreter runs each .ll as it is (LLVM2Lean/Tests/Frontend/Asm.lean, and
# LLVM2Lean/Tests/InterpCli/Posix.lean for sys_libc). The native program is the same .ll compiled at
# -O0 and -O2.
#
# Native runs (x86-64 Linux): each program runs twice, with empty standard input, 10 s and 2 GiB of
# address space, no core file. The manifest's columns:
#   id, level        the twin and the native build's level;
#   exit             the first run's status (128 + S for a signal S);
#   stdout, stderr   the first run's output, with `\`, tab and newline written `\\`, `\t`, `\n`;
#   stable           `yes` when the second run gave the same status and output;
#   expected         the semantics' outcome for the .ll: `ret N` or `exit N` (with the native
#                    output), or `ub` (the native run is then one of the outcomes UB allows);
#   row              the case the twin backs.
#
# Usage: sh corpus/syscall/gen.sh
#   CC=<clang with its flags> (default: clang).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
CC=${CC:-clang}
echo "# clang: $($CC --version | head -n 1)"
echo "# host: $(uname -n) $(uname -m)"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/syscall-gen.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
TAB=$(printf '\t')
timeout 120 $CC -O0 -S -emit-llvm -o sys_libc.ll sys_libc.c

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
      timeout 120 $CC -"$O" -o "$exe" "$id.ll"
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
sys_write${TAB}ub${TAB}write through TinyGo's template without ~{memory}: the kernel reads a buffer the constraints do not declare
sys_write_mem${TAB}ret 6${TAB}write through TinyGo's template with ~{memory}: defined, 6 bytes written
sys_getpid${TAB}ret 0${TAB}getpid through TinyGo's six-argument template without ~{memory}: no buffer, defined, a positive pid
sys_exit_group${TAB}exit 7${TAB}exit_group through TinyGo's six-argument template without ~{memory}: no buffer, defined, the process ends with 7
sys_musl${TAB}exit 0${TAB}the raw tier-1 calls through musl's template: write, write to a closed descriptor, clock_gettime, getrandom, getpid, getppid, exit_group
sys_libc${TAB}ret 0${TAB}the C library's syscall(): write from a stack buffer with an int descriptor and a size_t length, getpid, close of the int descriptor -1 (EBADF)
EOF
} > manifest.tsv
cat manifest.tsv
