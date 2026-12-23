#!/bin/sh
# Checks of `llvm2lean-run --emit-verified` (the strip contract, `LLVM2Lean/Frontend/Strip.lean`).
#
#   sh LLVM2Lean/Tests/InterpCli/emit.sh [-x EXE] FILE.ll...
#
# For each FILE, with OUT the verified module `llvm2lean-run --emit-verified OUT FILE` writes:
#   1. the record's `sha256` is `shasum -a 256 OUT`;
#   2. `llvm-as` accepts OUT;
#   3. `opt -S OUT` shows none of the stripped kinds (`!tbaa`, `!tbaa.struct`, `!alias.scope`,
#      `!noalias`, `!llvm.access.group`, `!llvm.errno.tbaa`, `llvm.loop.parallel_accesses`);
#   4. it is otherwise the same program: `opt -S FILE`, with what `strip` removes removed by an
#      independent textual implementation, and `opt -S OUT` are equal, code and metadata contents,
#      up to the numbering of the metadata (`LLVM2Lean/Tests/InterpCli/mdnorm.py`);
#   5. `--require-no-alias-md` (through `--assumptions`, which runs nothing) accepts OUT, and
#      rejects FILE exactly when the record counts a stripped kind;
#   6. `llvm2lean-run FILE` and `llvm2lean-run OUT` print the same record but for `file`.
# A FILE the front end rejects (`--emit-verified` exits 1 with an `unsupported` record) is SKIP:
# no proof is about it, so it has no verified module.
#
# EXE defaults to `.lake/build/bin/llvm2lean-run` (`lake build llvm2lean-run`); EMIT_OUT is the
# artefact directory (default: a new temporary one), EMIT_FUEL the fuel of check 6 (`0` skips
# it: on a large module a run that times out then searches a `mustprogress` cycle for minutes,
# and the elaborated modules are already equal, `emitVerified`). Prints one
# line per file (PASS, SKIP, FAIL with the first failed check) and a summary; exit status 0 when
# no file fails and at least one passes, 1 otherwise, 2 when a tool is missing or no file is
# given.
set -u
cd "$(dirname "$0")/../../.."
LLVM=${LLVM:-$(brew --prefix llvm 2>/dev/null)/bin}
EXE=.lake/build/bin/llvm2lean-run
if [ "${1:-}" = "-x" ]; then EXE=$2; shift 2; fi
for tool in "$LLVM/llvm-as" "$LLVM/opt" "$EXE"; do
  if [ ! -x "$tool" ]; then echo "emit: $tool not found" >&2; exit 2; fi
done
if [ $# -eq 0 ]; then echo "emit: no input file" >&2; exit 2; fi
OUT=${EMIT_OUT:-$(mktemp -d)}
mkdir -p "$OUT"
KINDS='!(tbaa|tbaa\.struct|alias\.scope|noalias|llvm\.access\.group) |llvm\.errno\.tbaa|llvm\.loop\.parallel_accesses'
# field JSON KEY: a top-level field of a one-line JSON record (strings unquoted).
field() { python3 -I -c 'import json,sys; v=json.loads(sys.argv[1]).get(sys.argv[2]); print(v if not isinstance(v, dict) else sum(v.values()))' "$1" "$2"; }
# norm F [--strip]: `opt -S` of F normalised by `mdnorm.py` (with `--strip`: after removing what
# `strip` removes). Blank lines are dropped (the one before the named metadata may go with
# `!llvm.errno.tbaa`).
norm() { "$LLVM/opt" -S < "$1" 2> /dev/null | python3 -I LLVM2Lean/Tests/InterpCli/mdnorm.py ${2:-}; }
# run F: the record of `llvm2lean-run F` without its `file` field, with fuel $EMIT_FUEL (default
# 10^6 steps; a `timeout` on both sides compares equal).
run() { "$EXE" --fuel "${EMIT_FUEL:-1000000}" "$1" | sed -E 's/^\{"file": "[^"]*", //'; }
check() {
  f=$1; v=$2
  rec=$("$EXE" --emit-verified "$v" "$f"); rc=$?
  if [ $rc -ne 0 ]; then
    if [ "$(field "$rec" verdict)" = unsupported ]; then res=skip; return; fi
    why="emit failed: $rec"; return 1
  fi
  sha=$(shasum -a 256 "$v" | cut -d' ' -f1)
  [ "$(field "$rec" sha256)" = "$sha" ] || { why="sha256 differs from shasum ($sha)"; return 1; }
  "$LLVM/llvm-as" "$v" -o /dev/null 2> "$v.as.err" || { why="llvm-as: $(head -1 "$v.as.err")"; return 1; }
  if "$LLVM/opt" -S "$v" 2> /dev/null | grep -qE "$KINDS"; then why="opt -S shows a stripped kind"; return 1; fi
  norm "$f" --strip > "$v.in.norm"; norm "$v" > "$v.out.norm"
  cmp -s "$v.in.norm" "$v.out.norm" || { why="not the same program: $(diff "$v.in.norm" "$v.out.norm" | grep '^[<>]' | head -2 | tr '\n' ' ')"; return 1; }
  # Through `--assumptions`, which elaborates under the option and runs nothing.
  case $("$EXE" --assumptions --require-no-alias-md "$v") in
    *"unsupported alias metadata"*) why="--require-no-alias-md rejects the verified module"; return 1 ;;
  esac
  stripped=$(field "$rec" stripped)
  case $("$EXE" --assumptions --require-no-alias-md "$f") in
    *"unsupported alias metadata"*) [ "$stripped" -gt 0 ] || { why="--require-no-alias-md rejects a source without alias metadata"; return 1; } ;;
    *) [ "$stripped" -eq 0 ] || { why="--require-no-alias-md accepts a source with alias metadata"; return 1; } ;;
  esac
  if [ "${EMIT_FUEL:-1000000}" != 0 ]; then
    [ "$(run "$f")" = "$(run "$v")" ] || { why="the runs differ"; return 1; }
  fi
  res=pass
}
pass=0; skip=0; fail=0; i=0
for f in "$@"; do
  i=$((i + 1)); res=fail; why=""
  check "$f" "$OUT/$i.$(basename "$f" .ll).v.ll"
  case $res in
    pass) pass=$((pass + 1)); echo "PASS  $f" ;;
    skip) skip=$((skip + 1)); echo "SKIP  $f (rejected by the front end)" ;;
    *) fail=$((fail + 1)); echo "FAIL  $f: $why" ;;
  esac
done
echo "summary: $i files: pass $pass, skip $skip, fail $fail"
echo "artefacts: $OUT"
[ $fail -eq 0 ] && [ $pass -gt 0 ]
