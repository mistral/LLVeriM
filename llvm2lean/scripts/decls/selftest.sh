#!/bin/sh
# Self-test of the decls tools that needs no build:
# - the block between `shared:begin` and `shared:end` is the same in Dump.lean and Closure.lean;
# - diff.sh reports each kind of change on hand-written dumps, as expected.
#   usage: sh scripts/decls/selftest.sh
set -u
cd "$(dirname "$0")" || exit 2
errors=0
shared() { sed -n '/-- shared:begin/,/-- shared:end/p' "$1"; }
if [ -z "$(shared Dump.lean)" ]; then
  echo "FAIL shared block: no shared:begin/shared:end markers in Dump.lean"; errors=$((errors + 1))
elif [ "$(shared Dump.lean)" != "$(shared Closure.lean)" ]; then
  echo "FAIL shared block: Dump.lean and Closure.lean differ"; errors=$((errors + 1))
else
  echo "ok   shared block: the same in Dump.lean and Closure.lean"
fi

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
T=$(printf '\t')
row() { printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$@"; }
# before: one declaration per case
{
  echo '#name	module	kind	visibility	type_hash	value_hash'
  row A.same    M def     public  01 a1
  row A.ty      M theorem public  02 -
  row A.body    M def     public  03 a3
  row A.tybody  M def     public  04 a4
  row A.old     M theorem public  05 -
  row A.oldb    M def     public  06 a6
  row A.vis     M def     public  07 a7
  row A.priv    M theorem private 08 -
  row A.mv      M def     public  09 a9
  row A.far     M theorem public  10 -
  row A.kind    M def     public  11 b1
  row A.gone    M theorem public  12 -
} > "$tmp/b.tsv"
# after
{
  echo '#name	module	kind	visibility	type_hash	value_hash'
  row A.same    M def     public  01 a1
  row A.ty      M theorem public  22 -
  row A.body    M def     public  03 b3
  row A.tybody  M def     public  24 b4
  row A.new     M theorem public  05 -
  row A.newb    M def     public  06 b6
  row A.vis     M def     private 07 a7
  row A.priv    N theorem private 08 -
  row A.mv      N def     public  09 a9
  row A.farther N theorem public  10 -
  row A.kind    M abbrev  public  11 b1
  row A.fresh   M theorem public  13 -
} > "$tmp/a.tsv"
printf 'A.ty\tM\tTrue\n' > "$tmp/b.tsv.pp"
printf 'A.ty\tM\tFalse\n' > "$tmp/a.tsv.pp"
cat > "$tmp/want" <<EOF
changed${T}A.kind${T}-${T}M${T}-${T}kind def->abbrev
changed${T}A.ty${T}-${T}M${T}-${T}type${T}True${T}False
changed${T}A.tybody${T}-${T}M${T}-${T}type body
changed${T}A.vis${T}-${T}M${T}-${T}visibility public->private
renamed${T}A.old${T}A.new${T}M${T}-
moved${T}A.mv${T}-${T}M${T}N
moved${T}A.priv${T}-${T}M${T}N
renamed-moved${T}A.far${T}A.farther${T}M${T}N
removed${T}A.gone${T}-${T}M${T}-
removed${T}A.oldb${T}-${T}M${T}-
added${T}A.fresh${T}-${T}M${T}-
added${T}A.newb${T}-${T}M${T}-
body${T}A.body${T}-${T}M${T}-
EOF
check() {  # name, expected file, diff.sh arguments...
  _name=$1; _want=$2; shift 2
  sh ./diff.sh "$@" > "$tmp/got" 2> "$tmp/err"
  if cmp -s "$tmp/got" "$_want"; then echo "ok   diff.sh: $_name"
  else echo "FAIL diff.sh: $_name"; diff "$_want" "$tmp/got"; errors=$((errors + 1)); fi
}
check "every category" "$tmp/want" "$tmp/b.tsv" "$tmp/a.tsv"
grep -v '^body' "$tmp/want" | sed 's/type body$/type/' > "$tmp/want-nobody"
check "--no-body" "$tmp/want-nobody" --no-body "$tmp/b.tsv" "$tmp/a.tsv"
: > "$tmp/empty"
check "a dump against itself" "$tmp/empty" "$tmp/b.tsv" "$tmp/b.tsv"
grep -q 'no differences' "$tmp/err" || { echo "FAIL diff.sh: no 'no differences' summary"; errors=$((errors + 1)); }
echo "decls self-test: $([ "$errors" -eq 0 ] && echo ok || echo FAILED) ($errors errors)"
[ "$errors" -eq 0 ]
