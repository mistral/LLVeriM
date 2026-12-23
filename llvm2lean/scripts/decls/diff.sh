#!/bin/sh
# Compare two declaration dumps written by Dump.lean.
#   usage: sh scripts/decls/diff.sh [--no-body] <before.tsv> <after.tsv>
# Prints one tab-separated line per difference, sorted by category:
#   changed        name  -    module  module'  detail   same declaration, other type, kind or
#                                                       visibility (detail says which; `body` is
#                                                       added when the body changed too)
#   renamed        old   new  module  -                 same module, kind, visibility, type and body
#   moved          name  -    old     new               same name, other module
#   renamed-moved  old   new  old     new               same kind, visibility, type and body
#   removed        name  -    module  -
#   added          name  -    module  -
#   body           name  -    module  module'           same type, other body (definitions and
#                                                       instances; left out with --no-body)
# A declaration is the same one across the dumps when its name matches (and its module, for a
# private one), or when only its visibility changed between private and public in one module.
# Renames are best effort: a removed and an added declaration pair up only when their signature
# (module, kind, visibility, type hash, value hash) is unique to them, then the same without the
# module; so a renamed declaration whose type, body or visibility also changed shows as removed
# and added, never as a plain rename. When <before.tsv>.pp and <after.tsv>.pp exist (Dump.lean
# --pp), a `changed` line carries the old and new types in two more columns. A summary goes to
# stderr.
set -e
body=1
if [ "${1:-}" = "--no-body" ]; then body=0; shift; fi
[ $# -eq 2 ] || { echo "usage: sh diff.sh [--no-body] <before.tsv> <after.tsv>" >&2; exit 2; }
b=$1; a=$2
bpp=/dev/null; app=/dev/null
[ -f "$b.pp" ] && bpp="$b.pp"
[ -f "$a.pp" ] && app="$a.pp"
awk -F'\t' -v OFS='\t' -v body=$body -v bppf="$bpp" -v appf="$app" '
  function key(name, mod, vis) { return vis == "private" ? name "@" mod : name }
  function loadpp(f, m,   line, p) {
    while ((getline line < f) > 0) { split(line, p, "\t"); m[p[1] SUBSEP p[2]] = p[3] }
    close(f)
  }
  # Report the differences between two dumps of one declaration.
  function compare(ol, nl,   o, n, d, line) {
    split(ol, o, "\t"); split(nl, n, "\t")
    if (o[2] != n[2]) print "moved", o[1], "-", o[2], n[2]
    d = ""
    if (o[3] != n[3]) d = d "kind " o[3] "->" n[3] " "
    if (o[4] != n[4]) d = d "visibility " o[4] "->" n[4] " "
    if (o[5] != n[5]) d = d "type "
    if (d != "") {
      if (body && o[6] != n[6]) d = d "body "
      line = "changed" OFS o[1] OFS "-" OFS o[2] OFS (o[2] == n[2] ? "-" : n[2]) OFS substr(d, 1, length(d) - 1)
      if ((o[1] SUBSEP o[2]) in bpp || (n[1] SUBSEP n[2]) in app)
        line = line OFS bpp[o[1] SUBSEP o[2]] OFS app[n[1] SUBSEP n[2]]
      print line
    } else if (body && o[6] != n[6]) print "body", o[1], "-", o[2], (o[2] == n[2] ? "-" : n[2])
  }
  BEGIN { loadpp(bppf, bpp); loadpp(appf, app) }
  /^#/ { next }
  NR == FNR { k = key($1, $2, $4); B[k] = $0; next }
  { k = key($1, $2, $4); A[k] = $0 }
  END {
    # The same key: the same declaration.
    for (k in B) if (k in A) compare(B[k], A[k]); else rem[k] = 1
    for (k in A) if (!(k in B)) add[k] = 1
    # Only the visibility changed between private and public: the key changed with it.
    for (k in rem) {
      split(B[k], o, "\t")
      k2 = (o[4] == "private") ? o[1] : o[1] "@" o[2]
      if (!(k2 in add)) continue
      split(A[k2], n, "\t")
      if (n[2] != o[2]) continue
      compare(B[k], A[k2]); delete rem[k]; delete add[k2]
    }
    # Rename signatures: kind, visibility, type and body, within a module and then across.
    for (k in rem) {
      split(B[k], o, "\t")
      t = o[3] SUBSEP o[4] SUBSEP o[5] SUBSEP o[6]; s = o[2] SUBSEP t
      rs[s] = rs[s] " " k; rc[s]++; rt[t] = rt[t] " " k; rtc[t]++
    }
    for (k in add) {
      split(A[k], n, "\t")
      t = n[3] SUBSEP n[4] SUBSEP n[5] SUBSEP n[6]; s = n[2] SUBSEP t
      as[s] = as[s] " " k; ac[s]++; at[t] = at[t] " " k; atc[t]++
    }
    for (s in rc) if (rc[s] == 1 && ac[s] == 1) {
      ok = substr(rs[s], 2); nk = substr(as[s], 2)
      split(B[ok], o, "\t"); split(A[nk], n, "\t")
      print "renamed", o[1], n[1], o[2], "-"
      delete rem[ok]; delete add[nk]
    }
    for (t in rtc) if (rtc[t] == 1 && atc[t] == 1) {
      ok = substr(rt[t], 2); nk = substr(at[t], 2)
      if (!(ok in rem) || !(nk in add)) continue
      split(B[ok], o, "\t"); split(A[nk], n, "\t")
      if (o[1] == n[1]) print "moved", o[1], "-", o[2], n[2]
      else print "renamed-moved", o[1], n[1], o[2], n[2]
      delete rem[ok]; delete add[nk]
    }
    for (k in rem) { split(B[k], o, "\t"); print "removed", o[1], "-", o[2], "-" }
    for (k in add) { split(A[k], n, "\t"); print "added", n[1], "-", n[2], "-" }
  }' "$b" "$a" | awk -F'\t' '
    BEGIN { r["changed"]=1; r["renamed"]=2; r["moved"]=3; r["renamed-moved"]=4; r["removed"]=5; r["added"]=6; r["body"]=7 }
    { print r[$1] "\t" $0 }' | sort -t "$(printf '\t')" -k1,1n -k3,3 -k5,5 | cut -f2- | awk -F'\t' '
    { print; c[$1]++ }
    END {
      split("changed renamed moved renamed-moved removed added body", ks, " "); s = ""
      for (i = 1; i <= 7; i++) if (ks[i] in c) s = s ks[i] " " c[ks[i]] "  "
      print (s == "" ? "no differences" : s) > "/dev/stderr" }'
