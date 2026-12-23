#!/bin/sh
# Experiment: the C library's readings rechecked against a release of glibc or musl. Rebuilds and
# reruns the probes of corpus/llvm-readings/ (`p*.c`, behind the README's second table, "The C
# library's readings", rows L01 on) against the release and lists the rows whose evidence changed.
#
#   sh scripts/llvm/recheck-libc.sh [--cc CC] [--dir DIR] [--write] LIB-RELEASE [PROBE or ROW...]
#   sh scripts/llvm/recheck-libc.sh --self-test
#
# LIB-RELEASE is the library and its release, `glibc-2.35` or `musl-1.2.5`. PROBE is a probe id
# (`p01`) or name (`p01-libc`), ROW a row of the second table (`L10`: its probes); default every
# probe. First the release: for glibc, a program built with CC prints `gnu_get_libc_version()`;
# for musl, which has no such call, CC's `libc.so` run as a program prints `Version X`. Then, for
# each probe:
#   - CC with the flags of the probe's `// CFLAGS:` line builds it in a work directory;
#   - the program runs once, or once per line of `<probe>.args` with that line's words as its
#     arguments, each run with 60 s and 2 GiB of address space;
#   - its standard output is compared byte for byte with the stored `<probe>.<lib>.out` (`<lib>`
#     glibc or musl). With an args file, each run's output follows a line `== ARGS`. A run that
#     exits with a status N other than 0 adds a line `exit N` (128 + S for a signal S, as
#     `timeout` reports it); a run that times out adds `timeout`. Standard error is not compared.
# Also checked on every run, over the whole directory: each stored output and args file belongs
# to a probe, each probe has a CFLAGS line, and each probe a row cites exists. The script prints
# each difference (the diffs are in the work directory it prints), then the rows that cite a
# changed probe and, after a run of every probe, the rows with no probe (`none`), whose sources
# are re-read by hand at a new release. Exit 0: nothing changed; 1: an output changed, a probe
# failed to build or a file is missing; 2: usage, or no CC, or CC's library not LIB-RELEASE.
#
#   --cc CC      the compiler that builds against LIB-RELEASE (default gcc for glibc, musl-gcc
#                for musl)
#   --dir DIR    the probes (default corpus/llvm-readings)
#   --write      after the comparison, store the fresh outputs of the probes run, once each change
#                is reviewed (scripts/llvm/README.md, "A C library bump")
#   --self-test  needs no compiler: on copies of corpus/llvm-readings/ with a stub CC whose
#                programs replay the stored outputs, the copy as stored passes, and an edited
#                output, an edited run and an edited exit status of an args file (`p04`), a
#                missing output, a stray output, a probe with no CFLAGS line, a row citing a
#                missing probe and a release that is not CC's are each flagged
#
# Run it where the release's library is (Linux x86-64), never in the gate, which runs --self-test
# only. The probes' outputs are glibc 2.35's; no musl output is stored yet.
set -u
cd "$(dirname "$0")/../.." || exit 2
me=scripts/llvm/recheck-libc.sh
die() { echo "recheck-libc.sh: $*" >&2; exit 2; }

# probes: the probes, by name.
probes() { for f in "$dir"/p*.c; do [ -f "$f" ] && { b=${f##*/}; echo "${b%.c}"; }; done; }
# cflags PROBE: the flags of the probe's `// CFLAGS:` line.
cflags() { sed -n 's|^// CFLAGS: *||p' "$dir/$1.c" | head -n 1; }
# rows: the second table's rows (`| L07 | ... |`), cells split on `|`: $2 row, $5 settled by,
# $6 cases.
rows() { [ -f "$dir/README.md" ] && grep -E '^\| L[0-9]+ \|' "$dir/README.md"; }
# cited: the probe ids the rows cite, in backticks.
cited() { rows | awk -F '|' '{ print $6 }' | grep -o '`p[0-9][0-9]*`' | tr -d '`' | sort -u; }
# rows_citing ID: the rows whose cases cell names `ID`.
rows_citing() { rows | awk -F '|' -v id="\`$1\`" 'index($6, id) { gsub(/ /, "", $2); print $2 }'; }
# row_probes ROW: the probe ids of row ROW.
row_probes() {
  rows | awk -F '|' -v r="$1" '{ x = $2; gsub(/ /, "", x) } x == r { print $6 }' \
    | grep -o '`p[0-9][0-9]*`' | tr -d '`'
}
# bounded OUT CMD...: CMD in the work directory, 60 s and 2 GiB, no standard input, standard
# output to OUT and standard error to OUT.err; its status.
bounded() {
  o=$1; shift
  ( cd "$work" || exit 2; ulimit -v 2097152 2>/dev/null
    timeout 60 "$@" < /dev/null 2> "$o.err"; exit $? ) > "$o" 2> /dev/null
}
changed=""
# flag ID MSG: report a difference of probe ID.
flag() { echo "CHANGED $1: $2"; note "$1"; }
note() { case " $changed " in *" $1 "*) ;; *) changed="$changed $1" ;; esac; }
# run1 PROBE ARGS...: one run of the built probe, its output and status line appended to PROBE.out.
run1() {
  p=$1; shift
  bounded "$work/$p.run" "./$p.bin" "$@"; s=$?
  cat "$work/$p.run" >> "$work/$p.out"
  if [ "$s" = 124 ]; then echo timeout >> "$work/$p.out"
  elif [ "$s" != 0 ]; then echo "exit $s" >> "$work/$p.out"; fi
}

# check PROBE: build and run one probe into the work directory and compare.
check() {
  p=$1; id=${p%%-*}
  cp "$dir/$p.c" "$work/$p.c" || { flag "$id" "cannot copy $p.c"; return; }
  : > "$work/$p.out"
  # shellcheck disable=SC2046 # the flags split into words
  if ! bounded "$work/$p.cc" "$cc" $(cflags "$p") -o "$p.bin" "$p.c"; then
    flag "$id" "$cc fails on $p.c: $(head -n 1 "$work/$p.cc.err")"; return
  fi
  if [ -f "$dir/$p.args" ]; then
    while read -r a; do
      echo "== $a" >> "$work/$p.out"
      # shellcheck disable=SC2086 # the line's words are the arguments
      run1 "$p" $a
    done < "$dir/$p.args"
  else run1 "$p"
  fi
  if [ ! -f "$dir/$p.$lib.out" ]; then flag "$id" "$p.$lib.out is not stored"
  elif ! cmp -s "$dir/$p.$lib.out" "$work/$p.out"; then
    diff -u "$dir/$p.$lib.out" "$work/$p.out" > "$work/$p.diff"
    flag "$id" "$p.$lib.out differs ($(grep -c '^[-+][^-+]' "$work/$p.diff") lines; $work/$p.diff)"
  fi
}

# structure: the stored files and the rows agree with one another.
structure() {
  for f in "$dir"/p*.*.out "$dir"/p*.args; do
    [ -f "$f" ] || continue
    b=${f##*/}; p=${b%%.*}
    [ -f "$dir/$p.c" ] || echo "CHANGED ${p%%-*}: $b has no probe $p.c"
  done
  for p in $(probes); do
    [ -n "$(cflags "$p")" ] || echo "CHANGED ${p%%-*}: $p.c has no CFLAGS line"
  done
  for id in $(cited); do
    [ -n "$(probes | grep "^$id-")" ] || echo "CHANGED $id: a row cites $id, which is not stored"
  done
}

self_test() {
  st=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-recheck-libc-st.XXXXXX") || return 2
  mkdir "$st/bin" && cp -R corpus/llvm-readings "$st/ref" || return 2
  # The stub CC: the version program prints `stub`; a probe's program replays its stored glibc
  # output from $RECHECK_REF (the copy as stored), through one awk: with an args file, the section
  # of its arguments, and the status of an `exit N` line.
  cat > "$st/bin/cc" <<'EOF'
#!/bin/sh
o=""; f=""; prev=""
for a; do
  [ "$prev" = -o ] && o=$a
  case $a in *.c) f=$a ;; esac
  prev=$a
done
[ -n "$o" ] && [ -n "$f" ] || { echo "stub cc: no -o or source" >&2; exit 1; }
b=${f##*/}; b=${b%.c}; sec=0; [ -f "$RECHECK_REF/$b.args" ] && sec=1
if [ "$b" = version ]; then printf '#!/bin/sh\necho stub\n' > "$o"
else
  printf '#!/bin/sh\nexec awk -v sec=%s -v a="$*" -f "%s" "%s"\n' \
    "$sec" "$RECHECK_STUB/replay.awk" "$RECHECK_REF/$b.glibc.out" > "$o"
fi
chmod +x "$o"
EOF
  cat > "$st/bin/replay.awk" <<'EOF'
sec && $0 == "== " a { on = 1; next }
sec && /^== / { on = 0; next }
!sec || on { if ($0 ~ /^exit [0-9]+$/) st = $2 + 0; else print }
END { exit st }
EOF
  chmod +x "$st/bin/cc"
  export RECHECK_REF="$st/ref" RECHECK_STUB="$st/bin"
  fails=0
  # expect NAME STATUS PATTERN DIR RELEASE [PROBE...]: the run on DIR exits STATUS, prints PATTERN.
  expect() {
    n=$1 s=$2 pat=$3 d=$4; shift 4
    TMPDIR=$st sh "$me" --cc "$st/bin/cc" --dir "$d" "$@" > "$st/$n.out" 2>&1
    got=$?
    if [ "$got" = "$s" ] && grep -q -e "$pat" "$st/$n.out"; then echo "  ok   $n"
    else
      echo "  FAIL $n (exit $got, want $s and /$pat/):"
      sed 's/^/       /' "$st/$n.out" | tail -n 12
      fails=$((fails + 1))
    fi
  }
  # copy NAME: a fresh copy of the stored directory.
  copy() { cp -R "$st/ref" "$st/$1"; }
  echo "recheck-libc self-test (stub cc, $st)"
  copy same; expect as-stored 0 'no change' "$st/same" glibc-stub
  copy out; echo 'edited' >> "$st/out/p01-libc.glibc.out"
  expect edited-output 1 'p01: L01 ' "$st/out" glibc-stub L05
  # Two runs of p04 (a shorter args file), one line and one exit status edited: four lines.
  copy run; printf 'tolowerf -2\nupper 2000000000\n' > "$st/run/p04-ctype.args"
  printf '== tolowerf -2\ntolower-func(-2)=-2\n== upper 2000000000\nexit 134\n' \
    > "$st/run/p04-ctype.glibc.out"
  expect edited-run 1 'p04-ctype.glibc.out differs (4 lines' "$st/run" glibc-stub L13
  copy gone; rm "$st/gone/p03-underflow.glibc.out"
  expect missing-output 1 'p03-underflow.glibc.out is not stored' "$st/gone" glibc-stub p03
  copy stray; cp "$st/ref/p02-guard-page.glibc.out" "$st/stray/p09-stray.glibc.out"
  expect stray-output 1 'p09-stray.glibc.out has no probe' "$st/stray" glibc-stub p02
  copy flags; grep -v '^// CFLAGS:' "$st/ref/p03-underflow.c" > "$st/flags/p03-underflow.c"
  expect no-cflags 1 'p03-underflow.c has no CFLAGS line' "$st/flags" glibc-stub p02
  copy cite; sed '/^| L10 |/s/`p03`/`p08`/' "$st/ref/README.md" > "$st/cite/README.md"
  expect stale-citation 1 'a row cites p08, which is not stored' "$st/cite" glibc-stub p01
  copy rel; expect wrong-release 2 'glibc stub, not 2.99' "$st/rel" glibc-2.99
  if [ "$fails" = 0 ]; then rm -rf "$st"; echo "recheck-libc self-test: ok"; return 0; fi
  echo "recheck-libc self-test: $fails failed (kept $st)"; return 1
}

cc=""; dir=corpus/llvm-readings; write=0
while [ $# -gt 0 ]; do
  case "$1" in
    --cc) [ $# -ge 2 ] || die "--cc needs CC"; cc=$2; shift 2 ;;
    --dir) [ $# -ge 2 ] || die "--dir needs DIR"; dir=$2; shift 2 ;;
    --write) write=1; shift ;;
    --self-test) self_test; exit $? ;;
    -*) die "unknown option $1" ;;
    *) break ;;
  esac
done
usage="usage: $me [--cc CC] [--dir DIR] [--write] LIB-RELEASE [PROBE or ROW...] | --self-test"
[ $# -ge 1 ] || die "$usage"
lib=${1%%-*}; release=${1#*-}; shift
case $lib in
  glibc) [ -n "$cc" ] || cc=gcc ;;
  musl) [ -n "$cc" ] || cc=musl-gcc ;;
  *) die "$usage (LIB-RELEASE: glibc-X or musl-X)" ;;
esac
command -v "$cc" > /dev/null 2>&1 || die "no compiler $cc (--cc CC)"
dir=$(cd "$dir" 2>/dev/null && pwd) || die "no directory $dir (--dir DIR)"
work=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-recheck-libc.XXXXXX") || exit 2

# The library's release.
if [ "$lib" = glibc ]; then
  { echo '#include <stdio.h>'; echo '#include <gnu/libc-version.h>'
    echo 'int main(void) { puts(gnu_get_libc_version()); return 0; }'; } > "$work/version.c"
  bounded "$work/version.cc" "$cc" -o version.bin version.c || die "$cc cannot build version.c"
  bounded "$work/version.run" ./version.bin; v=$(head -n 1 "$work/version.run")
else
  so=$("$cc" -print-file-name=libc.so 2>/dev/null)
  v=$("$so" 2>&1 | awk '$1 == "Version" { print $2; exit }')
fi
[ "$v" = "$release" ] || die "$cc builds against $lib ${v:-?}, not $release"

probes_run=""
if [ $# = 0 ]; then probes_run=$(probes); all=1
else
  all=0
  for a in "$@"; do
    case $a in
      L[0-9]*) ids=$(row_probes "$a"); [ -n "$ids" ] || die "row $a cites no probe" ;;
      *) ids=${a%%-*} ;;
    esac
    for id in $ids; do
      p=$(probes | grep "^$id-") || die "no probe $id in $dir"
      probes_run="$probes_run $p"
    done
  done
fi
n=$(echo $probes_run | wc -w | tr -d ' ')
echo "recheck-libc: $lib $release ($cc), $n probes in $dir, outputs in $work"
for p in $probes_run; do check "$p"; done
structure > "$work/structure.txt"
if [ -s "$work/structure.txt" ]; then
  cat "$work/structure.txt"
  for id in $(sed -n 's/^CHANGED \([^:]*\):.*/\1/p' "$work/structure.txt"); do note "$id"; done
fi

if [ "$write" = 1 ]; then
  for p in $probes_run; do [ -s "$work/$p.out" ] && cp "$work/$p.out" "$dir/$p.$lib.out"; done
  echo "recheck-libc: wrote the outputs of the probes run"
fi

if [ -z "$changed" ]; then
  echo "recheck-libc: no change at $lib $release"
else
  echo "recheck-libc: rows citing a changed probe:"
  for id in $changed; do
    r=$(rows_citing "$id" | tr '\n' ' ')
    echo "  $id: ${r:-no row}"
  done
fi
if [ "$all" = 1 ]; then
  echo "recheck-libc: rows with no probe, re-read their sources at $lib $release:"
  rows | awk -F '|' 'index($6, "none") {
    gsub(/^ +| +$/, "", $2); gsub(/^ +| +$/, "", $8); print "  " $2 ": " $8 }'
fi
[ -z "$changed" ]
