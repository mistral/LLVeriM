#!/bin/sh
# The LLVM tools of the experiments and of the difftest's records: those of LLVM's newest published
# release for Linux x86-64, provisioned reproducibly into the tools cache ($LLVM2LEAN_TOOLS, default
# ~/.cache/llvm2lean-tools). The release asset is fetched from GitHub, checked against the SHA-256
# that GitHub publishes for it (the asset's digest, recorded below), and only the named tools are
# unpacked, into $LLVM2LEAN_TOOLS/llvm-<version>/bin. The release's tools are linked statically: no
# library is needed.
#
#   sh scripts/llvm-release.sh [--archive FILE] [TOOL...]
#       Make sure each TOOL (default: llubi opt llvm-as llvm-dis clang, the experiments', and
#       llvm-link, the corpus build's) is in the cache and prints this release's version. Tools
#       already there that do are kept and nothing is downloaded; a re-run is a no-op. Otherwise
#       the archive is downloaded to $LLVM2LEAN_TOOLS/downloads (1.2 GB; deleted once the tools are
#       in place) or, with --archive, read from FILE (a copy made elsewhere, kept as it is).
#       Decoding takes 1 GiB of memory (the archive's zstd frames use a 1 GiB window) and each
#       step has a time limit: run it in a job.
#   sh scripts/llvm-release.sh --version
#       Print the release's version.
#
# Refuses, before writing anything, when the cache, a directory it would create or write in, or a
# tool's path is a symbolic link (bin/clang becomes the release's own link to clang-<major>), and
# refuses an archive whose SHA-256 is not the published one. Writes nothing outside the cache.
# The archive's own link to clang is kept as a link.
#
# exit: 0 done; 1 a step failed; 2 usage; 3 refused (see above).
set -u
LLVM_VERSION=23.1.6
LLVM_ASSET=LLVM-$LLVM_VERSION-Linux-X64
# GitHub's digest of the asset (`gh api repos/llvm/llvm-project/releases/tags/llvmorg-23.1.6`,
# field `assets[].digest`), published 2026-11-17; 1198414275 bytes.
LLVM_SHA256=59e14234f145927f982b50627e8bafaf2fca50151b7d973d6a0b40796ddcfe9a
LLVM_URL=https://github.com/llvm/llvm-project/releases/download/llvmorg-$LLVM_VERSION/$LLVM_ASSET.tar.zst

usage() { sed -n '2,/^set -u/p' "$0" | sed '$d; s/^# \{0,1\}//' >&2; exit 2; }
die() { echo "llvm-release: $2" >&2; exit "$1"; }
nolink() { [ -L "$1" ] && die 3 "$1 is a symbolic link: refusing to write through it"; return 0; }

archive=
while [ $# -gt 0 ]; do
  case "$1" in
    --version) echo "$LLVM_VERSION"; exit 0 ;;
    --archive) [ $# -ge 2 ] || usage; archive=$2; shift 2 ;;
    -h|--help) usage ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done
tools=${*:-llubi opt llvm-as llvm-dis clang llvm-link}

T=${LLVM2LEAN_TOOLS:-$HOME/.cache/llvm2lean-tools}
dir=$T/llvm-$LLVM_VERSION
bin=$dir/bin

# A tool is in place when it runs and names this release.
ok() { "$bin/$1" --version 2>/dev/null | grep -q "version $LLVM_VERSION\\b"; }

missing=""
for t in $tools; do
  case $t in */*|.*|'') die 2 "not a tool name: $t" ;; esac
  ok "$t" || missing="$missing $t"
done
if [ -z "$missing" ]; then echo "llvm-release: $bin has$(printf ' %s' $tools)"; exit 0; fi

# Every path written below, before anything is written.
nolink "$(dirname "$T")"
for p in "$T" "$T/downloads" "$dir" "$bin"; do nolink "$p"; done
for t in $missing; do nolink "$bin/$t"; done

sha() { sha256sum "$1" | cut -d' ' -f1; }
if [ -n "$archive" ]; then
  [ -f "$archive" ] || die 1 "no archive $archive"
  got=$(timeout 600 sha256sum "$archive" | cut -d' ' -f1)
  [ "$got" = "$LLVM_SHA256" ] \
    || die 3 "$archive has SHA-256 $got, not the published $LLVM_SHA256: refused"
  arc=$archive keep=1
else
  mkdir -p "$T/downloads" || die 1 "cannot create $T/downloads"
  arc=$T/downloads/$LLVM_ASSET.tar.zst keep=0
  nolink "$arc"; nolink "$arc.part"
  if [ ! -f "$arc" ] || [ "$(timeout 600 sha256sum "$arc" | cut -d' ' -f1)" != "$LLVM_SHA256" ]; then
    echo "llvm-release: downloading $LLVM_URL"
    # Resumed after a reset (-C -), as the 1.2 GB transfer has failed midway before.
    timeout 1800 curl -sSfL --retry 5 --retry-all-errors -C - -o "$arc.part" "$LLVM_URL" \
      || die 1 "download failed (a partial $arc.part is kept for a resumed retry)"
    got=$(timeout 600 sha256sum "$arc.part" | cut -d' ' -f1)
    if [ "$got" != "$LLVM_SHA256" ]; then
      rm -f "$arc.part"
      die 3 "the download has SHA-256 $got, not the published $LLVM_SHA256: refused (deleted)"
    fi
    mv "$arc.part" "$arc" || die 1 "cannot move $arc.part"
  fi
fi

unz="zstd --long=31"
tmp=$(mktemp -d "$T/llvm-extract.XXXXXX") || die 1 "cannot create a directory in $T"
trap 'rm -rf "$tmp"' EXIT
timeout 900 tar --use-compress-program="$unz" -tvf "$arc" > "$tmp/list" \
  || die 1 "cannot list $arc"
# The missing tools, with the target of each one that is a link (bin/clang -> clang-<major>).
for t in $missing; do
  line=$(grep -E " $LLVM_ASSET/bin/$t( -> [^/]*)?\$" "$tmp/list" | head -1)
  [ -n "$line" ] || die 1 "$t is not in $LLVM_ASSET"
  echo "$LLVM_ASSET/bin/$t"
  case $line in *" -> "*)
    target=${line##* -> }; nolink "$bin/$target"; echo "$LLVM_ASSET/bin/$target" ;;
  esac
done > "$tmp/want"
timeout 900 tar --use-compress-program="$unz" -xf "$arc" -C "$tmp" -T "$tmp/want" \
  || die 1 "cannot extract from $arc"
# Added beside the tools already there, which a running gate may be using.
mkdir -p "$bin" || die 1 "cannot create $bin"
for f in "$tmp/$LLVM_ASSET/bin/"*; do
  mv -f "$f" "$bin/" || die 1 "cannot move $f into $bin"
done
for t in $missing; do ok "$t" || die 1 "$bin/$t does not run or does not print version $LLVM_VERSION"; done
printf '%s\n' "asset $LLVM_URL" "sha256 $LLVM_SHA256" "tools$(printf ' %s' $tools)" > "$dir/SOURCE"
[ "$keep" = 1 ] || rm -f "$arc"
echo "llvm-release: $bin ($("$bin/llvm-as" --version 2>/dev/null | grep -m1 -i 'version'))"
