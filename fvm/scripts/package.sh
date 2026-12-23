#!/bin/sh
# Package check (CONTRIBUTING.md, "Versions and tags"; docs: working on FVM, "Checking a
# contribution"): a Lake project outside the repository requires FVM from Git, as a language does,
# imports a layer of the core and a library, and builds. FVM's own build cannot show this: there
# FVM is the root of the workspace, built from the working tree. Here Lake resolves the package by
# its name, in the folder fvm/ of the repository (`subDir`), at a commit and at its version's tag,
# from the files a commit holds (a file that .gitignore leaves out is missing, as in a clone), and
# builds the part of FVM that a module outside it imports.
#
#   sh scripts/package.sh
#
# First, `FVM.version`, in FVM's root module FVM/Core.lean, must be the version of lakefile.toml,
# which a language checks in its own build (docs: building a language on FVM, "Keeping in step with
# FVM"). Then these steps, in a new temporary directory, deleted at the end:
#   1. The repository as a Git repository with one commit: FVM's package in its folder fvm/, a copy
#      of every top-level file and folder of the package but docs/, the manual's own package, which
#      a language never builds, and the repository's .gitignore at the top, committed under it;
#      the commit gets the annotated tag `fvm-v<version>`, the version of lakefile.toml, as a
#      release does.
#   2. The outside project: its own lean-toolchain (FVM's), a lakefile.toml that requires the
#      package `fvm` as a language does, from FVM's Git URL with `subDir = "fvm"`, at the commit's
#      hash, and one module, which imports the machine layer (`FVM.Core.Machine`) and the library
#      `FrontendKit` and checks a result of each with `#guard`. Git, in this script's environment
#      only, fetches that URL from the repository of step 1 (`url.<it>.insteadOf`), so the
#      manifest records the URL that a language's records. `lake build --wfail` resolves the
#      dependency, then builds the module and the part of FVM it imports, and nothing else.
#   3. The same requirement at the tag `fvm-v<version>`: `lake update` resolves it to the same
#      commit, and `lake build --wfail` builds again.
# After steps 2 and 3, the dependency's checkout and the manifest must be at the commit, the
# manifest must record the URL and the folder fvm/, and the module's and the two imports' .olean
# files must exist. Prints Lake's output and one verdict line; exits 1 if a step or a check failed,
# 2 if the work directories cannot be set up or the run is interrupted, 0 otherwise. Needs git and
# lake (elan) on the PATH, and the toolchain installed: it makes no network access of its own.
set -u
cd "$(dirname "$0")/.." || exit 2
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 2' INT TERM

fail() { echo "package: FAILED ($1)"; exit 1; }

# The URL that a language requires FVM from, and FVM's folder in the repository.
url=https://github.com/mistral/LLVeriM.git
sub=fvm

version=$(sed -n 's/^version = "\([^"]*\)"$/\1/p' lakefile.toml)
[ -n "$version" ] || fail "no version = \"…\" line in lakefile.toml"
tag="fvm-v$version"
grep -q "^def version : String := \"$version\"\$" FVM/Core.lean ||
  fail "FVM.version in FVM/Core.lean is not \"$version\", the version of lakefile.toml"

# 1. The repository at one commit, tagged, with FVM's package in fvm/.
repo="$work/repo"
mkdir -p "$repo/$sub" || exit 2
for f in *; do
  [ "$f" = docs ] || cp -R "$f" "$repo/$sub/" || fail "cannot copy $f"
done
[ -f ../.gitignore ] && cp ../.gitignore "$repo/"
git -C "$repo" init -q && git -C "$repo" add -A &&
  git -C "$repo" -c user.name=package-check -c user.email=package-check@localhost \
    -c commit.gpgsign=false commit -q -m "FVM at the checked tree" &&
  git -C "$repo" -c user.name=package-check -c user.email=package-check@localhost \
    -c tag.gpgsign=false tag -a -m "FVM $version" "$tag" || fail "cannot make the Git repository"
sha=$(git -C "$repo" rev-parse HEAD)

# Git, as Lake runs it, fetches FVM's URL from the repository of step 1.
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0="url.$repo.insteadOf" GIT_CONFIG_VALUE_0="$url"
export GIT_CONFIG_COUNT GIT_CONFIG_KEY_0 GIT_CONFIG_VALUE_0

# 2. The outside project, at the commit.
out="$work/outside"
mkdir "$out" && cp lean-toolchain "$out/" || exit 2
# lakefile REV: the outside project's lakefile.toml, requiring FVM at revision REV.
lakefile() {
  cat > "$out/lakefile.toml" <<EOF
name = "outside"
defaultTargets = ["Outside"]

[[require]]
name = "fvm"
git = "$url"
rev = "$1"
subDir = "$sub"

[[lean_lib]]
name = "Outside"
EOF
}
cat > "$out/Outside.lean" <<'EOF'
import FVM.Core.Machine
import FVM.Libraries.FrontendKit

/-! A module of a package outside FVM's repository: a frame semantics on the machine layer, run
by the big step and by the machine, and a digest by the library `FrontendKit`. -/

open FVM

/-- `fact n`: a frame holds `n`; at `0` it returns `1`, otherwise it calls `fact (n - 1)` and
resumes with `n` times the result. -/
def fact : FrameSem Option Nat Nat Nat where
  init n := pure n
  fstep n := pure (if n = 0 then .inr (.inl 1) else .inr (.inr (n - 1, n)))
  resume n r := pure (.inr (n * r))

#guard callBig fact 5 == some 120
#guard runM fact (.call 5 []) == some 120

example (n : Nat) : runM fact (.call n []) = callBig fact n := runM_call_nil fact n

#guard FVM.FrontendKit.sha256Hex "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
EOF

# at REV: the dependency's checkout and the manifest are at the commit, the manifest records the
# URL and the folder, and the outputs exist.
at() {
  _head=$(git -C "$out/.lake/packages/fvm" rev-parse HEAD 2>/dev/null)
  [ "$_head" = "$sha" ] || fail "at $1: the dependency is checked out at '$_head', not $sha"
  for _field in "\"rev\": \"$sha\"" "\"inputRev\": \"$1\"" "\"url\": \"$url\"" \
      "\"subDir\": \"$sub\""; do
    grep -q "$_field" "$out/lake-manifest.json" ||
      fail "at $1: the manifest does not record $_field"
  done
  for _o in .lake/build/lib/lean/Outside.olean \
      ".lake/packages/fvm/$sub/.lake/build/lib/lean/FVM/Core/Machine.olean" \
      ".lake/packages/fvm/$sub/.lake/build/lib/lean/FVM/Libraries/FrontendKit.olean"; do
    [ -f "$out/$_o" ] || fail "at $1: no $_o"
  done
}

lakefile "$sha"
(cd "$out" && lake build --wfail) || fail "lake build at the commit"
at "$sha"

# 3. The same requirement at the tag.
lakefile "$tag"
(cd "$out" && lake update && lake build --wfail) || fail "lake build at the tag $tag"
at "$tag"

echo "package: ok (fvm $version from Git, in $sub/, at a commit and at $tag;" \
  "FVM.Core.Machine and FrontendKit built as a dependency)"
