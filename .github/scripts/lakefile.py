#!/usr/bin/env python3
"""Check that each package requires FVM and the repository's other packages as the rules say.

Usage:
    python3 -I .github/scripts/lakefile.py [--root DIR] [--base COMMIT] --branch BRANCH PACKAGE...
    python3 -I .github/scripts/lakefile.py --self-test

Why: a language package requires FVM from Git, in the repository's folder `fvm/`, at a tag on its
`main` and at a tag or a commit's hash on a development branch, never by a path, and commits the
manifest and the toolchain that go with that FVM (fvm/CONTRIBUTING.md, "Language packages", "A
change for a language", "Versions and tags"; fvm/README.md, "Requiring FVM"). An application
requires the languages that it uses, and a package any other package of the repository, in the
same way, by tag (AGENTS.md, "The rules every change follows"; applications/svcomp/CONTRIBUTING.md,
"Dependencies"), all of them on one FVM. A package that strays still builds, against
whatever `fvm/` or the other package holds or wherever a branch points, so its build in CI does
not catch it; this script does, before the build.

Inputs, under `--root`, the top of the repository (by default the one that holds this script):
  - each PACKAGE, a folder at the top beside `fvm/` or under `applications/`, with its
    `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`;
  - the repository's packages, which a package may require: each folder at the top of the
    repository, other than `fvm/`, `applications/` and the hidden ones, that holds a
    `lakefile.toml` or a `lakefile.lean`; its name is the folder's. An application is required by
    nothing, so only these count;
  - the repository's history and tags, whole (a shallow clone is an error: the workflow checks it
    out with `fetch-depth: 0`): the commit of a tag or a hash, whether it is an ancestor of the
    base, FVM's `fvm/lean-toolchain` at that commit, and a required package's `lakefile.toml` at
    its commit;
  - `--branch`, the branch the package's change lands on: on `main`, FVM and the other packages are
    required at a tag only;
  - `--base`, the commit that main holds, against which a tag's ancestry is tested: a pull
    request's base commit, else the pushed commit; HEAD by default. In a pull request's run, HEAD
    is GitHub's merge commit, which holds the request's own commits, and a squash merge leaves
    them out of main. A base that names no commit is an error.

The rules, each a problem when broken; every problem of every package is reported:
  1. `lakefile.toml` exists and is TOML (a package with a `lakefile.lean` only is refused);
  2. its `name` is the folder's;
  3. its `version` is `MAJOR.MINOR.PATCH`, three numbers;
  4. its `versionTags` is `{ startsWith = "<package>-v" }`;
  5. it has one `[[require]]` of `fvm`, without `path`, with `subDir = "fvm"`, a `rev`, and `git =
     "https://github.com/mistral/LLVeriM.git"`, README's URL, which CI maps to its checkout;
  6. the `rev` is a tag `fvm-v<MAJOR.MINOR.PATCH>` of the repository, on `main` one whose commit is
     an ancestor of the base, main's commit, or, on another branch only, a commit of the
     repository by its full hash;
  7. `lake-manifest.json` is JSON and records FVM from Git at the require's URL, folder and rev,
     and at the commit that the rev names;
  8. `lean-toolchain` is FVM's `fvm/lean-toolchain` at that commit;
  9. for a package other than an application (the packages under `applications/` are their
     authors', and rules 9 to 11 leave their requires to them), each other `[[require]]` whose
     `name` is a package of the repository is one, without `path`,
     with `subDir` the package's folder, a `rev`, and the same `git`; its `rev` is a tag
     `<package>-v<MAJOR.MINOR.PATCH>` of the repository, on `main` one whose commit is an
     ancestor of the base, or, on another branch only, a commit by its full hash. The table
     COMMIT_PINS excepts a named require from the tag: it is a commit by its full hash, on any
     branch, and on `main` one that is an ancestor of the base, and the table says why and until
     when. Requires of packages outside this repository are not checked;
 10. the manifest records each such package from Git at the require's URL, folder and rev, and at
     the commit that the rev names;
 11. FVM is one in the build: the required package's `lakefile.toml` at that commit requires `fvm`
     at the `rev` of this package's require of `fvm`;
 12. an entry of COMMIT_PINS for this package whose require is no commit pin, because it is at a
     tag or is no require, is stale: it is removed with the pin.
When rule 5 is broken, rules 6 to 8 are not checked, and when the rev names no commit that the
branch admits, neither are the parts of rules 7 and 8 that need the commit: their problems would
repeat the first. The same holds of rule 9 for rules 10 and 11, and of rule 5 for rule 11.

Output: on stdout, a line per package, `<package>: ok, FVM at <rev> (<commit>)`, followed by `,
<package> at <rev> (<commit>)` for each other required package of the repository (`, <package> at
<hash> (a commit pin, excepted)` for an excepted pin), or `<package>: <n> problems`; each problem on
stderr, with what to do and the section of the rules, as an error annotation on the package's file
in GitHub Actions. Exits 1 when a package has a problem, git fails or the base names no commit, and
0 otherwise.

`--self-test` builds a git repository with FVM's history, a tag on its main branch and one on a
side branch, and a language package of its own, tagged on main and on a side branch, then checks
conforming packages and a package for each way of breaking each rule: its problems, their files
and their messages, and the output of a run over several packages; then a merge of the side
branch, as a pull request's run checks out, against HEAD and against the base. Python 3.11
standard library and git only; safe under `python3 -I` (no import from the script's directory). An
older Python, which a change of the runner's image could bring, stops the script with that reason.
"""

import sys

if sys.version_info < (3, 11):
    sys.exit(f"lakefile: needs Python 3.11 or later (tomllib), not {sys.version.split()[0]}")

import argparse  # noqa: E402
import contextlib  # noqa: E402
import io  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import tomllib  # noqa: E402
from collections.abc import Callable  # noqa: E402
from pathlib import Path  # noqa: E402
from typing import Any, NamedTuple  # noqa: E402

TOP = Path(__file__).resolve().parents[2]
FRAMEWORK = "fvm"
APPLICATIONS = "applications"
MAIN = "main"
LAKEFILE = "lakefile.toml"
MANIFEST = "lake-manifest.json"
TOOLCHAIN = "lean-toolchain"
# README's [[require]] of FVM: the URL that the workflows map to their checkout of the repository.
GIT_URL = "https://github.com/mistral/LLVeriM.git"
VERSION = re.compile(r"[0-9]+\.[0-9]+\.[0-9]+")
HASH = re.compile(r"[0-9a-f]{40}")
HEX = re.compile(r"[0-9a-fA-F]{4,40}")
# The sections of FVM's rules that the messages cite.
PACKAGES = '(fvm/CONTRIBUTING.md, "Language packages")'
FOR_A_LANGUAGE = '(fvm/CONTRIBUTING.md, "A change for a language")'
VERSIONS = '(fvm/CONTRIBUTING.md, "Versions and tags")'
REQUIRING = '(fvm/README.md, "Requiring FVM")'
# The sections that the messages about a require of another package of the repository cite.
REQUIRES = (
    '(AGENTS.md, "The rules every change follows"; '
    'applications/svcomp/CONTRIBUTING.md, "Dependencies")'
)
UPDATE = "run `lake update {}` in {}/ and commit lake-manifest.json"

# Requires of a repository package by a commit on main instead of a tag, each with its reason and
# its end: (package folder, required package) -> why. On main such a require must name, by its full
# hash, a commit that is an ancestor of the base; an entry that no longer matches a commit pin is a
# problem itself, so that it is removed with the pin.
COMMIT_PINS: dict[tuple[str, str], str] = {}

Env = dict[str, str] | None
# A problem: the package's file it is about, and what is wrong with it and what to do.
Problem = tuple[str, str]
Report = Callable[[str, str], None]


class ConfigError(Exception):
    """A problem that stops the check: git failing, or a repository without its whole history."""


def git(top: Path, args: list[str], env: Env) -> subprocess.CompletedProcess:
    """`git -C top ARGS`, run, whatever its exit status; an error when git cannot start."""
    try:
        return subprocess.run(
            ["git", "-C", str(top), *args], check=False, capture_output=True, text=True, env=env
        )
    except OSError as e:
        raise ConfigError(f"git {' '.join(args)} failed in {top}: {e}") from e


def git_out(top: Path, args: list[str], env: Env) -> str | None:
    """The output of `git -C top ARGS`, stripped, or None when it fails."""
    r = git(top, args, env)
    return r.stdout.strip() if r.returncode == 0 else None


def whole(top: Path, env: Env) -> None:
    """An error unless `top` is a git repository with its whole history, which the tags need."""
    shallow = git_out(top, ["rev-parse", "--is-shallow-repository"], env)
    if shallow is None:
        raise ConfigError(f"{top} is not a git repository")
    if shallow != "false":
        raise ConfigError(
            f"{top} is a shallow clone, without the tags and history that the rules need: "
            "check it out whole (actions/checkout's `fetch-depth: 0`)"
        )


def base_commit(top: Path, base: str, env: Env) -> str:
    """The commit that `base` names, against which a tag's ancestry is tested; an error when it
    names none, since a tag would then pass or fail against nothing."""
    args = ["rev-parse", "--verify", "-q", "--end-of-options", f"{base}^{{commit}}"]
    found = git_out(top, args, env)
    if found is None:
        raise ConfigError(
            f"--base {shown(base)} names no commit of {top}: pass the commit that main holds, a "
            "pull request's base commit or the pushed commit, in a checkout with its whole history"
        )
    return found


def is_ancestor(top: Path, commit: str, base: str, env: Env) -> bool:
    """Whether `commit` is an ancestor of `base`, or `base` itself."""
    r = git(top, ["merge-base", "--is-ancestor", commit, base], env)
    if r.returncode not in (0, 1):
        raise ConfigError(f"git merge-base --is-ancestor failed in {top}: {r.stderr.strip()}")
    return r.returncode == 0


def shown(value: object) -> str:
    """A value as TOML or JSON writes it, for a message."""
    if value is None:
        return "absent"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, str):
        return json.dumps(value)
    if isinstance(value, dict):
        return "{ " + ", ".join(f"{k} = {shown(v)}" for k, v in value.items()) + " }"
    if isinstance(value, list):
        return "[" + ", ".join(shown(v) for v in value) + "]"
    return str(value)


def setting(conf: dict, key: str) -> str:
    """How a table sets `key`, for a message: `key = value`, or `no key`."""
    return f"{key} = {shown(conf[key])}" if key in conf else f"no {key}"


class Words(NamedTuple):
    """How the messages name a required package and which sections they cite for it."""

    who: str
    packages: str
    change: str
    versions: str


def words(name: str) -> Words:
    """The words of the messages about a require of `name`: FVM's, or another package's."""
    if name == FRAMEWORK:
        return Words("FVM", PACKAGES, FOR_A_LANGUAGE, VERSIONS)
    return Words(name, REQUIRES, REQUIRES, REQUIRES)


def tag_of(name: str) -> re.Pattern[str]:
    """The form of the tags of the package `name`: `<name>-v<MAJOR.MINOR.PATCH>`."""
    return re.compile(rf"{re.escape(name)}-v{VERSION.pattern}")


def require_form(req: dict, name: str, bad: Report) -> bool:
    """Whether the `[[require]]` `req` of `name` is README's: from Git at a rev, in the folder of
    the package; the problems of each way it is not, otherwise."""
    w = words(name)
    fvm = name == FRAMEWORK
    if "path" in req:
        bad(
            LAKEFILE,
            f"requires {w.who} by path = {shown(req['path'])}: require it from Git at a tag, "
            f"{'as README shows, ' if fvm else ''}and build against a local {w.who} through an "
            f"override {PACKAGES if fvm else w.packages}",
        )
        return False
    ok = True
    url_of = "README's URL" if fvm else "the repository's URL"
    if req.get("git") != GIT_URL:
        ok = False
        bad(
            LAKEFILE,
            f'requires {w.who} with {setting(req, "git")}: set git = "{GIT_URL}", {url_of}, '
            f"which CI maps to its checkout of the repository {REQUIRING if fvm else w.packages}",
        )
    if req.get("subDir") != name:
        ok = False
        bad(
            LAKEFILE,
            f'requires {w.who} with {setting(req, "subDir")}: set subDir = "{name}", the folder of '
            f"{w.who}'s package in the repository {w.versions}",
        )
    if not isinstance(req.get("rev"), str) or not req["rev"]:
        ok = False
        bad(
            LAKEFILE,
            f'requires {w.who} with {setting(req, "rev")}: set rev = "{name}-v<version>", the tag '
            f"of the release it requires {w.packages}",
        )
    return ok


def requires_of(conf: dict) -> list[dict]:
    """The `[[require]]` tables of a lakefile, in order."""
    reqs = conf.get("require", [])
    if not isinstance(reqs, list):
        reqs = []
    return [r for r in reqs if isinstance(r, dict)]


def required(conf: dict, bad: Report) -> dict | None:
    """The `[[require]]` of FVM, when it is README's: from Git at a rev, in the folder `fvm/`."""
    fvms = [r for r in requires_of(conf) if r.get("name") == FRAMEWORK]
    if len(fvms) != 1:
        bad(
            LAKEFILE,
            f'{len(fvms) or "no"} [[require]] with name = "fvm": require FVM once, from Git at '
            f"a tag, as README shows {REQUIRING}",
        )
        return None
    return fvms[0] if require_form(fvms[0], FRAMEWORK, bad) else None


def kind(rev: str) -> str:
    """What a rev that is no tag is, and why it does not do, for a message."""
    if HASH.fullmatch(rev):
        return "a commit's hash"
    if HEX.fullmatch(rev) and len(rev) < 40:
        return "a short hash, which a later commit may make ambiguous"
    if HEX.fullmatch(rev):
        return "a hash with capitals, not as git writes it"
    return "neither a tag nor a hash, such as a branch, which moves"


def resolve(
    top: Path,
    rev: str,
    branch: str,
    base: str,
    env: Env,
    bad: Report,
    name: str = FRAMEWORK,
    pinned: bool = False,
) -> str | None:
    """The commit that `rev` names, when it names one that a change landing on `branch` may
    require of the package `name`: a tag's, on `main` a tag on its history up to `base`, or on
    another branch a commit by its hash. With `pinned`, an exception of COMMIT_PINS, a commit by its
    hash on any branch, on `main` one on its history up to `base`."""
    w = words(name)
    if tag_of(name).fullmatch(rev):
        commit = git_out(top, ["rev-parse", "--verify", "-q", f"refs/tags/{rev}^{{commit}}"], env)
        if commit is None:
            bad(
                LAKEFILE,
                f"rev = {shown(rev)} is no tag of the repository: require a release that exists, "
                f'one of `git tag --list "{name}-v*"` {w.versions}',
            )
            return None
        if branch == MAIN and not is_ancestor(top, commit, base, env):
            bad(
                LAKEFILE,
                f"rev = {shown(rev)} is a tag off main, its commit {commit[:8]} not an ancestor "
                f"of main's commit {base[:8]}: on main, require a release tagged on main "
                f"{w.versions}",
            )
            return None
        return commit
    if branch == MAIN and not pinned:
        bad(
            LAKEFILE,
            f"rev = {shown(rev)} is {kind(rev)}: main requires {w.who} at a release's tag only, "
            f'rev = "{name}-v<MAJOR.MINOR.PATCH>", since the commit of a development branch may '
            f"be gone once the branch is rewritten {w.change}",
        )
        return None
    if not HASH.fullmatch(rev):
        bad(
            LAKEFILE,
            f'rev = {shown(rev)} is {kind(rev)}: require a tag "{name}-v<MAJOR.MINOR.PATCH>", or, '
            f"on a development branch{' or by the exception of COMMIT_PINS' if pinned else ''}, "
            f"a commit by its full hash, 40 lowercase hexadecimal digits {w.change}",
        )
        return None
    if git_out(top, ["cat-file", "-e", f"{rev}^{{commit}}"], env) is None:
        head = (
            "the head of the language's FVM branch, pushed"
            if name == FRAMEWORK
            else "a commit of the repository, pushed"
        )
        bad(
            LAKEFILE,
            f"rev = {shown(rev)} names no commit of the repository: require {head} {w.change}",
        )
        return None
    if branch == MAIN and not is_ancestor(top, rev, base, env):
        bad(
            LAKEFILE,
            f"rev = {shown(rev)} is a commit off main, not an ancestor of main's commit "
            f"{base[:8]}: the exception of COMMIT_PINS admits, on main, a commit of main only "
            f"{w.change}",
        )
        return None
    return rev


def load_manifest(top: Path, pkg: str, name: str, bad: Report) -> list | None:
    """The packages that the manifest of `pkg` records, or None after a problem: the manifest is
    missing or not JSON, which `name`'s update puts right."""
    update = UPDATE.format(name, pkg)
    cite = words(name).packages
    try:
        data = json.loads((top / pkg / MANIFEST).read_text(encoding="utf-8"))
    except FileNotFoundError:
        bad(MANIFEST, f"missing: every package commits its manifest; {update} {cite}")
        return None
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as e:
        bad(MANIFEST, f"not JSON: {e}; {update} {cite}")
        return None
    pkgs = data.get("packages") if isinstance(data, dict) else None
    return pkgs if isinstance(pkgs, list) else []


def check_manifest(
    pkg: str, pkgs: list, name: str, req: dict, commit: str | None, bad: Report
) -> None:
    """Rules 7 and 10: the manifest, whose packages are `pkgs`, records the package `name` that the
    require names, at `commit` when known."""
    w = words(name)
    update = UPDATE.format(name, pkg)
    entries = [p for p in pkgs if isinstance(p, dict) and p.get("name") == name]
    if len(entries) != 1:
        bad(MANIFEST, f"records {len(entries) or 'no'} package {name}: {update} {w.packages}")
        return
    entry = entries[0]
    if entry.get("type") == "path":
        bad(
            MANIFEST,
            f"records {w.who} by path, dir = {shown(entry.get('dir'))}, as a require by path "
            f"writes it: with the require from Git, {update} {w.packages}",
        )
        return
    if entry.get("type") != "git":
        bad(
            MANIFEST,
            f"records {w.who} as type {shown(entry.get('type'))}, not git: {update} {w.packages}",
        )
        return
    stale = [
        f"its {key} is {shown(entry.get(key))} where {what} {shown(want)}"
        for key, want, what in (
            ("url", req["git"], "the require's git is"),
            ("subDir", req["subDir"], "the require's subDir is"),
            ("inputRev", req["rev"], "the require's rev is"),
            ("rev", commit, f"{req['rev']} names"),
        )
        if want is not None and entry.get(key) != want
    ]
    if stale:
        bad(MANIFEST, f"the manifest is out of date ({'; '.join(stale)}): {update} {w.packages}")


def check_toolchain(
    top: Path, pkg: str, rev: str, commit: str | None, env: Env, bad: Report
) -> None:
    """Rule 8: the package's toolchain is FVM's at `commit`, when known."""
    try:
        ours = (top / pkg / TOOLCHAIN).read_text(encoding="utf-8").strip()
    except FileNotFoundError:
        bad(TOOLCHAIN, f"missing: copy fvm/lean-toolchain of the FVM it requires, {rev} {PACKAGES}")
        return
    except (OSError, UnicodeDecodeError) as e:
        bad(TOOLCHAIN, f"unreadable: {e} {PACKAGES}")
        return
    if commit is None:
        return
    fvm = git_out(top, ["show", f"{commit}:{FRAMEWORK}/{TOOLCHAIN}"], env)
    if fvm is None:
        bad(
            TOOLCHAIN,
            f"FVM's commit {commit[:8]}, of rev = {shown(rev)}, has no fvm/lean-toolchain: "
            f"require a commit of FVM {FOR_A_LANGUAGE}",
        )
    elif ours != fvm:
        bad(
            TOOLCHAIN,
            f"{shown(ours)} is not FVM's toolchain at {rev} ({commit[:8]}), {shown(fvm)}: a "
            f"language package uses the toolchain of the FVM release it requires {PACKAGES}",
        )


def check_one_fvm(
    top: Path, name: str, rev: str, commit: str, fvm_rev: str, env: Env, bad: Report
) -> None:
    """Rule 11: the package `name`, required at `rev` (commit `commit`), requires FVM at the rev
    `fvm_rev` that the requiring package does, so that the build holds one FVM."""
    where = f"{name}'s {LAKEFILE} at {rev} ({commit[:8]})"
    text = git_out(top, ["show", f"{commit}:{name}/{LAKEFILE}"], env)
    if text is None:
        bad(
            LAKEFILE,
            f"{where} does not exist: require a commit of {name} that has its {LAKEFILE}, which "
            f"this check reads for the FVM that {name} requires {REQUIRES}",
        )
        return
    try:
        conf = tomllib.loads(text)
    except tomllib.TOMLDecodeError as e:
        bad(LAKEFILE, f"{where} is not TOML: {e}; require a commit whose lakefile is {REQUIRES}")
        return
    fvms = [r for r in requires_of(conf) if r.get("name") == FRAMEWORK]
    theirs = fvms[0].get("rev") if len(fvms) == 1 else None
    if theirs != fvm_rev:
        bad(
            LAKEFILE,
            f"{where} requires FVM with rev = {shown(theirs)}, where this package requires it with "
            f"rev = {shown(fvm_rev)}: Lake builds one FVM, so require the FVM that {name} does, or "
            f"a release of {name} built on {shown(fvm_rev)} {REQUIRES}",
        )


def repository_packages(top: Path) -> list[str]:
    """The packages of the repository that another package may require: the folders at the top of
    `top`, other than FVM's, the applications' and the hidden ones, that hold a lakefile."""
    return sorted(
        d.name
        for d in top.iterdir()
        if d.is_dir()
        and not d.name.startswith(".")
        and d.name not in (FRAMEWORK, APPLICATIONS)
        and ((d / LAKEFILE).is_file() or (d / "lakefile.lean").is_file())
    )


def package_name(pkg: str) -> str | None:
    """The Lake package's name for a repository folder (`<name>` beside `fvm/`, or
    `applications/<name>`), or None when `pkg` names neither."""
    if not pkg:
        return None
    parts = pkg.split("/")
    if len(parts) == 1:
        name = parts[0]
        if not name or name.startswith(".") or name in (FRAMEWORK, APPLICATIONS):
            return None
        return name
    if len(parts) == 2 and parts[0] == APPLICATIONS:
        name = parts[1]
        if not name or name.startswith(".") or name in (FRAMEWORK, APPLICATIONS):
            return None
        return name
    return None


# A required package that passed its rules: its name, rev, commit and whether it is a commit pin.
Other = tuple[str, str, str, bool]
# What a package that has no problem requires: FVM's rev and commit, and its other requires.
Found = tuple[str, str, tuple[Other, ...]]


def check(
    top: Path,
    pkg: str,
    branch: str,
    env: Env = None,
    base: str = "HEAD",
    pins: dict[tuple[str, str], str] = COMMIT_PINS,
) -> tuple[list[Problem], Found | None]:
    """The problems of the package in the folder `pkg`, for a change that lands on `branch` while
    main holds `base`, with the exceptions `pins`, and, when it has none, what it requires: the rev
    and commit of FVM, and those of each other package of the repository."""
    problems: list[Problem] = []

    def bad(file: str, msg: str) -> None:
        problems.append((file, msg))

    name = package_name(pkg)
    folder = top / pkg
    if name is None:
        bad(
            LAKEFILE,
            f"{shown(pkg)} names no language or application package: give the folder of one, at "
            f"the top of the repository beside fvm/ or under {APPLICATIONS}/ {PACKAGES}",
        )
        return problems, None
    if not folder.is_dir():
        bad(
            LAKEFILE,
            f"no folder {pkg}/ in the repository: each language or application package is a "
            f"folder beside fvm/ or under {APPLICATIONS}/, named after its package {PACKAGES}",
        )
        return problems, None
    # Rule 1: lakefile.toml, TOML.
    try:
        conf = tomllib.loads((folder / LAKEFILE).read_text(encoding="utf-8"))
    except FileNotFoundError:
        lean = (folder / "lakefile.lean").is_file()
        bad(
            LAKEFILE,
            ("missing, with a lakefile.lean only" if lean else "missing")
            + f": a language package has its own {LAKEFILE}, which this check reads {PACKAGES}",
        )
        return problems, None
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        bad(LAKEFILE, f"not TOML: {e}; fix it, since this check reads it {PACKAGES}")
        return problems, None
    # Rule 2: named after its folder.
    if conf.get("name") != name:
        bad(
            LAKEFILE,
            f'{setting(conf, "name")}: set name = "{name}", since each package is in a folder '
            f"named after its package {PACKAGES}",
        )
    # Rule 3: a version.
    version = conf.get("version")
    if not isinstance(version, str) or not VERSION.fullmatch(version):
        bad(
            LAKEFILE,
            f'{setting(conf, "version")}: set version = "MAJOR.MINOR.PATCH", three numbers, such '
            f'as "0.1.0" {VERSIONS}',
        )
    # Rule 4: the form of its tags.
    tags = {"startsWith": f"{name}-v"}
    if conf.get("versionTags") != tags:
        bad(
            LAKEFILE,
            f"{setting(conf, 'versionTags')}: set versionTags = {shown(tags)}, so that Lake reads "
            f"the package's tags, {name}-v<version> {PACKAGES}",
        )
    # Rules 5 and 6: README's require of FVM, and its rev. Rules 7 and 8 depend on them.
    fvm_req = required(conf, bad)
    fvm_commit = None
    # The requires that passed the rule on their form: the package, the require, its commit.
    checked: list[tuple[str, dict, str | None]] = []
    if fvm_req is not None:
        fvm_commit = resolve(top, fvm_req["rev"], branch, base, env, bad)
        checked.append((FRAMEWORK, fvm_req, fvm_commit))
    # Rule 9: the requires of other packages of the repository, and their revs; not for an
    # application, whose requires are its author's (rules 9 to 11 cover the other packages).
    others: list[Other] = []
    ours = [] if Path(pkg).parts[0] == APPLICATIONS else repository_packages(top)
    seen: set[str] = set()
    for req in requires_of(conf):
        other = req.get("name")
        if not isinstance(other, str) or other not in ours or other in seen:
            continue
        seen.add(other)
        same = [r for r in requires_of(conf) if r.get("name") == other]
        if len(same) != 1:
            bad(
                LAKEFILE,
                f'{len(same)} [[require]] with name = "{other}": require {other} once, from Git '
                f"at a tag {REQUIRES}",
            )
        elif require_form(req, other, bad):
            rev = req["rev"]
            pinned = (pkg, other) in pins and not tag_of(other).fullmatch(rev)
            commit = resolve(top, rev, branch, base, env, bad, other, pinned)
            checked.append((other, req, commit))
            if commit is not None:
                others.append((other, rev, commit, pinned))
    # Rules 7 and 10: the manifest records each.
    if checked:
        recorded = load_manifest(top, pkg, checked[0][0], bad)
        if recorded is not None:
            for req_name, req, commit in checked:
                check_manifest(pkg, recorded, req_name, req, commit, bad)
    # Rule 8: FVM's toolchain.
    if fvm_req is not None:
        check_toolchain(top, pkg, fvm_req["rev"], fvm_commit, env, bad)
    # Rule 11: one FVM in the build.
    if fvm_req is not None:
        for other, rev, commit, _ in others:
            check_one_fvm(top, other, rev, commit, fvm_req["rev"], env, bad)
    # Rule 12: an exception whose require is no commit pin.
    for (pins_pkg, other), why in sorted(pins.items()):
        if pins_pkg != pkg:
            continue
        mine = [r for r in requires_of(conf) if r.get("name") == other]
        at_tag = [
            r for r in mine if isinstance(r.get("rev"), str) and tag_of(other).fullmatch(r["rev"])
        ]
        if not mine or at_tag:
            now = f"requires it at {at_tag[0]['rev']}, a tag" if at_tag else "has no require of it"
            bad(
                LAKEFILE,
                f"the exception for {other} in COMMIT_PINS is stale ({why}): this package {now}, "
                f"so the exception matches no commit pin; remove ({shown(pkg)}, {shown(other)}) "
                f"from COMMIT_PINS in .github/scripts/lakefile.py {REQUIRES}",
            )
    if problems or fvm_req is None or fvm_commit is None:
        return problems, None
    return problems, (fvm_req["rev"], fvm_commit, tuple(others))


def escape(text: str, prop: bool = False) -> str:
    """`text` escaped for a workflow command of GitHub Actions, as data or, with `prop`, as the
    value of a property."""
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return text.replace(":", "%3A").replace(",", "%2C") if prop else text


def report(file: str | None, msg: str) -> None:
    """A problem, on stderr: stdout holds a line per package."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        where = f" file={escape(file, prop=True)}" if file else ""
        print(f"::error{where}::{escape(msg)}", file=sys.stderr)
    else:
        print(f"lakefile: error: {file + ': ' if file else ''}{msg}", file=sys.stderr)


def run(
    top: Path,
    branch: str,
    pkgs: list[str],
    env: Env = None,
    base: str = "HEAD",
    pins: dict[tuple[str, str], str] = COMMIT_PINS,
) -> int:
    try:
        whole(top, env)
        main_commit = base_commit(top, base, env)
    except ConfigError as e:
        report(None, str(e))
        return 1
    failed = False
    for pkg in pkgs:
        try:
            problems, found = check(top, pkg, branch, env, main_commit, pins)
        except ConfigError as e:
            problems, found = [(LAKEFILE, str(e))], None
        if found is not None:
            line = f"{pkg}: ok, FVM at {found[0]} ({found[1][:8]})"
            for other, rev, commit, pinned in found[2]:
                line += (
                    f", {other} at {rev[:8]} (a commit pin, excepted)"
                    if pinned
                    else f", {other} at {rev} ({commit[:8]})"
                )
            print(line, flush=True)
            continue
        failed = True
        n = len(problems)
        print(f"{pkg}: {n} problem{'' if n == 1 else 's'}", flush=True)
        for file, msg in problems:
            report(f"{pkg}/{file}", msg)
    return 1 if failed else 0


# --- self-test -------------------------------------------------------------------------------


def fixture_env() -> dict[str, str]:
    """An environment in which git ignores the user's and the system's configuration, and any
    repository that a caller, such as a git hook, points it to."""
    who = {"NAME": "lakefile self-test", "EMAIL": "self-test@example.invalid"}
    outer = ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY")
    return (
        {k: v for k, v in os.environ.items() if k not in outer}
        | {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        | {f"GIT_{role}_{k}": v for role in ("AUTHOR", "COMMITTER") for k, v in who.items()}
    )


def write(root: Path, files: dict[str, str | None]) -> None:
    """Write `files` under `root`; None deletes the file, if there is one."""
    for rel, text in files.items():
        if text is None:
            (root / rel).unlink(missing_ok=True)
            continue
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")


def fixture_git(root: Path, *args: str) -> str:
    """The output of `git -C root ARGS`, in the fixtures' environment."""
    return subprocess.run(
        ["git", "-C", str(root), *args],
        check=True,
        capture_output=True,
        text=True,
        env=fixture_env(),
    ).stdout


def commit(root: Path, files: dict[str, str | None]) -> str:
    """Write `files` in the git repository at `root` and commit them; the commit's hash."""
    root.mkdir(parents=True, exist_ok=True)
    if not (root / ".git").exists():
        fixture_git(root, "init", "-q")
    write(root, files)
    fixture_git(root, "add", "-A")
    fixture_git(root, "commit", "-q", "-m", "fixture")
    return fixture_git(root, "rev-parse", "HEAD").strip()


FVM_LAKEFILE = 'name = "fvm"\nversion = "0.1.0"\nversionTags = { startsWith = "fvm-v" }\n'
LEAN = "leanprover/lean4:v4.35.0"
LEAN_NEXT = "leanprover/lean4:v4.36.0"
DEV = "lang-dev"
BY_PATH = {"type": "path", "dir": "../fvm", "url": None, "rev": None, "inputRev": None}


def package(
    folder: str,
    rev: str,
    sha: str,
    lean: str = LEAN,
    *,
    lines: dict[str, str | None] | None = None,
    entry: dict[str, object] | None = None,
) -> dict[str, str | None]:
    """The files of a language or application package in `folder` that requires FVM at `rev`, whose
    commit is `sha`, as CONTRIBUTING asks, with `lean` as its toolchain; `lines` replaces lines of
    its lakefile.toml, by key, and `entry` fields of FVM's entry in its manifest (None drops
    either)."""
    pkg_name = Path(folder).name
    toml = {
        "name": f'name = "{pkg_name}"',
        "version": 'version = "0.1.0"',
        "versionTags": f'versionTags = {{ startsWith = "{pkg_name}-v" }}',
        "require": '\n[[require]]\nname = "fvm"',
        "git": f'git = "{GIT_URL}"',
        "rev": f'rev = "{rev}"',
        "subDir": 'subDir = "fvm"',
    } | (lines or {})
    fvm = {
        "url": GIT_URL,
        "type": "git",
        "subDir": "fvm",
        "scope": "",
        "rev": sha,
        "name": "fvm",
        "manifestFile": "lake-manifest.json",
        "inputRev": rev,
        "inherited": False,
        "configFile": "lakefile.toml",
    } | (entry or {})
    manifest = {
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": [{k: v for k, v in fvm.items() if v is not None}],
        "name": pkg_name,
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    return {
        f"{folder}/{LAKEFILE}": "".join(f"{line}\n" for line in toml.values() if line is not None),
        f"{folder}/{MANIFEST}": json.dumps(manifest, indent=1) + "\n",
        f"{folder}/{TOOLCHAIN}": lean + "\n",
    }


def uses(
    files: dict[str, str | None],
    folder: str,
    rev: str,
    sha: str,
    *,
    name: str = "lang",
    lines: dict[str, str | None] | None = None,
    entry: dict[str, object] | None = None,
) -> dict[str, str | None]:
    """`files`, those of the package in `folder`, with a require of the repository's package `name`
    at `rev`, whose commit is `sha`, in its lakefile.toml and its manifest; `lines` replaces lines
    of the require, by key, and `entry` fields of its entry in the manifest (None drops either)."""
    toml = {
        "require": f'\n[[require]]\nname = "{name}"',
        "git": f'git = "{GIT_URL}"',
        "rev": f'rev = "{rev}"',
        "subDir": f'subDir = "{name}"',
    } | (lines or {})
    recorded = {
        "url": GIT_URL,
        "type": "git",
        "subDir": name,
        "scope": "",
        "rev": sha,
        "name": name,
        "manifestFile": "lake-manifest.json",
        "inputRev": rev,
        "inherited": False,
        "configFile": "lakefile.toml",
    } | (entry or {})
    out = dict(files)
    out[f"{folder}/{LAKEFILE}"] = (files[f"{folder}/{LAKEFILE}"] or "") + "".join(
        f"{line}\n" for line in toml.values() if line is not None
    )
    manifest = json.loads(files[f"{folder}/{MANIFEST}"] or "")
    manifest["packages"].append({k: v for k, v in recorded.items() if v is not None})
    out[f"{folder}/{MANIFEST}"] = json.dumps(manifest, indent=1) + "\n"
    return out


def captured(
    argv: list[str], actions: bool, env: Env, pins: dict[tuple[str, str], str] = COMMIT_PINS
) -> tuple[int, str, str]:
    """The exit status, stdout and stderr of `main(argv)`, in GitHub Actions or not."""
    out, err = io.StringIO(), io.StringIO()
    saved = os.environ.get("GITHUB_ACTIONS")
    os.environ["GITHUB_ACTIONS"] = "true" if actions else "false"
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main(argv, env, pins)
    finally:
        if saved is None:
            del os.environ["GITHUB_ACTIONS"]
        else:
            os.environ["GITHUB_ACTIONS"] = saved
    return code, out.getvalue(), err.getvalue()


def self_test() -> int:
    errors: list[str] = []
    checks = 0
    env = fixture_env()
    # The exceptions of the fixture's packages; the repository's own table is not the test's.
    pins = {(folder, "lang"): "a fixture" for folder in ("pinned", "pinoff", "pinbranch", "stale")}
    pins[(f"{APPLICATIONS}/nopin", "lang")] = "a fixture"

    def expect(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            errors.append(f"{name}: got {got!r}, expected {want!r}")

    def accepted(
        name: str,
        folder: str,
        branch: str,
        rev: str,
        sha: str,
        base: str = "HEAD",
        others: tuple[Other, ...] = (),
    ) -> None:
        expect(name, check(repo, folder, branch, env, base, pins), ([], (rev, sha, others)))

    def refused(
        name: str, folder: str, branch: str, file: str, fragment: str, base: str = "HEAD"
    ) -> None:
        """One problem, in `file`, which says `fragment`: no other rule's problem follows."""
        nonlocal checks
        checks += 1
        found, ok = check(repo, folder, branch, env, base, pins)
        if ok is not None or len(found) != 1 or found[0][0] != file or fragment not in found[0][1]:
            errors.append(f"{name}: {found!r}, expected one problem in {file} saying {fragment!r}")

    with tempfile.TemporaryDirectory() as tmp:
        # FVM's history: a release, a release on a side branch that main never took, with a newer
        # toolchain, and a later commit on main, which is HEAD.
        repo = Path(tmp) / "repo"
        first = commit(repo, {"fvm/lakefile.toml": FVM_LAKEFILE, "fvm/lean-toolchain": LEAN + "\n"})
        fixture_git(repo, "tag", "-a", "-m", "release", "fvm-v0.1.0")
        fixture_git(repo, "checkout", "-q", "-b", "side")
        side = commit(repo, {"fvm/lean-toolchain": LEAN_NEXT + "\n"})
        fixture_git(repo, "tag", "-a", "-m", "release", "fvm-v0.9.0")
        fixture_git(repo, "checkout", "-q", "-")
        later = commit(repo, {"fvm/FVM.lean": "-- 2\n"})
        tag = ("fvm-v0.1.0", first)
        # A language package `lang/`, which requires FVM at fvm-v0.1.0: a release on main, a later
        # commit on main that no tag names, a release on main whose lakefile requires another FVM,
        # and a release on a side branch that main never took.
        lang_files = package("lang", *tag)
        lang_commit = commit(repo, {k: v for k, v in lang_files.items() if k.endswith(LAKEFILE)})
        fixture_git(repo, "tag", "-a", "-m", "release", "lang-v0.1.0")
        lang_pin = commit(repo, {"lang/Lang.lean": "-- pin\n"})
        lang_fvm = package("lang", "fvm-v0.9.0", side, LEAN_NEXT)
        lang_next = commit(repo, {k: v for k, v in lang_fvm.items() if k.endswith(LAKEFILE)})
        fixture_git(repo, "tag", "-a", "-m", "release", "lang-v0.2.0")
        fixture_git(repo, "checkout", "-q", "-b", "lang-side", lang_pin)
        lang_side = commit(repo, {"lang/Side.lean": "-- side\n"})
        fixture_git(repo, "tag", "-a", "-m", "release", "lang-v0.3.0")
        fixture_git(repo, "checkout", "-q", "-")
        fixture_git(repo, "checkout", "-q", "-b", "lang-broken", lang_pin)
        lang_broken = commit(repo, {"lang/lakefile.toml": "name = \n"})
        fixture_git(repo, "checkout", "-q", "-")
        ltag = ("lang-v0.1.0", lang_commit)

        # Conforming packages: at a tag on main and on a development branch, at a hash on a
        # development branch, and at the side branch's tag on a development branch only.
        write(repo, package("tagged", *tag))
        accepted("a tag on main", "tagged", MAIN, *tag)
        accepted("a tag on a development branch", "tagged", DEV, *tag)
        write(repo, package("applications/app", *tag))
        accepted("an application on main", "applications/app", MAIN, *tag)
        accepted("an application on a development branch", "applications/app", DEV, *tag)
        write(repo, package("hashed", later, later))
        accepted("a hash on a development branch", "hashed", DEV, later, later)
        refused("a hash on main", "hashed", MAIN, LAKEFILE, "main requires FVM at a release's tag")
        write(repo, package("side", "fvm-v0.9.0", side, LEAN_NEXT))
        accepted("a tag off main, on a development branch", "side", DEV, "fvm-v0.9.0", side)
        refused("a tag off main, on main", "side", MAIN, LAKEFILE, "not an ancestor of main's")

        # Each way of breaking a rule, alone: one problem, and none of the rules that follow. Each
        # case's package is in a folder of its own, which also names the case.
        # Rule 1: the folder, and lakefile.toml in it, TOML.
        write(repo, {"leanonly/lakefile.lean": "import Lake\n", "nolake/README.md": "x\n"})
        write(repo, package("nottoml", *tag) | {"nottoml/lakefile.toml": "name = \n"})
        refused("lakefile.lean only", "leanonly", MAIN, LAKEFILE, "missing, with a lakefile.lean")
        refused("no lakefile", "nolake", MAIN, LAKEFILE, "missing: a language package has its own")
        refused("not TOML", "nottoml", MAIN, LAKEFILE, "not TOML: ")
        refused("a missing folder", "absent", MAIN, LAKEFILE, "no folder absent/")
        refused("a missing application", "applications/absent", MAIN, LAKEFILE, "no folder applications/absent/")
        refused("FVM itself", "fvm", MAIN, LAKEFILE, "names no language or application package")
        refused("applications container", "applications", MAIN, LAKEFILE, "names no language or application package")
        refused("a path", "tagged/x", MAIN, LAKEFILE, "names no language or application package")
        refused("a nested application path", "applications/app/x", MAIN, LAKEFILE, "names no language or application package")

        # Rules 2 to 4: the name, the version and the form of the tags.
        for folder, lines, fragment in (
            ("named", {"name": 'name = "other"'}, 'name = "other": set name = "named"'),
            (
                "applications/badname",
                {"name": 'name = "applications/badname"'},
                'name = "applications/badname": set name = "badname"',
            ),
            (
                "applications/badtags",
                {"versionTags": 'versionTags = { startsWith = "applications/badtags-v" }'},
                '{ startsWith = "applications/badtags-v" }: set versionTags = { startsWith = "badtags-v" }',
            ),
            ("noname", {"name": None}, 'no name: set name = "noname"'),
            ("nover", {"version": None}, 'no version: set version = "MAJOR.MINOR.PATCH"'),
            ("ver1", {"version": 'version = "0.1"'}, 'version = "0.1": set'),
            ("ver2", {"version": 'version = "v0.1.0"'}, 'version = "v0.1.0": set'),
            ("ver3", {"version": 'version = "0.1.0-rc1"'}, 'version = "0.1.0-rc1": set'),
            ("ver4", {"version": "version = 1"}, "version = 1: set"),
            ("notags", {"versionTags": None}, "no versionTags: set"),
            (
                "tagstr",
                {"versionTags": 'versionTags = "tagstr-v"'},
                'versionTags = "tagstr-v": set',
            ),
            (
                "prefix",
                {"versionTags": 'versionTags = { startsWith = "v" }'},
                '{ startsWith = "v" }: set versionTags = { startsWith = "prefix-v" }',
            ),
        ):
            write(repo, package(folder, *tag, lines=lines))
            refused(folder, folder, MAIN, LAKEFILE, fragment)

        # Rule 5: README's require. The toolchain and the manifest's rev are stale too, but rules 6
        # to 8 are not checked: one problem.
        https = "https://example.invalid/other.git"  # a URL that is not GIT_URL
        for folder, lines, entry, fragment in (
            (
                "bypath",
                {"git": 'path = "../fvm"', "rev": None, "subDir": None},
                BY_PATH,
                'requires FVM by path = "../fvm": require it from Git at a tag',
            ),
            ("https", {"git": f'git = "{https}"'}, {"url": https}, f'"{https}": set git = "{GIT_URL}"'),
            ("nogit", {"git": None}, {}, f'no git: set git = "{GIT_URL}"'),
            ("nosub", {"subDir": None}, {"subDir": None}, 'no subDir: set subDir = "fvm"'),
            ("othersub", {"subDir": 'subDir = "."'}, {"subDir": "."}, 'subDir = ".": set subDir'),
            ("norev", {"rev": None}, {}, 'no rev: set rev = "fvm-v<version>"'),
            (
                "noreq",
                dict.fromkeys(("require", "git", "rev", "subDir")),
                {},
                "no [[require]] with",
            ),
            (
                "tworeq",
                {"subDir": 'subDir = "fvm"\n[[require]]\nname = "fvm"'},
                {},
                "2 [[require]]",
            ),
        ):
            write(repo, package(folder, *tag, LEAN_NEXT, lines=lines, entry={"rev": later} | entry))
            refused(folder, folder, MAIN, LAKEFILE, fragment)

        # Rule 6: the rev. The toolchain is stale too, but the rev names no commit that the branch
        # admits, so rule 8 is not checked: one problem.
        for folder, branch, rev, fragment in (
            ("branch", DEV, "fvm-for-lang", "such as a branch, which moves"),
            ("branchmain", MAIN, "fvm-for-lang", "main requires FVM at a release's tag only"),
            ("short", DEV, later[:7], "a short hash, which a later commit may make ambiguous"),
            ("shortmain", MAIN, later[:7], "main requires FVM at a release's tag only"),
            ("upper", DEV, later.upper(), "a hash with capitals"),
            ("unknowntag", MAIN, "fvm-v0.3.0", 'rev = "fvm-v0.3.0" is no tag of the repository'),
            ("unknownhash", DEV, "1" * 40, "names no commit of the repository"),
        ):
            write(repo, package(folder, rev, later, LEAN_NEXT))
            refused(folder, folder, branch, LAKEFILE, fragment)

        # Rule 7: the manifest.
        write(repo, package("nomanifest", *tag) | {"nomanifest/lake-manifest.json": None})
        write(repo, package("notjson", *tag) | {"notjson/lake-manifest.json": "{\n"})
        refused("no manifest", "nomanifest", MAIN, MANIFEST, "missing: every package commits")
        refused("a manifest not JSON", "notjson", MAIN, MANIFEST, "not JSON: ")
        for folder, entry, fragment in (
            ("nofvm", {"name": "other"}, "records no package fvm"),
            ("pathentry", BY_PATH, 'records FVM by path, dir = "../fvm"'),
            ("otherentry", {"type": "reservoir"}, 'records FVM as type "reservoir", not git'),
            (
                "staleinput",
                {"inputRev": "fvm-v0.0.9"},
                (
                    'the manifest is out of date (its inputRev is "fvm-v0.0.9" where the '
                    'require\'s rev is "fvm-v0.1.0"): run `lake update fvm` in staleinput/'
                ),
            ),
            ("stalerev", {"rev": later}, f'its rev is "{later}" where fvm-v0.1.0 names "{first}"'),
            (
                "staleurl",
                {"url": "../fvm"},
                f'its url is "../fvm" where the require\'s git is "{GIT_URL}"',
            ),
            ("stalesub", {"subDir": None}, "its subDir is absent where the require's subDir is"),
        ):
            write(repo, package(folder, *tag, entry=entry))
            refused(folder, folder, MAIN, MANIFEST, fragment)

        # Rule 8: the toolchain, FVM's at the commit that the rev names.
        write(repo, package("lean", *tag, LEAN_NEXT))
        write(repo, package("nolean", *tag) | {"nolean/lean-toolchain": None})
        refused(
            "another toolchain",
            "lean",
            MAIN,
            TOOLCHAIN,
            f'"{LEAN_NEXT}" is not FVM\'s toolchain at fvm-v0.1.0 ({first[:8]}), "{LEAN}"',
        )
        refused("no toolchain", "nolean", MAIN, TOOLCHAIN, "missing: copy fvm/lean-toolchain")

        # Rules 9 to 12: the requires of another package of the repository, `lang`. The package
        # that requires it requires FVM at fvm-v0.1.0, as lang's release does.
        def app(folder: str, rev: str, sha: str, **kw: Any) -> str:
            """A package at the top of the repository, in `<folder>`, that requires lang at `rev`."""
            path = folder
            write(repo, uses(package(path, *tag), path, rev, sha, **kw))
            return path

        def lang(rev: str, sha: str, **found: Any) -> tuple[Other, ...]:
            return (("lang", rev, sha, found.get("pinned", False)),)

        write(repo, package("applications/nopin", *tag))
        write(repo, uses(package("applications/byauthor", *tag), "applications/byauthor", lang_pin, lang_pin))
        accepted(
            "an application's require of lang is its author's: rules 9 to 11 leave it",
            "applications/byauthor",
            MAIN,
            *tag,
        )
        expect("the repository's packages", "lang" in repository_packages(repo), True)
        expect(
            "the repository's packages: not FVM, applications, hidden or a package of them",
            [d for d in ("fvm", APPLICATIONS, ".git", "nopin") if d in repository_packages(repo)],
            [],
        )
        for branch in (MAIN, DEV):
            folder = app(f"tag-{branch}", *ltag)
            accepted(f"lang at a tag on {branch}", folder, branch, *tag, others=lang(*ltag))
        folder = app("tag-side", "lang-v0.3.0", lang_side)
        accepted(
            "lang at a tag off main, on a development branch",
            folder,
            DEV,
            *tag,
            others=lang("lang-v0.3.0", lang_side),
        )
        folder = app("hash", lang_pin, lang_pin)
        accepted(
            "lang at a hash on a development branch",
            folder,
            DEV,
            *tag,
            others=lang(lang_pin, lang_pin),
        )
        # An exception: a commit pin by its full hash on any branch, on main an ancestor of main's.
        for branch in (MAIN, DEV):
            folder = app("pinned", lang_pin, lang_pin)
            accepted(
                f"lang at a commit pin on {branch}",
                folder,
                branch,
                *tag,
                others=lang(lang_pin, lang_pin, pinned=True),
            )
        # A require of a package that is not the repository's is not checked.
        outside = "outside"
        other = uses(package(outside, *tag), outside, *ltag)
        other[f"{outside}/{LAKEFILE}"] += (
            '\n[[require]]\nname = "external"\ngit = "https://github.com/x/external"\n'
            'rev = "master"\n[[require]]\nname = "plausible"\npath = "../plausible"\n'
        )
        write(repo, other)
        accepted("a package outside the repository", outside, MAIN, *tag, others=lang(*ltag))

        # Each way of breaking a rule, alone, as above.
        https = "https://example.invalid/other.git"  # a URL that is not GIT_URL
        for folder, lines, entry, fragment in (
            (
                "bypath",
                {"git": 'path = "../lang"', "rev": None, "subDir": None},
                {"type": "path", "dir": "../lang", "url": None, "rev": None, "inputRev": None},
                'requires lang by path = "../lang": require it from Git at a tag',
            ),
            ("gitother", {"git": f'git = "{https}"'}, {"url": https}, f'"{https}": set git = "'),
            ("subdirdot", {"subDir": 'subDir = "."'}, {"subDir": "."}, 'subDir = ".": set subDir'),
            ("subdirnone", {"subDir": None}, {"subDir": None}, 'no subDir: set subDir = "lang"'),
            ("norev", {"rev": None}, {}, 'no rev: set rev = "lang-v<version>"'),
            (
                "tworeq",
                {"subDir": 'subDir = "lang"\n[[require]]\nname = "lang"'},
                {},
                '2 [[require]] with name = "lang"',
            ),
        ):
            folder = app(folder, *ltag, lines=lines, entry=entry)
            refused(f"lang: {folder}", folder, MAIN, LAKEFILE, fragment)
        for folder, branch, rev, sha, fragment in (
            ("branch", DEV, "lang-dev", lang_pin, "neither a tag nor a hash, such as a branch"),
            ("branchmain", MAIN, "lang-dev", lang_pin, "main requires lang at a release's tag"),
            ("short", DEV, lang_pin[:7], lang_pin, "a short hash, which a later commit may make"),
            ("hashmain", MAIN, lang_pin, lang_pin, "main requires lang at a release's tag only"),
            ("othertag", MAIN, "fvm-v0.1.0", first, "main requires lang at a release's tag only"),
            ("othertagdev", DEV, "fvm-v0.1.0", first, 'require a tag "lang-v<MAJOR.MINOR.PATCH>"'),
            ("notag", MAIN, "lang-v0.9.9", lang_pin, '"lang-v0.9.9" is no tag of the repository'),
            ("unknown", DEV, "1" * 40, lang_pin, "names no commit of the repository"),
            ("tagoff", MAIN, "lang-v0.3.0", lang_side, "a tag off main, its commit"),
        ):
            folder = app(folder, rev, sha)
            refused(f"lang: {folder}", folder, branch, LAKEFILE, fragment)
        # The manifest.
        for folder, entry, fragment in (
            ("nolang", {"name": "other"}, "records no package lang"),
            ("langtype", {"type": "reservoir"}, 'records lang as type "reservoir", not git'),
            (
                "staleinput",
                {"inputRev": "lang-v0.0.9"},
                'the manifest is out of date (its inputRev is "lang-v0.0.9" where the require\'s '
                'rev is "lang-v0.1.0"): run `lake update lang` in staleinput/',
            ),
            ("stalerev", {"rev": lang_pin}, f'its rev is "{lang_pin}" where lang-v0.1.0 names'),
            ("staleurl", {"url": "../lang"}, 'its url is "../lang" where the require\'s git is'),
        ):
            folder = app(folder, *ltag, entry=entry)
            refused(f"lang manifest: {folder}", folder, MAIN, MANIFEST, fragment)
        folder = app("nomanifest", *ltag)
        write(repo, {f"{folder}/{MANIFEST}": None})
        refused("lang: no manifest", folder, MAIN, MANIFEST, "missing: every package commits")
        # One FVM: lang's release requires fvm-v0.9.0 where the application requires fvm-v0.1.0.
        folder = app("otherfvm", "lang-v0.2.0", lang_next)
        refused(
            "lang: another FVM",
            folder,
            MAIN,
            LAKEFILE,
            'requires FVM with rev = "fvm-v0.9.0", where this package requires it with '
            'rev = "fvm-v0.1.0"',
        )
        # A commit with no lakefile for lang, or one that is not TOML: lang's folder at `first`.
        folder = app("nolangfile", first, first)
        refused("lang: no lakefile at its commit", folder, DEV, LAKEFILE, "does not exist")
        folder = app("langnottoml", lang_broken, lang_broken)
        refused("lang: lakefile not TOML", folder, DEV, LAKEFILE, "is not TOML")
        # An exception: a commit off main on main, and a stale one, at a tag or with no require.
        folder = app("pinoff", lang_side, lang_side)
        off = "a commit off main, not an ancestor"
        refused("a commit pin off main", folder, MAIN, LAKEFILE, off)
        folder = app("pinbranch", "lang-dev", lang_pin)
        refused(
            "a commit pin, as a branch", folder, DEV, LAKEFILE, "by the exception of COMMIT_PINS"
        )
        folder = app("stale", *ltag)
        stale = "the exception for lang in COMMIT_PINS is stale"
        refused("a stale exception: a tag", folder, MAIN, LAKEFILE, stale)
        refused("a stale exception: no require", "applications/nopin", MAIN, LAKEFILE, stale)

        # Every problem of a package is reported, not the first only.
        write(
            repo,
            package(
                "several",
                *tag,
                LEAN_NEXT,
                lines={"name": None, "version": 'version = "1"', "versionTags": None},
                entry={"inputRev": "fvm-v0.0.9"},
            ),
        )
        problems, _ = check(repo, "several", MAIN, env)
        starts = [
            (LAKEFILE, "no name: "),
            (LAKEFILE, 'version = "1": '),
            (LAKEFILE, "no versionTags: "),
            (MANIFEST, "the manifest is out of date (its inputRev is "),
            (TOOLCHAIN, f'"{LEAN_NEXT}" is not FVM'),
        ]
        expect(
            "every problem",
            [(f, m[: len(start)]) for (f, m), (_, start) in zip(problems, starts)],
            starts,
        )
        expect("every problem: count", len(problems), len(starts))

        # A run over two packages, one with a problem: both reported, exit 1; and the
        # annotation in GitHub Actions. A run whose packages conform exits 0.
        argv = ["--root", str(repo), "--branch", MAIN, "notags", "tagged"]
        code, out, err = captured(argv, False, env)
        expect("two packages: exit", code, 1)
        expect(
            "two packages: stdout",
            out,
            f"notags: 1 problem\ntagged: ok, FVM at fvm-v0.1.0 ({first[:8]})\n",
        )
        expect(
            "two packages: stderr",
            err.startswith("lakefile: error: notags/lakefile.toml: no versionTags: set"),
            True,
        )
        expect("two packages: one error", err.count("\n"), 1)
        code, out, err = captured(argv, True, env)
        expect(
            "annotation",
            err.startswith("::error file=notags/lakefile.toml::no versionTags: set"),
            True,
        )
        code, out, err = captured(
            ["--root", str(repo), "--branch", DEV, "tagged", "hashed", "side"], False, env
        )
        expect("conforming: exit", (code, err), (0, ""))
        expect("conforming: stdout", out.count(": ok, FVM at "), 3)
        # A run over packages that require lang: its ok line, and a commit pin's.
        code, out, err = captured(
            ["--root", str(repo), "--branch", MAIN, "tag-main", "pinned"],
            False,
            env,
            pins,
        )
        expect(
            "lang: stdout",
            (code, out, err),
            (
                0,
                f"tag-main: ok, FVM at fvm-v0.1.0 ({first[:8]}), "
                f"lang at lang-v0.1.0 ({lang_commit[:8]})\n"
                f"pinned: ok, FVM at fvm-v0.1.0 ({first[:8]}), "
                f"lang at {lang_pin[:8]} (a commit pin, excepted)\n",
                "",
            ),
        )
        expect("escape: data", escape("50%\nnext: a, b"), "50%25%0Anext: a, b")
        expect("escape: property", escape("a:b,c", prop=True), "a%3Ab%2Cc")

        # A pull request's run: HEAD is GitHub's merge of the request into main, here of the side
        # branch, whose tag main never took. Against HEAD the tag passes, and main, which a squash
        # merge leaves without the side branch's commits, refuses it after the merge; against the
        # base, main's commit before the merge, the request is refused already.
        fixture_git(repo, "checkout", "-q", "--detach", later)
        fixture_git(repo, "merge", "-q", "--no-ff", "--no-edit", side)
        accepted("a tag off main, in a merge, against HEAD", "side", MAIN, "fvm-v0.9.0", side)
        moved = f"not an ancestor of main's commit {later[:8]}"
        refused("a tag off main, in a merge, against main", "side", MAIN, LAKEFILE, moved, later)
        accepted("a tag on main, in a merge, against the base", "tagged", MAIN, *tag, later)
        code, out, err = captured(
            ["--root", str(repo), "--branch", MAIN, "--base", later, "side", "tagged"], False, env
        )
        expect(
            "--base: a run",
            (code, out, moved in err),
            (1, f"side: 1 problem\ntagged: ok, FVM at fvm-v0.1.0 ({first[:8]})\n", True),
        )
        # A base that names no commit is an error, on any branch, before any package.
        for branch, base in ((MAIN, "1" * 40), (DEV, "nobranch")):
            code, out, err = captured(
                ["--root", str(repo), "--branch", branch, "--base", base, "tagged"], False, env
            )
            expect(f"--base {base}", (code, out, "names no commit" in err), (1, "", True))
        fixture_git(repo, "checkout", "-q", "-")

        # A shallow clone, or no repository, is an error before any package.
        shallow = Path(tmp) / "shallow"
        fixture_git(Path(tmp), "clone", "-q", "--depth", "1", repo.as_uri(), str(shallow))
        write(shallow, package("tagged", *tag))
        code, out, err = captured(["--root", str(shallow), "--branch", MAIN, "tagged"], False, env)
        expect("shallow clone", (code, out, "is a shallow clone" in err), (1, "", True))
        plain = Path(tmp) / "plain"
        write(plain, package("tagged", *tag))
        code, out, err = captured(["--root", str(plain), "--branch", MAIN, "tagged"], False, env)
        expect("no repository", (code, out, "is not a git repository" in err), (1, "", True))

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"lakefile self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(
    argv: list[str] | None = None, env: Env = None, pins: dict[tuple[str, str], str] = COMMIT_PINS
) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--root", type=Path, default=TOP, help="the repository (default: %(default)s)")
    ap.add_argument(
        "--branch",
        help="the branch the package's change lands on; on main, FVM and the repository's other "
        "packages are required at a tag only",
    )
    ap.add_argument(
        "--base",
        default="HEAD",
        metavar="COMMIT",
        help="the commit that main holds, against which a tag's ancestry is tested: a pull "
        "request's base commit, else the pushed commit (default: %(default)s)",
    )
    ap.add_argument("packages", nargs="*", metavar="PACKAGE", help="a language package's folder")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if not opts.branch or not opts.packages:
        ap.error("--branch and at least one PACKAGE are required")
    return run(opts.root, opts.branch, opts.packages, env, opts.base, pins)


if __name__ == "__main__":
    sys.exit(main())
