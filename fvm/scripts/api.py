#!/usr/bin/env python3
"""List FVM's public declarations and modules, and report what a release removes from them.

Usage:
    python3 -I scripts/api.py run [--since TAG] [--root DIR] [--no-seed] [--modules-only]
                                  [--save DIR] [--fail-on-tests]
    python3 -I scripts/api.py names [--root DIR] [--out FILE] [--no-build]
    python3 -I scripts/api.py compare OLD NEW [--fail-on-tests]
    python3 -I scripts/api.py --self-test

Why: a language that moves to a newer release of FVM breaks on each declaration and module the
release removed. CONTRIBUTING keeps a renamed declaration's old name for one release, as an alias
marked `@[deprecated newName (since := "fvm-v<version>")]` ("Keeping languages in step"), and asks
the tag message to list every other break, a moved or removed module among them ("Versions and
tags"). Neither Lean nor Lake compares two releases, so a rename without its alias shows only when
a language fails to build. This script makes the comparison a check, and its report is the tag
message's list.

Modules: a module is a `.lean` file under `FVM/` (dots for slashes). The listing imports the
modules of the roots that `scripts/layers.py --roots` of the same tree prints (the core, its tests,
every library with its tests and its validation): each root's file and every file under its folder,
as the axiom gate does; a tree whose layers.py has no `--roots` imports every module under `FVM/`.

The public declarations of a module: every constant the module declares, except
  - private names, and internal names, a component of which starts with `_` (macro scopes and
    auxiliary names such as `_private`, `_auxLemma`, `_sizeOf_1`, `_unsafe_rec`);
  - the companions Lean generates beside a declaration, which follow it and are never written
    alone: beside an inductive type its recursor and auxiliary recursors (`rec`, `recOn`,
    `casesOn`, `below`, `brecOn`, ...), `noConfusion`, `noConfusionType`, `ctorIdx` and the
    enumeration's `ofNat` and `ofNat_ctorIdx`; beside a constructor `injEq`, `inj`,
    `sizeOf_spec`, `elim`; beside a definition or a theorem its equation lemmas (`eq_1`, `eq_def`,
    `eq_unfold`), functional induction (`induct`, `fun_cases`, ...), and what `coinductive` and
    `partial_fixpoint` add (`casesOn`, `coinduct`, `functor_unfold`, `fixpoint_induct`); beside
    any declaration `congr_simp`, its matchers (`match_1`, `match_1_2`) and abstracted proofs
    (`proof_1`); and every name under a companion (`f.match_1.splitter`). An alias of a renamed
    declaration does not carry them: a language that wrote `Old.casesOn` moves to `New.casesOn`;
  - instances named `inst...`, as Lean names an unnamed instance (`instReprCfg`) and as FVM names
    some (`instWP`), with the declarations under them (the `repr` that `deriving Repr` puts under
    `instReprCfg`): a language finds an instance by search, and the name follows the type's.
Constructors, structure fields (their projections) and named instances are listed: a language
writes them. A declaration is deprecated when it carries `@[deprecated]`
(`Lean.Linter.deprecatedAttr`), with the name it points to and its `since`.

Parts: core (`FVM.Core.*`), libraries (`FVM.Libraries.*`), tests (`FVM.Tests.*`) and validations
(`FVM.Validations.*`). No language imports FVM's tests (layers.py refuses it), so their removals
are reported in a section of their own, for FVM's record, which fails the check only with
`--fail-on-tests`.

Subcommands:
  run      the release check, run from the current tree (`--root`, by default this script's
           package): a temporary detached `git worktree` of TAG (`--since`, by default the newest
           tag reachable from HEAD, `git describe --tags --match 'fvm-v*' --abbrev=0`), its
           listing and the current tree's, then the report; the worktree is removed at the end.
           Each listing first builds its modules (`lake build +M ...`); the tag's build starts
           from a copy of the current tree's `.lake/build` unless `--no-seed` (Lake's traces are
           content hashes, so it rebuilds only the modules that differ). Module paths come from
           `git ls-tree` at TAG and the current tree's files. `--modules-only` builds nothing
           and reports the modules removed. `--save DIR` also writes the two listings, as
           `names` does, to DIR/old.json and DIR/new.json. On a commit that TAG itself points
           to, pass `--since` the tag before it.
  names    in a built tree (`--root`): build its modules (unless `--no-build`), run the listing
           program, write the listing as JSON (`--out`, default stdout): `modules` (every module
           under `FVM/`), `imported` (the modules the program imported), `decls` (objects with
           `name`, `module`, `part`, `kind`, `deprecated`, `to`, `since`).
  compare  the report from two such files, OLD then NEW; module paths from their `modules`.

The listing program is Lean, kept in this file (NAMES_LEAN), written to a temporary directory and
run as `lake env lean --run Names.lean MODULE...` in the tree: it imports the modules and prints
one line per public declaration, tab-separated (name, module, kind, then `deprecated`, the new
name and `since`, or `-`). It imports with `loadExts := true`, after
`enableInitializersExecution`, since without it every environment extension keeps its initial
state, and `@[deprecated]`, instances and matchers read empty. It runs at each tree's own
toolchain (elan reads its `lean-toolchain`), so it must elaborate at the toolchains of both trees.

Output of run and compare, the tag message's list: a header naming the two trees, then a section
per category with its count: declarations removed without a deprecated alias (core and libraries;
then tests and validations), renames (`old → new`, the aliases new since OLD, with `since`),
deprecated aliases removed (deprecated at OLD, gone now: the alias's planned end), deprecated
aliases kept from before OLD (the release removes them), declarations moved to another module
(`name: old module → new module`), modules removed; then `api: ok` or `api: FAILED` with the
counts. Exit codes: 1 if a declaration of the core or a library (with `--fail-on-tests`, of any
part) was removed without a deprecated alias; 2 on a usage error, or if git, a build or the listing
fails; 0 otherwise. Moved and removed modules never fail it: CONTRIBUTING gives them no alias,
only a line in the tag message.

`--self-test` runs the comparison on fixture listings, parses fixture output of the listing
program, finds the modules of a fixture tree with and without `--roots`, and reads module paths
at a tag of a temporary git repository; no Lean. Python 3 stdlib and git only; safe under
`python3 -I` (no import from the script's directory).
"""

import argparse
import contextlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
SRC = "FVM"
TAG_GLOB = "fvm-v*"
# The parts, by the prefix of their modules; the first two fail the check, the others only with
# --fail-on-tests.
PARTS = (
    ("FVM.Core", "core"),
    ("FVM.Libraries", "libraries"),
    ("FVM.Tests", "tests"),
    ("FVM.Validations", "validations"),
)
STRICT = ("core", "libraries")

# The listing program: imports the modules named on its command line and prints one line per
# public declaration they declare (the module doc above says which).
NAMES_LEAN = r"""import Lean
open Lean

/-- The kind of a constant, as the listing prints it. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

/-- Whether `s` is `pre` followed by a digit, then digits and underscores, such as `eq_1` for
`eq_` or `match_1_2` for `match_`. -/
def numbered (pre s : String) : Bool :=
  match s.toList.drop pre.length with
  | c :: rest => s.startsWith pre && c.isDigit && rest.all (fun c => c.isDigit || c == '_')
  | [] => false

/-- The last components that Lean generates beside an inductive type. -/
def typeCompanions : List String :=
  ["rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "ibelow", "brecOn",
   "binductionOn", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "ofNat",
   "ofNat_toCtorIdx", "ofNat_ctorIdx"]

/-- The last components that Lean generates beside a constructor. -/
def ctorCompanions : List String :=
  ["injEq", "inj", "sizeOf_spec", "hinj", "elim", "noConfusion"]

/-- The last components that Lean generates beside a definition or a theorem, those of
`coinductive` and `partial_fixpoint` included. -/
def defCompanions : List String :=
  ["eq_def", "eq_unfold", "induct", "mutual_induct", "fun_cases", "induct_unfolding",
   "mutual_induct_unfolding", "fun_cases_unfolding", "casesOn", "coinduct", "functor_unfold",
   "fixpoint_induct", "partial_correctness"]

/-- Whether the constant `n` is a companion that Lean generated beside another constant, an
instance named `inst...`, or lies under one of them. -/
partial def generated (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    let parent := env.find? p
    let beside := match parent with
      | some (.inductInfo _) => typeCompanions.contains s
      | some (.ctorInfo _) => ctorCompanions.contains s
      | some (.defnInfo _) | some (.thmInfo _) | some (.opaqueInfo _) =>
        defCompanions.contains s || numbered "eq_" s
      | _ => false
    isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n
      || (env.find? n matches some (.recInfo _))
      || (Meta.isInstanceCore env n && s.startsWith "inst")
      || (parent.isSome
          && (beside || s == "congr_simp" || numbered "proof_" s || numbered "match_" s))
      || generated env p
  | _ => false

/-- Whether the constant `n` is listed: not private, not internal, not generated. -/
def listed (env : Environment) (n : Name) : Bool :=
  !isPrivateName n && !n.isInternal && !generated env n

/-- Imports the modules named on the command line and prints each listed constant they declare:
name, module, kind, then `deprecated`, the new name and `since`, or `-`, tab-separated. -/
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun m => ({ module := m } : Import)) {} (trustLevel := 1024)
    (loadExts := true)
  let want : Std.HashSet Name := mods.foldl (·.insert ·) {}
  let mut count := 0
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless want.contains m do continue
    unless listed env name do continue
    let dep := match Linter.deprecatedAttr.getParam? env name with
      | some e => s!"deprecated\t{(e.newName?.map toString).getD ""}\t{e.since?.getD ""}"
      | none => "-\t\t"
    IO.println s!"{name}\t{m}\t{kindOf ci}\t{dep}"
    count := count + 1
  IO.eprintln s!"names: {count} declarations in {mods.size} modules"
  return 0
"""


class Failure(Exception):
    """A step that cannot run: git, a build or the listing failed (exit 2)."""


@dataclass(frozen=True)
class Decl:
    """A public declaration: its name, its module and its part, its kind, and, for a deprecated
    alias, the name it points to and its `since`."""

    name: str
    module: str
    part: str
    kind: str
    deprecated: bool = False
    to: str = ""
    since: str = ""


@dataclass
class Listing:
    """What `names` writes: the modules under `FVM/`, those imported, and the declarations."""

    modules: list[str]
    imported: list[str]
    decls: list[Decl]


@dataclass
class Report:
    """The categories of the comparison of two listings, each sorted."""

    removed: list[Decl] = field(default_factory=list)
    renamed: list[Decl] = field(default_factory=list)
    expired: list[Decl] = field(default_factory=list)
    stale: list[Decl] = field(default_factory=list)
    moved: list[tuple[Decl, Decl]] = field(default_factory=list)
    modules_removed: list[str] = field(default_factory=list)
    added: int = 0
    modules_added: int = 0


def part_of(module: str) -> str:
    """The part of FVM that `module` belongs to, or `other`."""
    for prefix, part in PARTS:
        if module == prefix or module.startswith(prefix + "."):
            return part
    return "other"


def module_of(rel: str) -> str | None:
    """The module of the file `rel` (relative to the package), if it is a `.lean` file under
    `FVM/`."""
    if not rel.startswith(SRC + "/") or not rel.endswith(".lean"):
        return None
    return rel.removesuffix(".lean").replace("/", ".")


def modules_on_disk(root: Path) -> list[str]:
    """Every module under `FVM/` in the tree at `root`."""
    src = root / SRC
    rels = [p.relative_to(root).as_posix() for p in src.rglob("*.lean")] if src.is_dir() else []
    return sorted(m for m in map(module_of, rels) if m)


def git(cwd: Path, args: list[str], env: dict[str, str] | None = None) -> str:
    """The output of `git ARGS` in `cwd`; Failure if git fails."""
    try:
        return subprocess.run(
            ["git", *args], cwd=cwd, capture_output=True, check=True, text=True, env=env
        ).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        err = getattr(e, "stderr", "") or str(e)
        raise Failure(f"git {' '.join(args)}: {err.strip()}") from e


def locate(root: Path, env: dict[str, str] | None = None) -> tuple[Path, str]:
    """The top of the repository that holds the package at `root`, and the package's folder in it,
    `""` at the top or a path ending in `/`."""
    top, prefix = (git(root, ["rev-parse", "--show-toplevel", "--show-prefix"], env).split("\n")
                   + [""])[:2]
    return Path(top), prefix


def previous_tag(root: Path, env: dict[str, str] | None = None) -> str:
    """The newest tag of FVM reachable from HEAD."""
    return git(root, ["describe", "--tags", "--match", TAG_GLOB, "--abbrev=0"], env).strip()


def modules_at(root: Path, rev: str, env: dict[str, str] | None = None) -> list[str]:
    """Every module under `FVM/` of the package at `root`, at the commit `rev` (no checkout).
    Run in `root`, `git ls-tree` reads and prints paths relative to it."""
    out = git(root, ["ls-tree", "-r", "--name-only", "-z", rev, "--", SRC + "/"], env)
    return sorted(m for m in map(module_of, out.split("\0")) if m)


def roots_of(root: Path) -> list[str] | None:
    """The roots that the tree's own `scripts/layers.py --roots` prints, or None if it fails."""
    script = root / "scripts" / "layers.py"
    if not script.is_file():
        return None
    try:
        out = subprocess.run(
            [sys.executable, "-I", str(script), "--roots"],
            cwd=root, capture_output=True, check=True, text=True, timeout=120,
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return None
    return out.split() or None


def imported_modules(root: Path) -> list[str]:
    """The modules the listing imports: each root's file and every file under its folder, or every
    module under `FVM/` when the tree has no roots."""
    every = modules_on_disk(root)
    roots = roots_of(root)
    if roots is None:
        return every
    return [m for m in every if any(m == r or m.startswith(r + ".") for r in roots)]


def parse_listing(text: str) -> list[Decl]:
    """The declarations of the listing program's output, sorted by name; Failure on a malformed
    line."""
    decls = []
    for i, line in enumerate(text.splitlines(), 1):
        if not line:
            continue
        cols = line.split("\t")
        if len(cols) != 6 or cols[3] not in ("deprecated", "-"):
            raise Failure(f"listing line {i}: unexpected {line!r}")
        name, module, kind, dep, to, since = cols
        decls.append(Decl(name, module, part_of(module), kind, dep == "deprecated", to, since))
    return sorted(decls, key=lambda d: d.name)


def lake(root: Path, args: list[str], what: str) -> str:
    """The output of `lake ARGS` in `root`; Failure with the end of its output if it fails."""
    try:
        proc = subprocess.run(["lake", *args], cwd=root, capture_output=True, text=True)
    except OSError as e:
        raise Failure(f"{what}: {e}") from e
    if proc.returncode != 0:
        tail = "\n".join((proc.stdout + proc.stderr).splitlines()[-40:])
        raise Failure(f"{what} failed in {root} (exit {proc.returncode}):\n{tail}")
    return proc.stdout


def names(root: Path, build: bool = True) -> Listing:
    """The listing of the tree at `root`, after building its modules unless `build` is false."""
    imported = imported_modules(root)
    if not imported:
        raise Failure(f"no module under {root / SRC}")
    if build:
        lake(root, ["build", *("+" + m for m in imported)], "lake build of the listed modules")
    with tempfile.TemporaryDirectory(prefix="fvm-api-") as tmp:
        prog = Path(tmp) / "Names.lean"
        prog.write_text(NAMES_LEAN, encoding="utf-8")
        out = lake(root, ["env", "lean", "--run", str(prog), *imported], "the listing program")
    return Listing(modules_on_disk(root), imported, parse_listing(out))


def to_json(listing: Listing) -> str:
    return json.dumps(
        {"modules": listing.modules, "imported": listing.imported,
         "decls": [asdict(d) for d in listing.decls]},
        ensure_ascii=False, indent=0,
    )


def from_json(text: str) -> Listing:
    data = json.loads(text)
    return Listing(data["modules"], data["imported"], [Decl(**d) for d in data["decls"]])


def compare(old: Listing, new: Listing) -> Report:
    """The report: what OLD declares that NEW lacks, the aliases, the moves and the modules."""
    was = {d.name: d for d in old.decls}
    now = {d.name: d for d in new.decls}
    r = Report()
    for d in old.decls:
        if d.name not in now:
            (r.expired if d.deprecated else r.removed).append(d)
    for d in new.decls:
        if not d.deprecated:
            continue
        before = was.get(d.name)
        (r.stale if before is not None and before.deprecated else r.renamed).append(d)
    r.moved = [(was[n], now[n]) for n in sorted(was.keys() & now.keys())
               if was[n].module != now[n].module]
    r.modules_removed = sorted(set(old.modules) - set(new.modules))
    r.added = len(now.keys() - was.keys())
    r.modules_added = len(set(new.modules) - set(old.modules))
    return r


def failing(r: Report, fail_on_tests: bool) -> list[Decl]:
    """The removals that fail the check."""
    return [d for d in r.removed if fail_on_tests or d.part in STRICT]


def render(r: Report, old: str, new: str, fail_on_tests: bool = False) -> tuple[list[str], int]:
    """The report's lines and the exit code."""
    lines = [f"api: {old} → {new}"]

    def section(title: str, items: list[str]) -> None:
        lines.append(f"{title} ({len(items)}):")
        lines.extend("  " + i for i in items)

    def where(d: Decl) -> str:
        return f"{d.name}  ({d.kind}, {d.module})"

    strict = [d for d in r.removed if d.part in STRICT]
    rest = [d for d in r.removed if d.part not in STRICT]
    section("Removed without a deprecated alias, core and libraries", [where(d) for d in strict])
    section("Removed without a deprecated alias, tests and validations", [where(d) for d in rest])
    section("Renames, old → new, with their deprecated aliases",
            [f"{d.name} → {d.to or '?'}" + (f"  (since {d.since})" if d.since else "")
             for d in r.renamed])
    section("Deprecated aliases removed", [f"{d.name} → {d.to or '?'}" for d in r.expired])
    section("Deprecated aliases kept from an earlier release, to remove",
            [f"{d.name} → {d.to or '?'}  (since {d.since or '?'})" for d in r.stale])
    section("Moved to another module",
            [f"{a.name}: {a.module} → {b.module}" for a, b in r.moved])
    section("Modules removed", r.modules_removed)
    bad = failing(r, fail_on_tests)
    counts = (f"{len(bad)} removed without an alias, {len(r.renamed)} renames, "
              f"{len(r.modules_removed)} modules removed; {r.added} declarations and "
              f"{r.modules_added} modules added")
    lines.append(f"api: {'FAILED' if bad else 'ok'} ({counts})")
    return lines, 1 if bad else 0


def report(old: Listing, new: Listing, old_label: str, new_label: str, fail_on_tests: bool) -> int:
    lines, code = render(compare(old, new), old_label, new_label, fail_on_tests)
    print("\n".join(lines))
    return code


def run(root: Path, since: str | None, seed: bool, modules_only: bool, fail_on_tests: bool,
        save: Path | None = None) -> int:
    """The release check from the tree at `root` against the tag `since` (default: the previous
    tag), writing the two listings to `save` if given."""
    root = root.resolve()
    tag = since or previous_tag(root)
    old_mods = modules_at(root, tag)
    new_mods = modules_on_disk(root)
    if modules_only:
        return report(Listing(old_mods, [], []), Listing(new_mods, [], []), tag, str(root),
                      fail_on_tests)
    top, prefix = locate(root)
    with tempfile.TemporaryDirectory(prefix="fvm-api-") as tmp:
        tree = Path(tmp) / "old"
        git(top, ["worktree", "add", "--detach", "--quiet", str(tree), tag])
        try:
            old_root = tree / prefix
            here_build = root / ".lake" / "build"
            if seed and here_build.is_dir():
                shutil.copytree(here_build, old_root / ".lake" / "build", symlinks=True)
            old = names(old_root)
            new = names(root)
        finally:
            try:
                git(top, ["worktree", "remove", "--force", str(tree)])
            except Failure:
                shutil.rmtree(tree, ignore_errors=True)
                git(top, ["worktree", "prune"])
    old.modules, new.modules = old_mods, new_mods
    if save is not None:
        save.mkdir(parents=True, exist_ok=True)
        (save / "old.json").write_text(to_json(old) + "\n", encoding="utf-8")
        (save / "new.json").write_text(to_json(new) + "\n", encoding="utf-8")
    return report(old, new, tag, str(root), fail_on_tests)


# --- self-test -------------------------------------------------------------------------------


def listing(*rows: str, modules: tuple[str, ...] = ()) -> Listing:
    """A fixture listing from lines of the listing program's output."""
    return Listing(list(modules), list(modules), parse_listing("\n".join(rows)))


def row(name: str, module: str, kind: str = "theorem", to: str = "", since: str = "") -> str:
    dep = f"deprecated\t{to}\t{since}" if to else "-\t\t"
    return f"{name}\t{module}\t{kind}\t{dep}"


OLD = listing(
    row("FVM.keep", "FVM.Core.Machine.Basic", "def"),
    row("FVM.oldName", "FVM.Core.Machine.Basic"),
    row("FVM.Memory.gone", "FVM.Core.Memory.Prog"),
    row("FVM.Concurrency.Thr.mk", "FVM.Libraries.Concurrency.Pool.Basic", "constructor"),
    row("FVM.Tests.toyLemma", "FVM.Tests.Core.Machine.Toy"),
    row("FVM.expiring", "FVM.Core.Logic.Basic", to="FVM.keep", since="fvm-v0.1.0"),
    row("FVM.lingering", "FVM.Core.Logic.Basic", to="FVM.keep", since="fvm-v0.0.9"),
    row("FVM.mover", "FVM.Core.Logic.Basic"),
    modules=("FVM.Core.Logic.Basic", "FVM.Core.Machine.Basic", "FVM.Core.Memory.Prog",
             "FVM.Libraries.Concurrency.Pool.Basic", "FVM.Tests.Core.Machine.Toy"),
)
NEW = listing(
    row("FVM.keep", "FVM.Core.Machine.Basic", "def"),
    row("FVM.newName", "FVM.Core.Machine.Basic"),
    row("FVM.oldName", "FVM.Core.Machine.Basic", to="FVM.newName", since="fvm-v0.3.0"),
    row("FVM.lingering", "FVM.Core.Logic.Basic", to="FVM.keep", since="fvm-v0.0.9"),
    row("FVM.mover", "FVM.Core.Logic.Moved"),
    modules=("FVM.Core.Logic.Basic", "FVM.Core.Logic.Moved", "FVM.Core.Machine.Basic",
             "FVM.Libraries.Concurrency.Pool.Basic"),
)
WANT_REPORT = [
    "api: OLD → NEW",
    "Removed without a deprecated alias, core and libraries (2):",
    "  FVM.Concurrency.Thr.mk  (constructor, FVM.Libraries.Concurrency.Pool.Basic)",
    "  FVM.Memory.gone  (theorem, FVM.Core.Memory.Prog)",
    "Removed without a deprecated alias, tests and validations (1):",
    "  FVM.Tests.toyLemma  (theorem, FVM.Tests.Core.Machine.Toy)",
    "Renames, old → new, with their deprecated aliases (1):",
    "  FVM.oldName → FVM.newName  (since fvm-v0.3.0)",
    "Deprecated aliases removed (1):",
    "  FVM.expiring → FVM.keep",
    "Deprecated aliases kept from an earlier release, to remove (1):",
    "  FVM.lingering → FVM.keep  (since fvm-v0.0.9)",
    "Moved to another module (1):",
    "  FVM.mover: FVM.Core.Logic.Basic → FVM.Core.Logic.Moved",
    "Modules removed (2):",
    "  FVM.Core.Memory.Prog",
    "  FVM.Tests.Core.Machine.Toy",
    "api: FAILED (2 removed without an alias, 1 renames, 2 modules removed; "
    "1 declarations and 1 modules added)",
]


def git_env() -> dict[str, str]:
    """An environment in which git ignores the user's and the system's configuration."""
    return os.environ | {
        "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
        "GIT_COMMITTER_EMAIL": "t@t",
    }


def write_tree(root: Path, files: dict[str, str]) -> None:
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")


def self_test() -> int:
    errors: list[str] = []
    checks = 0

    def expect(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            errors.append(f"{name}: got {got!r}, expected {want!r}")

    # The comparison and its report; the tests' removal fails only with --fail-on-tests.
    expect("report", render(compare(OLD, NEW), "OLD", "NEW"), (WANT_REPORT, 1))
    no_core = Listing(OLD.modules, OLD.imported,
                      [d for d in OLD.decls if d.name not in ("FVM.Memory.gone",
                                                              "FVM.Concurrency.Thr.mk")])
    expect("tests only: exit", render(compare(no_core, NEW), "a", "b")[1], 0)
    expect("tests only, --fail-on-tests: exit",
           render(compare(no_core, NEW), "a", "b", fail_on_tests=True)[1], 1)
    expect("same: exit", render(compare(NEW, NEW), "a", "b")[1], 0)
    expect("same: no rename", compare(NEW, NEW).renamed, [])
    expect("json round trip", from_json(to_json(NEW)), NEW)

    # The listing program's output.
    expect("parts", [part_of(m) for m in ("FVM.Core", "FVM.Core.X", "FVM.Libraries.G.L",
                                          "FVM.Tests.Core.X", "FVM.Validations.I", "FVM.CoreX",
                                          "AllTests")],
           ["core", "core", "libraries", "tests", "validations", "other", "other"])
    expect("parse", parse_listing("FVM.b\tFVM.Core.M\tdef\tdeprecated\tFVM.a\tfvm-v0.3.0\n\n"
                                  "FVM.«a b»\tFVM.Tests.M\ttheorem\t-\t\t\n"),
           [Decl("FVM.b", "FVM.Core.M", "core", "def", True, "FVM.a", "fvm-v0.3.0"),
            Decl("FVM.«a b»", "FVM.Tests.M", "tests", "theorem")])
    for bad in ("FVM.a\tFVM.Core.M\tdef", "FVM.a\tFVM.Core.M\tdef\tyes\t\t"):
        try:
            parse_listing(bad)
            errors.append(f"parse {bad!r}: no failure")
        except Failure:
            pass
        checks += 1
    expect("module of", [module_of(p) for p in ("FVM/Core/A.lean", "FVM/Core.lean",
                                                 "AllTests.lean", "FVM/x.md", "docs/A.lean")],
           ["FVM.Core.A", "FVM.Core", None, None, None])
    expect("program pieces", all(s in NAMES_LEAN for s in (
        "def main (args : List String)", "Linter.deprecatedAttr.getParam?", "isPrivateName",
        "isAuxRecursor", "Meta.isMatcherCore", "(loadExts := true)",
        "enableInitializersExecution")), True)

    with tempfile.TemporaryDirectory() as tmp:
        # The imported modules: by the tree's roots, or every module without them.
        tree = Path(tmp) / "tree"
        files = {f"{SRC}/Core.lean": "", f"{SRC}/Core/A.lean": "", f"{SRC}/Tests/Core.lean": "",
                 f"{SRC}/Libraries/L.lean": "", f"{SRC}/Libraries/L/B.lean": "",
                 f"{SRC}/Stray.lean": "", "AllTests.lean": "", "docs/D.lean": ""}
        write_tree(tree, files)
        every = ["FVM.Core", "FVM.Core.A", "FVM.Libraries.L", "FVM.Libraries.L.B", "FVM.Stray",
                 "FVM.Tests.Core"]
        expect("on disk", modules_on_disk(tree), every)
        expect("no layers.py: every module", imported_modules(tree), every)
        write_tree(tree, {"scripts/layers.py": "import sys\nsys.exit(2)\n"})
        expect("no --roots: every module", imported_modules(tree), every)
        write_tree(tree, {"scripts/layers.py":
                          "print('FVM.Core FVM.Tests.Core FVM.Libraries.L')\n"})
        expect("by --roots", imported_modules(tree),
               ["FVM.Core", "FVM.Core.A", "FVM.Libraries.L", "FVM.Libraries.L.B",
                "FVM.Tests.Core"])

        # Module paths at a tag, without a checkout, for a package in a folder of its repository;
        # the previous tag; the modules-only report.
        repo = Path(tmp) / "repo"
        pkg = repo / "fvm"
        env = git_env()
        write_tree(pkg, {f"{SRC}/Core.lean": "", f"{SRC}/Core/Old.lean": "", "lakefile.toml": ""})
        g = ["git", "-C", str(repo)]
        subprocess.run(["git", "init", "-q", str(repo)], check=True, env=env)
        subprocess.run([*g, "add", "-A"], check=True, env=env)
        subprocess.run([*g, "commit", "-q", "-m", "a", "--no-gpg-sign"], check=True, env=env)
        subprocess.run([*g, "tag", "fvm-v0.1.0"], check=True, env=env)
        (pkg / SRC / "Core" / "Old.lean").unlink()
        write_tree(pkg, {f"{SRC}/Core/New.lean": ""})
        subprocess.run([*g, "add", "-A"], check=True, env=env)
        subprocess.run([*g, "commit", "-q", "-m", "b", "--no-gpg-sign"], check=True, env=env)
        expect("at the tag", modules_at(pkg, "fvm-v0.1.0", env), ["FVM.Core", "FVM.Core.Old"])
        expect("previous tag", previous_tag(pkg, env), "fvm-v0.1.0")
        r = compare(Listing(modules_at(pkg, "fvm-v0.1.0", env), [], []),
                    Listing(modules_on_disk(pkg), [], []))
        expect("modules removed", (r.modules_removed, r.modules_added), (["FVM.Core.Old"], 1))
        try:
            modules_at(pkg, "fvm-v9.9.9", env)
            errors.append("unknown tag: no failure")
        except Failure:
            pass
        checks += 1

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"api self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    r = sub.add_parser("run", help="compare the tree with a tag (the release check)")
    r.add_argument("--since", metavar="TAG", help="the tag to compare with (default: previous)")
    r.add_argument("--no-seed", action="store_true", help="build the tag's tree from scratch")
    r.add_argument("--modules-only", action="store_true", help="no build: modules removed only")
    r.add_argument("--save", type=Path, metavar="DIR", help="write old.json and new.json there")
    n = sub.add_parser("names", help="write the listing of a built tree as JSON")
    n.add_argument("--out", type=Path, help="output file (default: stdout)")
    n.add_argument("--no-build", action="store_true", help="the modules are built already")
    c = sub.add_parser("compare", help="report from two listings, OLD then NEW")
    c.add_argument("old", type=Path)
    c.add_argument("new", type=Path)
    for p in (r, n):
        p.add_argument("--root", type=Path, default=PKG, help="package root (default: %(default)s)")
    for p in (r, c):
        p.add_argument("--fail-on-tests", action="store_true",
                       help="a removal from the tests or validations fails the check too")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    try:
        if opts.cmd == "run":
            return run(opts.root, opts.since, not opts.no_seed, opts.modules_only,
                       opts.fail_on_tests, opts.save)
        if opts.cmd == "names":
            got = names(opts.root.resolve(), build=not opts.no_build)
            text = to_json(got) + "\n"
            if opts.out:
                opts.out.write_text(text, encoding="utf-8")
            else:
                sys.stdout.write(text)
            by_part = {p: sum(d.part == p for d in got.decls) for _, p in PARTS}
            print(f"api names: {len(got.decls)} declarations "
                  f"({', '.join(f'{k} {v}' for k, v in by_part.items())}), "
                  f"{sum(d.deprecated for d in got.decls)} deprecated, "
                  f"{len(got.imported)} modules imported of {len(got.modules)}", file=sys.stderr)
            return 0
        if opts.cmd == "compare":
            old = from_json(opts.old.read_text(encoding="utf-8"))
            new = from_json(opts.new.read_text(encoding="utf-8"))
            return report(old, new, str(opts.old), str(opts.new), opts.fail_on_tests)
    except (Failure, OSError, ValueError, KeyError, TypeError) as e:
        print(f"api: {e}", file=sys.stderr)
        return 2
    ap.print_usage(sys.stderr)
    return 2


if __name__ == "__main__":
    with contextlib.suppress(BrokenPipeError):
        sys.exit(main())
