#!/usr/bin/env python3
"""Check that imports follow the layers of FVM and the rules of its libraries.

Usage:
    python3 -I scripts/layers.py [--root DIR] [--summary]
    python3 -I scripts/layers.py --language FILE [--root DIR] [--summary]
    python3 -I scripts/layers.py --roots
    python3 -I scripts/layers.py --self-test

Why: each layer of FVM builds and is checked without the higher layers (README). That holds only
if nothing in a layer imports a higher layer, and Lake does not check it: an upward import builds
fine and is found only when a layer is built without the higher layers. This script makes the
order a check.

The rules, lowest first. A module belongs to the first rule that matches its name (`X` matches
`X` itself and every `X.*`), and its layer, in the rest of this script and in its messages, is the
rank of that rule's layer in the table below, which orders the layers; the prose of the repository
names the layers and never cites these ranks. The base is three modules at the top of `FVM/Core/`,
so three roots. Each layer above it is one folder with one umbrella, so one root each; the trace
layer has two. The trace layer's event steps are its lower part, with a rank of their own, so that
the gate keeps them free of the rest of the layer; they are not a layer:
     1 Base        FVM.Core.{Order,Iter,IterMorph}
     2 Iteration   FVM.Core.Iteration
     3 Logic       FVM.Core.Logic
     4 Machine     FVM.Core.Machine
     5 Trace.Step  FVM.Core.Trace.Step*: the trace layer's event steps, event steps and their step
                   sequences on event lists, lower than the rest of the layer, so that a language
                   that builds an event step uses them without the trace base `T` or `WP`
     6 Trace       the rest of FVM.Core.Trace: the trace base `T` and what is built on it
     7 Effects     FVM.Core.Effects
     8 Choice      FVM.Core.Choice
     9 Memory      FVM.Core.Memory
A module that no rule, library or language of the run (below) classifies is unclassified, which
fails the check, and an FVM module importing such a name imports a module outside the layers, which
is a violation.
Rule: a module may import `Init`, `Std` and `Lean` (and their submodules), and modules of its
own layer or a lower one; a module of the top layer (the test driver `AllTests`) may import any
module of the layers and of the libraries, and no other. A library module may not import a test
module.

Libraries sit beside the core, outside its layers. Each is a row of LIBS: its root module
`FVM.Libraries.R`, for a library named `R` (file `FVM/Libraries/R.lean`, folder `FVM/Libraries/R/`,
dots as slashes), whose tests are `FVM.Tests.R` (`FVM/Tests/R.lean`, `FVM/Tests/R/`), the packages
it may import (`external`), the highest layer of the core it may import (`core`, a layer's name, or
None for no core module), the libraries it may import (`libs`, rows listed before it, so the table's
order is an order of the libraries), the libraries whose modules its tests may also import, not
their tests (`test_libs`, rows listed before it too), its meta modules (`meta`), and whether it has
experiments (`experiments`). A library with experiments also has a validation `FVM.Validations.R`
(`FVM/Validations/R.lean`, `FVM/Validations/R/`): its experiments against outside references, with
their generators, tool pins and recorded results, and the modules that check the recorded verdicts
(CONTRIBUTING, "Tests and validation"). The library, its tests and its validation are the row's
three parts. A name with dots, such as `Memory.WeakModels` or `Concurrency.Pool`, puts a library in
a group, whose folders (`FVM/Libraries/Memory/`, `FVM/Tests/Memory/`) have no module of their own.
  - The core never imports a library: no module of FVM.Core or FVM.Tests.Core, umbrellas included,
    imports a module of a library, of its tests or of its validation.
  - A module of `FVM.Libraries.R` imports only its packages, modules of `FVM.Libraries.R`, core
    library modules of layer `core` or lower, and modules of the libraries in `libs`; never a test
    or validation module.
  - A module of `FVM.Tests.R` imports the same and also modules of `FVM.Tests.R`, the core's tests
    of layer `core` or lower, the tests of the libraries in `libs`, and the modules (not the tests)
    of the libraries in `test_libs`: a library that the tests compare R with, and R does not use.
  - A module of `FVM.Validations.R` imports what a module of `FVM.Tests.R` may, the library's tests
    included (for their shared support), and modules of `FVM.Validations.R`. Only the test driver
    imports a validation module from outside it, so no test depends on an experiment.
  - Only a library's meta modules (`meta`, roots inside `FVM.Libraries.R`) and their counterparts in
    its tests and validation (the same path under `FVM.Tests.R` or `FVM.Validations.R`) may also
    import `Lean`. Only they and the umbrellas `FVM.Libraries.R`, `FVM.Tests.R` and
    `FVM.Validations.R` import a meta module, a counterpart of one, or the umbrella of a library
    with meta modules, so no other module loads `Lean` through a library; a module may still load it
    through the core, whose tactics import it.
  - Inside a library no order is checked: Lean refuses import cycles.

lakefile.toml must agree with LIBS, so that a library missing from the table fails the check. The
package's lean_libs are `FVM` (root `FVM.Core`), `FVMTests` (root `FVM.Tests.Core`), the test driver
`AllTests`, and for each row `L` (root `FVM.Libraries.R`), `LTests` (root `FVM.Tests.R`) and, for a
row with experiments, `LValidation` (root `FVM.Validations.R`), where `L` is the library's name `R`
without its dots; every lean_lib is in `defaultTargets`; `testDriver` is `AllTests`, which imports
`FVM.Tests.Core`, every `FVM.Tests.R` and every `FVM.Validations.R`, so that `lake test` checks the
recorded verdicts too. `--roots` prints the root modules of the core and of every part of every
library, for the axiom gate.

Cases: a module whose body declares a `#guard_case` (outside its comments and strings) is imported,
directly or not, by the root module of an executable of the package's lakefile.toml (a `lean_exe`;
its root is its name by default), in FVM's run and in a language's, or its cases run nowhere (docs:
test kit, "Guards as cases").

Languages sit outside FVM (docs: building a language on FVM, "Checking what a language imports").
A language built on FVM is a row of `Lang`: its root modules (`roots`), the roots of its tests
(`tests`; a module under both a root and a root of the tests is a test, so the tests may sit inside
a root, and a language that mirrors FVM's layout lists its validations, `<Lang>.Validations`, there
too), the packages other than FVM that it may import (`external`), and the libraries it may
import (`libs`, roots of rows of LIBS). Its name, in messages, is its first root. An import's name
says what it is: a name under `FVM`, or `AllTests`, is FVM's, judged by the rules and LIBS, never
by `external`; a name under a root of a language of the run is that language's; any other name
belongs to the package that its first component names.
  - A module of the language imports only the packages in `external`, the language's modules, the
    core's modules of every layer, and the modules of the libraries in `libs`, their meta modules
    included (the rule on `Lean` is the libraries'); never a test or validation module, nor the
    test driver.
  - A module of its tests imports the same and also the language's tests; never a test of FVM's,
    the core's or a library's, nor a validation module or the test driver. FVM's tests are not
    API: a release of FVM may change or move them, so a language copies the fixture it needs or
    uses what a library offers.
  - A language imports no other language. Nothing in FVM imports a language: no module of the core,
    of a library, of their tests or of a validation, nor the test driver, so that `lake test` checks
    FVM alone; a language's tests run in its own package, at the version of FVM it requires.

LANGS, FVM's table of languages, is empty: FVM's package holds no language (the self-test checks a
package that holds FVM and two fixture languages side by side). A language is a Lake package of its
own, in a folder beside FVM's in FVM's repository or in a repository of its own, that requires FVM
through Lake, keeps its row there in a TOML file, with the keys `roots` (not empty), `tests`,
`external` and `libs`, each a list of names, empty by default (the keys `bv_decide` and
`bv_decide_certificates`, also lists of names, are the axiom gate's: this script checks their type
and nothing else), and checks its package with this
script, from its folder, in the copy of FVM that Lake checked out at the version it requires:
    python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language layers.toml
That run scans the language's package (`--root`, by default the folder of the file), where FVM's
modules, under the hidden `.lake/`, are not scanned, nor the other packages of FVM's repository,
which sit outside the folder; it judges each import of FVM's by its name, with the rules and LIBS of
that version. Every module it scans must be the language's. It knows no other language, so an
import of another language's module is one of a package outside the row, unless `external` names
that package. It does not check the language's lakefile.toml, nor that its test driver imports
every test, which are the language's own, nor LIBS, which FVM's run checks; the test driver, a
module of the package, must be under a root of the row like every other.

Umbrellas (aggregator modules such as FVM/Core/Machine.lean) belong to the layer they aggregate, so
they may import only that layer and lower ones. An umbrella over several layers (FVM/Core.lean,
FVM/Tests/Core.lean) belongs to the highest of them: the name matches no rule, and its layer is the
highest layer of the rules for its submodules.

Tests: FVM/Tests/Core/<path> mirrors FVM/Core/<path>, so `FVM.Tests.Core.X` has the layer of
`FVM.Core.X` (whether that module exists or not: test-support modules such as
FVM/Tests/Core/Machine/Toy.lean have no library counterpart). A test of layer L may import library
and test modules of layers <= L; test-support modules are not told apart from tests, since the layer
is what makes a moved test build.

Scanned: every `.lean` file of the package root, except under `docs/`, `scripts/` and hidden folders
(`.lake`, `.github`), and the root's `lakefile.lean`, Lake's configuration if it is written in
Lean. A scanned module that matches no rule, is no umbrella and belongs to no library and no
language of the run is reported, so a new module tree has to be given a layer or a row here; in a
language's run, every module outside its row is. Only the header is read (`module`, `prelude`,
`[public] [meta] import [all] M`, with comments between): an `import` in a doc comment or after the
first declaration is not an import.

Output: one line per problem of the tables, of a language's row or of lakefile.toml, per
unclassified module (in a language's run, per module outside its row) and per violation,
`FILE:LINE imports M (layer A) from layer B`; then a count. `--summary` first prints each module's
layer, library or language. Exits 1 on a violation, a problem, an unclassified module or a module
outside the row, 2 if there is no module or the row of `--language` cannot be read, 0 otherwise.
`--self-test` writes synthetic packages to a temporary directory and checks that every planted
violation is found, with its line, and that a clean package passes. Python 3.11 stdlib only
(`tomllib`); safe under `python3 -I` (no import from the script's directory).
"""

import argparse
import contextlib
import io
import os
import re
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
EXTERNAL = ("Init", "Std", "Lean")
# The packages that only a library's meta modules may import.
META = ("Lean",)
# Higher than every layer.
TOP = 10
NAMES = {
    1: "Base",
    2: "Iteration",
    3: "Logic",
    4: "Machine",
    5: "Trace.Step",
    6: "Trace",
    7: "Effects",
    8: "Choice",
    9: "Memory",
    TOP: "top",
}


@dataclass(frozen=True)
class Rule:
    """`root` matches itself and `root.*`; with `stem`, its last component is a prefix
    (`FVM.Core.Trace.Step` also matches `FVM.Core.Trace.StepLemmas.X`)."""

    root: str
    layer: int
    stem: bool = False

    def matches(self, name: str) -> bool:
        if name == self.root or name.startswith(self.root + "."):
            return True
        if not self.stem:
            return False
        parent, _, last = self.root.rpartition(".")
        prefix = parent + "." if parent else ""
        if not name.startswith(prefix):
            return False
        return name[len(prefix) :].split(".", 1)[0].startswith(last)


# First match wins: Trace.Step before Trace.
LIB_RULES = (
    Rule("FVM.Core.Order", 1),
    Rule("FVM.Core.Iter", 1),
    Rule("FVM.Core.IterMorph", 1),
    Rule("FVM.Core.Iteration", 2),
    Rule("FVM.Core.Logic", 3),
    Rule("FVM.Core.Machine", 4),
    Rule("FVM.Core.Trace.Step", 5, stem=True),
    Rule("FVM.Core.Trace", 6),
    Rule("FVM.Core.Effects", 7),
    Rule("FVM.Core.Choice", 8),
    Rule("FVM.Core.Memory", 9),
)
# The test driver, and the executables' roots: the test runner `fvm-cases` (lakefile.toml).
DRIVER = "AllTests"
RUNNER = "AllCases"
TOP_RULES: tuple[Rule, ...] = (Rule(DRIVER, TOP), Rule(RUNNER, TOP))
# The roots of the core and of its tests, which mirror it: `FVM.Tests.Core.X` has the layer of
# `FVM.Core.X`.
CORE = "FVM.Core"
CORE_TESTS = "FVM.Tests.Core"
TEST_RULES = tuple(Rule(CORE_TESTS + r.root[len(CORE) :], r.layer, r.stem) for r in LIB_RULES)
RULES = LIB_RULES + TOP_RULES + TEST_RULES


def within(name: str, root: str) -> bool:
    return name == root or name.startswith(root + ".")


def is_test(name: str) -> bool:
    return within(name, CORE_TESTS)


def layer_of(name: str) -> int | None:
    """The layer of module `name`: its first matching rule, else (an umbrella over several
    layers) the highest layer of the rules for its submodules, else None (external or
    unclassified)."""
    for r in RULES:
        if r.matches(name):
            return r.layer
    below = [r.layer for r in RULES if r.root.startswith(name + ".")]
    return max(below) if below else None


# The parts of a library, by the suffix of their Lake library's name: the library itself (""), its
# tests and its validation.
TESTS = "Tests"
VALIDATION = "Validation"
PART_NAMES = {"": "library", TESTS: "tests of library", VALIDATION: "validation of library"}
# The prefix of the root module of each part: a library named `R` (`Memory.WeakModels`) has its
# root module `FVM.Libraries.R`, its tests `FVM.Tests.R` and its validation `FVM.Validations.R`.
PART_PREFIX = {"": "FVM.Libraries", TESTS: "FVM.Tests", VALIDATION: "FVM.Validations"}


@dataclass(frozen=True)
class Lib:
    """A library beside the core, a row of LIBS: its root module, the packages it may import, the
    name of the highest core layer it may import (None: no core module), the roots of the
    libraries it may import, each a row listed before it, its meta modules, the only ones that
    may also import `Lean`, whether it has experiments, hence a validation, and the libraries
    whose modules (not tests) its tests and validation may also import, rows listed before it."""

    root: str
    external: tuple[str, ...]
    core: str | None = None
    libs: tuple[str, ...] = ()
    meta: tuple[str, ...] = ()
    experiments: bool = False
    test_libs: tuple[str, ...] = ()

    @property
    def name(self) -> str:
        """Its name: its root module without `FVM.Libraries.` (`Memory.WeakModels`)."""
        return self.root.removeprefix(PART_PREFIX[""] + ".")

    def part_root(self, part: str) -> str:
        """The root module of its part `part` (a suffix of PART_NAMES): `FVM.Libraries.R`,
        `FVM.Tests.R` or `FVM.Validations.R` for the library named `R`."""
        return f"{PART_PREFIX[part]}.{self.name}"

    def is_meta(self, name: str, part: str) -> bool:
        """Whether module `name` of the part `part` (a suffix of PART_NAMES) is a meta module or
        the counterpart of one in the tests or the validation."""
        base = self.part_root(part)
        return any(within(name, base + r[len(self.root) :]) for r in self.meta)

    @property
    def tests(self) -> str:
        return self.part_root(TESTS)

    @property
    def validation(self) -> str:
        return self.part_root(VALIDATION)

    @property
    def parts(self) -> tuple[str, ...]:
        """The suffixes of its parts: the library, its tests, and its validation if it has
        experiments."""
        return ("", TESTS) + ((VALIDATION,) if self.experiments else ())

    @property
    def lake(self) -> str:
        """Its lean_lib: its name without dots (`MemoryWeakModels` for
        `FVM.Libraries.Memory.WeakModels`)."""
        return self.name.replace(".", "")


# The libraries, in an order in which each imports only libraries listed before it. A new library
# adds its row here, its lean_libs `L` and `LTests` to lakefile.toml and its `defaultTargets`, and
# an import of `FVM.Tests.R` to AllTests.lean; the check fails until the four agree (docs: working
# on FVM, "Adding a library"). A library with experiments sets `experiments=True` and adds
# `LValidation` and an import of `FVM.Validations.R` the same way. A row reads
#   Lib("FVM.Libraries.Name", ("Init", "Std"), "Choice", libs=("FVM.Libraries.Other",),
#       meta=("FVM.Libraries.Name.Elab",))
# for a library that imports Init, Std, the core up to the choice layer and the library Other, and
# whose module FVM.Libraries.Name.Elab (with its submodules and its test) may also import Lean.
LIBS: tuple[Lib, ...] = (
    Lib("FVM.Libraries.IEEEFloat", ("Init",), experiments=True),
    Lib("FVM.Libraries.FrontendKit", ("Init",), meta=("FVM.Libraries.FrontendKit.Literal",)),
    Lib(
        "FVM.Libraries.TestKit",
        ("Init", "Std"),
        meta=("FVM.Libraries.TestKit.GuardCase", "FVM.Libraries.TestKit.LightInit"),
    ),
    Lib("FVM.Libraries.Concurrency.Graph", ("Init",), "Trace"),
    Lib("FVM.Libraries.Concurrency.Model", ("Init",), libs=("FVM.Libraries.Concurrency.Graph",)),
    Lib(
        "FVM.Libraries.Concurrency.Pool",
        ("Init",),
        "Memory",
        libs=("FVM.Libraries.Concurrency.Graph",),
    ),
    Lib(
        "FVM.Libraries.Concurrency.PoolLogic",
        ("Init",),
        "Memory",
        libs=("FVM.Libraries.Concurrency.Pool",),
    ),
    Lib(
        "FVM.Libraries.Concurrency.PoolGraph",
        ("Init",),
        "Memory",
        libs=("FVM.Libraries.Concurrency.Graph", "FVM.Libraries.Concurrency.Pool"),
    ),
    Lib(
        "FVM.Libraries.Memory.WeakModels",
        ("Init",),
        libs=("FVM.Libraries.Concurrency.Graph", "FVM.Libraries.Concurrency.Model"),
        experiments=True,
    ),
    Lib(
        "FVM.Libraries.Memory.Races",
        ("Init",),
        libs=("FVM.Libraries.Concurrency.Model", "FVM.Libraries.Concurrency.Pool"),
        # Its tests compare the clock pass with RC11's happens-before.
        test_libs=("FVM.Libraries.Memory.WeakModels",),
    ),
    Lib(
        "FVM.Libraries.Memory.Binding",
        ("Init",),
        "Memory",
        libs=(
            "FVM.Libraries.Concurrency.Graph",
            "FVM.Libraries.Concurrency.Model",
            "FVM.Libraries.Concurrency.Pool",
            "FVM.Libraries.Concurrency.PoolLogic",
            "FVM.Libraries.Concurrency.PoolGraph",
            "FVM.Libraries.Memory.WeakModels",
        ),
    ),
    Lib("FVM.Libraries.Memory.Product", ("Init",), "Memory"),
    Lib(
        "FVM.Libraries.SyncObjects",
        ("Init",),
        "Memory",
        libs=(
            "FVM.Libraries.Concurrency.Pool",
            "FVM.Libraries.Concurrency.PoolLogic",
            "FVM.Libraries.Memory.WeakModels",
            "FVM.Libraries.Memory.Races",
            "FVM.Libraries.Memory.Binding",
        ),
    ),
    Lib(
        "FVM.Libraries.GpuKit",
        ("Init",),
        libs=(
            "FVM.Libraries.Concurrency.Graph",
            "FVM.Libraries.Concurrency.Model",
            "FVM.Libraries.Concurrency.Pool",
            "FVM.Libraries.Concurrency.PoolGraph",
            "FVM.Libraries.Concurrency.PoolLogic",
        ),
    ),
    Lib(
        "FVM.Libraries.OS",
        ("Init",),
        "Memory",
        libs=(
            "FVM.Libraries.Concurrency.Pool",
            "FVM.Libraries.Memory.WeakModels",
            "FVM.Libraries.SyncObjects",
        ),
        test_libs=("FVM.Libraries.Memory.Product",),
        experiments=True,
    ),
)

LAYER_BY_NAME = {v: k for k, v in NAMES.items() if k != TOP}


def lib_of(name: str, libs: tuple[Lib, ...] = LIBS) -> tuple[Lib, str] | None:
    """The library that module `name` belongs to, and the suffix of its part (`""`, `TESTS` or
    `VALIDATION`); or None."""
    for lib in libs:
        for part in lib.parts:
            if within(name, lib.part_root(part)):
                return lib, part
    return None


def roots(libs: tuple[Lib, ...] = LIBS) -> list[str]:
    """The root modules of the core and of every part of each library."""
    return [CORE, CORE_TESTS] + [lib.part_root(part) for lib in libs for part in lib.parts]


def table_problems(libs: tuple[Lib, ...] = LIBS) -> list[str]:
    """What is wrong with the table itself, one message each."""
    out: list[str] = []
    taken = [CORE, CORE_TESTS, DRIVER, RUNNER]
    above: list[str] = []
    for lib in libs:
        where = f"scripts/layers.py: LIBS row {lib.root}"
        # The validation's name is the row's even before it has experiments.
        mine = (lib.root, lib.tests, lib.validation)
        if any(within(r, t) or within(t, r) for r in mine for t in taken):
            out.append(f"{where} overlaps the core, the test driver or an earlier row")
        for r in lib.meta:
            if not within(r, lib.root):
                out.append(f"{where}: meta module {r} is not a module of the library")
        if lib.core is not None and lib.core not in LAYER_BY_NAME:
            out.append(f"{where}: no layer named {lib.core!r} (the names are in NAMES)")
        for other in lib.libs:
            if other not in above:
                out.append(f"{where} imports {other}, which is not a row listed before it")
        for other in lib.test_libs:
            if other not in above:
                out.append(
                    f"{where}: its tests import {other}, which is not a row listed before it"
                )
        taken += mine
        above.append(lib.root)
    return out


# --- languages -------------------------------------------------------------------------------

# The first components of FVM's module names: the core's, the tests', the libraries' and the
# validations' (`FVM`), the test driver's and the test runner's.
FVM_HEADS = (CORE.split(".", 1)[0], DRIVER, RUNNER)
# The parts of a language: its modules ("") and its tests.
LANG_PART_NAMES = {"": "language", TESTS: "tests of language"}


@dataclass(frozen=True)
class Lang:
    """A language built on FVM, a row of LANGS or of a language's file (`--language`): its root
    modules, the roots of its tests, the packages other than FVM it may import, and the roots of
    the libraries it may import, each a row of LIBS. It may import every layer of the core."""

    roots: tuple[str, ...]
    tests: tuple[str, ...] = ()
    external: tuple[str, ...] = ()
    libs: tuple[str, ...] = ()

    @property
    def name(self) -> str:
        """Its name in messages: its first root."""
        return self.roots[0] if self.roots else "(no root)"

    def part_of(self, name: str) -> str | None:
        """The part that module `name` belongs to: `TESTS` under a root of its tests, tried first
        so that the tests may sit inside a root, `""` under a root, else None."""
        if any(within(name, t) for t in self.tests):
            return TESTS
        if any(within(name, r) for r in self.roots):
            return ""
        return None


# The languages whose modules sit in FVM's package: none, since a language is a package of its own
# and checks it with its row in a file (`--language`). FVM's run still finds an FVM module that
# imports a language: the name is outside the layers.
LANGS: tuple[Lang, ...] = ()
# The keys of a language's file, each a list of names.
LANG_KEYS = ("roots", "tests", "external", "libs")
# The keys of the same file that other gates read (the axiom gate and hygiene.py: the modules that
# may use `bv_decide`, and its certificates), each a list of names; the layer check ignores them.
OTHER_KEYS = ("bv_decide", "bv_decide_certificates")


def lang_of(name: str, langs: tuple[Lang, ...] = LANGS) -> tuple[Lang, str] | None:
    """The language that module `name` belongs to, and the suffix of its part (`""` or `TESTS`);
    or None."""
    for lang in langs:
        part = lang.part_of(name)
        if part is not None:
            return lang, part
    return None


def lang_problems(
    langs: tuple[Lang, ...] = LANGS,
    libs: tuple[Lib, ...] = LIBS,
    where: str = "scripts/layers.py: LANGS row",
) -> list[str]:
    """What is wrong with the rows of languages `langs`, given in `where`, one message each."""
    out: list[str] = []
    known = [lib.root for lib in libs]
    taken: list[str] = []
    for lang in langs:
        here = f"{where} {lang.name}"
        mine = lang.roots + lang.tests
        if not lang.roots:
            out.append(f"{here} has no root module")
        for r in mine:
            if r.split(".", 1)[0] in FVM_HEADS + EXTERNAL:
                out.append(f"{here}: {r} is a name of FVM or of a package of Lean")
        # Roots of one kind are apart; a root of the tests may sit inside a root, not the reverse.
        for kind in (lang.roots, lang.tests):
            for i, a in enumerate(kind):
                for b in kind[i + 1 :]:
                    if within(a, b) or within(b, a):
                        out.append(f"{here}: {a} and {b} overlap")
        for r in lang.roots:
            for t in lang.tests:
                if within(r, t):
                    out.append(f"{here}: root {r} is inside the tests' root {t}")
        if any(within(r, t) or within(t, r) for r in mine for t in taken):
            out.append(f"{here} overlaps an earlier row")
        for lib in lang.libs:
            if lib not in known:
                out.append(f"{here} imports {lib}, which is not a library of FVM (a row of LIBS)")
        taken += mine
    return out


def load_lang(path: Path) -> tuple[Lang | None, list[str]]:
    """The row of a language in its file `path`, and what is wrong with the file, one message
    each; no row if the file cannot be read, a key is not a list of names or `roots` is empty."""
    try:
        cfg = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        return None, [f"{path}: {e}"]
    out = [
        f"{path}: unknown key {k!r} (the keys are {list(LANG_KEYS + OTHER_KEYS)})"
        for k in cfg
        if k not in LANG_KEYS + OTHER_KEYS
    ]
    vals: dict[str, tuple[str, ...]] = {}
    for k in LANG_KEYS + OTHER_KEYS:
        v = cfg.get(k, [])
        if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            return None, out + [f"{path}: {k} is not a list of names"]
        vals[k] = tuple(v)
    if not vals["roots"]:
        return None, out + [f"{path}: no roots, the root modules of the language"]
    return Lang(vals["roots"], vals["tests"], vals["external"], vals["libs"]), out


def describe(layer: int | None) -> str:
    if layer is None:
        return "outside the layers"
    return "top" if layer == TOP else f"{layer} {NAMES[layer]}"


# --- headers ---------------------------------------------------------------------------------

RE_WORD = re.compile(r"(?:«[^»]*»|[^\s«/-])+")


def header_imports(text: str) -> list[tuple[int, str]]:
    """The `(line, module)` imports of a Lean header: the commands `module`, `prelude` and
    `[public] [meta] import [all] M`, with whitespace and comments (`--`, nested `/- -/`)
    between them. The header ends at the first other token."""
    out: list[tuple[int, str]] = []
    i, n = 0, len(text)
    pending_import = False

    def skip() -> int:
        j = i
        while j < n:
            if text[j].isspace():
                j += 1
            elif text.startswith("--", j):
                k = text.find("\n", j)
                j = n if k < 0 else k + 1
            elif text.startswith("/-", j):
                depth, j = 1, j + 2
                while j < n and depth:
                    if text.startswith("/-", j):
                        depth, j = depth + 1, j + 2
                    elif text.startswith("-/", j):
                        depth, j = depth - 1, j + 2
                    else:
                        j += 1
            else:
                break
        return j

    while True:
        i = skip()
        m = RE_WORD.match(text, i)
        if not m:
            break
        word = m.group(0)
        if pending_import:
            if word == "all":
                i = m.end()
                continue
            out.append((text.count("\n", 0, i) + 1, word.replace("«", "").replace("»", "")))
            pending_import = False
        elif word == "import":
            pending_import = True
        elif word not in ("module", "prelude", "public", "private", "meta"):
            break
        i = m.end()
    return out


# --- the check -------------------------------------------------------------------------------


@dataclass
class Module:
    name: str
    path: str  # relative to the root, for messages
    layer: int | None
    imports: list[tuple[int, str]]
    lib: tuple[Lib, str] | None = None  # its library, and the suffix of its part
    lang: tuple[Lang, str] | None = None  # its language, and the suffix of its part
    cases: bool = False  # whether its body declares a `#guard_case`, outside comments and strings


# Top-level folders that hold no module of the package.
SKIP = ("docs", "scripts")
# Lake's configuration, at the root, when written in Lean: not a module of the package.
LAKEFILE_LEAN = "lakefile.lean"


def code_only(text: str) -> str:
    """`text` without its comments (`--`, nested `/- -/`), string literals and character literals,
    each replaced by a space."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c, two = text[i], text[i : i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
            else:
                i += 1
            if not depth:
                out.append(" ")
        elif two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif c == "'" and not (out and (out[-1].isalnum() or out[-1] in "_'.!?")):
            m = re.match(r"'(\\.[^']*|[^'\\])'", text[i:])
            i += m.end() if m else 1
            out.append(" ")
        else:
            out.append(c)
            i += 1
    return "".join(out)


GUARD_CASE = re.compile(r"(?<![\w'.])#guard_case\b")


def has_guard_case(text: str) -> bool:
    """Whether the Lean text `text` declares a case, `#guard_case`, outside its comments and
    strings."""
    return bool(GUARD_CASE.search(code_only(text)))


def case_problems(root: Path, mods: list[Module]) -> list[str]:
    """The modules that declare `#guard_case`s and that no executable of the package (each
    `lean_exe` of `root/lakefile.toml`, its root module by default its name) imports, directly or
    not: their cases would run nowhere (docs: test kit, "Guards as cases"). One message each."""
    cased = [m for m in mods if m.cases]
    if not cased:
        return []
    path = root / "lakefile.toml"
    try:
        cfg = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError):
        cfg = {}
    runners = [str(e.get("root", e.get("name"))) for e in cfg.get("lean_exe", [])]
    graph = {m.name: [imp for _, imp in m.imports] for m in mods}
    reached: set[str] = set()
    todo = [r for r in runners if r in graph]
    while todo:
        name = todo.pop()
        if name not in reached:
            reached.add(name)
            todo.extend(i for i in graph.get(name, []) if i in graph)
    where = ", ".join(runners) if runners else "none in lakefile.toml"
    return [
        f"{m.path}: declares #guard_case cases, but no executable imports it (runners: {where}), "
        "so they run nowhere"
        for m in cased
        if m.name not in reached
    ]


def scan(
    root: Path, libs: tuple[Lib, ...] = LIBS, langs: tuple[Lang, ...] = LANGS
) -> list[Module]:
    """Every module of the package at `root`."""
    mods: list[Module] = []
    for d, dirs, files in os.walk(root):
        here = Path(d)
        dirs[:] = sorted(
            x for x in dirs if not x.startswith(".") and not (here == root and x in SKIP)
        )
        for f in sorted(files):
            if not f.endswith(".lean") or (here == root and f == LAKEFILE_LEAN):
                continue
            rel = (here / f).relative_to(root).with_suffix("")
            name = ".".join(rel.parts)
            text = (here / f).read_text(encoding="utf-8")
            mods.append(
                Module(
                    name,
                    rel.as_posix() + ".lean",
                    layer_of(name),
                    header_imports(text),
                    lib_of(name, libs),
                    lang_of(name, langs),
                    has_guard_case(text),
                )
            )
    return mods


def lang_part(imp: str, langs: tuple[Lang, ...]) -> str | None:
    """The part of a language that module `imp` belongs to, as messages name it
    (`language Toy`, `tests of language Toy`), or None."""
    owner = lang_of(imp, langs)
    return f"{LANG_PART_NAMES[owner[1]]} {owner[0].name}" if owner else None


def lib_import_problem(
    m: Module, imp: str, libs: tuple[Lib, ...], langs: tuple[Lang, ...] = LANGS
) -> str | None:
    """Why module `m` of a library may not import `imp`, or None if it may."""
    lib, part = m.lib or (None, "")
    assert lib is not None
    kind = PART_NAMES[part]
    test = part != ""  # the tests and the validation may import test modules
    head = imp.split(".", 1)[0]
    meta = lib.is_meta(m.name, part)
    if head in lib.external or (head in META and meta):
        return None
    if lang := lang_part(imp, langs):
        return f"({lang}) from {kind} {lib.root}: FVM imports no language"
    if head in EXTERNAL:
        return f"(package {head}) from {kind} {lib.root}, which imports only {list(lib.external)}"
    owner = lib_of(imp, libs)
    if owner is not None:
        other, other_part = owner
        if other_part == VALIDATION and (other.root, part) != (lib.root, VALIDATION):
            return f"(a validation module) from {kind} {lib.root}"
        if other_part and not test:
            return f"(a test module) from library {lib.root}"
        umbrellas = [other.part_root(p) for p in other.parts]
        loads_meta = other.meta and (other.is_meta(imp, other_part) or imp in umbrellas)
        if loads_meta and not meta and m.name not in umbrellas:
            return f"(it loads {list(META)}) from {kind} {lib.root}, outside its meta modules"
        if other.root == lib.root or other.root in lib.libs:
            return None
        if test and not other_part and other.root in lib.test_libs:
            return None
        return f"(library {other.root}) from {kind} {lib.root}, which imports {list(lib.libs)}"
    got = layer_of(imp)
    if got is None or got == TOP:
        return f"(layer {describe(got)}) from {kind} {lib.root}"
    if is_test(imp) and not test:
        return f"(a test module) from library {lib.root}"
    if lib.core is None:
        return f"(layer {describe(got)}) from {kind} {lib.root}, which imports no core module"
    if got > LAYER_BY_NAME[lib.core]:
        ceiling = describe(LAYER_BY_NAME[lib.core])
        return f"(layer {describe(got)}) from {kind} {lib.root}, whose core is layer {ceiling}"
    return None


def lang_import_problem(
    m: Module, imp: str, libs: tuple[Lib, ...], langs: tuple[Lang, ...]
) -> str | None:
    """Why module `m` of a language may not import `imp`, or None if it may."""
    lang, part = m.lang or (None, "")
    assert lang is not None
    kind = f"{LANG_PART_NAMES[part]} {lang.name}"
    test = part == TESTS
    # No module of a language imports a test of FVM's, the core's or a library's; its tests are
    # told why, since they may import their own.
    fvm_test = f"(a test module) from {kind}"
    if test:
        fvm_test = (
            f"(a test module of FVM) from {kind}: FVM's tests are not API (copy the fixture, or "
            "use a library)"
        )
    owner = lang_of(imp, langs)
    if owner is not None:
        other, other_part = owner
        if other != lang:
            return f"({lang_part(imp, langs)}) from {kind}: a language imports no other language"
        if other_part and not test:
            return f"(a test module) from {kind}"
        return None
    head = imp.split(".", 1)[0]
    if head not in FVM_HEADS:
        if head in lang.external:
            return None
        return f"(package {head}) from {kind}, which imports only {list(lang.external)}"
    found = lib_of(imp, libs)
    if found is not None:
        other_lib, other_part = found
        if other_part == VALIDATION:
            return f"(a validation module) from {kind}"
        if other_part:
            return fvm_test
        if other_lib.root in lang.libs:
            return None
        return f"(library {other_lib.root}) from {kind}, which imports {list(lang.libs)}"
    got = layer_of(imp)
    if got is None or got == TOP:
        return f"(layer {describe(got)}) from {kind}"
    if is_test(imp):
        return fvm_test
    return None


def check(
    mods: list[Module], libs: tuple[Lib, ...] = LIBS, langs: tuple[Lang, ...] = LANGS
) -> tuple[list[str], list[str]]:
    """(violations, unclassified modules), one message each."""
    bad: list[str] = []
    unclassified = [
        f"{m.path}: module {m.name} has no layer and no library "
        "(add a rule or a row of LIBS to scripts/layers.py)"
        for m in mods
        if m.layer is None and m.lib is None and m.lang is None
    ]
    for m in mods:
        if m.lang is not None or m.lib is not None:
            judge = lang_import_problem if m.lang is not None else lib_import_problem
            for line, imp in m.imports:
                problem = judge(m, imp, libs, langs)
                if problem:
                    bad.append(f"{m.path}:{line} imports {imp} {problem}")
            continue
        if m.layer is None:
            continue
        for line, imp in m.imports:
            if imp.split(".", 1)[0] in EXTERNAL:
                continue
            got = layer_of(imp)
            owner = lib_of(imp, libs)
            where = f"{m.path}:{line} imports {imp}"
            if lang := lang_part(imp, langs):
                bad.append(
                    f"{where} ({lang}) from layer {describe(m.layer)}: FVM imports no language"
                )
            elif m.layer == TOP:
                if got is None and owner is None:
                    bad.append(f"{where} (layer {describe(got)}) from layer {describe(m.layer)}")
            elif owner is not None:
                what = PART_NAMES[owner[1]]
                bad.append(
                    f"{where} ({what} {owner[0].root}) from layer {describe(m.layer)}: "
                    "the core imports no library"
                )
            elif is_test(imp) and not is_test(m.name):
                bad.append(f"{where} (a test module) from library layer {describe(m.layer)}")
            elif got is None or got > m.layer:
                bad.append(f"{where} (layer {describe(got)}) from layer {describe(m.layer)}")
    return bad, unclassified


def lake_problems(root: Path, mods: list[Module], libs: tuple[Lib, ...] = LIBS) -> list[str]:
    """Where lakefile.toml and the test driver disagree with LIBS, one message each."""
    path = root / "lakefile.toml"
    if not path.is_file():
        return [f"lakefile.toml: no such file under {root}"]
    try:
        cfg = tomllib.loads(path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        return [f"lakefile.toml: {e}"]
    declared = {
        str(lib.get("name")): [str(r) for r in lib.get("roots", [lib.get("name")])]
        for lib in cfg.get("lean_lib", [])
    }
    want = {"FVM": [CORE], "FVMTests": [CORE_TESTS], DRIVER: [DRIVER]}
    for lib in libs:
        for part in lib.parts:
            want[lib.lake + part] = [lib.part_root(part)]
    out: list[str] = []
    for name, rs in want.items():
        if name not in declared:
            out.append(f"lakefile.toml: no lean_lib {name} with roots {rs}")
        elif declared[name] != rs:
            out.append(f"lakefile.toml: lean_lib {name} has roots {declared[name]}, not {rs}")
    for name in declared:
        if name not in want:
            out.append(
                f"lakefile.toml: lean_lib {name} is not the core, the test driver or a library "
                "(add a row of LIBS to scripts/layers.py)"
            )
    targets = cfg.get("defaultTargets", [])
    for name in declared:
        if name not in targets:
            out.append(f"lakefile.toml: lean_lib {name} is not in defaultTargets")
    if cfg.get("testDriver") != DRIVER:
        out.append(f"lakefile.toml: testDriver is {cfg.get('testDriver')!r}, not {DRIVER!r}")
    driver = next((m for m in mods if m.name == DRIVER), None)
    imported = {imp for _, imp in driver.imports} if driver else set()
    driven = [CORE_TESTS] + [lib.part_root(part) for lib in libs for part in lib.parts if part]
    for root in driven:
        if root not in imported:
            out.append(f"{DRIVER}.lean: does not import {root}, so `lake test` does not build it")
    return out


def where_of(m: Module) -> str:
    if m.lang is not None:
        lang, part = m.lang
        return f"{LANG_PART_NAMES[part]} {lang.name}"
    if m.lib is not None:
        lib, part = m.lib
        return {"": "library ", TESTS: "tests of ", VALIDATION: "validation of "}[part] + lib.root
    return describe(m.layer)


def summary(mods: list[Module]) -> None:
    order = sorted(
        mods,
        key=lambda m: (
            m.lang is not None,
            m.lib is not None,
            m.layer or 0,
            where_of(m),
            is_test(m.name),
            m.name,
        ),
    )
    for m in order:
        print(f"{where_of(m):<14} {m.name}")
    counts: dict[str, int] = {}
    for m in order:
        counts[where_of(m)] = counts.get(where_of(m), 0) + 1
    print(
        "modules per layer, library or language: "
        + ", ".join(f"{k}: {v}" for k, v in counts.items())
    )


def run(
    root: Path,
    show_summary: bool,
    libs: tuple[Lib, ...] = LIBS,
    langs: tuple[Lang, ...] = LANGS,
) -> int:
    """FVM's run: the package at `root` holds FVM, and the modules of the languages `langs`."""
    mods = scan(root, libs, langs)
    if not mods:
        print(f"layers: no Lean modules under {root}", file=sys.stderr)
        return 2
    if show_summary:
        summary(mods)
    bad, unclassified = check(mods, libs, langs)
    problems = (
        table_problems(libs)
        + lang_problems(langs, libs)
        + lake_problems(root, mods, libs)
        + case_problems(root, mods)
    )
    for line in problems + unclassified + bad:
        print(line)
    nimp = sum(len(m.imports) for m in mods)
    failed = bad or unclassified or problems
    print(
        f"layers: {'FAILED' if failed else 'ok'} ({len(bad)} violations, {len(unclassified)} "
        f"unclassified modules, {len(problems)} table and lakefile problems; {len(mods)} modules, "
        f"{nimp} imports, {len(libs)} libraries)"
    )
    return 1 if failed else 0


def run_language(
    root: Path,
    show_summary: bool,
    lang: Lang,
    where: str,
    row_problems: list[str],
    libs: tuple[Lib, ...] = LIBS,
) -> int:
    """A language's run: the package at `root` is the package of language `lang`, whose row
    comes from `where`, with the problems `row_problems` of its file. FVM's modules are known by
    their names; every module scanned must be the language's."""
    mods = scan(root, libs, (lang,))
    if not mods:
        print(f"layers: no Lean modules under {root}", file=sys.stderr)
        return 2
    if show_summary:
        summary(mods)
    mine = [m for m in mods if m.lang is not None]
    outside = [
        f"{m.path}: module {m.name} is outside the row of language {lang.name} (add its root to "
        f"{where})"
        for m in mods
        if m.lang is None
    ]
    bad, _ = check(mine, libs, (lang,))
    problems = (
        row_problems
        + lang_problems((lang,), libs, f"{where}: row of language")
        + case_problems(root, mods)
    )
    for line in problems + outside + bad:
        print(line)
    nimp = sum(len(m.imports) for m in mods)
    failed = bad or outside or problems
    print(
        f"layers: {'FAILED' if failed else 'ok'} (language {lang.name}: {len(bad)} violations, "
        f"{len(outside)} modules outside its row, {len(problems)} row problems; {len(mods)} "
        f"modules, {nimp} imports)"
    )
    return 1 if failed else 0


# --- self-test -------------------------------------------------------------------------------

# A package with the layers' shape (effects, choice and memory included) and no violation. Paths
# are relative to the package root.
CLEAN = {
    "FVM/Core.lean": (
        "import FVM.Core.Machine\nimport FVM.Core.Choice.Decoders\nimport FVM.Core.Memory.Model\n"
    ),
    "FVM/Core/Order.lean": "import Std.Data.HashMap\nimport Init.Data.List\n",
    "FVM/Core/Iter.lean": "import FVM.Core.Order\n",
    "FVM/Core/IterMorph.lean": "import FVM.Core.Iter\n",
    "FVM/Core/Iteration/Laws.lean": "import FVM.Core.IterMorph\n",
    "FVM/Core/Logic/Floyd.lean": "import FVM.Core.Iteration.Laws\nimport Lean\n",
    # Comments, modifiers and `all` between the header's commands.
    "FVM/Core/Machine/Frame.lean": (
        "module\n-- a comment\n/- a /- nested -/ block\n-/\npublic import FVM.Core.Logic.Floyd"
        "\nmeta import all FVM.Core.Machine.Extra -- trailing\n"
        "/-! doc: import FVM.Core.Trace.T -/\n\nnamespace X\nimport FVM.Core.Effects.Monad\n"
    ),
    "FVM/Core/Machine/Extra.lean": "prelude\nimport Init.Prelude\n",
    "FVM/Core/Machine.lean": "import FVM.Core.Machine.Frame\n",
    "FVM/Core/Trace/Step.lean": "import FVM.Core.Machine\n",
    "FVM/Core/Trace/StepLemmas.lean": "import FVM.Core.Trace.Step\n",
    "FVM/Core/Trace/T.lean": "import FVM.Core.Trace.StepLemmas\n",
    "FVM/Core/Trace/Progress.lean": "import FVM.Core.Trace.T\n",
    "FVM/Core/Trace.lean": "import FVM.Core.Trace.Step\nimport FVM.Core.Trace.T\n",
    "FVM/Core/Effects/Monad.lean": "import FVM.Core.Trace.Progress\n",
    "FVM/Core/Choice/Decoders.lean": "import FVM.Core.Effects.Monad\n",
    "FVM/Core/Memory/Model.lean": "import FVM.Core.Choice.Decoders\nimport Lean\n",
    "FVM/Tests/Core.lean": "import FVM.Tests.Core.Machine\n",
    "FVM/Tests/Core/Machine.lean": "import FVM.Tests.Core.Machine.Frame\n",
    "FVM/Tests/Core/Machine/Toy.lean": "import FVM.Core.Machine.Frame\n",
    "FVM/Tests/Core/Machine/Frame.lean": (
        "import FVM.Tests.Core.Machine.Toy\nimport FVM.Tests.Core.Logic.S\n"
    ),
    "FVM/Tests/Core/Logic/S.lean": "import FVM.Core.Logic.Floyd\n",
    "FVM/Tests/Core/Memory/Toy.lean": (
        "import FVM.Core.Memory.Model\nimport FVM.Tests.Core.Machine.Toy\n"
    ),
    # Fixtures and other packages: not scanned.
    "scripts/t/pkg/Foo.lean": "import Nowhere\n",
    "docs/FVMManual.lean": "import VersoManual\n",
    ".lake/packages/x/Y.lean": "import Nowhere\n",
    # Libraries (FIXTURE_LIBS): a group folder `FVM/Libraries/Memory/` with no module of its own, a
    # library with Lean, one over the machine layer, one over the logic layer and the library
    # FVM.Libraries.Memory.Models. Floats and FVM.Libraries.Memory.Models have experiments, hence a
    # validation.
    "FVM/Libraries/Floats.lean": "import FVM.Libraries.Floats.Format\n",
    "FVM/Libraries/Floats/Format.lean": "import Init.Data.Nat\n",
    "FVM/Tests/Floats.lean": "import FVM.Tests.Floats.Format\n",
    "FVM/Tests/Floats/Format.lean": (
        "import FVM.Libraries.Floats.Format\nimport FVM.Tests.Floats.Harness\n"
    ),
    "FVM/Tests/Floats/Harness.lean": "import FVM.Libraries.Floats\n",
    "FVM/Validations/Floats.lean": "import FVM.Validations.Floats.Ref\n",
    "FVM/Validations/Floats/Ref.lean": "import FVM.Validations.Floats.Harness\n",
    # A validation module may import its library's tests, for their shared support.
    "FVM/Validations/Floats/Harness.lean": (
        "import FVM.Libraries.Floats\nimport FVM.Tests.Floats.Harness\n"
    ),
    "FVM/Libraries/Kit.lean": "import FVM.Libraries.Kit.Literal\nimport FVM.Libraries.Kit.Cfg\n",
    "FVM/Libraries/Kit/Literal.lean": (
        "import Lean.Elab\nimport Std.Data.HashMap\nimport FVM.Libraries.Kit.Cfg\n"
    ),
    "FVM/Libraries/Kit/Literal/Syntax.lean": "import Lean.Parser\n",
    "FVM/Libraries/Kit/Cfg.lean": "import Std.Data.HashMap\n",
    "FVM/Tests/Kit.lean": "import FVM.Libraries.Kit\nimport FVM.Tests.Kit.Literal\n",
    "FVM/Tests/Kit/Literal.lean": (
        "import FVM.Libraries.Kit.Literal\nimport Lean\nimport FVM.Tests.Kit.Cfg\n"
    ),
    "FVM/Tests/Kit/Cfg.lean": "import FVM.Libraries.Kit.Cfg\n",
    "FVM/Libraries/Memory/Models.lean": "import FVM.Libraries.Memory.Models.A\n",
    "FVM/Libraries/Memory/Models/A.lean": "import FVM.Core.Machine.Frame\nimport Std.Data\n",
    "FVM/Tests/Memory/Models.lean": "import FVM.Tests.Memory.Models.T\n",
    "FVM/Tests/Memory/Models/T.lean": (
        "import FVM.Libraries.Memory.Models.A\nimport FVM.Tests.Core.Machine.Toy\n"
    ),
    "FVM/Validations/Memory/Models.lean": "import FVM.Validations.Memory.Models.Suite\n",
    "FVM/Validations/Memory/Models/Suite.lean": (
        "import FVM.Libraries.Memory.Models.A\nimport FVM.Tests.Memory.Models.T\n"
        "import FVM.Tests.Core.Machine.Toy\n"
        "import Std.Data\n"
    ),
    "FVM/Libraries/Sync.lean": "import FVM.Libraries.Sync.Lock\n",
    "FVM/Libraries/Sync/Lock.lean": (
        "import FVM.Libraries.Memory.Models.A\nimport FVM.Core.Logic.Floyd\n"
        "import FVM.Libraries.Kit.Cfg\n"
    ),
    "FVM/Tests/Sync.lean": "import FVM.Tests.Sync.Lock\n",
    "FVM/Tests/Sync/Lock.lean": (
        "import FVM.Libraries.Sync.Lock\nimport FVM.Tests.Memory.Models.T\n"
        "import FVM.Tests.Core.Logic.S\nimport FVM.Libraries.Floats.Format\n"
    ),
    "AllTests.lean": (
        "import FVM.Tests.Core\nimport FVM.Tests.Floats\nimport FVM.Validations.Floats\n"
        "import FVM.Tests.Kit\n"
        "import FVM.Tests.Memory.Models\nimport FVM.Validations.Memory.Models\n"
        "import FVM.Tests.Sync\nimport FVM.Core\n"
    ),
    "lakefile.toml": (
        'name = "pkg"\ndefaultTargets = ["FVM", "FVMTests", "Floats", "FloatsTests",\n'
        '  "FloatsValidation", "Kit", "KitTests", "MemoryModels", "MemoryModelsTests",\n'
        '  "MemoryModelsValidation", "Sync", "SyncTests", "AllTests"]\n'
        'testDriver = "AllTests"\n'
        + "".join(
            f'[[lean_lib]]\nname = "{n}"\n' + (f'roots = ["{r}"]\n' if r else "")
            for n, r in [
                ("FVM", "FVM.Core"),
                ("FVMTests", "FVM.Tests.Core"),
                ("Floats", "FVM.Libraries.Floats"),
                ("FloatsTests", "FVM.Tests.Floats"),
                ("FloatsValidation", "FVM.Validations.Floats"),
                ("Kit", "FVM.Libraries.Kit"),
                ("KitTests", "FVM.Tests.Kit"),
                ("MemoryModels", "FVM.Libraries.Memory.Models"),
                ("MemoryModelsTests", "FVM.Tests.Memory.Models"),
                ("MemoryModelsValidation", "FVM.Validations.Memory.Models"),
                ("Sync", "FVM.Libraries.Sync"),
                ("SyncTests", "FVM.Tests.Sync"),
                ("AllTests", ""),
            ]
        )
    ),
}

FIXTURE_LIBS = (
    Lib("FVM.Libraries.Floats", ("Init",), experiments=True),
    Lib("FVM.Libraries.Kit", ("Init", "Std"), meta=("FVM.Libraries.Kit.Literal",)),
    Lib("FVM.Libraries.Memory.Models", ("Init", "Std"), "Machine", experiments=True),
    Lib(
        "FVM.Libraries.Sync",
        ("Init", "Std"),
        "Logic",
        libs=("FVM.Libraries.Kit", "FVM.Libraries.Memory.Models"),
        test_libs=("FVM.Libraries.Floats",),
    ),
)

# Planted violations: (path, text, the expected messages' "FILE:LINE imports M" parts).
PLANTED = [
    # A machine module that reads the trace classifier and the semantic monad (adequacy stated in
    # the machine layer).
    (
        "FVM/Core/Machine/Adequacy.lean",
        "import FVM.Core.Machine.Frame\nimport FVM.Core.Trace.T\nimport FVM.Core.Effects.Monad\n",
        ["2 imports FVM.Core.Trace.T", "3 imports FVM.Core.Effects.Monad"],
    ),
    # The event lists must not import T.
    (
        "FVM/Core/Trace/StepT.lean",
        "-- events\nimport FVM.Core.Trace.T\n",
        ["2 imports FVM.Core.Trace.T"],
    ),
    # An umbrella over one layer importing a higher one.
    (
        "FVM/Core/Logic.lean",
        "import FVM.Core.Logic.Floyd\n/- x -/ import FVM.Core.Machine\n",
        ["2 imports FVM.Core.Machine"],
    ),
    # A library module importing a test module or an unknown package.
    (
        "FVM/Core/Machine/Bad.lean",
        "import FVM.Tests.Core.Machine.Toy\nimport Plausible\n",
        ["1 imports FVM.Tests.Core.Machine.Toy", "2 imports Plausible"],
    ),
    # The choice layer does not import the memory layer, which is higher.
    (
        "FVM/Core/Choice/Bad.lean",
        "import FVM.Core.Choice.Decoders\nimport FVM.Core.Memory.Model\n",
        ["2 imports FVM.Core.Memory.Model"],
    ),
    # FVM never imports a module outside its own and its packages, such as a language's that the
    # run does not know: not from the memory layer, the highest, nor from the umbrella, a library or
    # the test driver.
    (
        "FVM/Core/Memory/Instance.lean",
        "import FVM.Core.Memory.Model\nimport Outside.Sem\n",
        ["2 imports Outside.Sem"],
    ),
    (
        "FVM/Core.lean",
        "import FVM.Core.Machine\nimport Outside\n",
        ["2 imports Outside"],
    ),
    (
        "FVM/Libraries/Sync/Instance.lean",
        "import FVM.Libraries.Sync.Lock\nimport Outside.Sem\n",
        ["2 imports Outside.Sem"],
    ),
    ("AllTests.lean", CLEAN["AllTests.lean"] + "import Outside\n", ["9 imports Outside"]),
    # The test runner's root, of the top layer too.
    ("AllCases.lean", "import FVM.Tests.Kit\nimport Outside\n", ["2 imports Outside"]),
    # A test of the logic importing a machine test-support module and a machine module.
    (
        "FVM/Tests/Core/Logic/Bad.lean",
        "import FVM.Tests.Core.Logic.S\nimport FVM.Tests.Core.Machine.Toy\n\n"
        "import FVM.Core.Machine.Frame\n",
        ["2 imports FVM.Tests.Core.Machine.Toy", "4 imports FVM.Core.Machine.Frame"],
    ),
    # The core and its tests import no library, nor a library's tests.
    (
        "FVM/Core/Machine/Lib.lean",
        "import FVM.Core.Machine.Frame\nimport FVM.Libraries.Floats.Format\n",
        ["2 imports FVM.Libraries.Floats.Format"],
    ),
    (
        "FVM/Tests/Core/Choice/Lib.lean",
        "import FVM.Libraries.Memory.Models.A\nimport FVM.Tests.Sync.Lock\n",
        ["1 imports FVM.Libraries.Memory.Models.A", "2 imports FVM.Tests.Sync.Lock"],
    ),
    # A library with no core: no core module, no package outside its row, no test module.
    (
        "FVM/Libraries/Floats/Bad.lean",
        "import FVM.Core.Order\nimport Lean\nimport FVM.Tests.Floats.Harness\nimport Std.Data\n",
        [
            "1 imports FVM.Core.Order",
            "2 imports Lean",
            "3 imports FVM.Tests.Floats.Harness",
            "4 imports Std.Data",
        ],
    ),
    (
        "FVM/Libraries/Kit/Bad.lean",
        "import FVM.Core.Iter\nimport FVM.Libraries.Floats\nimport Plausible\n",
        ["1 imports FVM.Core.Iter", "2 imports FVM.Libraries.Floats", "3 imports Plausible"],
    ),
    # Lean outside the meta modules; a meta module or a test of one from a module that is not meta.
    (
        "FVM/Libraries/Kit/Cfg/Bad.lean",
        "import Lean\nimport FVM.Libraries.Kit.Literal.Syntax\nimport FVM.Libraries.Kit.Cfg\n",
        ["1 imports Lean", "2 imports FVM.Libraries.Kit.Literal.Syntax"],
    ),
    (
        "FVM/Tests/Kit/Cfg/Bad.lean",
        "import FVM.Libraries.Kit.Literal\nimport FVM.Tests.Kit.Literal\nimport Lean.Elab\n",
        [
            "1 imports FVM.Libraries.Kit.Literal",
            "2 imports FVM.Tests.Kit.Literal",
            "3 imports Lean.Elab",
        ],
    ),
    # Another library: no meta module, nor the umbrella of a library with meta modules.
    (
        "FVM/Libraries/Sync/Meta.lean",
        "import FVM.Libraries.Kit\nimport FVM.Libraries.Kit.Literal\n"
        "import FVM.Libraries.Kit.Cfg\n",
        ["1 imports FVM.Libraries.Kit", "2 imports FVM.Libraries.Kit.Literal"],
    ),
    # Above its core layer, a library outside its row, a test of a library of its row.
    (
        "FVM/Libraries/Sync/Bad.lean",
        "import FVM.Core.Machine.Frame\nimport FVM.Libraries.Floats.Format\n"
        "import FVM.Tests.Memory.Models.T\n",
        [
            "1 imports FVM.Core.Machine.Frame",
            "2 imports FVM.Libraries.Floats.Format",
            "3 imports FVM.Tests.Memory.Models.T",
        ],
    ),
    # Tests: no test of a library outside the row, no core test above the core layer.
    (
        "FVM/Tests/Memory/Models/Bad.lean",
        "import FVM.Tests.Sync.Lock\nimport FVM.Libraries.Sync\n"
        "import FVM.Tests.Core.Trace.Step\nimport AllTests\n",
        [
            "1 imports FVM.Tests.Sync.Lock",
            "2 imports FVM.Libraries.Sync",
            "3 imports FVM.Tests.Core.Trace.Step",
            "4 imports AllTests",
        ],
    ),
    # Nothing outside a validation imports it but the test driver: not its library, not its tests,
    # not the core's tests.
    (
        "FVM/Libraries/Floats/Val.lean",
        "import FVM.Libraries.Floats.Format\nimport FVM.Validations.Floats.Ref\n",
        ["2 imports FVM.Validations.Floats.Ref"],
    ),
    (
        "FVM/Tests/Floats/Val.lean",
        "import FVM.Tests.Floats.Harness\nimport FVM.Validations.Floats\n",
        ["2 imports FVM.Validations.Floats"],
    ),
    (
        "FVM/Tests/Core/Logic/Val.lean",
        "import FVM.Tests.Core.Logic.S\nimport FVM.Validations.Memory.Models.Suite\n",
        ["2 imports FVM.Validations.Memory.Models.Suite"],
    ),
    # A validation, as its tests: no core module above the core layer, no library outside the row,
    # no package outside it, no test of a library outside it, no core test above the core layer;
    # and no other library's validation.
    (
        "FVM/Validations/Memory/Models/Bad.lean",
        "import FVM.Core.Trace.T\nimport FVM.Libraries.Floats\n"
        "import FVM.Validations.Floats.Harness\nimport Lean\n"
        "import FVM.Tests.Sync.Lock\nimport FVM.Tests.Core.Trace.Step\n",
        [
            "1 imports FVM.Core.Trace.T",
            "2 imports FVM.Libraries.Floats",
            "3 imports FVM.Validations.Floats.Harness",
            "4 imports Lean",
            "5 imports FVM.Tests.Sync.Lock",
            "6 imports FVM.Tests.Core.Trace.Step",
        ],
    ),
    # A library's tests may import the modules of the libraries in its `test_libs` (Sync's tests:
    # Floats), not their tests; the library itself may not.
    (
        "FVM/Libraries/Sync/Fl.lean",
        "import FVM.Libraries.Floats.Format\n",
        ["1 imports FVM.Libraries.Floats.Format"],
    ),
    (
        "FVM/Tests/Sync/Fl.lean",
        "import FVM.Libraries.Floats.Format\nimport FVM.Tests.Floats.Format\n",
        ["2 imports FVM.Tests.Floats.Format"],
    ),
]

# Modules that belong to no layer and no library: a group's umbrella, a module of the group folder
# outside its libraries, a name that only starts like a library, a folder with no rule, the
# validation of a library whose row has no experiments.
UNCLASSIFIED = [
    "FVM/Libraries/Memory.lean",
    "FVM/Libraries/Memory/Foo/Bar.lean",
    "MemoryX.lean",
    "Stray/A.lean",
    "FVM/Validations/Kit/A.lean",
]

# Planted problems of lakefile.toml and the test driver: (path, edit, expected message prefixes).
LAKE_PLANTED = [
    (
        "lakefile.toml",
        lambda t: t.replace('"SyncTests", ', ""),
        ["lakefile.toml: lean_lib SyncTests is not in defaultTargets"],
    ),
    (
        "lakefile.toml",
        lambda t: t + '[[lean_lib]]\nname = "Extra"\n',
        [
            "lakefile.toml: lean_lib Extra is not the core",
            "lakefile.toml: lean_lib Extra is not in defaultTargets",
        ],
    ),
    (
        "lakefile.toml",
        lambda t: t.replace(
            'roots = ["FVM.Libraries.Memory.Models"]', 'roots = ["FVM.Libraries.Memory.Model"]'
        ),
        ["lakefile.toml: lean_lib MemoryModels has roots ['FVM.Libraries.Memory.Model']"],
    ),
    (
        "lakefile.toml",
        lambda t: t.replace('[[lean_lib]]\nname = "Kit"\nroots = ["FVM.Libraries.Kit"]\n', ""),
        ["lakefile.toml: no lean_lib Kit with roots ['FVM.Libraries.Kit']"],
    ),
    (
        "lakefile.toml",
        lambda t: t.replace('testDriver = "AllTests"', 'testDriver = "FVMTests"'),
        ["lakefile.toml: testDriver is 'FVMTests'"],
    ),
    (
        "AllTests.lean",
        lambda t: t.replace("import FVM.Tests.Sync\n", ""),
        ["AllTests.lean: does not import FVM.Tests.Sync"],
    ),
    (
        "lakefile.toml",
        lambda t: t.replace(
            '[[lean_lib]]\nname = "FloatsValidation"\nroots = ["FVM.Validations.Floats"]\n', ""
        ),
        ["lakefile.toml: no lean_lib FloatsValidation with roots ['FVM.Validations.Floats']"],
    ),
    (
        "AllTests.lean",
        lambda t: t.replace("import FVM.Validations.Memory.Models\n", ""),
        ["AllTests.lean: does not import FVM.Validations.Memory.Models"],
    ),
]

# Planted problems of the table: (rows, expected message prefixes).
TABLE_PLANTED = [
    (
        (
            Lib("FVM.Libraries.Sync", ("Init",), "Logic", test_libs=("FVM.Libraries.Floats",)),
            *FIXTURE_LIBS[:3],
        ),
        [
            "scripts/layers.py: LIBS row FVM.Libraries.Sync: its tests import "
            "FVM.Libraries.Floats, which is not a row listed"
        ],
    ),
    (
        (
            Lib("FVM.Libraries.Sync", ("Init",), "Logic", libs=("FVM.Libraries.Memory.Models",)),
            *FIXTURE_LIBS[:3],
        ),
        [
            "scripts/layers.py: LIBS row FVM.Libraries.Sync imports FVM.Libraries.Memory.Models, "
            "which is not a row listed"
        ],
    ),
    (
        (Lib("FVM.Libraries.Floats", ("Init",), "Graph"),),
        ["scripts/layers.py: LIBS row FVM.Libraries.Floats: no layer named 'Graph'"],
    ),
    (
        (Lib("FVM.Libraries.Kit", ("Init",), meta=("FVM.Tests.Kit.Literal",)),),
        [
            "scripts/layers.py: LIBS row FVM.Libraries.Kit: meta module FVM.Tests.Kit.Literal is "
            "not a module"
        ],
    ),
    (
        (
            Lib("FVM.Core.Extra", ("Init",)),
            Lib("FVM.Libraries.Kit", ("Init",)),
            Lib("FVM.Libraries.Kit.Sub", ("Init",)),
        ),
        [
            "scripts/layers.py: LIBS row FVM.Core.Extra overlaps",
            "scripts/layers.py: LIBS row FVM.Libraries.Kit.Sub overlaps",
        ],
    ),
    (
        (Lib("FVM.Libraries.Kit", ("Init",)), Lib("FVM.Validations.Kit", ("Init",))),
        ["scripts/layers.py: LIBS row FVM.Validations.Kit overlaps"],
    ),
]

# Expected layers of names, umbrellas included.
LAYER_CASES = [
    ("FVM.Core.Order", 1),
    ("FVM.Core.Iter", 1),
    ("FVM.Core.IterMorph", 1),
    ("FVM.Core.Iteration", 2),
    ("FVM.Core.Iteration.Fuel", 2),
    ("FVM.Core.Logic.Jumps", 3),
    ("FVM.Core.Machine", 4),
    ("FVM.Core.Trace.Step", 5),
    ("FVM.Core.Trace.StepLemmas.X", 5),
    ("FVM.Core.Trace.Stepper", 5),
    ("FVM.Core.Trace.T", 6),
    ("FVM.Core.Trace", 6),
    ("FVM.Core.Choice", 8),
    ("FVM.Core.Memory", 9),
    ("FVM.Core.Memory.Sep", 9),
    # A library has no layer.
    ("FVM.Libraries.Concurrency.Pool", None),
    ("FVM.Core", 9),
    ("FVM.Tests.Core.Machine.Toy", 4),
    ("FVM.Tests.Core.Trace.Step", 5),
    ("FVM.Tests.Core.Memory.Toy", 9),
    ("FVM.Tests.Concurrency.Pool.Toy", None),
    ("FVM.Tests.Core", 9),
    ("FVMX", None),
    ("FVMTestsX.Machine", None),
    ("Outside", None),
    ("Outside.Sem", None),
    ("Std.Data", None),
    ("AllTests", TOP),
    ("FVM.Libraries.Memory.Models.A", None),
]

# Expected libraries of names: (name, (root, is a test) or None).
LIB_CASES = [
    ("FVM.Libraries.Floats", ("FVM.Libraries.Floats", "")),
    ("FVM.Libraries.Floats.Format", ("FVM.Libraries.Floats", "")),
    ("FVM.Tests.Floats.Harness", ("FVM.Libraries.Floats", "Tests")),
    ("FVM.Validations.Floats", ("FVM.Libraries.Floats", "Validation")),
    ("FVM.Validations.Floats.Ref", ("FVM.Libraries.Floats", "Validation")),
    ("FloatsValidationX", None),
    ("FloatsX", None),
    ("FVM.Validations.Kit.A", None),
    ("FVM.Libraries.Memory", None),
    ("FVM.Libraries.Memory.Models", ("FVM.Libraries.Memory.Models", "")),
    ("FVM.Tests.Memory.Models.T", ("FVM.Libraries.Memory.Models", "Tests")),
    ("FVM.Validations.Memory.Models.Suite", ("FVM.Libraries.Memory.Models", "Validation")),
    ("FVM.Libraries.Memory.ModelsX", None),
    ("FVM.Core.Order", None),
]


# --- self-test: languages ----------------------------------------------------------------------

# Two fixture languages beside the fixture libraries. `Toy` has a second root, `Main`, keeps its
# tests inside its root, and picks the libraries Kit and Sync; `Other` keeps its tests beside its
# root and picks the library Floats, which has a validation.
FIXTURE_LANGS = (
    Lang(
        ("Toy", "Main"),
        ("Toy.Tests",),
        ("Init", "Std"),
        ("FVM.Libraries.Kit", "FVM.Libraries.Sync"),
    ),
    Lang(("Other",), ("OtherTests",), ("Init",), ("FVM.Libraries.Floats",)),
)

# The two languages with no violation, beside CLEAN: a language module imports the core at several
# layers, the highest included, a library of its row, a meta module of one (the rule on `Lean` is
# the libraries'), its packages and its own modules; a test the same, and its own tests.
LANG_CLEAN = {
    "Toy.lean": "import Toy.Sem\n",
    "Toy/Sem.lean": (
        "import FVM.Core.Memory.Model\nimport FVM.Core.Trace.T\nimport FVM.Libraries.Sync.Lock\n"
        "import FVM.Libraries.Kit.Literal\nimport Std.Data\n"
    ),
    "Main.lean": "import Toy\nimport FVM.Libraries.Kit\n",
    "Toy/Tests.lean": "import Toy.Tests.Sem\n",
    "Toy/Tests/Sem.lean": (
        "import Toy.Sem\nimport Toy.Tests.Support\nimport FVM.Libraries.Sync.Lock\n"
        "import FVM.Core.Memory.Model\nimport FVM.Libraries.Kit.Literal\n"
    ),
    "Toy/Tests/Support.lean": "import FVM.Core.Machine.Frame\nimport Main\n",
    "Other.lean": "import FVM.Core.Machine\n",
    "OtherTests.lean": "import Other\nimport FVM.Core.Machine\nimport FVM.Libraries.Floats\n",
}

# Planted imports between FVM and the languages, each beside CLEAN and LANG_CLEAN: (path, text, the
# expected messages' "FILE:LINE imports M" parts).
LANG_PLANTED = [
    # Nothing in FVM imports a language: not the core, its tests, a library, its tests, its
    # validation, nor the test driver.
    (
        "FVM/Core/Memory/Lang.lean",
        "import FVM.Core.Memory.Model\nimport Toy.Sem\n",
        ["2 imports Toy.Sem"],
    ),
    (
        "FVM/Tests/Core/Machine/Lang.lean",
        "import FVM.Tests.Core.Machine.Toy\nimport Toy.Tests.Support\n",
        ["2 imports Toy.Tests.Support"],
    ),
    (
        "FVM/Libraries/Sync/Lang.lean",
        "import FVM.Libraries.Sync.Lock\nimport Main\n",
        ["2 imports Main"],
    ),
    ("FVM/Tests/Sync/Lang.lean", "import FVM.Tests.Sync.Lock\nimport Other\n", ["2 imports Other"]),
    (
        "FVM/Validations/Floats/Lang.lean",
        "import FVM.Validations.Floats.Ref\nimport OtherTests\n",
        ["2 imports OtherTests"],
    ),
    ("AllTests.lean", CLEAN["AllTests.lean"] + "import Toy.Tests\n", ["9 imports Toy.Tests"]),
    # A language's module: no library outside its row, no test module (the core's, one of a library
    # of its row, its own), no validation, no package outside its row, not the test driver, and no
    # other language.
    (
        "Toy/Bad.lean",
        "import FVM.Libraries.Floats.Format\nimport FVM.Tests.Core.Logic.S\n"
        "import Toy.Tests.Support\nimport FVM.Validations.Memory.Models.Suite\nimport Lean\n"
        "import AllTests\nimport FVM.Tests.Sync.Lock\nimport Other\nimport FVM.Core.Memory.Model\n",
        [
            "1 imports FVM.Libraries.Floats.Format",
            "2 imports FVM.Tests.Core.Logic.S",
            "3 imports Toy.Tests.Support",
            "4 imports FVM.Validations.Memory.Models.Suite",
            "5 imports Lean",
            "6 imports AllTests",
            "7 imports FVM.Tests.Sync.Lock",
            "8 imports Other",
        ],
    ),
    # Its tests: no module of a library outside its row (Memory.Models, which Sync imports,
    # included), no test of FVM's (one of a library outside its row or of its row, the core's at
    # any layer), no validation, not the test driver, no other language's tests; its own tests and
    # a library of its row.
    (
        "Toy/Tests/Bad.lean",
        "import FVM.Tests.Floats.Harness\nimport FVM.Libraries.Memory.Models.A\n"
        "import FVM.Validations.Floats.Ref\nimport OtherTests\nimport FVM.Tests.Core.Trace.Step\n"
        "import FVM.Tests.Sync.Lock\nimport AllTests\nimport FVM.Tests.Core\n"
        "import Toy.Tests.Support\nimport FVM.Libraries.Sync.Lock\n",
        [
            "1 imports FVM.Tests.Floats.Harness",
            "2 imports FVM.Libraries.Memory.Models.A",
            "3 imports FVM.Validations.Floats.Ref",
            "4 imports OtherTests",
            "5 imports FVM.Tests.Core.Trace.Step",
            "6 imports FVM.Tests.Sync.Lock",
            "7 imports AllTests",
            "8 imports FVM.Tests.Core",
        ],
    ),
    # The other language: not the first, nor a library outside its row; and a name under `FVM` that
    # is no module of its rules or libraries (a group folder). Its tests: neither the tests nor the
    # validation of a library of its row.
    (
        "Other/Bad.lean",
        "import Other\nimport Toy\nimport FVM.Libraries.Sync\nimport FVM.Libraries.Memory\n",
        ["2 imports Toy", "3 imports FVM.Libraries.Sync", "4 imports FVM.Libraries.Memory"],
    ),
    (
        "OtherTests/Bad.lean",
        "import FVM.Tests.Floats.Harness\nimport FVM.Validations.Floats.Ref\n",
        ["1 imports FVM.Tests.Floats.Harness", "2 imports FVM.Validations.Floats.Ref"],
    ),
]

# Planted problems of rows of languages, against the fixture libraries: (rows, expected messages).
LANG_TABLE_PLANTED = [
    ((Lang(()),), ["scripts/layers.py: LANGS row (no root) has no root module"]),
    (
        (Lang(("FVM.Toy",), ("AllTests",)), Lang(("Std.Toy",))),
        [
            "scripts/layers.py: LANGS row FVM.Toy: FVM.Toy is a name of FVM or of a package of "
            "Lean",
            "scripts/layers.py: LANGS row FVM.Toy: AllTests is a name of FVM or of a package of "
            "Lean",
            "scripts/layers.py: LANGS row Std.Toy: Std.Toy is a name of FVM or of a package of "
            "Lean",
        ],
    ),
    (
        (Lang(("Toy", "Toy.Sem"), ("ToyTests", "ToyTests.A")),),
        [
            "scripts/layers.py: LANGS row Toy: Toy and Toy.Sem overlap",
            "scripts/layers.py: LANGS row Toy: ToyTests and ToyTests.A overlap",
        ],
    ),
    (
        (Lang(("Toy.Tests.Sem", "Main"), ("Toy.Tests", "Main")),),
        [
            "scripts/layers.py: LANGS row Toy.Tests.Sem: root Toy.Tests.Sem is inside the tests' "
            "root Toy.Tests",
            "scripts/layers.py: LANGS row Toy.Tests.Sem: root Main is inside the tests' root Main",
        ],
    ),
    (
        (Lang(("Toy",)), Lang(("Other",), ("Toy.Tests",))),
        ["scripts/layers.py: LANGS row Other overlaps an earlier row"],
    ),
    (
        (Lang(("Toy",), libs=("FVM.Libraries.Kit", "FVM.Libraries.Nope")),),
        [
            "scripts/layers.py: LANGS row Toy imports FVM.Libraries.Nope, which is not a library "
            "of FVM (a row of LIBS)"
        ],
    ),
]

# Expected languages of names: (name, (the language's name, the suffix of its part) or None).
LANG_CASES = [
    ("Toy", ("Toy", "")),
    ("Toy.Sem", ("Toy", "")),
    ("Main", ("Toy", "")),
    ("Toy.Tests", ("Toy", "Tests")),
    ("Toy.Tests.Sem", ("Toy", "Tests")),
    ("OtherTests.A", ("Other", "Tests")),
    ("ToyX", None),
    ("MainX.A", None),
    ("FVM.Core.Order", None),
]

# A language's file, for the language Toy, and other files, each with its row or none and its
# problems: (text, the row or None, the expected messages' parts after the file's path, or None for
# one message of the TOML parser, whatever its text).
TOY_FILE = (
    'roots = ["Toy", "Main"]\ntests = ["Toy.Tests"]\nexternal = ["Init", "Std"]\n'
    'libs = ["FVM.Libraries.Kit", "FVM.Libraries.Sync"]\n'
)
LANG_FILES = [
    (TOY_FILE, FIXTURE_LANGS[0], []),
    ('roots = ["Other"]\n', Lang(("Other",)), []),
    (
        'roots = ["Toy"]\nlib = []\n',
        Lang(("Toy",)),
        [
            "unknown key 'lib' (the keys are ['roots', 'tests', 'external', 'libs', 'bv_decide', "
            "'bv_decide_certificates'])"
        ],
    ),
    (
        'roots = ["Toy"]\nbv_decide = ["Toy.Bits"]\nbv_decide_certificates = ["Toy/Certs"]\n',
        Lang(("Toy",)),
        [],
    ),
    ('roots = ["Toy"]\nbv_decide = "Toy.Bits"\n', None, ["bv_decide is not a list of names"]),
    ('roots = ["Toy"\n', None, None),
    ('roots = ["Toy"]\ntests = "Toy.Tests"\n', None, ["tests is not a list of names"]),
    ('tests = ["Toy.Tests"]\n', None, ["no roots, the root modules of the language"]),
]

# A language's package: Toy's modules, its row in `layers.toml`, its own lakefile.toml (and a
# lakefile.lean, which is not scanned either), and FVM as Lake checks it out, under the hidden
# `.lake/`, with modules that would fail the run if they were scanned. No module of FVM and no test
# driver of FVM's is in the package itself.
LANG_REPO = {k: v for k, v in LANG_CLEAN.items() if k.startswith(("Toy", "Main"))} | {
    "layers.toml": TOY_FILE,
    "lakefile.toml": (
        'name = "toy"\ndefaultTargets = ["Toy", "ToyTests"]\ntestDriver = "ToyTests"\n\n'
        '[[require]]\nname = "fvm"\ngit = "git@example.org:fvm.git"\nrev = "fvm-v0.1.0"\n'
        'subDir = "fvm"\n\n'
        '[[lean_lib]]\nname = "Toy"\nroots = ["Toy", "Main"]\n\n'
        '[[lean_lib]]\nname = "ToyTests"\nroots = ["Toy.Tests"]\n'
    ),
    ".lake/packages/fvm/fvm/FVM/Core/Order.lean": "import Toy\n",
    ".lake/packages/fvm/fvm/AllTests.lean": "import Toy.Tests\nimport Nowhere\n",
    ".lake/packages/fvm/fvm/lakefile.toml": 'name = "fvm"\n',
    "lakefile.lean": "import Lake\n",
}

# Planted in a language's package: (path, text, expected lines: "FILE:LINE imports M" parts of
# violations, or the path of a module outside the row).
LANG_REPO_PLANTED = [
    # FVM's modules are known by their names, the libraries by the run's table (the fixture's here);
    # a package that the row does not name, such as another language's, is outside it.
    (
        "Toy/Bad.lean",
        "import FVM.Libraries.Floats\nimport Other.Sem\nimport FVM.Validations.Floats\n"
        "import FVM.Core.Machine\n",
        [
            "Toy/Bad.lean:1 imports FVM.Libraries.Floats",
            "Toy/Bad.lean:2 imports Other.Sem",
            "Toy/Bad.lean:3 imports FVM.Validations.Floats",
        ],
    ),
    # Every module of the package is the language's: not a copy of one of FVM's, not FVM's
    # test driver, not another language's, not a stray one.
    ("FVM/Core/Order.lean", "import Init\n", ["FVM/Core/Order.lean"]),
    ("AllTests.lean", "import Toy.Tests\n", ["AllTests.lean"]),
    ("Other.lean", "import FVM.Core\n", ["Other.lean"]),
    ("Stray/A.lean", "import Toy\n", ["Stray/A.lean"]),
    # A file named lakefile.lean below the root is a module like any other.
    ("Toy/lakefile.lean", "import Lake\n", ["Toy/lakefile.lean:1 imports Lake"]),
]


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

    for name, want in LAYER_CASES:
        expect(f"layer_of({name})", layer_of(name), want)
    for name, want in LIB_CASES:
        got = lib_of(name, FIXTURE_LIBS)
        expect(f"lib_of({name})", (got[0].root, got[1]) if got else None, want)
    expect(
        "roots",
        roots(FIXTURE_LIBS),
        [
            "FVM.Core",
            "FVM.Tests.Core",
            "FVM.Libraries.Floats",
            "FVM.Tests.Floats",
            "FVM.Validations.Floats",
            "FVM.Libraries.Kit",
            "FVM.Tests.Kit",
            "FVM.Libraries.Memory.Models",
            "FVM.Tests.Memory.Models",
            "FVM.Validations.Memory.Models",
            "FVM.Libraries.Sync",
            "FVM.Tests.Sync",
        ],
    )
    expect("lake name", FIXTURE_LIBS[2].lake, "MemoryModels")
    expect("parts", [lib.parts for lib in FIXTURE_LIBS[:2]], [("", "Tests", "Validation"),
                                                             ("", "Tests")])
    expect("table: real", table_problems(), [])
    expect("table: fixture", table_problems(FIXTURE_LIBS), [])
    for i, (rows, want) in enumerate(TABLE_PLANTED):
        got = table_problems(rows)
        trimmed = [g[: len(w)] for g, w in zip(got, want)] + got[len(want) :]
        expect(f"table planted {i}", trimmed, want)
    expect("languages: real", (LANGS, lang_problems()), ((), []))
    expect("languages: fixture", lang_problems(FIXTURE_LANGS, FIXTURE_LIBS), [])
    for i, (rows, want) in enumerate(LANG_TABLE_PLANTED):
        expect(f"languages planted {i}", lang_problems(rows, FIXTURE_LIBS), want)
    for name, want in LANG_CASES:
        got_lang = lang_of(name, FIXTURE_LANGS)
        expect(f"lang_of({name})", (got_lang[0].name, got_lang[1]) if got_lang else None, want)
    expect(
        "header",
        header_imports(CLEAN["FVM/Core/Machine/Frame.lean"]),
        [(5, "FVM.Core.Logic.Floyd"), (6, "FVM.Core.Machine.Extra")],
    )
    expect("header «»", header_imports("import «A».B\nimport C\ndef x"), [(1, "A.B"), (2, "C")])

    with tempfile.TemporaryDirectory() as tmp:
        clean = Path(tmp) / "clean"
        write_tree(clean, CLEAN)
        mods = scan(clean, FIXTURE_LIBS)
        names = {m.name for m in mods}
        expect("clean: violations", check(mods, FIXTURE_LIBS), ([], []))
        expect("clean: lakefile", lake_problems(clean, mods, FIXTURE_LIBS), [])
        expect("clean: fixture not scanned", "scripts.t.pkg.Foo" in names, False)
        expect("clean: docs not scanned", "docs.FVMManual" in names, False)
        expect("clean: hidden not scanned", any(n.startswith(".") for n in names), False)
        expect("clean: tests scanned", "FVM.Tests.Core.Logic.S" in names, True)
        expect("clean: group scanned", "FVM.Tests.Memory.Models.T" in names, True)
        expect("clean: exit", run_quiet(clean), 0)

        # Cases: a module with a `#guard_case` that no executable imports is reported; one in
        # a comment or a string is no case; a module the runner reaches through another is.
        cases = Path(tmp) / "cases"
        exe = '[[lean_exe]]\nname = "pkg-cases"\nroot = "AllCases"\n'
        case_files = {
            "AllCases.lean": "import FVM.Tests.Kit.Cases\n",
            "FVM/Tests/Kit/Cases.lean": "import FVM.Tests.Kit.More\n#guard_case true\n",
            "FVM/Tests/Kit/More.lean": "#guard_case 1 == 1\n",
            "FVM/Tests/Kit/Orphan.lean": "-- #guard_case\n#guard_case 2 == 2\n",
            "FVM/Tests/Kit/Quiet.lean": '/- #guard_case -/\ndef s := "#guard_case"\n',
        }
        write_tree(cases, CLEAN | case_files | {"lakefile.toml": CLEAN["lakefile.toml"] + exe})
        orphan = (
            "FVM/Tests/Kit/Orphan.lean: declares #guard_case cases, but no executable imports it "
            "(runners: AllCases), so they run nowhere"
        )
        expect("cases: orphan", case_problems(cases, scan(cases, FIXTURE_LIBS)), [orphan])
        expect("cases: exit", run_quiet(cases), 1)
        nexe = Path(tmp) / "cases-no-exe"
        write_tree(nexe, CLEAN | {"FVM/Tests/Kit/More.lean": "#guard_case 1 == 1\n"})
        expect(
            "cases: no executable",
            case_problems(nexe, scan(nexe, FIXTURE_LIBS)),
            [
                "FVM/Tests/Kit/More.lean: declares #guard_case cases, but no executable imports "
                "it (runners: none in lakefile.toml), so they run nowhere"
            ],
        )

        # Each planted file alone: exactly its violations, with their lines.
        for i, (rel, text, want) in enumerate(PLANTED):
            root = Path(tmp) / f"bad{i}"
            write_tree(root, CLEAN | {rel: text})
            bad, unclassified = check(scan(root, FIXTURE_LIBS), FIXTURE_LIBS)
            got = sorted(b.split(" (")[0] for b in bad)
            expect(f"planted {rel}", got, sorted(f"{rel}:{w}" for w in want))
            expect(f"planted {rel}: unclassified", unclassified, [])
            expect(f"planted {rel}: exit", run_quiet(root), 1)

        # A message names both layers.
        root = Path(tmp) / "bad0"
        bad, _ = check(scan(root, FIXTURE_LIBS), FIXTURE_LIBS)
        expect(
            "message",
            bad[-1] if bad else None,
            "FVM/Core/Machine/Adequacy.lean:3 imports FVM.Core.Effects.Monad "
            "(layer 7 Effects) from layer 4 Machine",
        )

        # A library message names the library and its row; a validation's, its part too.
        def planted(rel: str) -> Path:
            return Path(tmp) / f"bad{next(i for i, p in enumerate(PLANTED) if p[0] == rel)}"

        root = planted("FVM/Libraries/Sync/Bad.lean")
        bad, _ = check(scan(root, FIXTURE_LIBS), FIXTURE_LIBS)
        expect(
            "library message",
            bad[0] if bad else None,
            "FVM/Libraries/Sync/Bad.lean:1 imports FVM.Core.Machine.Frame (layer 4 Machine) from "
            "library FVM.Libraries.Sync, whose "
            "core is layer 3 Logic",
        )
        root = planted("FVM/Validations/Memory/Models/Bad.lean")
        bad, _ = check(scan(root, FIXTURE_LIBS), FIXTURE_LIBS)
        expect(
            "validation message",
            bad[:3:2],
            [
                "FVM/Validations/Memory/Models/Bad.lean:1 imports FVM.Core.Trace.T (layer 6 "
                "Trace) from "
                "validation of library FVM.Libraries.Memory.Models, whose core is layer 4 Machine",
                "FVM/Validations/Memory/Models/Bad.lean:3 imports FVM.Validations.Floats.Harness "
                "(a validation "
                "module) from validation of library FVM.Libraries.Memory.Models",
            ],
        )

        # A module with no layer fails the run: a module tree, say, needs a rule.
        root = Path(tmp) / "unclassified"
        write_tree(root, CLEAN | {"Outside.lean": "import FVM.Core\n"})
        expect(
            "unclassified",
            check(scan(root, FIXTURE_LIBS), FIXTURE_LIBS)[1],
            [
                "Outside.lean: module Outside has no layer and no library (add a rule or a "
                "row of LIBS to scripts/layers.py)"
            ],
        )
        expect("unclassified: exit", run_quiet(root), 1)

        # Modules outside every layer and library, in a library's group folder or beside it.
        for i, rel in enumerate(UNCLASSIFIED):
            root = Path(tmp) / f"stray{i}"
            write_tree(root, CLEAN | {rel: "import Init\n"})
            got = [u.split(":")[0] for u in check(scan(root, FIXTURE_LIBS), FIXTURE_LIBS)[1]]
            expect(f"unclassified {rel}", got, [rel])
            expect(f"unclassified {rel}: exit", run_quiet(root), 1)

        # The lakefile and the test driver disagree with the table.
        for i, (rel, edit, want) in enumerate(LAKE_PLANTED):
            root = Path(tmp) / f"lake{i}"
            write_tree(root, CLEAN | {rel: edit(CLEAN[rel])})
            got = lake_problems(root, scan(root, FIXTURE_LIBS), FIXTURE_LIBS)
            trimmed = [g[: len(w)] for g, w in zip(got, want)] + got[len(want) :]
            expect(f"lake planted {i}", trimmed, want)
            expect(f"lake planted {i}: exit", run_quiet(root), 1)

        # Languages beside FVM: the clean package passes, and each planted import is found.
        both = CLEAN | LANG_CLEAN
        root = Path(tmp) / "langs"
        write_tree(root, both)
        mods = scan(root, FIXTURE_LIBS, FIXTURE_LANGS)
        expect("langs: violations", check(mods, FIXTURE_LIBS, FIXTURE_LANGS), ([], []))
        expect("langs: lakefile", lake_problems(root, mods, FIXTURE_LIBS), [])
        expect("langs: exit", run_quiet(root, FIXTURE_LANGS), 0)
        expect(
            "langs: parts",
            sorted({where_of(m) for m in mods if m.lang}),
            ["language Other", "language Toy", "tests of language Other", "tests of language Toy"],
        )

        def lang_check(root: Path) -> tuple[list[str], list[str]]:
            return check(scan(root, FIXTURE_LIBS, FIXTURE_LANGS), FIXTURE_LIBS, FIXTURE_LANGS)

        for i, (rel, text, want) in enumerate(LANG_PLANTED):
            root = Path(tmp) / f"langbad{i}"
            write_tree(root, both | {rel: text})
            bad, unclassified = lang_check(root)
            got = sorted(b.split(" (")[0] for b in bad)
            expect(f"lang planted {rel}", got, sorted(f"{rel}:{w}" for w in want))
            expect(f"lang planted {rel}: unclassified", unclassified, [])
            expect(f"lang planted {rel}: exit", run_quiet(root, FIXTURE_LANGS), 1)

        # The messages name the language, its part, and the importer's layer, library or language.
        def lang_planted(rel: str) -> list[str]:
            i = next(i for i, p in enumerate(LANG_PLANTED) if p[0] == rel)
            return lang_check(Path(tmp) / f"langbad{i}")[0]

        expect(
            "lang messages: FVM",
            lang_planted("FVM/Core/Memory/Lang.lean")
            + lang_planted("AllTests.lean")
            + lang_planted("FVM/Validations/Floats/Lang.lean"),
            [
                "FVM/Core/Memory/Lang.lean:2 imports Toy.Sem (language Toy) from layer 9 Memory: "
                "FVM imports no language",
                "AllTests.lean:9 imports Toy.Tests (tests of language Toy) from layer top: FVM "
                "imports no language",
                "FVM/Validations/Floats/Lang.lean:2 imports OtherTests (tests of language Other) "
                "from validation of library FVM.Libraries.Floats: FVM imports no language",
            ],
        )
        expect(
            "lang messages: tests",
            lang_planted("OtherTests/Bad.lean") + lang_planted("Toy/Tests/Bad.lean")[4:8],
            [
                "OtherTests/Bad.lean:1 imports FVM.Tests.Floats.Harness (a test module of FVM) "
                "from tests of language Other: FVM's tests are not API (copy the fixture, or use "
                "a library)",
                "OtherTests/Bad.lean:2 imports FVM.Validations.Floats.Ref (a validation module) "
                "from tests of language Other",
                "Toy/Tests/Bad.lean:5 imports FVM.Tests.Core.Trace.Step (a test module of FVM) "
                "from tests of language Toy: FVM's tests are not API (copy the fixture, or use a "
                "library)",
                "Toy/Tests/Bad.lean:6 imports FVM.Tests.Sync.Lock (a test module of FVM) from "
                "tests of language Toy: FVM's tests are not API (copy the fixture, or use a "
                "library)",
                "Toy/Tests/Bad.lean:7 imports AllTests (layer top) from tests of language Toy",
                "Toy/Tests/Bad.lean:8 imports FVM.Tests.Core (a test module of FVM) from tests of "
                "language Toy: FVM's tests are not API (copy the fixture, or use a library)",
            ],
        )
        bad = lang_planted("Toy/Bad.lean")
        expect(
            "lang messages: language",
            bad[:8:2] + bad[7:],
            [
                "Toy/Bad.lean:1 imports FVM.Libraries.Floats.Format (library FVM.Libraries.Floats) "
                "from language Toy, which imports ['FVM.Libraries.Kit', 'FVM.Libraries.Sync']",
                "Toy/Bad.lean:3 imports Toy.Tests.Support (a test module) from language Toy",
                "Toy/Bad.lean:5 imports Lean (package Lean) from language Toy, which imports only "
                "['Init', 'Std']",
                "Toy/Bad.lean:7 imports FVM.Tests.Sync.Lock (a test module) from language Toy",
                "Toy/Bad.lean:8 imports Other (language Other) from language Toy: a language "
                "imports no other language",
            ],
        )

        # FVM's names are judged by its rules and libraries, whatever the row's packages say.
        wide = Lang(("Wide",), external=("FVM", "AllTests"))
        root = Path(tmp) / "wide"
        write_tree(root, CLEAN | {"Wide.lean": "import FVM.Libraries.Floats\nimport AllTests\n"})
        bad, _ = check(scan(root, FIXTURE_LIBS, (wide,)), FIXTURE_LIBS, (wide,))
        expect(
            "lang: FVM's names",
            [b.split(" (")[0] for b in bad],
            ["Wide.lean:1 imports FVM.Libraries.Floats", "Wide.lean:2 imports AllTests"],
        )

        # A language's file: its row, or what keeps the file from giving one.
        for i, (text, want, msgs) in enumerate(LANG_FILES):
            path = Path(tmp) / f"row{i}.toml"
            path.write_text(text, encoding="utf-8")
            got_row, problems = load_lang(path)
            expect(f"lang file {i}", got_row, want)
            if msgs is None:
                expect(f"lang file {i}: problems", len(problems), 1)
            else:
                expect(f"lang file {i}: problems", problems, [f"{path}: {m}" for m in msgs])
        expect("lang file: missing", load_lang(Path(tmp) / "none.toml")[0], None)

        # A language's run on its package: FVM's modules under `.lake/` are not scanned, its
        # lakefile.toml is not checked, and every module scanned is the language's.
        def lang_run(root: Path) -> tuple[int, list[str]]:
            path = root / "layers.toml"
            lang, problems = load_lang(path)
            if lang is None:
                return 2, problems
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = run_language(root, False, lang, str(path), problems, FIXTURE_LIBS)
            return code, out.getvalue().splitlines()[:-1]

        repo = Path(tmp) / "repo"
        write_tree(repo, LANG_REPO)
        expect("lang run", lang_run(repo), (0, []))
        # A language package in a folder of FVM's repository: FVM's folder and another language's,
        # beside it, are outside the run's root, so not scanned.
        shared = Path(tmp) / "monorepo"
        write_tree(shared / "toy", LANG_REPO)
        write_tree(
            shared / "fvm",
            {"FVM/Core/Order.lean": "import Toy\n", "AllTests.lean": "import Toy.Tests\n"},
        )
        write_tree(shared / "other", {"Other.lean": "import Toy\nimport Nowhere\n"})
        expect("lang run: in FVM's repository", lang_run(shared / "toy"), (0, []))
        # FVM's layout in a language: validations under `Toy.Validations`, listed among the tests,
        # import the code and the tests, and the code imports none of them.
        mirrored = Path(tmp) / "mirrored"
        row = TOY_FILE.replace('tests = ["Toy.Tests"]', 'tests = ["Toy.Tests", "Toy.Validations"]')
        validation = {"Toy/Validations/Ref.lean": "import Toy.Sem\nimport Toy.Tests.Sem\n"}
        write_tree(mirrored, LANG_REPO | validation | {"layers.toml": row})
        expect("lang run: validations among the tests", lang_run(mirrored), (0, []))
        write_tree(mirrored, {"Toy/Bad.lean": "import Toy.Validations.Ref\n"})
        code, out = lang_run(mirrored)
        expect(
            "lang run: the code imports a validation",
            (code, [line.split(" (")[0] for line in out]),
            (1, ["Toy/Bad.lean:1 imports Toy.Validations.Ref"]),
        )
        with contextlib.redirect_stdout(io.StringIO()):
            code = run_language(repo, True, FIXTURE_LANGS[0], "layers.toml", [], FIXTURE_LIBS)
        expect("lang run: summary", code, 0)
        for i, (rel, text, want) in enumerate(LANG_REPO_PLANTED):
            root = Path(tmp) / f"repo{i}"
            write_tree(root, LANG_REPO | {rel: text})
            code, out = lang_run(root)
            got = sorted(line.split(" (")[0].split(": module")[0] for line in out)
            expect(f"lang run planted {rel}", (code, got), (1, sorted(want)))
        # A row with a problem fails the run: an unknown key, a library that is not FVM's.
        root = Path(tmp) / "repo-row"
        nope = TOY_FILE.replace('Sync"]', 'Sync", "FVM.Libraries.Nope"]') + 'lib = ["X"]\n'
        write_tree(root, LANG_REPO | {"layers.toml": nope})
        path = root / "layers.toml"
        expect(
            "lang run: row problems",
            lang_run(root),
            (
                1,
                [
                    f"{path}: unknown key 'lib' (the keys are ['roots', 'tests', 'external', "
                    "'libs', 'bv_decide', 'bv_decide_certificates'])",
                    f"{path}: row of language Toy imports FVM.Libraries.Nope, which is not a "
                    "library of FVM (a row of LIBS)",
                ],
            ),
        )

        # The command line: the run's root is the folder of the language's file unless `--root`
        # names another, and the libraries are LIBS.
        cli = Path(tmp) / "cli"
        lib = LIBS[0]
        write_tree(
            cli,
            {
                "row.toml": f'roots = ["Lang"]\ntests = ["LangTests"]\nlibs = ["{lib.root}"]\n',
                "Lang.lean": f"import FVM.Core.Memory\nimport {lib.root}\n",
                "LangTests.lean": f"import Lang\nimport {lib.root}\nimport FVM.Core\n",
                ".lake/packages/fvm/fvm/FVM/Core.lean": "import Lang\n",
            },
        )
        row = str(cli / "row.toml")
        expect("lang cli", main_quiet(["--language", row]), 0)
        expect("lang cli: --root", main_quiet(["--language", row, "--root", str(clean)]), 1)
        write_tree(cli, {"LangTests/Bad.lean": f"import {lib.tests}\n"})
        expect("lang cli: tests import FVM's tests", main_quiet(["--language", row]), 1)
        (cli / "LangTests/Bad.lean").unlink()
        write_tree(cli, {"Lang/Bad.lean": "import FVM.Tests.Core\n"})
        expect("lang cli: violation", main_quiet(["--language", row]), 1)
        expect("lang cli: no row", main_quiet(["--language", str(cli / "none.toml")]), 2)

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"layers self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def run_quiet(root: Path, langs: tuple[Lang, ...] = ()) -> int:
    with contextlib.redirect_stdout(io.StringIO()):
        return run(root, show_summary=True, libs=FIXTURE_LIBS, langs=langs)


def main_quiet(argv: list[str]) -> int:
    with contextlib.redirect_stdout(io.StringIO()):
        return main(argv)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument(
        "--root",
        type=Path,
        help=f"package root (default: {PKG}, or the folder of the file of --language)",
    )
    ap.add_argument(
        "--language",
        type=Path,
        metavar="FILE",
        help="check the package of the language whose row FILE holds, not FVM's",
    )
    ap.add_argument(
        "--summary", action="store_true", help="print the layer, library or language of each module"
    )
    ap.add_argument("--roots", action="store_true", help="print the root modules, for axioms.sh")
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if opts.roots:
        print(" ".join(roots()))
        return 0
    if opts.language is not None:
        lang, row_problems = load_lang(opts.language)
        if lang is None:
            for line in row_problems:
                print(line)
            print(f"layers: FAILED (no row of a language in {opts.language})")
            return 2
        root = opts.root or opts.language.resolve().parent
        return run_language(root, opts.summary, lang, str(opts.language), row_problems)
    return run(opts.root or PKG, opts.summary)


if __name__ == "__main__":
    sys.exit(main())
