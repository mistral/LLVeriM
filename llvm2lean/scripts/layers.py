#!/usr/bin/env python3
"""Check that imports follow the layers of LLVM2Lean.

Usage:
    python3 -I scripts/layers.py [--root DIR] [--summary] [--all]
    python3 -I scripts/layers.py --self-test

Why: LLVM2Lean is the LLVM instance of FVM, the generic core and libraries of the Lake package
`fvm` (modules `FVM.*`), which it requires; FVM checks its own layers. Over FVM, the
instance is built so that its semantics reads none of its proofs and each of its directories can
be moved or renamed on its own, the kits for user proofs stay out of LLVM2Lean and its tests, and
no library module loads a test. Lake checks none of that: an import that breaks it builds fine
and is found only when a move breaks. This script makes it a check. Inside the instance, a
declared table of nodes says what each part may import (below).

The package has FVM's layout (FVM's CONTRIBUTING, "Language packages"): every library is a folder
of `LLVM2Lean/`, the tests are under LLVM2Lean.Tests and the validations, the comparisons with an
outside reference, under LLVM2Lean.Validations. The layers, lowest first (a module belongs to the
first rule that matches its name; `X` matches `X` itself and every `X.*`):
     1 LLVM   LLVM2Lean.IR and LLVM2Lean.Frontend: the LLVM instance, and the umbrella LLVM2Lean
     2 top    the executables (Interp, the root of llvm2lean-run; Main*), the user proofs
              (LLVM2Lean.Tests.Bench, LLVM2Lean.Tests.CaseStudies), the top libraries (LLVMKit,
              LLVM2Lean.Kit, and its tests, LLVM2Lean.Tests.Kit) and the pbt package (Pbt, its
              Main)
FVM is a package outside the layers, as `Init`, `Std` and `Lean` are: every layer imports its
core (`FVM.Core.*`) and its libraries (`FVM.Libraries.*`). No module of the package imports FVM's
tests (`FVM.Tests` and `FVM.Tests.*`), a test included, as FVM's gate of a language refuses it
(FVM's CONTRIBUTING, "A change for a language"): they are not FVM's API, and a release of FVM may
change or move them.

The ratchet: the imports between library modules of the LLVM instance that the layers or the
table of nodes reject today are listed in scripts/layers-allow.txt, one row each,
`<importer glob> <imported glob>  # <reason>` (module names, fnmatch globs); a violation from a
library module of the instance to another that a row matches is allowed, and a row that matches
no violation is an error, so the list only shrinks: a new such import fails the check, and an
import that goes away takes its row with it. No row applies to the other rules.

Side libraries sit beside the layers, outside their order (layer 0, "side"): a library over FVM
that holds no LLVM notion. Each is a row of SIDE_LIBS, of one of two kinds. A kit is for user
proofs, and LLVM2Lean does not use it:
  ProofKit  the proof kit, LLVM2Lean.ProofKit, its tests LLVM2Lean.Tests.ProofKit: generic tactics
            and lemmas for user proofs, over FVM's core; only the top imports it (it is to move
            to FVM as a library)
A staged library (`staged`) is FVM code that the LLVM instance uses and FVM does not hold yet,
kept here until it moves to FVM as a library: the instance's tests import it, and of the
instance's library the nodes whose rows reach it (its `users` is the LLVM layer; the nodes,
below), and its row carries its review point (`review`), a version of this package. There is
one:
  FrameWrap the wrappers of a frame semantics, LLVM2Lean.FrameWrap, its tests
            LLVM2Lean.Tests.FrameWrap: an asynchronous entry and a non-local jump in FVM's
            terms, over FVM's core; FVM can take it in as a library
A side library, its modules `<root>` and its tests `<tests>`, follows one rule:
  - a module of `<root>` imports only `Init`, `Std`, modules of `<root>` and the modules its row
    names as its base (ProofKit: FVM.Core, so no library of FVM); a module of `<tests>` also
    imports `<root>`, so of FVM only the base, as the library does. The library's meta modules,
    listed with it, and their tests also import `Lean`, and only they and the two umbrellas
    `<root>` and `<tests>` import a meta module, a test of one or an umbrella of a library with
    meta modules, so no other module loads `Lean`;
  - a module of a layer below the side library's users (the top, for ProofKit), or a test of
    one, does not import it, so LLVM2Lean and its tests import no kit; a library module
    imports no module of `<tests>`;
  - the tests of a staged library are closed: no module outside them imports one, a test
    included, since at the move they become FVM's tests, which FVM's gate of a language refuses;
  - its review point: once `version` in the package's lakefile.toml reaches a staged library's
    `review`, the run fails until the library has moved to FVM or its row has a later point, with
    the reason in the row's comment (CONTRIBUTING.md, "Side libraries sit beside the layers").
    The version counts by its leading `MAJOR.MINOR.PATCH`, so a pre-release has reached its own
    version (`X.Y.Z-rc1` has reached X.Y.Z). A staged row without a point `MAJOR.MINOR.PATCH`, a
    kit's row with one, and a staged row with no version to compare (none in lakefile.toml, or
    one without a leading `MAJOR.MINOR.PATCH`) are problems.
Top libraries (TOP_LIBS: LLVMKit, LLVM2Lean.Kit, the LLVM proof kit over LLVM2Lean, FVM and
ProofKit) sit in the top layer with their tests (LLVM2Lean.Tests.Kit): no module of a lower layer
or of a side library imports them; a module of one imports of the top only its own library (its
tests: also the library), so no user proof and no executable; a library module imports no test
module. The kits (KITS: ProofKit and the top libraries), with their tests, are for user proofs:
LLVM2Lean's own tests and validations (under LLVM2Lean.Tests and LLVM2Lean.Validations, but the
kits' tests and the user proofs; LLVM2Lean.Tests.InterpCli included) import none of them.

Rule: a module may import `Init`, `Std`, `Lean` and FVM's library modules (and their
submodules), and modules of its own layer or a lower one; a module of the top layer may import
anything but FVM's tests, except that the user proofs (LLVM2Lean.Tests.Bench,
LLVM2Lean.Tests.CaseStudies) import no test module: they stand for what a user of the library
writes, so they are not test modules though they sit in the tests' folder, and the top libraries
and LLVM2Lean's tests follow their rules above. A library module may not import a test module, of
LLVM2Lean or of a kit, and no module imports one of FVM's (above). Only a validation imports a
validation (as in FVM, no test depends on an experiment).

The LLVM instance's library (layer 1) is a table of nodes, NODES. A node is the modules
`LLVM2Lean.<name>` and `LLVM2Lean.<name>.*` that no earlier row takes, so the modules placed apart
from their directory (IR/Memory/DataLayout, IR/Sound/Logic, IR/Spec/MemModel) have rows before
their directory's. A row gives the node's kind: semantics, proof, or mixed (IR/Concurrency
holds the threads' semantics and their pool proofs). It lists the nodes its modules may import,
and through their rows everything those reach: a module of node A may import a module of node B
when B is A or A's row reaches B. A row may name a staged library as it names a node, and a
module of node A imports a staged library only when A's row reaches its name; the library counts
as a mixed node, since it holds a semantics and proofs about it. The rows (`->` lists the nodes
and staged libraries a row names):
  semantics  IR.Basic, IR.Ops, IR.Outcome: no node; IR.Target, IR.Memory.DataLayout -> IR.Basic; IR.Value -> IR.Basic,
             IR.Ops, IR.Outcome; IR.Memory, IR.Syntax -> IR.Memory.DataLayout, IR.Target,
             IR.Value; Frontend -> IR.Syntax; IR.Sem -> IR.Memory, IR.Syntax; IR.Gpu, IR.AliasMd
             (the alias judgement over runs) -> IR.Sem
  proof      IR.Progress -> IR.Sem, IR.AliasMd; IR.Sound.Logic (the `ST` state logic),
             IR.Spec.MemModel (the lens onto the memory) -> IR.Sem; IR.Sound, IR.Spec ->
             IR.Sound.Logic; IR.Refine -> IR.Spec; IR.CallKept -> IR.Spec.MemModel, IR.Sound;
             IR.Own -> IR.Spec, IR.CallKept
  mixed      IR.Sjlj (non-local jumps: the semantics under FrameWrap's wrapper, its safety claims
             and refinements) -> IR.Refine, IR.Progress, FrameWrap; IR.Concurrency -> IR.Gpu,
             IR.Spec.MemModel
An umbrella over several nodes (LLVM2Lean.lean) may import every node, and a module of a node imports
no such umbrella, which would hide the nodes it reaches. A library module of layer 1 that is in no
node and is no such umbrella is reported, like an unclassified module. The tests of the LLVM
instance are not held to the nodes: a test may run modules of any node end to end (the front end's
address-space tests run the semantics, the memory model's tests use the logic's lens), and no
library module imports a test, so a test cannot close a cycle in the library.

The table itself is checked at every run, before the imports, and a problem fails the run:
  - each row names rows of the table or staged libraries, has a kind, and comes before the rows
    of the modules around it (`IR.Sound.Logic` before `IR.Sound`; after it, it would match
    nothing);
  - the rows form no cycle;
  - nor do they once each node is merged into its directory (`IR.<X>` for `IR.<X>` and every
    `IR.<X>.*`, so a top-level file such as IR/Basic.lean is a directory of its own, and
    `Frontend`), self-loops dropped. Every import lies inside its row's reach, so a cycle of
    directories in the imports would be one of the table: the directories can be moved or renamed
    one at a time;
  - a semantics node reaches no proof node, no mixed node and no staged library, so the
    semantics imports no proof.
A table edit is an architecture change: an edge added low in the table widens every row that
reaches it.

Umbrellas (aggregator modules such as LLVM2Lean/Frontend.lean) belong to the layer they aggregate,
so they may import only that layer and lower ones. An umbrella whose name matches no rule
(LLVM2Lean/Tests.lean) has the highest layer of the rules below it, so an umbrella over several
layers (LLVM2Lean/Tests.lean, over the instance's tests, the executable's and the user proofs)
belongs to the highest of them. The umbrella LLVM2Lean.lean has a rule of its own, layer 1: the
kits, the tests and the user proofs sit in its folder, but it imports only the instance.

Tests: LLVM2Lean/Tests/<path> mirrors the library, so `LLVM2Lean.Tests.X` has the layer of
`LLVM2Lean.X` (whether that module exists or not: a test-support module may have no library
counterpart), and LLVM2Lean.Tests.InterpCli, the tests of the executable, is top. A test of layer
L may import library and test modules of layers <= L, and FVM's core and libraries, not its tests;
test-support modules are not told apart from tests, since the layer is what makes a moved test
build. The validations (LLVM2Lean.Validations) are of layer 1 and import as tests do, LLVM2Lean's
tests included.

Scanned: in the package root and in the nested scripts/pbt/ package, each top-level `X.lean` and
every `.lean` file under the directory `X/`. A scanned module that matches no rule and is no
umbrella is reported, so a new library has to be given a layer here. Only the header is read
(`module`, `prelude`, `[public] [meta] import [all] M`, with comments between): an `import` in a doc
comment or after the first declaration is not an import. A name ends where Lean's identifiers
end, so a keyword glued to an escaped name (`import«A».B`) is read as two words.

Output: one line per problem of the table, `scripts/layers.py: NODES ...`, and of the allowlist,
`scripts/layers-allow.txt:LINE: ...` (a malformed row, a row that matches no violation), and per
violation, `FILE:LINE imports M (layer A) from layer B` (in the LLVM instance `(node B, kind) from
node A, kind`); then a count, with the imports the allowlist lets through. `--summary` first prints
each module's layer (with its node in the LLVM instance); `--all` also prints the allowlisted
violations. Exits 1 on a problem, a violation or an unclassified module, 0 otherwise. `--self-test`
checks the table's checks on synthetic tables (a cycle, a cycle of directories only, a semantics
row reaching a proof row, a mixed row or a staged library, a name of no row, a kit's name, a row
after the row holding it, a kind of none), the real table's reach on the edges it is meant to
allow or forbid (FrameWrap's from IR.Sjlj, the semantics, the front end and a proof node
included, and a module of the semantics importing FrameWrap), the header's reading of glued
words, and that the real table has no problem; then it writes synthetic packages to a temporary
directory, checked against a synthetic table, and checks that every planted violation is found,
with its line, and that a clean package passes. The clean package imports FVM's core and libraries
from every layer, the proof kit included, and FVM's tests from no module. The LLVM instance's
nodes are planted on each side: a semantics, a proof and a mixed node importing a node their rows
do not reach, a node importing the umbrella LLVM2Lean or a module of no node, and a keyword glued
to an escaped name hiding a later import. The layers are planted: the umbrella LLVM2Lean importing
the executable, a library module importing a test module of LLVM2Lean or of FVM, the executable or
an unknown package, a test of the instance importing FVM's tests (`FVM.Tests` itself, a test of its
core or of a library), the executable or its tests, a validation and the executable importing a
test of FVM, and the user proofs importing a test module; and the allowlist: rows by name and by
glob that let node violations through, a row that lets a node import the umbrella, a row matching
nothing, malformed rows, rows outside the instance's library at either end. The side library's
rule is planted too: the LLVM instance and a test of it importing ProofKit, ProofKit importing the
LLVM instance, `Lean`, its own tests, a test of FVM, a library of FVM or LLVMKit, and its tests
importing ProofKit's umbrella (which loads `Lean`), `Lean`, a test of the LLVM instance, LLVMKit
or a test of FVM, of a library or of the core, its base. The top libraries' rule too: the LLVM
instance, a test of it and the executable's tests importing LLVMKit or its tests (the latter also
ProofKit), LLVMKit importing a test module of LLVM2Lean or of FVM, its own tests, ProofKit's
tests, a user proof or the executable, its tests importing a test of FVM, a user proof or the
executable's tests, and the user proofs importing LLVMKit's, ProofKit's or FVM's tests.
The staged libraries' rule is planted on a synthetic row, `Wrap` over FVM's core, swapped in for
those cases with a table whose mixed row IR.Sjlj names it: that node and the instance's tests
importing it pass; the semantics, the front end and a proof node importing it fail, and no
allowlist row lets them through; it importing the instance, ProofKit, LLVMKit, `Lean`, a library
of FVM, a test of FVM or its own tests fails, and so do the instance, LLVM2Lean's tests and
LLVMKit's tests importing its tests, ProofKit importing it, a staged row without a review point, a
kit's row with one, a package whose version reached the point (`0.6.0-rc1` included), and one with
no version.
Python 3.11 stdlib only (`tomllib`); safe under `python3 -I` (no import from the script's
directory).
"""

import argparse
import contextlib
import fnmatch
import io
import re
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
# Nested Lake packages scanned as their own source root (module names relative to them). Others,
# such as the stub package of scripts/difftest/testdata/, are fixtures and are not scanned.
NESTED = ("scripts/pbt",)
# Packages outside the layers, which every layer imports: Lean's, and FVM, the package the LLVM
# instance is an instance of (its test modules excepted, FVM_TESTS).
EXTERNAL = ("Init", "Std", "Lean", "FVM")
# FVM's tests: test modules, which no module of the package imports, a test included (FVM's gate of
# a language refuses it).
FVM_TESTS = "FVM.Tests"
# LLVM2Lean's tests and its validations (the comparisons with an outside reference), in FVM's layout
# (FVM's CONTRIBUTING, "Language packages"): `LLVM2Lean.Tests.X` tests `LLVM2Lean.X`.
TESTS = "LLVM2Lean.Tests"
VALIDATIONS = "LLVM2Lean.Validations"
LLVM = 1
TOP = 2
# The layer number of the side libraries, outside the order of the layers (see SIDE_LIBS).
SIDE = 0
NAMES = {SIDE: "side", LLVM: "LLVM", TOP: "top"}


def under(name: str, roots: tuple[str, ...]) -> bool:
    """Module `name` is one of `roots` or under one."""
    return any(name == r or name.startswith(r + ".") for r in roots)


@dataclass(frozen=True)
class SideLib:
    """A side library `name` (its Lake library), its modules under `root` and its tests under
    `tests`: its modules import only SIDE_EXTERNAL, its own modules and the modules under `base`
    (its tests also the library), and the modules under `meta` (and their tests) also `Lean`,
    which no other module loads through them or the umbrellas; only modules of layer `users` and
    above, their tests and the top import it. A `staged` library is FVM code kept here until it
    moves to FVM: it is no kit, no module outside its tests imports them, and `review`
    (`MAJOR.MINOR.PATCH`) is the version of this package at which its row is reviewed."""

    name: str
    root: str
    tests: str
    users: int
    meta: tuple[str, ...] = ()
    base: tuple[str, ...] = ()
    staged: bool = False
    review: str = ""


SIDE_LIBS = (
    # The proof kit: generic tactics and lemmas for user proofs, over FVM's core (no library of
    # FVM). Only the top imports it (LLVMKit, the user proofs): nothing in LLVM2Lean or its tests
    # does, since it is to move to FVM as a library of its own.
    SideLib(
        "ProofKit",
        "LLVM2Lean.ProofKit",
        TESTS + ".ProofKit",
        TOP,
        meta=(
            "LLVM2Lean.ProofKit.Eval.Diag",
            "LLVM2Lean.ProofKit.Perf.Profile",
            "LLVM2Lean.ProofKit.VC.Tags",
        ),
        base=("FVM.Core",),
    ),
    # The wrappers of a frame semantics (withEntry, withJump), FVM code staged here, over FVM's
    # core. Trigger: FVM takes the wrappers into a library. Until then the gate fails once the
    # package's version reaches `review`, unless the row names a later point and says why here.
    SideLib(
        "FrameWrap",
        "LLVM2Lean.FrameWrap",
        TESTS + ".FrameWrap",
        LLVM,
        base=("FVM.Core",),
        staged=True,
        review="0.5.0",
    ),
)
# What a side library may import beside itself: Lean core and Std, not the `Lean` package.
SIDE_EXTERNAL = ("Init", "Std")


@dataclass(frozen=True)
class TopLib:
    """A top library `name` (its Lake library), its modules under `root` and its tests under
    `tests`."""

    name: str
    root: str
    tests: str


# Top libraries: kits over LLVM2Lean (and FVM and the side libraries) for the user proofs, each with
# its tests, both in the top layer. A module of one imports nothing else of the top but its own
# library (its tests: also the library), so neither a user proof nor an executable; a library
# module imports no test module. Only the top imports them, and of the top not LLVM2Lean's tests
# (LLVM2Lean.Tests.InterpCli, the umbrella LLVM2Lean.Tests).
TOP_LIBS = (TopLib("LLVMKit", "LLVM2Lean.Kit", TESTS + ".Kit"),)


def kits(side_libs: tuple[SideLib, ...]) -> tuple[tuple[str, str, str], ...]:
    """The kits among `side_libs` (those not staged) and TOP_LIBS: (name, root, root of the
    tests)."""
    return (
        *((lib.name, lib.root, lib.tests) for lib in side_libs if not lib.staged),
        *((lib.name, lib.root, lib.tests) for lib in TOP_LIBS),
    )


# The kits that LLVM2Lean's tests and validations do not import, with their tests: they are for
# user proofs. (name, root, root of the tests)
KITS = kits(SIDE_LIBS)
# The user proofs, in the tests' folder: they stand for what a user of the library writes, so they
# are not test modules.
USER_PROOF_ROOTS = (TESTS + ".Bench", TESTS + ".CaseStudies")


@dataclass(frozen=True)
class Rule:
    """`root` matches itself and `root.*`; with `stem`, its last component is a prefix (`Main`
    also matches `MainRoundTrip` and `MainBench.X`); with `exact`, only itself."""

    root: str
    layer: int
    stem: bool = False
    exact: bool = False

    def matches(self, name: str) -> bool:
        if self.exact:
            return name == self.root
        if name == self.root or name.startswith(self.root + "."):
            return True
        if not self.stem:
            return False
        parent, _, last = self.root.rpartition(".")
        prefix = parent + "." if parent else ""
        if not name.startswith(prefix):
            return False
        return name[len(prefix) :].split(".", 1)[0].startswith(last)


# The LLVM instance's library: its IR and its front end.
LIB_RULES = (
    Rule("LLVM2Lean.IR", LLVM),
    Rule("LLVM2Lean.Frontend", LLVM),
)
TOP_RULES = (
    Rule("Interp", TOP),
    Rule("Main", TOP, stem=True),
    *(Rule(root, TOP) for root in USER_PROOF_ROOTS),
    Rule("Pbt", TOP),
    *(Rule(root, TOP) for lib in TOP_LIBS for root in (lib.root, lib.tests)),
)
# LLVM2Lean.Tests.X mirrors LLVM2Lean.X; the tests of the executable are top. The validations run
# the instance's library against outside references, as its tests do.
TEST_RULES = (
    Rule(TESTS + ".InterpCli", TOP),
    *(Rule(TESTS + r.root[len("LLVM2Lean") :], r.layer, r.stem) for r in LIB_RULES),
    Rule(VALIDATIONS, LLVM),
)
SIDE_RULES = tuple(Rule(root, SIDE) for lib in SIDE_LIBS for root in (lib.root, lib.tests))
# The umbrella over the instance, LLVM2Lean.lean, is of the instance's layer, though the folders of
# the kits, the tests and the user proofs are in its own.
UMBRELLA_RULES = (Rule("LLVM2Lean", LLVM, exact=True),)
RULES = LIB_RULES + TOP_RULES + TEST_RULES + SIDE_RULES + UMBRELLA_RULES
# User proofs: top-layer modules that may not import a test module.
USER_PROOFS = tuple(Rule(root, TOP) for root in USER_PROOF_ROOTS)


# The kinds of a node of the LLVM instance: its modules give the semantics, prove things about it,
# or both.
SEM, PROOF, MIXED = "semantics", "proof", "mixed"
KINDS = (SEM, PROOF, MIXED)


@dataclass(frozen=True)
class Node:
    """A row of the LLVM instance's table: the modules `LLVM2Lean.<name>` and `LLVM2Lean.<name>.*` that
    no earlier row takes, of kind `kind` (KINDS), which may import the nodes of `row` and, through
    their rows, every node those reach."""

    name: str
    kind: str
    row: tuple[str, ...] = ()

    @property
    def rule(self) -> Rule:
        return Rule("LLVM2Lean." + self.name, LLVM)

    @property
    def directory(self) -> str:
        """`IR.<X>` for `IR.<X>` and every `IR.<X>.*`; else the first component (`Frontend`)."""
        parts = self.name.split(".")
        return ".".join(parts[:2]) if parts[0] == "IR" else parts[0]


# The nodes of the LLVM instance's library (layer 1), first match wins: the modules placed apart
# from their directory come before the directory's row. A row lists the nodes imported directly;
# what those reach follows.
NODES: tuple[Node, ...] = (
    # The data layout, which the syntax and the front end read without the memory model.
    Node("IR.Memory.DataLayout", SEM, ("IR.Basic",)),
    # The `ST` state logic, which the program logic's runs and the soundness results use.
    Node("IR.Sound.Logic", PROOF, ("IR.Sem",)),
    # The lens onto the state's memory and the memory adapters, which CallKept and the threads
    # use without the program logic.
    Node("IR.Spec.MemModel", PROOF, ("IR.Sem",)),
    # The vocabularies the raw AST and the IR share, and the targets.
    Node("IR.Basic", SEM),
    Node("IR.Ops", SEM),
    Node("IR.Outcome", SEM),
    Node("IR.Target", SEM, ("IR.Basic",)),
    Node("IR.Value", SEM, ("IR.Basic", "IR.Ops", "IR.Outcome")),
    Node("IR.Memory", SEM, ("IR.Memory.DataLayout", "IR.Target", "IR.Value")),
    # The AST and the checker read the data layout, not the memory model.
    Node("IR.Syntax", SEM, ("IR.Memory.DataLayout", "IR.Target", "IR.Value")),
    # Text to IR, and `ll_def`.
    Node("Frontend", SEM, ("IR.Syntax",)),
    # The semantics and its driver: no front end, no proof.
    Node("IR.Sem", SEM, ("IR.Memory", "IR.Syntax")),
    # The launch's pieces, below the threads; the launch itself is in IR.Concurrency.
    Node("IR.Gpu", SEM, ("IR.Sem",)),
    # The alias judgement over the machine's runs: what the side table of alias metadata means.
    Node("IR.AliasMd", SEM, ("IR.Sem",)),
    Node("IR.Progress", PROOF, ("IR.Sem", "IR.AliasMd")),
    Node("IR.Sound", PROOF, ("IR.Sound.Logic",)),
    # The program logic's specifications and library, which the ownership logic stands on.
    Node("IR.Spec", PROOF, ("IR.Sound.Logic",)),
    Node("IR.Refine", PROOF, ("IR.Spec",)),
    # The call rules that keep the caller's memory, over the lens and the `ST` results.
    Node("IR.CallKept", PROOF, ("IR.Spec.MemModel", "IR.Sound")),
    # The ownership logic, over the program logic's library and the call rules.
    Node("IR.Own", PROOF, ("IR.Spec", "IR.CallKept")),
    # Non-local jumps: the semantics under the staged wrapper FrameWrap, with its safety claims
    # and refinements, over the plain semantics and IR.Progress's claims. The only row that
    # names FrameWrap, so the only node that imports it.
    Node("IR.Sjlj", MIXED, ("IR.Refine", "IR.Progress", "FrameWrap")),
    # Threads, their heaps and the bindings, with their pool proofs; the semantics reads the
    # lens's splits.
    Node("IR.Concurrency", MIXED, ("IR.Gpu", "IR.Spec.MemModel")),
)


def is_test(name: str) -> bool:
    """Module `name` is a test module: of LLVM2Lean (its validations included, its user proofs
    not), of a kit or of FVM."""
    return under(name, (TESTS, VALIDATIONS, FVM_TESTS)) and not under(name, USER_PROOF_ROOTS)


def is_validation(name: str) -> bool:
    """Module `name` is one of LLVM2Lean's validations, which only validations import."""
    return under(name, (VALIDATIONS,))


def is_own_test(name: str) -> bool:
    """Module `name` is a test or a validation of LLVM2Lean itself: not of a kit, nor FVM's."""
    return is_test(name) and kit_of(name) is None and not under(name, (FVM_TESTS,))


def top_lib_of(name: str) -> str | None:
    """The top library of module `name`, a module of the library or of its tests; else None."""
    for lib in TOP_LIBS:
        if under(name, (lib.root, lib.tests)):
            return lib.name
    return None


def kit_of(name: str) -> str | None:
    """The kit (KITS) of module `name`, a module of the kit or of its tests; else None."""
    for kit, root, tests in KITS:
        if under(name, (root, tests)):
            return kit
    return None


def side_of(name: str) -> SideLib | None:
    """The side library of module `name`, a module of the library or of its tests; else None."""
    for lib in SIDE_LIBS:
        if under(name, (lib.root, lib.tests)):
            return lib
    return None


def layer_of(name: str) -> int | None:
    """The layer of module `name`: its first matching rule, else (an umbrella over several
    layers) the highest layer of the rules below it, else None (external or unclassified)."""
    for r in RULES:
        if r.matches(name):
            return r.layer
    below = [r.layer for r in RULES if r.root.startswith(name + ".")]
    return max(below) if below else None


def is_user_proof(name: str) -> bool:
    return any(r.matches(name) for r in USER_PROOFS)


def describe(layer: int | None) -> str:
    if layer is None:
        return "outside the layers"
    return "top" if layer == TOP else f"{layer} {NAMES[layer]}"


# --- the nodes of the LLVM instance ----------------------------------------------------------


def node_of(name: str, nodes: tuple[Node, ...] = NODES) -> Node | None:
    """The node of library module `name` of the LLVM instance: its first matching row; None for a
    test, an umbrella over several nodes, and a module of no row."""
    if is_test(name):
        return None
    return next((n for n in nodes if n.rule.matches(name)), None)


def is_umbrella_of_nodes(name: str, nodes: tuple[Node, ...] = NODES) -> bool:
    """Module `name` is an umbrella over several nodes (LLVM2Lean, LLVM2Lean.IR): it matches no row
    and rows lie under it."""
    return (
        not is_test(name)
        and node_of(name, nodes) is None
        and any(n.rule.root.startswith(name + ".") for n in nodes)
    )


def reach(nodes: tuple[Node, ...] = NODES) -> dict[str, set[str]]:
    """For each row, the nodes it reaches: its row, their rows, and so on (a name of no row is
    reached, and reaches nothing)."""
    rows = {n.name: n.row for n in nodes}
    out: dict[str, set[str]] = {}
    for n in nodes:
        seen: set[str] = set()
        todo = list(n.row)
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo += rows.get(x, ())
        out.setdefault(n.name, seen)
    return out


def staged_kinds() -> dict[str, str]:
    """The staged libraries of SIDE_LIBS by name, each of kind mixed: a row may name one as it
    names a node, and a staged library holds a semantics and proofs about it (FrameWrap: the
    wrappers and the theorems about their runs)."""
    return {lib.name: MIXED for lib in SIDE_LIBS if lib.staged}


def node_import_error(
    name: str, imp: str, nodes: tuple[Node, ...], reached: dict[str, set[str]]
) -> str | None:
    """Why library module `name` of the LLVM instance may not import `imp`, a module of the LLVM
    instance that is no test or a module of a staged library, as `(what imp is) from node A,
    kind`; None if it may. A staged library is imported as a node is: when A's row reaches its
    name. An umbrella over several nodes may import every node and every staged library, and a
    module of no node is reported as unclassified, not here."""
    a = node_of(name, nodes)
    if a is None:
        return None
    lib = side_of(imp)
    b = node_of(imp, nodes)
    if lib is not None and lib.staged:
        if lib.name in reached[a.name]:
            return None
        what = f"staged library {lib.name}, {MIXED}"
    elif b is None:
        what = "an umbrella over several nodes" if is_umbrella_of_nodes(imp, nodes) else "no node"
    elif b.name == a.name or b.name in reached[a.name]:
        return None
    else:
        what = f"node {b.name}, {b.kind}"
    return f"({what}) from node {a.name}, {a.kind}"


def strong_components(graph: dict[str, set[str]]) -> list[list[str]]:
    """The strongly connected sets of two or more vertices of `graph` (Tarjan), each sorted, in
    order of their first vertex."""
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    comps: list[list[str]] = []

    def visit(v: str) -> None:
        index[v] = low[v] = len(index)
        stack.append(v)
        on_stack.add(v)
        for w in sorted(graph.get(v, ())):
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp: list[str] = []
            while True:
                w = stack.pop()
                on_stack.discard(w)
                comp.append(w)
                if w == v:
                    break
            comps.append(sorted(comp))

    for v in sorted(graph):
        if v not in index:
            visit(v)
    return sorted(c for c in comps if len(c) > 1)


def table_problems(nodes: tuple[Node, ...] = NODES) -> list[str]:
    """What is wrong with the table of nodes itself, one message each."""
    out: list[str] = []
    where = "scripts/layers.py: NODES row"
    known = {n.name: n for n in nodes}
    kinds = staged_kinds() | {n.name: n.kind for n in nodes}
    for i, n in enumerate(nodes):
        holder = next((m for m in nodes[:i] if m.rule.matches(n.rule.root)), None)
        if holder is not None:
            out.append(f"{where} {n.name} comes after row {holder.name}, which holds its modules")
        if n.kind not in KINDS:
            out.append(f"{where} {n.name}: kind {n.kind!r} is none of {', '.join(KINDS)}")
        for x in n.row:
            if x not in kinds:
                out.append(f"{where} {n.name} names {x}, which is no row and no staged library")
            elif x == n.name:
                out.append(f"{where} {n.name} names itself")
    graph = {n.name: {x for x in n.row if x in known and x != n.name} for n in nodes}
    for comp in strong_components(graph):
        out.append(f"scripts/layers.py: NODES rows {', '.join(comp)} reach each other")
    dirs: dict[str, set[str]] = {}
    for n in nodes:
        out_dirs = dirs.setdefault(n.directory, set())
        out_dirs |= {known[x].directory for x in graph[n.name]} - {n.directory}
    for comp in strong_components(dirs):
        edges = [
            f"{n.name} -> {x}"
            for n in nodes
            if n.directory in comp
            for x in sorted(graph[n.name])
            if known[x].directory in comp and known[x].directory != n.directory
        ]
        out.append(
            f"scripts/layers.py: NODES rows reach each other once merged into the directories "
            f"{', '.join(comp)}: {'; '.join(edges)}"
        )
    reached = reach(nodes)
    for n in nodes:
        if n.kind != SEM:
            continue
        bad = sorted(x for x in reached[n.name] if kinds.get(x) in (PROOF, MIXED))
        if bad:
            what = ", ".join(f"{x} ({kinds[x]})" for x in bad)
            out.append(f"{where} {n.name} ({SEM}) reaches {what}")
    return out


# --- headers ---------------------------------------------------------------------------------

# A word of the header: a name, its components (plain or `«escaped»`) joined by `.`. A component
# ends where the next character starts no `.` component, as Lean's identifiers do, so a keyword
# glued to an escaped name (`import«A».B`) and a name glued to a keyword (`import «A»import B`)
# are two words.
RE_PART = r"(?:«[^»]*»|[^\s«»./-]+)"
RE_WORD = re.compile(rf"{RE_PART}(?:\.{RE_PART})*")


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

    @property
    def in_instance(self) -> bool:
        """A library module of the LLVM instance (layer 1), held to the nodes."""
        return self.layer == LLVM and not is_test(self.name)


def scan(root: Path) -> list[Module]:
    """Every module of the package at `root` and of its NESTED packages."""
    mods: list[Module] = []
    for base in [root, *(root / d for d in NESTED)]:
        if not base.is_dir():
            continue
        for top in sorted(base.glob("*.lean")):
            files = [top, *sorted((base / top.stem).rglob("*.lean"))]
            for f in files:
                rel = f.relative_to(base).with_suffix("")
                name = ".".join(rel.parts)
                text = f.read_text(encoding="utf-8")
                mods.append(
                    Module(
                        name,
                        f.relative_to(root).as_posix(),
                        layer_of(name),
                        header_imports(text),
                    )
                )
    return mods


# --- the ratchet's allowlist ----------------------------------------------------------------

ALLOW_FILE = Path(__file__).with_name("layers-allow.txt")
ALLOW_NAME = "scripts/layers-allow.txt"


@dataclass
class Allow:
    """A row of the allowlist: an import from a module matching `importer` of one matching
    `imported` (fnmatch globs on module names), and why it is there."""

    line: int
    importer: str
    imported: str
    reason: str
    used: int = 0


def read_allow(text: str) -> tuple[list[Allow], list[str]]:
    """The rows of an allowlist's text, and one message per malformed row."""
    rows: list[Allow] = []
    errs: list[str] = []
    for k, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        body, _, reason = line.partition("#")
        fields = body.split()
        if len(fields) != 2 or not reason.strip():
            errs.append(f"{ALLOW_NAME}:{k}: want `<importer glob> <imported glob>  # <reason>`")
            continue
        rows.append(Allow(k, fields[0], fields[1], reason.strip()))
    return rows, errs


def allow_text() -> str:
    return ALLOW_FILE.read_text(encoding="utf-8") if ALLOW_FILE.exists() else ""


def check(
    mods: list[Module],
    nodes: tuple[Node, ...] = NODES,
    allow: str | None = None,
    allowed: list[str] | None = None,
) -> tuple[list[str], list[str]]:
    """(problems and violations, unclassified modules), one message each: the problems of the
    table of nodes and of the allowlist (`allow`, the text of scripts/layers-allow.txt by
    default), then the violations of the layers and of the nodes. The violations an allowlist row
    lets through go to `allowed`."""
    rows, errs = read_allow(allow_text() if allow is None else allow)
    bad, unclassified = check_layers(mods, nodes, rows, allowed)
    stale = [
        f"{ALLOW_NAME}:{a.line}: matches no violation: {a.importer} {a.imported} (delete the row)"
        for a in rows
        if not a.used
    ]
    return table_problems(nodes) + errs + stale + bad, unclassified


def check_layers(
    mods: list[Module],
    nodes: tuple[Node, ...] = NODES,
    allow: list[Allow] | None = None,
    allowed: list[str] | None = None,
) -> tuple[list[str], list[str]]:
    """(violations of the layers and of the nodes, unclassified modules), one message each. A
    violation from a library module of the LLVM instance to another that a row of `allow` matches
    goes to `allowed` instead, and counts as a use of the row."""
    bad: list[str] = []
    reached = reach(nodes)

    def flag(m: Module, imp: str, msg: str) -> None:
        if m.in_instance and under(imp, ("LLVM2Lean",)):
            rows = [
                a
                for a in allow or ()
                if fnmatch.fnmatchcase(m.name, a.importer) and fnmatch.fnmatchcase(imp, a.imported)
            ]
            for a in rows:
                a.used += 1
            if rows:
                if allowed is not None:
                    allowed.append(f"{msg}: allowed, {rows[0].reason}")
                return
        bad.append(msg)

    unclassified = [
        f"{m.path}: module {m.name} has no layer (add a rule to scripts/layers.py)"
        for m in mods
        if m.layer is None
    ] + [
        f"{m.path}: module {m.name} has no node of the LLVM instance (add a row to NODES in "
        "scripts/layers.py)"
        for m in mods
        if m.in_instance
        and node_of(m.name, nodes) is None
        and not is_umbrella_of_nodes(m.name, nodes)
    ]
    for m in mods:
        if m.layer is None:
            continue
        for line, imp in m.imports:
            where = f"{m.path}:{line} imports {imp}"
            if is_validation(imp) and not is_validation(m.name):
                bad.append(f"{where} (a validation module) from layer {describe(m.layer)}")
                continue
            if under(imp, (FVM_TESTS,)):
                bad.append(f"{where} (FVM's tests, which FVM's gate of a language refuses)")
                continue
            if m.layer == SIDE:
                why = side_import_error(m.name, imp)
                if why:
                    bad.append(f"{where} ({why}) from side library {side_of(m.name).name}")
                continue
            if under(imp, EXTERNAL):
                continue
            got = layer_of(imp)
            imp_kit = kit_of(imp)
            if imp_kit is not None and is_own_test(m.name):
                bad.append(f"{where} (kit {imp_kit}) from LLVM2Lean's tests")
                continue
            imp_side = side_of(imp)
            if imp_side is not None:
                if imp_side.staged and is_test(imp):
                    bad.append(
                        f"{where} (a test of staged library {imp_side.name}, one of FVM's tests "
                        "after its move) from outside its tests"
                    )
                elif is_test(imp) and not is_test(m.name):
                    bad.append(f"{where} (a test module) from library layer {describe(m.layer)}")
                elif m.layer != TOP and m.layer < imp_side.users:
                    bad.append(
                        f"{where} (side library {imp_side.name}, imported from layer "
                        f"{describe(imp_side.users)} up) from layer {describe(m.layer)}"
                    )
                elif imp_side.staged and m.in_instance:
                    # A node imports a staged library only when its row reaches it; no allowlist
                    # row applies.
                    why = node_import_error(m.name, imp, nodes, reached)
                    if why:
                        bad.append(f"{where} {why}")
                continue
            if m.layer == TOP:
                lib = top_lib_of(m.name)
                if lib is not None:
                    why = top_lib_import_error(lib, m.name, imp)
                    if why:
                        bad.append(f"{where} ({why}) from top library {lib}")
                elif is_user_proof(m.name) and is_test(imp):
                    bad.append(f"{where} (a test module) from the user proofs")
            elif is_test(imp) and not is_test(m.name):
                bad.append(f"{where} (a test module) from library layer {describe(m.layer)}")
            elif got is None or got > m.layer:
                flag(m, imp, f"{where} (layer {describe(got)}) from layer {describe(m.layer)}")
            elif m.in_instance and got == LLVM:
                why = node_import_error(m.name, imp, nodes, reached)
                if why:
                    flag(m, imp, f"{where} {why}")
    return bad, unclassified


def side_import_error(name: str, imp: str) -> str | None:
    """Why module `name` of a side library (or of its tests) may not import `imp`; None if it
    may."""
    lib = side_of(name)
    assert lib is not None, name
    if imp.split(".", 1)[0] in SIDE_EXTERNAL:
        return None
    if imp.split(".", 1)[0] == "Lean" and is_side_meta(lib, name):
        return None
    if under(imp, lib.base):
        return None
    imp_lib = side_of(imp)
    if imp_lib == lib and loads_lean(lib, imp) and not loads_lean(lib, name):
        meta = ", ".join(lib.meta)
        return f"which loads Lean; only {meta}, its tests and the umbrellas import it"
    if imp_lib == lib and (is_test(name) or not is_test(imp)):
        return None
    if imp_lib == lib:
        return "its tests"
    got = layer_of(imp)
    where = "outside the layers" if got is None else f"layer {describe(got)}"
    if is_test(imp):
        where += ", a test module"
    base = "".join(f", {r}" for r in lib.base)
    meta = f" (and Lean in {', '.join(lib.meta)})" if lib.meta else ""
    return f"{where}; it imports only Init, Std{base} and {lib.name}{meta}"


def is_side_meta(lib: SideLib, name: str) -> bool:
    """Module `name` of side library `lib` is under one of its meta modules, or is a test of one
    (`<tests>.X` tests `<root>.X`)."""
    tested = lib.root + name[len(lib.tests) :] if is_test(name) else name
    return under(tested, lib.meta)


def loads_lean(lib: SideLib, name: str) -> bool:
    """Module `name` of side library `lib` loads `Lean`: it is under a meta module or a test of one,
    or it is an umbrella (`<root>`, `<tests>`) of a library with meta modules, which imports
    them."""
    return is_side_meta(lib, name) or (bool(lib.meta) and name in (lib.root, lib.tests))


VERSION = re.compile(r"(\d+)\.(\d+)\.(\d+)")


def version_key(version: str) -> tuple[int, ...] | None:
    """The leading `MAJOR.MINOR.PATCH` of `version` as numbers (`0.6.0-rc1` gives (0, 6, 0));
    None without one."""
    m = VERSION.match(version)
    return tuple(map(int, m.groups())) if m else None


def side_lib_problems(libs: tuple[SideLib, ...], version: str | None) -> list[str]:
    """The problems of the rows of SIDE_LIBS: a staged row whose review point is no version
    `MAJOR.MINOR.PATCH`, a kit's row with one, and a staged row whose point the package's
    `version` has reached. The version counts by its leading `MAJOR.MINOR.PATCH`, so a
    pre-release has reached its own version (`X.Y.Z-rc1` has reached X.Y.Z):
    the review comes before the release. A staged row with no version to compare (None: none in
    lakefile.toml) or a version without that form is a problem too."""
    out: list[str] = []
    key = None if version is None else version_key(version)
    for lib in libs:
        where = f"scripts/layers.py: SIDE_LIBS {lib.name}"
        if lib.staged and not VERSION.fullmatch(lib.review):
            out.append(f"{where}: a staged library's review point is a version MAJOR.MINOR.PATCH")
        elif lib.review and not lib.staged:
            out.append(f"{where}: only a staged library has a review point")
        elif lib.staged and key is None:
            got = (
                "lakefile.toml gives the package no version"
                if version is None
                else f"the package's version {version} has no leading MAJOR.MINOR.PATCH"
            )
            out.append(f"{where}: {got} to compare with the row's review point {lib.review}")
        elif lib.staged and key >= version_key(lib.review):
            out.append(
                f"{where}: the package's version {version} has reached the row's review "
                f"point {lib.review}: move the library to FVM, or give the row a later point "
                'and its reason (CONTRIBUTING.md, "Side libraries sit beside the layers")'
            )
    return out


def package_version(root: Path) -> str | None:
    """`version` in the lakefile.toml at `root`; None without one."""
    path = root / "lakefile.toml"
    if not path.is_file():
        return None
    with path.open("rb") as fh:
        return tomllib.load(fh).get("version")


def top_lib_import_error(lib: str, name: str, imp: str) -> str | None:
    """Why module `name` of top library `lib` (or of its tests) may not import `imp`, a module
    outside `Init`, `Std`, `Lean`, FVM's modules (its tests included) and the side libraries
    (which check_layers judges); None if it may."""
    if is_test(imp) and not is_test(name):
        return "a test module"
    if layer_of(imp) == TOP and top_lib_of(imp) != lib:
        what = "a user proof" if is_user_proof(imp) else "layer top"
        own = f"{lib} and its tests" if is_test(name) else lib
        return f"{what}; of the top it imports only {own}"
    return None


def node_edges(mods: list[Module], nodes: tuple[Node, ...] = NODES) -> set[tuple[str, str]]:
    """The pairs of distinct nodes `(A, B)` such that a module of A imports one of B."""
    out: set[tuple[str, str]] = set()
    for m in mods:
        a = node_of(m.name, nodes) if m.in_instance else None
        if a is None:
            continue
        for _, imp in m.imports:
            b = node_of(imp, nodes)
            if b is not None and b.name != a.name:
                out.add((a.name, b.name))
    return out


def summary(mods: list[Module], nodes: tuple[Node, ...] = NODES) -> None:
    order = sorted(mods, key=lambda m: (m.layer or 0, is_test(m.name), m.name))
    for m in order:
        where = describe(m.layer)
        if m.in_instance:
            node = node_of(m.name, nodes)
            where = f"{NAMES[LLVM]} " + (node.name if node else "umbrella")
        print(f"{where:<20} {m.name}")
    counts: dict[str, int] = {}
    for m in order:
        counts[describe(m.layer)] = counts.get(describe(m.layer), 0) + 1
    print("modules per layer: " + ", ".join(f"{k}: {v}" for k, v in counts.items()))


def run(
    root: Path,
    show_summary: bool,
    nodes: tuple[Node, ...] = NODES,
    allow: str | None = None,
    show_allowed: bool = False,
) -> int:
    mods = scan(root)
    if not mods:
        print(f"layers: no Lean modules under {root}", file=sys.stderr)
        return 2
    if show_summary:
        summary(mods, nodes)
    allowed: list[str] = []
    bad, unclassified = check(mods, nodes, allow, allowed)
    bad = side_lib_problems(SIDE_LIBS, package_version(root)) + bad
    for line in (allowed if show_allowed else []) + unclassified + bad:
        print(line)
    nimp = sum(len(m.imports) for m in mods)
    nprob = sum(b.startswith("scripts/layers") for b in bad)
    status = "FAILED" if bad or unclassified else "ok"
    print(
        f"layers: {status} ({nprob} problems of the table of nodes or the allowlist, "
        f"{len(bad) - nprob} violations, {len(unclassified)} unclassified modules, {len(allowed)} "
        f"imports allowed by {ALLOW_NAME}; {len(mods)} modules, {nimp} imports; {len(nodes)} "
        f"nodes of the LLVM instance, {len(node_edges(mods, nodes))} edges between them)"
    )
    return 1 if bad or unclassified else 0


# --- self-test -------------------------------------------------------------------------------

# A package with the layers' shape and no violation. Paths are relative to the package root.
CLEAN = {
    # The umbrella over every node; it imports FVM's core and a library of FVM too.
    "LLVM2Lean.lean": (
        "import FVM.Core.Machine\nimport FVM.Libraries.Concurrency.Pool\nimport LLVM2Lean.IR.Sem\n"
        "import LLVM2Lean.Frontend\nimport LLVM2Lean.IR.Concurrency.Thread\n"
    ),
    # The LLVM instance, one module per node of TEST_NODES, over FVM's core and libraries. The data
    # layout has a node of its own, so the syntax may read it without the memory; so has the `ST`
    # state logic. Comments, modifiers and `all` between the header's commands.
    "LLVM2Lean/IR/Basic.lean": (
        "module\n-- a comment\n/- a /- nested -/ block\n-/\npublic import FVM.Core.Trace.Step"
        "\nmeta import all LLVM2Lean.IR.Basic.Cut -- trailing\n"
        "/-! doc: import LLVM2Lean.IR.Sem -/\n\nnamespace X\nimport LLVM2Lean.Frontend\n"
    ),
    "LLVM2Lean/IR/Basic/Cut.lean": "prelude\nimport Init.Prelude\n",
    "LLVM2Lean/IR/Memory/DataLayout.lean": "import LLVM2Lean.IR.Basic\nimport Std.Data.HashMap\n",
    "LLVM2Lean/IR/Value/Int.lean": "import LLVM2Lean.IR.Basic\nimport FVM.Core.Choice.Decoders\n",
    "LLVM2Lean/IR/Syntax/Wf.lean": (
        "import LLVM2Lean.IR.Value.Int\nimport LLVM2Lean.IR.Memory.DataLayout\n"
    ),
    "LLVM2Lean/IR/Memory/Mem.lean": "import LLVM2Lean.IR.Value.Int\nimport FVM.Core.Memory.Model\n",
    "LLVM2Lean/Frontend.lean": "import LLVM2Lean.IR.Syntax.Wf\n",
    "LLVM2Lean/Frontend/LLDef.lean": (
        "import LLVM2Lean.Frontend\nimport LLVM2Lean.IR.Syntax.Wf\nimport FVM.Libraries.Kit.Literal\n"
        "import Lean.Elab\n"
    ),
    "LLVM2Lean/IR/Sem.lean": (
        "import FVM.Core.Effects.Monad\nimport LLVM2Lean.IR.Memory.Mem\nimport LLVM2Lean.IR.Syntax.Wf\n"
    ),
    "LLVM2Lean/IR/Sound/Logic.lean": "import LLVM2Lean.IR.Sem\nimport FVM.Core.Logic.Floyd\n",
    "LLVM2Lean/IR/Logic/Run.lean": "import LLVM2Lean.IR.Sound.Logic\n",
    # A node reaches what its row's nodes reach: the semantics, through the logic.
    "LLVM2Lean/IR/Refine/Inst.lean": "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.IR.Sem\n",
    "LLVM2Lean/IR/Progress/Budget.lean": "import LLVM2Lean.IR.Sem\n",
    "LLVM2Lean/IR/Sound/Run.lean": "import LLVM2Lean.IR.Sound.Logic\n",
    # Two proof nodes over others: CallKept over Sound, the ownership logic over both logics.
    "LLVM2Lean/IR/CallKept/Local.lean": "import LLVM2Lean.IR.Sound.Run\n",
    "LLVM2Lean/IR/Own/Call.lean": "import LLVM2Lean.IR.CallKept.Local\nimport LLVM2Lean.IR.Logic.Run\n",
    "LLVM2Lean/IR/Gpu/Region.lean": "import LLVM2Lean.IR.Sem\n",
    "LLVM2Lean/IR/Concurrency/Thread.lean": (
        "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.IR.Gpu.Region\n"
        "import FVM.Libraries.Concurrency.Pool.Basic\nimport FVM.Libraries.Memory.WeakModels.RC11\n"
    ),
    # Tests are not held to the nodes: a test of the memory may use the logic. They import FVM's
    # core and libraries, and none of FVM's tests.
    "LLVM2Lean/Tests/IR/Sem/Exec.lean": (
        "import LLVM2Lean.Frontend\nimport LLVM2Lean.Tests.IR.Sem.Toy\n"
    ),
    "LLVM2Lean/Tests/IR/Sem/Toy.lean": "import LLVM2Lean.IR.Sem\nimport FVM.Core.Machine.Frame\n",
    "LLVM2Lean/Tests/IR/Memory/Model.lean": (
        "import LLVM2Lean.IR.Logic.Run\n"
        "import LLVM2Lean.Tests.IR.Sem.Toy\n"
    ),
    "LLVM2Lean/Tests/IR/Concurrency/Litmus.lean": (
        "import LLVM2Lean.IR.Concurrency.Thread\nimport FVM.Libraries.Memory.Binding\n"
    ),
    "LLVM2Lean/Tests/InterpCli.lean": "import Interp\n",
    "LLVM2Lean/Tests.lean": (
        "import LLVM2Lean.Tests.IR.Sem.Exec\n"
        "import LLVM2Lean.Tests.IR.Concurrency.Litmus\nimport LLVM2Lean.Tests.InterpCli\n"
    ),
    # The executable may import a test module of LLVM2Lean (none of FVM's).
    "Interp.lean": "import LLVM2Lean\nimport LLVM2Lean.Tests.IR.Sem.Toy\n",
    "LLVM2Lean/Tests/Bench.lean": (
        "import LLVM2Lean.Frontend.LLDef\nimport LLVM2Lean.IR.Logic.Run\nimport FVM.Core.Trace.Step\n"
    ),
    # The proof kit, a side library over FVM's core that only the top imports: it imports FVM's
    # core, its tests also the library (none of FVM's tests).
    "LLVM2Lean/ProofKit.lean": "import LLVM2Lean.ProofKit.Vc\n",
    "LLVM2Lean/ProofKit/Vc.lean": "import FVM.Core.Logic.Floyd\nimport Std.Tactic.Do\n",
    "LLVM2Lean/Tests/ProofKit.lean": "import LLVM2Lean.Tests.ProofKit.Vc\n",
    "LLVM2Lean/Tests/ProofKit/Vc.lean": (
        "import LLVM2Lean.ProofKit.Vc\n"
        "import FVM.Core.Logic.Floyd\n"
    ),
    # The LLVM proof kit, a top library: it imports LLVM2Lean, the proof kit, FVM and `Lean`; its
    # tests also the library, LLVM2Lean's tests and the proof kit's tests (none of FVM's).
    "LLVM2Lean/Kit.lean": "import LLVM2Lean.Kit.Vcgen\n",
    "LLVM2Lean/Kit/Vcgen.lean": (
        "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.ProofKit.Vc\n"
        "import FVM.Libraries.Concurrency.Pool.Basic\nimport Lean\n"
    ),
    "LLVM2Lean/Tests/Kit.lean": "import LLVM2Lean.Tests.Kit.Vcgen\n",
    "LLVM2Lean/Tests/Kit/Vcgen.lean": (
        "import LLVM2Lean.Kit.Vcgen\nimport LLVM2Lean.Tests.IR.Sem.Toy\nimport LLVM2Lean.Tests.ProofKit.Vc\n"
    ),
    # The case studies, user proofs: they import the two kits, LLVM2Lean and FVM.
    "LLVM2Lean/Tests/CaseStudies.lean": "import LLVM2Lean.Tests.CaseStudies.F1.Mid\n",
    "LLVM2Lean/Tests/CaseStudies/F1/Mid.lean": (
        "import LLVM2Lean.Kit\nimport LLVM2Lean.ProofKit.Vc\nimport LLVM2Lean.Frontend.LLDef\n"
        "import FVM.Core.Memory.ProgBare\n"
    ),
    # The validations: they run the library and may use its tests (none of FVM's).
    "LLVM2Lean/Validations.lean": "import LLVM2Lean.Validations.Value.Tab\n",
    "LLVM2Lean/Validations/Value/Tab.lean": (
        "import LLVM2Lean.IR.Value.Int\nimport LLVM2Lean.Tests.IR.Sem.Toy\n"
    ),
    # The package's version, before every review point of a staged library.
    "lakefile.toml": 'version = "0.1.0"\n',
    "scripts/pbt/lakefile.toml": "",
    "scripts/pbt/Main.lean": "import Pbt\nimport Plausible\n",
    "scripts/pbt/Pbt.lean": "import LLVM2Lean\n",
    # A fixture package: not scanned.
    "scripts/t/pkg/Foo.lean": "import Nowhere\n",
}

# Planted violations: (path, text, the expected messages' "FILE:LINE imports M" parts).
PLANTED = [
    # A validation imported by a test or by a library module; a validation importing a kit, the
    # executable or a test of FVM.
    (
        "LLVM2Lean/Tests/IR/Value/UsesVal.lean",
        "import LLVM2Lean.Validations.Value.Tab\n",
        ["1 imports LLVM2Lean.Validations.Value.Tab"],
    ),
    (
        "LLVM2Lean/IR/Value/UsesVal.lean",
        "import LLVM2Lean.Validations.Value.Tab\n",
        ["1 imports LLVM2Lean.Validations.Value.Tab"],
    ),
    (
        "LLVM2Lean/Validations/Value/UsesKit.lean",
        "import LLVM2Lean.Kit.Vcgen\nimport Interp\nimport FVM.Tests.Core.Effects.Adequacy\n",
        [
            "1 imports LLVM2Lean.Kit.Vcgen",
            "2 imports Interp",
            "3 imports FVM.Tests.Core.Effects.Adequacy",
        ],
    ),
    # The umbrella over every node importing a higher layer, the executable.
    ("LLVM2Lean.lean", "import LLVM2Lean.IR.Sem\n/- x -/ import Interp\n", ["2 imports Interp"]),
    # A library module importing a test module, an executable, or an unknown package.
    (
        "LLVM2Lean/IR/Value/Bad.lean",
        "import LLVM2Lean.Tests.IR.Sem.Toy\nimport Interp\nimport Plausible\n",
        ["1 imports LLVM2Lean.Tests.IR.Sem.Toy", "2 imports Interp", "3 imports Plausible"],
    ),
    # A library module importing a test module of FVM, of its core or of a library (FVM's core
    # and libraries are fine).
    (
        "LLVM2Lean/IR/Sem/FvmTest.lean",
        "import FVM.Core.Trace.Step\nimport FVM.Tests.Core.Effects.Adequacy\n"
        "import FVM.Libraries.Memory.WeakModels\nimport FVM.Tests.Memory.Binding.Check\n",
        ["2 imports FVM.Tests.Core.Effects.Adequacy", "4 imports FVM.Tests.Memory.Binding.Check"],
    ),
    # The LLVM instance's nodes (TEST_NODES), a node importing one its row does not reach: the
    # semantics the logic, the front end the semantics, the syntax the memory (but the data
    # layout, a node of its own, is fine), the refinement results the progress results, the logic
    # the soundness results beyond its `ST` state logic, the GPU pieces the threads, the call
    # rules the whole-state logic, and the threads (a mixed node) the progress results.
    (
        "LLVM2Lean/IR/Sem/Bad.lean",
        "import LLVM2Lean.IR.Sem\nimport LLVM2Lean.IR.Logic.Run\n",
        ["2 imports LLVM2Lean.IR.Logic.Run"],
    ),
    ("LLVM2Lean/Frontend/Bad.lean", "import LLVM2Lean.IR.Sem\n", ["1 imports LLVM2Lean.IR.Sem"]),
    # A keyword glued to an escaped name: the import is seen (a test module), and so is the later
    # one (a node the row does not reach).
    (
        "LLVM2Lean/IR/Sem/Glued.lean",
        "import«LLVM2Lean».Tests.IR.Sem.Toy\nimport LLVM2Lean.IR.Logic.Run\n",
        ["1 imports LLVM2Lean.Tests.IR.Sem.Toy", "2 imports LLVM2Lean.IR.Logic.Run"],
    ),
    (
        "LLVM2Lean/IR/Syntax/Bad.lean",
        "import LLVM2Lean.IR.Memory.DataLayout\nimport LLVM2Lean.IR.Memory.Mem\n",
        ["2 imports LLVM2Lean.IR.Memory.Mem"],
    ),
    (
        "LLVM2Lean/IR/Refine/Bad.lean",
        "import LLVM2Lean.IR.Progress.Budget\nimport LLVM2Lean.IR.Logic.Run\n",
        ["1 imports LLVM2Lean.IR.Progress.Budget"],
    ),
    (
        "LLVM2Lean/IR/Logic/Bad.lean",
        "import LLVM2Lean.IR.Sound.Logic\nimport LLVM2Lean.IR.Sound.Run\n",
        ["2 imports LLVM2Lean.IR.Sound.Run"],
    ),
    (
        "LLVM2Lean/IR/Gpu/Bad.lean",
        "import LLVM2Lean.IR.Concurrency.Thread\n",
        ["1 imports LLVM2Lean.IR.Concurrency.Thread"],
    ),
    (
        "LLVM2Lean/IR/CallKept/Bad.lean",
        "import LLVM2Lean.IR.Sound.Run\nimport LLVM2Lean.IR.Logic.Run\n",
        ["2 imports LLVM2Lean.IR.Logic.Run"],
    ),
    (
        "LLVM2Lean/IR/Concurrency/Bad.lean",
        "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.IR.Progress.Budget\n",
        ["2 imports LLVM2Lean.IR.Progress.Budget"],
    ),
    # The imports that would close a cycle of directories through a module placed apart from its
    # directory: an IR/Value module importing the data layout (IR/Memory imports IR/Value), and an
    # IR/Sound module importing the logic (IR/Logic imports IR/Sound/Logic). Their rows reach
    # neither.
    (
        "LLVM2Lean/IR/Value/Size.lean",
        "import LLVM2Lean.IR.Memory.DataLayout\n",
        ["1 imports LLVM2Lean.IR.Memory.DataLayout"],
    ),
    (
        "LLVM2Lean/IR/Sound/Lemma.lean",
        "import LLVM2Lean.IR.Sound.Logic\nimport LLVM2Lean.IR.Logic.Run\n",
        ["2 imports LLVM2Lean.IR.Logic.Run"],
    ),
    # A node importing the umbrella over every node, which hides what it reaches, and a module of
    # the LLVM instance in no node.
    ("LLVM2Lean/IR/Concurrency/All.lean", "import LLVM2Lean\n", ["1 imports LLVM2Lean"]),
    (
        "LLVM2Lean/IR/Sem/Heap.lean",
        "import LLVM2Lean.IR.Memory.Mem\nimport LLVM2Lean.IR.Heap.Access\n",
        ["2 imports LLVM2Lean.IR.Heap.Access"],
    ),
    # The user proofs importing a test module (the executable may).
    (
        "LLVM2Lean/Tests/Bench/Bad.lean",
        "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.Tests.IR.Sem.Toy\n",
        ["2 imports LLVM2Lean.Tests.IR.Sem.Toy"],
    ),
    # A test of the instance importing a test of FVM's core and the executable's tests (a test of
    # its layer is fine), and the executable.
    (
        "LLVM2Lean/Tests/IR/Sem/Bad.lean",
        "import LLVM2Lean.Tests.IR.Sem.Toy\n"
        "import FVM.Tests.Core.Machine.Toy\nimport LLVM2Lean.Tests.InterpCli\n",
        ["2 imports FVM.Tests.Core.Machine.Toy", "3 imports LLVM2Lean.Tests.InterpCli"],
    ),
    ("LLVM2Lean/Tests/IR/Sem/Interp.lean", "import Interp\n", ["1 imports Interp"]),
    # A test of the instance importing a test of a library of FVM and FVM's tests' umbrella, the
    # module FVM.Tests itself (FVM's libraries are fine).
    (
        "LLVM2Lean/Tests/IR/Concurrency/FvmTest.lean",
        "import LLVM2Lean.IR.Concurrency.Thread\nimport FVM.Libraries.Memory.Binding\n"
        "import FVM.Tests.Memory.Binding.Check\nimport FVM.Tests\n",
        ["3 imports FVM.Tests.Memory.Binding.Check", "4 imports FVM.Tests"],
    ),
    # The executable importing a test of FVM (a test of LLVM2Lean is fine).
    (
        "Interp.lean",
        "import LLVM2Lean\nimport LLVM2Lean.Tests.IR.Sem.Toy\nimport FVM.Tests.Core.Machine.Toy\n",
        ["3 imports FVM.Tests.Core.Machine.Toy"],
    ),
    # The proof kit, a side library over FVM's core that only the top imports: the LLVM instance
    # and a test of it importing it; it importing the LLVM instance, `Lean`, its tests, a test of
    # FVM's core, a library of FVM and the LLVM proof kit (FVM's core is fine); its tests
    # importing its umbrella, `Lean`, a test of the LLVM instance, the LLVM proof kit and a test of
    # FVM, of a library or of its core, the proof kit's base.
    (
        "LLVM2Lean/IR/Logic/Kit.lean",
        "import LLVM2Lean.IR.Sound.Logic\nimport LLVM2Lean.ProofKit.Vc\n",
        ["2 imports LLVM2Lean.ProofKit.Vc"],
    ),
    (
        "LLVM2Lean/Tests/IR/Sem/Kit.lean",
        "import LLVM2Lean.ProofKit.Vc\n",
        ["1 imports LLVM2Lean.ProofKit.Vc"],
    ),
    (
        "LLVM2Lean/ProofKit/Bad.lean",
        "import LLVM2Lean.ProofKit.Vc\nimport LLVM2Lean.IR.Sem\n"
        "import Lean\nimport LLVM2Lean.Tests.ProofKit.Vc\n"
        "import FVM.Tests.Core.Logic.S\nimport FVM.Libraries.Concurrency.Pool.Basic\n"
        "import LLVM2Lean.Kit\nimport FVM.Core.Trace.Step\n",
        [
            "2 imports LLVM2Lean.IR.Sem",
            "3 imports Lean",
            "4 imports LLVM2Lean.Tests.ProofKit.Vc",
            "5 imports FVM.Tests.Core.Logic.S",
            "6 imports FVM.Libraries.Concurrency.Pool.Basic",
            "7 imports LLVM2Lean.Kit",
        ],
    ),
    (
        "LLVM2Lean/Tests/ProofKit/Bad.lean",
        "import LLVM2Lean.ProofKit\nimport Lean.Elab\n"
        "import LLVM2Lean.Tests.IR.Sem.Toy\nimport LLVM2Lean.Kit.Vcgen\n"
        "import FVM.Tests.Memory.Binding.Check\nimport FVM.Tests.Core.Logic.S\n",
        # The umbrella `ProofKit` imports the meta module `LLVM2Lean.ProofKit.Eval.Diag`, so it loads `Lean`:
        # a test of another module may not import it.
        [
            "1 imports LLVM2Lean.ProofKit",
            "2 imports Lean.Elab",
            "3 imports LLVM2Lean.Tests.IR.Sem.Toy",
            "4 imports LLVM2Lean.Kit.Vcgen",
            "5 imports FVM.Tests.Memory.Binding.Check",
            "6 imports FVM.Tests.Core.Logic.S",
        ],
    ),
    # The LLVM proof kit, a top library: the LLVM instance, a test of it and LLVM2Lean's tests at
    # the top (the executable's) importing it or its tests (or the proof kit); it importing a
    # test module of LLVM2Lean or of FVM, its own tests, the proof kit's tests, a user proof and the
    # executable; its tests importing a test of FVM, a user proof and the executable's tests; the
    # user proofs importing its tests, the proof kit's or FVM's.
    (
        "LLVM2Lean/IR/Logic/UseKit.lean",
        "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.Kit.Vcgen\n",
        ["2 imports LLVM2Lean.Kit.Vcgen"],
    ),
    (
        "LLVM2Lean/Tests/IR/Sem/UseKit.lean",
        "import LLVM2Lean.Kit\nimport LLVM2Lean.Tests.Kit.Vcgen\n",
        ["1 imports LLVM2Lean.Kit", "2 imports LLVM2Lean.Tests.Kit.Vcgen"],
    ),
    (
        "LLVM2Lean/Tests/InterpCli/Kit.lean",
        "import Interp\nimport LLVM2Lean.ProofKit.Vc\nimport LLVM2Lean.Kit\nimport LLVM2Lean.Tests.Kit\n",
        ["2 imports LLVM2Lean.ProofKit.Vc", "3 imports LLVM2Lean.Kit", "4 imports LLVM2Lean.Tests.Kit"],
    ),
    (
        "LLVM2Lean/Kit/Bad.lean",
        "import LLVM2Lean.Kit.Vcgen\nimport LLVM2Lean.Tests.IR.Sem.Toy\nimport LLVM2Lean.Tests.Kit.Vcgen\n"
        "import LLVM2Lean.Tests.ProofKit.Vc\nimport LLVM2Lean.Tests.CaseStudies.F1.Mid\n"
        "import LLVM2Lean.Tests.Bench\nimport Interp\n"
        "import FVM.Tests.Core.Effects.Adequacy\n",
        [
            "2 imports LLVM2Lean.Tests.IR.Sem.Toy",
            "3 imports LLVM2Lean.Tests.Kit.Vcgen",
            "4 imports LLVM2Lean.Tests.ProofKit.Vc",
            "5 imports LLVM2Lean.Tests.CaseStudies.F1.Mid",
            "6 imports LLVM2Lean.Tests.Bench",
            "7 imports Interp",
            "8 imports FVM.Tests.Core.Effects.Adequacy",
        ],
    ),
    (
        "LLVM2Lean/Tests/Kit/Bad.lean",
        "import LLVM2Lean.Kit\nimport FVM.Tests.Core.Logic.S\nimport LLVM2Lean.Tests.CaseStudies\n"
        "import LLVM2Lean.Tests.InterpCli\n",
        [
            "2 imports FVM.Tests.Core.Logic.S",
            "3 imports LLVM2Lean.Tests.CaseStudies",
            "4 imports LLVM2Lean.Tests.InterpCli",
        ],
    ),
    (
        "LLVM2Lean/Tests/CaseStudies/Bad.lean",
        "import LLVM2Lean.Kit\nimport LLVM2Lean.Tests.Kit.Vcgen\nimport LLVM2Lean.Tests.ProofKit.Vc\n"
        "import FVM.Tests.Core.Logic.S\n",
        [
            "2 imports LLVM2Lean.Tests.Kit.Vcgen",
            "3 imports LLVM2Lean.Tests.ProofKit.Vc",
            "4 imports FVM.Tests.Core.Logic.S",
        ],
    ),
]

# The allowlist on a planted package: (its text, the planted file and text, the problems and
# violations left, "FILE:LINE imports M" parts or the allowlist's messages, and how many imports
# the rows let through).
ALLOW_CASES = [
    # Each node violation matched by a row, one of them by a glob.
    (
        "# a comment\n\n"
        "LLVM2Lean.IR.Sem.Bad LLVM2Lean.IR.Logic.Run  # why\n"
        "LLVM2Lean.IR.Sem.* LLVM2Lean.IR.Progress.*  # why\n",
        "LLVM2Lean/IR/Sem/Bad.lean",
        "import LLVM2Lean.IR.Logic.Run\nimport LLVM2Lean.IR.Progress.Budget\n",
        [],
        2,
    ),
    # A row matching nothing, a row with no reason and a row of three fields; the violation is
    # left.
    (
        "LLVM2Lean.IR.Sem.Bad LLVM2Lean.IR.Sound.Run  # why\n"
        "LLVM2Lean.IR.Sem.Bad LLVM2Lean.IR.Logic.Run\n"
        "a b c  # why\n",
        "LLVM2Lean/IR/Sem/Bad.lean",
        "import LLVM2Lean.IR.Logic.Run\n",
        [
            "scripts/layers-allow.txt:2: want `<importer glob> <imported glob>  # <reason>`",
            "scripts/layers-allow.txt:3: want `<importer glob> <imported glob>  # <reason>`",
            "scripts/layers-allow.txt:1: matches no violation: "
            "LLVM2Lean.IR.Sem.Bad LLVM2Lean.IR.Sound.Run (delete the row)",
            "LLVM2Lean/IR/Sem/Bad.lean:1 imports LLVM2Lean.IR.Logic.Run",
        ],
        0,
    ),
    # A node importing the umbrella over every node, allowed.
    (
        "LLVM2Lean.IR.Concurrency.All LLVM2Lean  # why\n",
        "LLVM2Lean/IR/Concurrency/All.lean",
        "import LLVM2Lean\n",
        [],
        1,
    ),
    # Outside the instance's library no row applies, at either end: the violations are left, the
    # rows stale. The importer: the proof kit importing the instance.
    (
        "LLVM2Lean.ProofKit.Bad LLVM2Lean.IR.Sem  # why\nLLVM2Lean.ProofKit.* LLVM2Lean.*  # why\n",
        "LLVM2Lean/ProofKit/Bad.lean",
        "import LLVM2Lean.ProofKit.Vc\nimport LLVM2Lean.IR.Sem\n",
        [
            "scripts/layers-allow.txt:1: matches no violation: "
            "LLVM2Lean.ProofKit.Bad LLVM2Lean.IR.Sem (delete the row)",
            "scripts/layers-allow.txt:2: matches no violation: "
            "LLVM2Lean.ProofKit.* LLVM2Lean.* (delete the row)",
            "LLVM2Lean/ProofKit/Bad.lean:2 imports LLVM2Lean.IR.Sem",
        ],
        0,
    ),
    # The imported: a test module of LLVM2Lean and of FVM, and the executable.
    (
        "LLVM2Lean.IR.Value.Bad LLVM2Lean.Tests.IR.Sem.Toy  # why\n"
        "LLVM2Lean.IR.* FVM.Tests.*  # why\n"
        "LLVM2Lean.* Interp  # why\n",
        "LLVM2Lean/IR/Value/Bad.lean",
        "import LLVM2Lean.IR.Basic\nimport LLVM2Lean.Tests.IR.Sem.Toy\nimport FVM.Tests.Core.Logic.S\n"
        "import Interp\n",
        [
            "scripts/layers-allow.txt:1: matches no violation: "
            "LLVM2Lean.IR.Value.Bad LLVM2Lean.Tests.IR.Sem.Toy (delete the row)",
            "scripts/layers-allow.txt:2: matches no violation: "
            "LLVM2Lean.IR.* FVM.Tests.* (delete the row)",
            "scripts/layers-allow.txt:3: matches no violation: LLVM2Lean.* Interp (delete the row)",
            "LLVM2Lean/IR/Value/Bad.lean:2 imports LLVM2Lean.Tests.IR.Sem.Toy",
            "LLVM2Lean/IR/Value/Bad.lean:3 imports FVM.Tests.Core.Logic.S",
            "LLVM2Lean/IR/Value/Bad.lean:4 imports Interp",
        ],
        0,
    ),
]

# Expected layers of names, umbrellas included.
LAYER_CASES = [
    ("LLVM2Lean.IR.Sem", LLVM),
    ("LLVM2Lean.IR.Memory.Mem", LLVM),
    ("LLVM2Lean.IR", LLVM),
    ("LLVM2Lean.IRX", None),
    ("LLVM2Lean.Frontend.Elab", LLVM),
    ("LLVM2Lean", LLVM),
    ("LLVM2LeanX", None),
    ("LLVM2Lean.Tests.IR.Sem.Toy", LLVM),
    ("LLVM2Lean.Tests.Frontend.Common", LLVM),
    ("LLVM2Lean.Tests.InterpCli.Oracle", TOP),
    ("LLVM2Lean.Tests", TOP),
    ("Main", TOP),
    ("MainBench", TOP),
    ("Mainly.X", TOP),
    ("Interp", TOP),
    ("Pbt.Exec", TOP),
    ("Std.Data", None),
    # FVM is outside the layers, its tests too.
    ("FVM.Core.Trace.Step", None),
    ("FVM.Libraries.Concurrency.Pool", None),
    ("FVM.Tests.Core.Effects.Adequacy", None),
    ("LLVM2Lean.ProofKit", SIDE),
    ("LLVM2Lean.ProofKit.Vc.Named", SIDE),
    ("LLVM2Lean.Tests.ProofKit", SIDE),
    ("LLVM2Lean.Tests.ProofKit.Vc", SIDE),
    ("LLVM2Lean.ProofKitX", None),
    ("LLVM2Lean.Kit", TOP),
    ("LLVM2Lean.Kit.Mem.Bounds", TOP),
    ("LLVM2Lean.Tests.Kit", TOP),
    ("LLVM2Lean.Tests.Kit.Mem", TOP),
    ("LLVM2Lean.KitX", None),
    ("LLVM2Lean.Tests.CaseStudies", TOP),
    ("LLVM2Lean.Tests.CaseStudies.F1.Midpoint", TOP),
    ("LLVM2Lean.Tests.Bench", TOP),
    ("LLVM2Lean.Validations", LLVM),
    ("LLVM2Lean.Validations.Value.Llubi.Part0", LLVM),
]

# Expected kinds of names: (name, is_test, its top library, its kit).
KIND_CASES = [
    ("LLVM2Lean.Kit.Vcgen", False, "LLVMKit", "LLVMKit"),
    ("LLVM2Lean.Tests.Kit.Vcgen", True, "LLVMKit", "LLVMKit"),
    ("LLVM2Lean.KitX", False, None, None),
    ("LLVM2Lean.ProofKit.Vc", False, None, "ProofKit"),
    ("LLVM2Lean.Tests.ProofKit", True, None, "ProofKit"),
    ("LLVM2Lean.Tests.CaseStudies.F1.Midpoint", False, None, None),
    ("LLVM2Lean.Tests.Bench.B2.Sum", False, None, None),
    ("LLVM2Lean.Tests.IR.Sem", True, None, None),
    ("LLVM2Lean.Validations.Value.Llubi", True, None, None),
    ("FVM.Tests.Core.Effects.Adequacy", True, None, None),
    ("FVM.Tests", True, None, None),
    ("FVM.TestsX", False, None, None),
    ("FVM.Core.Trace.Step", False, None, None),
]

# A table of nodes for the fixtures, of the real table's shape: the self-test checks the mechanism
# on it, so the real rows can change without touching the fixtures (`table_problems` checks them
# at every run).
TEST_NODES = (
    Node("IR.Memory.DataLayout", SEM, ("IR.Basic",)),
    Node("IR.Sound.Logic", PROOF, ("IR.Sem",)),
    Node("IR.Basic", SEM),
    Node("IR.Value", SEM, ("IR.Basic",)),
    Node("IR.Memory", SEM, ("IR.Memory.DataLayout", "IR.Value")),
    Node("IR.Syntax", SEM, ("IR.Memory.DataLayout", "IR.Value")),
    Node("Frontend", SEM, ("IR.Syntax",)),
    Node("IR.Sem", SEM, ("IR.Memory", "IR.Syntax")),
    Node("IR.Gpu", SEM, ("IR.Sem",)),
    Node("IR.Progress", PROOF, ("IR.Sem",)),
    Node("IR.Sound", PROOF, ("IR.Sound.Logic",)),
    Node("IR.Logic", PROOF, ("IR.Sound.Logic",)),
    Node("IR.Refine", PROOF, ("IR.Logic",)),
    Node("IR.CallKept", PROOF, ("IR.Sound",)),
    Node("IR.Own", PROOF, ("IR.Logic", "IR.CallKept")),
    Node("IR.Concurrency", MIXED, ("IR.Gpu", "IR.Logic")),
)


def with_rows(nodes: tuple[Node, ...], *changed: Node) -> tuple[Node, ...]:
    """`nodes` with the rows of `changed` in place of the rows of the same name, the others
    appended."""
    by_name = {n.name: n for n in changed}
    out = tuple(by_name.pop(n.name, n) for n in nodes)
    return out + tuple(by_name.values())


# Bad tables, each with its problems.
TABLE_CASES = [
    (
        "a name of no row",
        with_rows(TEST_NODES, Node("IR.Gpu", SEM, ("IR.Sem", "IR.Gpux"))),
        [
            "scripts/layers.py: NODES row IR.Gpu names IR.Gpux, which is no row and no staged "
            "library"
        ],
    ),
    (
        "a name of a kit, which no node imports",
        with_rows(TEST_NODES, Node("IR.Concurrency", MIXED, ("IR.Gpu", "IR.Logic", "ProofKit"))),
        [
            "scripts/layers.py: NODES row IR.Concurrency names ProofKit, which is no row and no "
            "staged library"
        ],
    ),
    (
        "a semantics row naming a staged library, of kind mixed",
        with_rows(TEST_NODES, Node("IR.Gpu", SEM, ("IR.Sem", "FrameWrap"))),
        ["scripts/layers.py: NODES row IR.Gpu (semantics) reaches FrameWrap (mixed)"],
    ),
    (
        "a row naming itself",
        with_rows(TEST_NODES, Node("IR.Gpu", SEM, ("IR.Sem", "IR.Gpu"))),
        ["scripts/layers.py: NODES row IR.Gpu names itself"],
    ),
    (
        "a kind of none",
        with_rows(TEST_NODES, Node("IR.Basic", "sem")),
        ["scripts/layers.py: NODES row IR.Basic: kind 'sem' is none of semantics, proof, mixed"],
    ),
    (
        "a row after the row holding its modules",
        (*TEST_NODES[:1], *TEST_NODES[2:], TEST_NODES[1]),
        [
            "scripts/layers.py: NODES row IR.Sound.Logic comes after row IR.Sound, which holds "
            "its modules"
        ],
    ),
    (
        "a cycle inside a directory",
        with_rows(TEST_NODES, Node("IR.Memory.DataLayout", SEM, ("IR.Basic", "IR.Memory"))),
        ["scripts/layers.py: NODES rows IR.Memory, IR.Memory.DataLayout reach each other"],
    ),
    (
        "a cycle between directories",
        with_rows(TEST_NODES, Node("IR.Sem", SEM, ("IR.Memory", "IR.Syntax", "IR.Gpu"))),
        [
            "scripts/layers.py: NODES rows IR.Gpu, IR.Sem reach each other",
            "scripts/layers.py: NODES rows reach each other once merged into the directories "
            "IR.Gpu, IR.Sem: IR.Sem -> IR.Gpu; IR.Gpu -> IR.Sem",
        ],
    ),
    (
        "a cycle of directories only",
        with_rows(TEST_NODES, Node("IR.Value", SEM, ("IR.Basic", "IR.Memory.DataLayout"))),
        [
            "scripts/layers.py: NODES rows reach each other once merged into the directories "
            "IR.Memory, IR.Value: IR.Value -> IR.Memory.DataLayout; IR.Memory -> IR.Value"
        ],
    ),
    (
        "a semantics row reaching a proof row and a mixed row",
        with_rows(
            TEST_NODES,
            Node("IR.Gpu", SEM, ("IR.Sem", "IR.Progress", "IR.Extra")),
            Node("IR.Extra", MIXED, ("IR.Sem",)),
        ),
        [
            "scripts/layers.py: NODES row IR.Gpu (semantics) reaches IR.Extra (mixed), "
            "IR.Progress (proof)"
        ],
    ),
]

# Expected nodes of names in the real table, and whether a name is an umbrella over several.
NODE_CASES = [
    ("LLVM2Lean.IR.Basic", "IR.Basic", False),
    ("LLVM2Lean.IR.Memory.DataLayout", "IR.Memory.DataLayout", False),
    ("LLVM2Lean.IR.Memory.DataLayoutX", "IR.Memory", False),
    ("LLVM2Lean.IR.Memory", "IR.Memory", False),
    ("LLVM2Lean.IR.Sound.Logic", "IR.Sound.Logic", False),
    ("LLVM2Lean.IR.Sound.Run", "IR.Sound", False),
    ("LLVM2Lean.IR.Spec.MemModel.Lens", "IR.Spec.MemModel", False),
    ("LLVM2Lean.IR.Spec.Run", "IR.Spec", False),
    ("LLVM2Lean.IR.Own.Call", "IR.Own", False),
    ("LLVM2Lean.Frontend.LLDef", "Frontend", False),
    ("LLVM2Lean.IR.Concurrency.Bind.Whole", "IR.Concurrency", False),
    ("LLVM2Lean", None, True),
    ("LLVM2Lean.IR", None, True),
    ("LLVM2Lean.IR.Heap.Access", None, False),
    ("LLVM2Lean.IRX", None, False),
    ("LLVM2Lean.Tests.IR.Sem.Exec", None, False),
]

# Imports between modules of the real table's nodes, and whether the table allows them.
REAL_EDGES = [
    # The call rules over the `ST` results: siblings under the sub-layers.
    ("LLVM2Lean.IR.CallKept.Local", "LLVM2Lean.IR.Sound.Mem", True),
    # The ownership logic over the call rules and the program logic's library.
    ("LLVM2Lean.IR.Own.Call", "LLVM2Lean.IR.CallKept.Local", True),
    ("LLVM2Lean.IR.Own.Call", "LLVM2Lean.IR.Spec.Run", True),
    ("LLVM2Lean.IR.Concurrency.Shared", "LLVM2Lean.IR.Spec.MemModel.Split", True),
    ("LLVM2Lean.Frontend.Elab", "LLVM2Lean.IR.Memory.DataLayout", True),
    ("LLVM2Lean.IR.Refine.Inst", "LLVM2Lean.IR.Sem.Exec", True),
    # The lens below the program logic's library, which may not reach it.
    ("LLVM2Lean.IR.Spec.MemModel.Lens", "LLVM2Lean.IR.Spec.Run", False),
    ("LLVM2Lean.IR.Concurrency.Thread", "LLVM2Lean.IR.Sound.Mem", False),
    ("LLVM2Lean.IR.Gpu.Region", "LLVM2Lean.IR.Progress.Budget", False),
    ("LLVM2Lean.Frontend.Elab", "LLVM2Lean.IR.Memory.Mem", False),
    # The staged library FrameWrap, which only IR.Sjlj's row names: not the semantics, the front
    # end or a proof node.
    ("LLVM2Lean.IR.Sjlj.Progress", "LLVM2Lean.FrameWrap.StepConj", True),
    ("LLVM2Lean.IR.Sjlj.Prim", "LLVM2Lean.FrameWrap.JumpRecs", True),
    ("LLVM2Lean.IR.Sem.Env", "LLVM2Lean.FrameWrap.StepConj", False),
    ("LLVM2Lean.Frontend.Lexer", "LLVM2Lean.FrameWrap.Jump", False),
    ("LLVM2Lean.IR.Progress.Budget", "LLVM2Lean.FrameWrap", False),
]

# Modules of the real instance importing FrameWrap, checked with the real table: (path, header,
# the expected violations). IR.Sjlj's row names it; the semantics may not import it.
REAL_STAGED = [
    ("LLVM2Lean/IR/Sjlj/Progress.lean", "import LLVM2Lean.FrameWrap.StepConj\n", []),
    (
        "LLVM2Lean/IR/Sem/Env.lean",
        "import LLVM2Lean.IR.Memory\nimport LLVM2Lean.FrameWrap.StepConj\n",
        [
            "LLVM2Lean/IR/Sem/Env.lean:2 imports LLVM2Lean.FrameWrap.StepConj (staged library "
            "FrameWrap, mixed) from node IR.Sem, semantics"
        ],
    ),
    # The instance's tests are not held to the nodes.
    ("LLVM2Lean/Tests/IR/Sem/Env.lean", "import LLVM2Lean.FrameWrap.StepConj\n", []),
]


def write_tree(root: Path, files: dict[str, str]) -> None:
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")


# A staged library for the self-test: `Wrap` over FVM's core, imported by the instance, with a
# review point.
STAGED_TEST = (
    SideLib("Wrap", "LLVM2Lean.Wrap", TESTS + ".Wrap", LLVM, base=("FVM.Core",), staged=True,
            review="0.5.0"),
)
# The fixtures' table with a mixed row naming `Wrap`, as IR.Sjlj's names FrameWrap.
STAGED_NODES = with_rows(TEST_NODES, Node("IR.Sjlj", MIXED, ("IR.Refine", "IR.Progress", "Wrap")))
# Its modules, its tests (a toy instance of their own, not FVM's), and the node whose row names it
# and the instance's tests importing it: no violation.
STAGED_CLEAN = {
    "LLVM2Lean/Wrap.lean": "import LLVM2Lean.Wrap.Entry\nimport LLVM2Lean.Wrap.Jump\n",
    "LLVM2Lean/Wrap/Entry.lean": "import FVM.Core.Machine\nimport Std.Data.HashMap\n",
    "LLVM2Lean/Wrap/Jump.lean": "import LLVM2Lean.Wrap.Entry\nimport FVM.Core.Choice.Congruence\n",
    "LLVM2Lean/Tests/Wrap.lean": "import LLVM2Lean.Tests.Wrap.Entry\n",
    "LLVM2Lean/Tests/Wrap/Toy.lean": "import FVM.Core.Effects.Adequacy\n",
    "LLVM2Lean/Tests/Wrap/Entry.lean": "import LLVM2Lean.Wrap.Entry\nimport LLVM2Lean.Tests.Wrap.Toy\n",
    "LLVM2Lean/IR/Sjlj/Jump.lean": (
        "import LLVM2Lean.IR.Refine.Inst\nimport LLVM2Lean.IR.Progress.Budget\n"
        "import LLVM2Lean.Wrap.Jump\n"
    ),
    "LLVM2Lean/Tests/IR/Sjlj/Jump.lean": "import LLVM2Lean.IR.Sjlj.Jump\nimport LLVM2Lean.Wrap\n",
    "LLVM2Lean/Tests/IR/Sem/Jump.lean": "import LLVM2Lean.IR.Sem\nimport LLVM2Lean.Wrap.Jump\n",
}
# Each alone: exactly its violations, with their lines.
STAGED_PLANTED = [
    # The nodes whose rows do not reach it importing it: the semantics, the front end, a proof
    # node.
    (
        "LLVM2Lean/IR/Sem/UsesWrap.lean",
        "import LLVM2Lean.IR.Sem\nimport LLVM2Lean.Wrap.Jump\n",
        ["2 imports LLVM2Lean.Wrap.Jump"],
    ),
    (
        "LLVM2Lean/Frontend/UsesWrap.lean",
        "import LLVM2Lean.Wrap.Entry\n",
        ["1 imports LLVM2Lean.Wrap.Entry"],
    ),
    (
        "LLVM2Lean/IR/Progress/UsesWrap.lean",
        "import LLVM2Lean.IR.Sem\nimport LLVM2Lean.Wrap\n",
        ["2 imports LLVM2Lean.Wrap"],
    ),
    # The staged library importing the instance, ProofKit, LLVMKit, `Lean`, a library of FVM, a
    # test of FVM, its own tests; FVM's core is its base.
    (
        "LLVM2Lean/Wrap/Bad.lean",
        "import LLVM2Lean.IR.Sem\nimport LLVM2Lean.ProofKit.Vc\nimport LLVM2Lean.Kit\n"
        "import Lean\nimport FVM.Libraries.Concurrency.Pool.Basic\n"
        "import FVM.Tests.Core.Machine.Toy\nimport LLVM2Lean.Tests.Wrap.Toy\n"
        "import FVM.Core.Trace.Step\n",
        [
            "1 imports LLVM2Lean.IR.Sem",
            "2 imports LLVM2Lean.ProofKit.Vc",
            "3 imports LLVM2Lean.Kit",
            "4 imports Lean",
            "5 imports FVM.Libraries.Concurrency.Pool.Basic",
            "6 imports FVM.Tests.Core.Machine.Toy",
            "7 imports LLVM2Lean.Tests.Wrap.Toy",
        ],
    ),
    # Its tests importing the instance, a test of the instance, a test of FVM.
    (
        "LLVM2Lean/Tests/Wrap/Bad.lean",
        "import LLVM2Lean.Wrap\nimport LLVM2Lean.IR.Sem\nimport LLVM2Lean.Tests.IR.Sem.Jump\n"
        "import FVM.Tests.Core.Machine.Toy\n",
        [
            "2 imports LLVM2Lean.IR.Sem",
            "3 imports LLVM2Lean.Tests.IR.Sem.Jump",
            "4 imports FVM.Tests.Core.Machine.Toy",
        ],
    ),
    # Its tests are closed: the instance, LLVM2Lean's tests and LLVMKit's tests import none.
    (
        "LLVM2Lean/IR/Sjlj/WrapTest.lean",
        "import LLVM2Lean.Wrap.Entry\nimport LLVM2Lean.Tests.Wrap.Toy\n",
        ["2 imports LLVM2Lean.Tests.Wrap.Toy"],
    ),
    (
        "LLVM2Lean/Tests/IR/Sem/WrapToy.lean",
        "import LLVM2Lean.Wrap.Entry\nimport LLVM2Lean.Tests.Wrap.Toy\n",
        ["2 imports LLVM2Lean.Tests.Wrap.Toy"],
    ),
    (
        "LLVM2Lean/Tests/Kit/WrapToy.lean",
        "import LLVM2Lean.Kit\nimport LLVM2Lean.Tests.Wrap.Entry\n",
        ["2 imports LLVM2Lean.Tests.Wrap.Entry"],
    ),
    # ProofKit, a kit, importing it.
    (
        "LLVM2Lean/ProofKit/UsesWrap.lean",
        "import LLVM2Lean.ProofKit.Vc\nimport LLVM2Lean.Wrap.Entry\n",
        ["2 imports LLVM2Lean.Wrap.Entry"],
    ),
]


@contextlib.contextmanager
def staged_rows(rows: tuple[SideLib, ...]):
    """Run with `rows` added to SIDE_LIBS, and the tables derived from it rebuilt."""
    global SIDE_LIBS, KITS, SIDE_RULES, RULES
    saved = SIDE_LIBS, KITS, SIDE_RULES, RULES
    SIDE_LIBS = saved[0] + rows
    KITS = kits(SIDE_LIBS)
    SIDE_RULES = tuple(Rule(root, SIDE) for lib in SIDE_LIBS for root in (lib.root, lib.tests))
    RULES = LIB_RULES + TOP_RULES + TEST_RULES + SIDE_RULES + UMBRELLA_RULES
    try:
        yield
    finally:
        SIDE_LIBS, KITS, SIDE_RULES, RULES = saved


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
    for name, want_test, want_top, want_kit in KIND_CASES:
        expect(f"is_test({name})", is_test(name), want_test)
        expect(f"top_lib_of({name})", top_lib_of(name), want_top)
        expect(f"kit_of({name})", kit_of(name), want_kit)
    # The nodes: the real table's rows and reach, the checks of a table on bad ones.
    expect("the real table's problems", table_problems(NODES), [])
    expect("the fixtures' table's problems", table_problems(TEST_NODES), [])
    for name, want, want_umbrella in NODE_CASES:
        node = node_of(name)
        expect(f"node_of({name})", node.name if node else None, want)
        expect(f"is_umbrella_of_nodes({name})", is_umbrella_of_nodes(name), want_umbrella)
    reached = reach(NODES)
    for name, imp, want in REAL_EDGES:
        got = node_import_error(name, imp, NODES, reached) is None
        expect(f"{name} may import {imp}", got, want)
    for path, text, want in REAL_STAGED:
        name = path.removesuffix(".lean").replace("/", ".")
        mod = Module(name, path, layer_of(name), header_imports(text))
        expect(f"the real table: {path}", check_layers([mod], NODES, []), (want, []))
    expect(
        "the semantics reaches no proof",
        sorted(x for x in reached["IR.Sem"] if node_of("LLVM2Lean." + x).kind != SEM),
        [],
    )
    expect(
        "the call rules' reach",
        sorted(reached["IR.CallKept"]),
        sorted(
            (
                "IR.Basic IR.Memory IR.Memory.DataLayout IR.Ops IR.Outcome "
                "IR.Sem IR.Sound IR.Sound.Logic IR.Spec.MemModel IR.Syntax IR.Target IR.Value"
            ).split()
        ),
    )
    for what, nodes, want in TABLE_CASES:
        expect(f"table: {what}", table_problems(nodes), want)
    expect("the real allowlist's rows", read_allow(allow_text())[1], [])
    expect(
        "header",
        header_imports(CLEAN["LLVM2Lean/IR/Basic.lean"]),
        [(5, "FVM.Core.Trace.Step"), (6, "LLVM2Lean.IR.Basic.Cut")],
    )
    expect("header «»", header_imports("import «A».B\nimport C\ndef x"), [(1, "A.B"), (2, "C")])
    # A keyword glued to an escaped name, and a name glued to a keyword: the words end where
    # Lean's identifiers end, so the glued import is seen, and so are the later ones.
    expect(
        "header, glued",
        header_imports(
            "import«LLVM2Lean».Tests.Frontend\nimport C\npublic import «D»import E\n"
            "import all«F».G\nimport H--c\ndef x"
        ),
        [(1, "LLVM2Lean.Tests.Frontend"), (2, "C"), (3, "D"), (3, "E"), (4, "F.G"), (5, "H")],
    )

    with tempfile.TemporaryDirectory() as tmp:
        clean = Path(tmp) / "clean"
        write_tree(clean, CLEAN)
        mods = scan(clean)
        expect("clean: violations", check(mods, TEST_NODES, ""), ([], []))
        expect("clean: fixture package not scanned", "Foo" in {m.name for m in mods}, False)
        expect("clean: pbt scanned", "Pbt" in {m.name for m in mods}, True)
        expect("clean: exit", run_quiet(clean), 0)
        # A problem of the table fails the run.
        expect("clean, a bad table: exit", run_quiet(clean, TABLE_CASES[0][1]), 1)

        # Each planted file alone: exactly its violations, with their lines.
        for i, (rel, text, want) in enumerate(PLANTED):
            root = Path(tmp) / f"bad{i}"
            write_tree(root, CLEAN | {rel: text})
            mods = scan(root)
            bad, unclassified = check(mods, TEST_NODES, "")
            got = sorted(b.split(" (")[0] for b in bad)
            expect(f"planted {rel}", got, sorted(f"{rel}:{w}" for w in want))
            expect(f"planted {rel}: unclassified", unclassified, [])
            expect(f"planted {rel}: exit", run_quiet(root), 1)

        # A message names both layers, or both nodes with their kinds; an import of FVM's tests has
        # one message, from a library module as from a test.
        for what, rel, want in (
            (
                "message",
                "LLVM2Lean.lean",
                ["LLVM2Lean.lean:2 imports Interp (layer top) from layer 1 LLVM"],
            ),
            (
                "node message",
                "LLVM2Lean/IR/Sem/Bad.lean",
                [
                    "LLVM2Lean/IR/Sem/Bad.lean:2 imports LLVM2Lean.IR.Logic.Run (node IR.Logic, proof) "
                    "from node IR.Sem, semantics"
                ],
            ),
            (
                "FVM's tests message",
                "LLVM2Lean/IR/Sem/FvmTest.lean",
                [
                    "LLVM2Lean/IR/Sem/FvmTest.lean:2 imports FVM.Tests.Core.Effects.Adequacy "
                    "(FVM's tests, which FVM's gate of a language refuses)",
                    "LLVM2Lean/IR/Sem/FvmTest.lean:4 imports FVM.Tests.Memory.Binding.Check (FVM's "
                    "tests, which FVM's gate of a language refuses)",
                ],
            ),
            (
                "FVM's tests message, from a test",
                "LLVM2Lean/Tests/IR/Concurrency/FvmTest.lean",
                [
                    "LLVM2Lean/Tests/IR/Concurrency/FvmTest.lean:3 imports "
                    "FVM.Tests.Memory.Binding.Check (FVM's tests, which FVM's gate of a language "
                    "refuses)",
                    "LLVM2Lean/Tests/IR/Concurrency/FvmTest.lean:4 imports FVM.Tests (FVM's tests, "
                    "which FVM's gate of a language refuses)",
                ],
            ),
        ):
            i = next(i for i, (r, _, _) in enumerate(PLANTED) if r == rel)
            bad, _ = check(scan(Path(tmp) / f"bad{i}"), TEST_NODES, "")
            expect(what, bad, want)

        # A module with no layer fails the run.
        root = Path(tmp) / "unclassified"
        write_tree(root, CLEAN | {"Extra.lean": "import LLVM2Lean\n"})
        expect(
            "unclassified",
            check(scan(root), TEST_NODES, "")[1],
            ["Extra.lean: module Extra has no layer (add a rule to scripts/layers.py)"],
        )
        expect("unclassified: exit", run_quiet(root), 1)

        # A library module of the LLVM instance in no node fails the run; a test module there
        # does not.
        root = Path(tmp) / "unclassified-node"
        write_tree(
            root,
            CLEAN
            | {"LLVM2Lean/IR/Extra/X.lean": "import LLVM2Lean.IR.Sem\n"}
            | {"LLVM2Lean/Tests/IR/Extra/X.lean": "import LLVM2Lean.IR.Sem\n"},
        )
        expect(
            "unclassified node",
            check(scan(root), TEST_NODES, "")[1],
            [
                "LLVM2Lean/IR/Extra/X.lean: module LLVM2Lean.IR.Extra.X has no node of the LLVM "
                "instance (add a row to NODES in scripts/layers.py)"
            ],
        )
        expect("unclassified node: exit", run_quiet(root), 1)

        # The allowlist: what it lets through, its stale and malformed rows.
        for i, (text, rel, planted, want, n_allowed) in enumerate(ALLOW_CASES):
            root = Path(tmp) / f"allow{i}"
            write_tree(root, CLEAN | {rel: planted})
            allowed: list[str] = []
            bad, _ = check(scan(root), TEST_NODES, text, allowed)
            got = [b if b.startswith("scripts/") else b.split(" (")[0] for b in bad]
            expect(f"allowlist {i}", got, want)
            expect(f"allowlist {i}: allowed", len(allowed), n_allowed)
            expect(f"allowlist {i}: exit", run_quiet(root, allow=text), 1 if want else 0)

    # The staged libraries, on the synthetic row STAGED_TEST swapped in.
    with staged_rows(STAGED_TEST), tempfile.TemporaryDirectory() as tmp:
        expect("staged: layer", layer_of("LLVM2Lean.Wrap.Entry"), SIDE)
        expect("staged: layer of its tests", layer_of("LLVM2Lean.Tests.Wrap.Toy"), SIDE)
        expect("staged: no kit", kit_of("LLVM2Lean.Wrap.Entry"), None)
        expect("staged: ProofKit still a kit", kit_of("LLVM2Lean.ProofKit.Vc"), "ProofKit")
        expect("staged: the table naming it", table_problems(STAGED_NODES), [])
        clean = Path(tmp) / "clean"
        write_tree(clean, CLEAN | STAGED_CLEAN)
        expect("staged clean: violations", check(scan(clean), STAGED_NODES, ""), ([], []))
        expect("staged clean: exit", run_quiet(clean, STAGED_NODES), 0)
        for i, (rel, text, want) in enumerate(STAGED_PLANTED):
            root = Path(tmp) / f"bad{i}"
            write_tree(root, CLEAN | STAGED_CLEAN | {rel: text})
            bad, unclassified = check(scan(root), STAGED_NODES, "")
            got = sorted(b.split(" (")[0] for b in bad)
            expect(f"staged planted {rel}", got, sorted(f"{rel}:{w}" for w in want))
            expect(f"staged planted {rel}: unclassified", unclassified, [])
            expect(f"staged planted {rel}: exit", run_quiet(root, STAGED_NODES), 1)
        # The messages of a closed test and of a node whose row does not reach it.
        for what, rel, want in (
            (
                "closed tests message",
                "LLVM2Lean/Tests/IR/Sem/WrapToy.lean",
                "LLVM2Lean/Tests/IR/Sem/WrapToy.lean:2 imports LLVM2Lean.Tests.Wrap.Toy (a test "
                "of staged library Wrap, one of FVM's tests after its move) from outside its tests",
            ),
            (
                "node message",
                "LLVM2Lean/IR/Sem/UsesWrap.lean",
                "LLVM2Lean/IR/Sem/UsesWrap.lean:2 imports LLVM2Lean.Wrap.Jump (staged library "
                "Wrap, mixed) from node IR.Sem, semantics",
            ),
        ):
            i = next(i for i, (r, _, _) in enumerate(STAGED_PLANTED) if r == rel)
            bad, _ = check(scan(Path(tmp) / f"bad{i}"), STAGED_NODES, "")
            expect(f"staged: {what}", bad, [want])
        # No allowlist row lets a node import it: the violation is left, the row stale.
        i = next(i for i, (r, _, _) in enumerate(STAGED_PLANTED) if r.endswith("Sem/UsesWrap.lean"))
        text = "LLVM2Lean.IR.Sem.* LLVM2Lean.Wrap.*  # why\n"
        bad, _ = check(scan(Path(tmp) / f"bad{i}"), STAGED_NODES, text)
        expect(
            "staged: no allowlist row",
            [b if b.startswith("scripts/") else b.split(" (")[0] for b in bad],
            [
                "scripts/layers-allow.txt:1: matches no violation: LLVM2Lean.IR.Sem.* "
                "LLVM2Lean.Wrap.* (delete the row)",
                "LLVM2Lean/IR/Sem/UsesWrap.lean:2 imports LLVM2Lean.Wrap.Jump",
            ],
        )
        # The review point, by the version's leading MAJOR.MINOR.PATCH: reached (a pre-release
        # included), not reached, no such version, no version; the rows' own problems.
        for version, want in (
            ("0.5.0", "has reached"),
            ("0.12.1", "has reached"),
            ("0.4.9", None),
            ("0.6.0-rc1", "has reached"),
            ("0.5.0-rc1", "has reached"),
            ("0.4.9-rc1", None),
            ("0.5", "no leading"),
            ("v0.5.0", "no leading"),
            (None, "no version"),
        ):
            got = side_lib_problems(STAGED_TEST, version)
            expect(f"staged: review at {version}", [want in p for p in got], [True] if want else [])
        root = Path(tmp) / "review"
        write_tree(root, CLEAN | STAGED_CLEAN | {"lakefile.toml": 'version = "0.5.0"\n'})
        expect("staged: review point reached: exit", run_quiet(root, STAGED_NODES), 1)
        write_tree(root, {"lakefile.toml": 'version = "0.6.0-rc1"\n'})
        expect("staged: a pre-release past the point: exit", run_quiet(root, STAGED_NODES), 1)
        write_tree(root, {"lakefile.toml": 'name = "x"\n'})
        expect("staged: no version: exit", run_quiet(root, STAGED_NODES), 1)
        write_tree(root, {"lakefile.toml": 'version = "0.4.0"\n'})
        expect("staged: review point ahead: exit", run_quiet(root, STAGED_NODES), 0)
        expect(
            "staged: a staged row without a point, a kit with one",
            [
                p.split(": ", 2)[1]
                for p in side_lib_problems(
                    (
                        SideLib("A", "LLVM2Lean.A", TESTS + ".A", LLVM, staged=True),
                        SideLib("B", "LLVM2Lean.B", TESTS + ".B", TOP, review="0.5.0"),
                    ),
                    "0.1.0",
                )
            ],
            ["SIDE_LIBS A", "SIDE_LIBS B"],
        )
    expect("staged: the real rows' problems", side_lib_problems(SIDE_LIBS, "0.0.0"), [])

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"layers self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def run_quiet(root: Path, nodes: tuple[Node, ...] = TEST_NODES, allow: str = "") -> int:
    with contextlib.redirect_stdout(io.StringIO()):
        return run(root, show_summary=True, nodes=nodes, allow=allow, show_allowed=True)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--root", type=Path, default=PKG, help="package root (default: %(default)s)")
    ap.add_argument("--summary", action="store_true", help="print the layer of each module")
    ap.add_argument("--all", action="store_true", help="also print the allowlisted violations")
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    return run(opts.root, opts.summary, show_allowed=opts.all)


if __name__ == "__main__":
    sys.exit(main())
