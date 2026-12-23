#!/usr/bin/env python3
"""Compare llubi oracle records with our interpreter's records (docs: fidelity, "The verdict
table").

Usage:
    python3 -I compare.py ORACLE.jsonl OURS.jsonl [--allowlist corpus/allowlist.txt]
                          [--details all|problems|none] [--jsonl OUT.jsonl]
                          [--summary-json OUT.json]
                          [--files FILES.txt [--seeds K] [--oracle-seeds K]]
    python3 -I compare.py --self-test

Both inputs are JSON Lines in the schema of scripts/difftest/README.md. Prints one line per
non-agreeing pair (or every pair with --details all), then the metrics, each with one meaning
(README.md, "Metrics"). Exits 1 if any result is failing
(`bug`, `critical`, `seed-critical`, `seed-unmatched`, `ours-crash`, `rejected-valid`: we
rejected, at stage `wf`, or at `elab` for another reason than an unsupported construct, a file
that LLVM's verifier accepted: llubi's record shows it got past its verifier, see
`verifier_accepted`), or if the run is degenerate: no pair was compared, some oracle record has
no record of ours (`missing-ours`), a side has two records for one file and mode, or, with
`--files`, a side lacks one record per listed file and mode (`det` and `seed:0..K-1` for llubi,
`det` and `oseed:0..K-1` for ours) or has a record for a file or mode that was not requested.
A record of ours under `sched:N` (`llvm2lean-run --sched-seed N`: another schedule of the threads,
every thread at the zero oracle, as under `det`) has no llubi partner, since llubi has no
scheduler seed: it is neither paired with an oracle record nor seeded evidence, and only its crash
is reported (`ours-crash`). runner.py runs no such mode, so `--files` reports one as not requested.
Exits 0 otherwise. A record of ours other than `crash`/`resource` (runner.py's records of a dead
process) must have a `stage` (`parse`, `elab`, `wf`, `run`); a missing or unknown one stops the
run, as in scripts/neg/neg.py. Our records' optional `stderr`, `outputs` and `inputs_used`
(`OUR_IO`) are type-checked, not compared: llubi's own `stderr` is its diagnostics, not the
program's. Files are keyed by `file_key`; `--files` lines are stripped.
A pair on a file that uses a feature LLVM2Lean models from LangRef at its pin and that the gate's
LLVM release lacks (corpus/untestable.tsv, see `untestable`) is `untestable`: reported with the
feature, not failing.
`--self-test` runs the fixtures of testdata/ and the degenerate runs of DEGENERATE, and exits 1
if a verdict or an exit status differs from the expected one. Python 3 stdlib only.
"""

import argparse
import contextlib
import fnmatch
import functools
import io
import json
import os
import re
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ORACLE_VERDICTS = ("ret", "ub", "unsupported", "timeout", "crash")
# `cut`: the run breaks a named assumption about the environment (`Outcome.cut`,
# IR/Outcome.lean), so it is not one of the program's runs. llubi has no such notion.
OUR_OUTCOME_VERDICTS = (*ORACLE_VERDICTS, "cut")
# `launch-failure`: under `--launch`, the host's launch failed, its configuration outside PTX's
# limits or the kernel's `reqntid`/`maxntid` (`launchRecord`, Interp.lean): no thread ran, so
# neither a return nor UB, and llubi has no launch. A launch is one record, never an `outcomes`
# entry. `resource`: our process died of a resource limit (runner.py), not of a bug.
OUR_VERDICTS = (*OUR_OUTCOME_VERDICTS, "launch-failure", "resource")
REQUIRED = ("file", "mode", "verdict", "value", "stdout", "ub_message")
# The rest of our run's input and output (the trace's events): `stderr`, what the program wrote
# to file descriptor 2; `outputs`, what it wrote to each descriptor other than 1 and 2; and
# `inputs_used`, what it read from each descriptor. Optional: an older interpreter emits none, and
# absent means `""` and `{}` (`our_io`). Not part of the outcome compared with llubi (`outcome_of`).
# llubi's records hold a `stderr` of their own, llubi's diagnostics, and never the other two.
OUR_IO = ("stderr", "outputs", "inputs_used")
RE_FD = re.compile(r"\d+")
RE_MODE = re.compile(r"^(det|seed:\d+|oseed:\d+|sched:\d+)$")
# Modes only our interpreter runs: oracle seeds and scheduler seeds.
OUR_MODES = ("oseed:", "sched:")
# Results that make the run fail. `seed-unmatched` fails unless an allowlist rule matches, in
# which case the result is `allowlisted` instead. `rejected-valid`: we rejected, as invalid, IR
# that LLVM's verifier accepted (`rejects_valid`).
FAILING = (
    "bug",
    "critical",
    "seed-critical",
    "seed-unmatched",
    "ours-crash",
    "rejected-valid",
)
# A pair is *compared* when both sides ran to a verdict that the table can judge.
COMPARED = (
    "agree",
    "allowlisted",
    "bug",
    "critical",
    "seed-critical",
    "seed-unmatched",
)
ORDER = (
    "agree",
    "allowlisted",
    "bug",
    "critical",
    "seed-critical",
    "seed-unmatched",
    "ours-crash",
    "rejected-valid",
    "inconclusive",
    "resource",
    "untestable",
    "skip-oracle",
    "skip-ours",
    "missing-ours",
    "seed-dup",
)
# Rule ID for layout-dependent values (allowlist.txt rule 3): llubi's and our runs pick different
# admissible address layouts, so a value derived from an address differs. Consulted only when
# both sides return a value; never for UB or poison rows.
LAYOUT_RULE = "3"
# Rule ID for a reviewed reading where the oracle is stricter than LangRef (allowlist.txt rule
# 8): llubi reports UB on a run that LangRef defines, and we have no UB. Consulted only for that
# row (llubi `ub`, no `ub` outcome of ours), never for an over-approximation. Each such rule
# names one file exactly (no glob) and matches llubi's own `ub_message` with a regex anchored at
# both ends (`load_allowlist` refuses anything else), so that a changed llubi message makes the
# rule match nothing (`allowlist_unused`) and sends the row back to review.
STRICTER_RULE = "8"
GLOB_CHARS = "*?["
TESTDATA = Path(__file__).resolve().parent / "testdata"
PKG = Path(__file__).resolve().parents[2]
# Our `stage` field (Interp.lean `Stage`): the step of `llvm2lean-run` that produced the record.
STAGES = ("parse", "elab", "wf", "run")
# Features LLVM2Lean models from LangRef at its pin (`c46feed`, a `main` commit) that the gate's
# LLVM release lacks (docs: limits, "Features untestable on the LLVM release"): one row per feature,
# `feature<TAB>llvm<TAB>regex<TAB> where`, where `llvm` is `rejected` (the release does not parse
# the IR) or `ignored` (it parses it and gives it no meaning), and `regex` is searched in a file's
# code, comments left out.
UNTESTABLE = PKG / "corpus" / "untestable.tsv"
UNTESTABLE_KINDS = ("rejected", "ignored")
# A string literal (kept) or a comment (dropped) on a line of a `.ll` file.
RE_LL_COMMENT = re.compile(r'("(?:[^"\\\n]|\\.)*")|;.*')
# llubi rejected the input before running it: its parser or its verifier.
RE_LLUBI_REJECTED = re.compile(r"^input rejected \((parse|verifier)\)")


def load(path: str, side: str) -> list[dict]:
    """Read and validate one side's JSON Lines; malformed records stop the run."""
    verdicts = ORACLE_VERDICTS if side == "oracle" else OUR_VERDICTS
    recs = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            rec = json.loads(line)
            where = f"{side} {path}:{n}"
            missing = [k for k in REQUIRED if k not in rec]
            assert not missing, f"{where}: missing fields {missing}"
            assert rec["verdict"] in verdicts, (
                f"{where}: bad verdict {rec['verdict']!r}"
            )
            assert RE_MODE.match(rec["mode"]), f"{where}: bad mode {rec['mode']!r}"
            if side == "oracle":
                assert not rec["mode"].startswith(OUR_MODES), (
                    f"{where}: {rec['mode'].partition(':')[0]} is ours"
                )
                ours_only = [k for k in OUR_IO[1:] if k in rec]
                assert not ours_only, f"{where}: {ours_only} are ours only"
            else:
                bad_io = io_problems(rec)
                assert not bad_io, f"{where}: {'; '.join(bad_io)}"
            if side == "ours" and rec["verdict"] not in ("crash", "resource"):
                # An `unsupported` record without a stage would dodge `rejects_valid`. Only
                # runner.py's records of a dead process have none.
                stage = rec.get("stage")
                assert stage in STAGES, (
                    f"{where}: stage {stage!r}, expected one of {STAGES} "
                    "(llvm2lean-run too old?)"
                )
                assert stage == "run" or rec["verdict"] == "unsupported", (
                    f"{where}: stage {stage} with verdict {rec['verdict']!r}"
                )
            outs = rec.get("outcomes")
            if outs is not None:
                assert side == "ours", f"{where}: outcomes are ours only"
                assert isinstance(outs, list) and outs, (
                    f"{where}: empty or bad outcomes"
                )
                for o in outs:
                    bad = [k for k in REQUIRED[2:] if k not in o]
                    assert not bad, f"{where}: outcome missing {bad}"
                    assert o["verdict"] in OUR_OUTCOME_VERDICTS, (
                        f"{where}: bad outcome verdict {o['verdict']!r}"
                    )
            recs.append(rec)
    return recs


def file_key(path: str) -> str:
    """The key of a record's file: the path relative to the package root if it is inside it,
    then from its first `corpus` component on, so that both sides can differ in root
    (`/x/corpus/a.ll` and `./corpus/a.ll` are `corpus/a.ll`). Only a whole `corpus` component
    counts (`mycorpus/a.ll` stays apart), and the first one (`corpus/b/corpus/a.ll` stays apart
    from `corpus/a.ll`)."""
    p = os.path.normpath(path.strip())
    if os.path.isabs(p):
        for root in (str(PKG), os.path.realpath(PKG)):
            if p.startswith(root + os.sep):
                p = os.path.relpath(p, root)
                break
    parts = p.replace(os.sep, "/").split("/")
    if "corpus" in parts:
        parts = parts[parts.index("corpus") :]
    return "/".join(parts)


def behaviours(rec: dict) -> list[dict]:
    """The behaviours a record of ours contributes to a seeded comparison: the `ret`/`ub`
    entries of its `outcomes` list (other entries, `cut` ones included, are samples that
    produced no behaviour), else the record itself if it is `ret` or `ub`."""
    outs = rec.get("outcomes", [rec])
    return [o for o in outs if o["verdict"] in ("ret", "ub")]


def outcome_of(rec: dict) -> tuple:
    return (rec["verdict"], rec["value"], rec["stdout"], rec["ub_message"])


def io_problems(rec: dict) -> list[str]:
    """Why a record of ours holds a mistyped `OUR_IO` field: `stderr` a string, `outputs` and
    `inputs_used` objects from decimal descriptor numbers to strings. Absent fields are fine."""
    out = []
    if not isinstance(rec.get("stderr", ""), str):
        out.append(f"stderr {rec['stderr']!r} is not a string")
    for k in OUR_IO[1:]:
        v = rec.get(k, {})
        if not isinstance(v, dict) or not all(
            isinstance(fd, str) and RE_FD.fullmatch(fd) and isinstance(s, str)
            for fd, s in v.items()
        ):
            out.append(f"{k} {v!r} is not an object from descriptor numbers to strings")
    return out


def our_io(rec: dict) -> tuple[str, dict, dict]:
    """A record's `OUR_IO` fields, absent ones as `""` and `{}` (an older interpreter's)."""
    return (rec.get("stderr", ""), rec.get("outputs", {}), rec.get("inputs_used", {}))


def mode_order(mode: str) -> tuple[int, int]:
    """det, then seed:0.., oseed:0.., sched:0.., outcome:0.. (numerically)."""
    kind, _, n = mode.partition(":")
    return ({"det": 0, "seed": 1, "oseed": 2, "sched": 3, "outcome": 4}[kind], int(n or 0))


# ---------------------------------------------------------------------------------------------
# Allowlist


@dataclass(frozen=True)
class Rule:
    rid: str
    glob: str
    regex: re.Pattern
    reason: str
    line: int  # in the allowlist file, to report rules that matched nothing


def load_allowlist(path: str | None) -> list[Rule]:
    rules: list[Rule] = []
    if not path:
        return rules
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = [p.strip() for p in line.split("|", 3)]
            assert len(parts) == 4, (
                f"{path}:{n}: expected 'ID | FILE_GLOB | REGEX | reason'"
            )
            if parts[0] == STRICTER_RULE:
                assert not any(c in parts[1] for c in GLOB_CHARS), (
                    f"{path}:{n}: a rule {STRICTER_RULE} names one file exactly, no glob"
                )
                assert parts[2].startswith("^") and parts[2].endswith("$"), (
                    f"{path}:{n}: a rule {STRICTER_RULE} regex is anchored at both ends"
                )
            rules.append(
                Rule(parts[0], parts[1], re.compile(parts[2]), parts[3], line=n)
            )
    return rules


def allowlisted(rules: list[Rule], ours: dict, outs: list[dict]) -> Rule | None:
    """The first rule whose glob matches our file and whose regex matches one of our UB
    messages (`outs`) or our record's detail."""
    texts = [o["ub_message"] or "" for o in outs] + [ours.get("detail") or ""]
    for r in rules:
        if fnmatch.fnmatch(ours["file"], r.glob) or fnmatch.fnmatch(
            file_key(ours["file"]), r.glob
        ):
            if any(r.regex.search(t) for t in texts):
                return r
    return None


def stricter(rules: list[Rule], orc: dict, ours: dict) -> Rule | None:
    """The first rule 8 (`STRICTER_RULE`) that names our file exactly (as given, or its
    `file_key`) and whose anchored regex matches llubi's own `ub_message`."""
    msg = orc["ub_message"] or ""
    for r in rules:
        if r.glob in (ours["file"], file_key(ours["file"])) and r.regex.search(msg):
            return r
    return None


# ---------------------------------------------------------------------------------------------
# UB kinds. Coarse kinds; a message may name several (ours "sdiv: divisor
# may be zero, or INT_MIN / -1" is division and overflow). `other` means "not classified".

UB_KINDS = (
    "division",
    "overflow",
    "poison-branch",
    "bounds",
    "dead-object",
    "read-only",
    "alignment",
    "null-provenance",
    "noundef-attribute",
    "free",
    "unreachable-assume",
    "library-call",
    "indirect-call",
    "other",
)

# llubi's immediate-UB messages (`reportImmediateUB()` in llvm/tools/llubi/lib at
# llvmorg-23.1.3; 62 call sites). Searched in the message; every match adds its kind.
LLUBI_KINDS: list[tuple[str, re.Pattern]] = [
    ("division", re.compile(r"^Division by zero")),
    ("overflow", re.compile(r"^Signed division overflow|overflows uint64_t")),
    (
        "poison-branch",
        re.compile(
            r"^(Branch|Switch) on poison|^Indirect branch on (poison|unlisted|invalid)"
        ),
    ),
    ("bounds", re.compile(r"^Memory access is out of bounds")),
    ("dead-object", re.compile(r"^Try to access a dead memory object")),
    ("read-only", re.compile(r"^Try to write to a constant memory object")),
    ("alignment", re.compile(r"^Misaligned memory access")),
    (
        "null-provenance",
        re.compile(
            r"^Invalid memory access (with a poison pointer|via a pointer with nullary)"
            r"|with poison (destination|source) pointer|called with poison destination"
            r"|^Poison pointer lane"
        ),
    ),
    (
        "noundef-attribute",
        re.compile(
            r"violates .*(attribute|metadata)\.$|^The value loaded contains undefined bits"
            r"|byval"
        ),
    ),
    ("free", re.compile(r"^(double-)?freeing")),
    (
        "unreachable-assume",
        re.compile(r"^Unreachable code|^Assume on|assumption\.$"),
    ),
    (
        "library-call",
        re.compile(
            r"printf|library call|C-string|^Not enough arguments provided for the format"
            r"|^memcpy with overlapping|intrinsic with poison length|called with poison length"
        ),
    ),
    ("indirect-call", re.compile(r"^Indirect call through")),
]

# Our `ub_message` strings (`ub "..."` in LLVM2Lean/IR/{Sem,Memory}, `IBinOp.ubWhy`,
# `asCond`, `getDefined`, the mustprogress detector of Interp.lean).
OUR_KINDS: list[tuple[str, re.Pattern]] = [
    ("division", re.compile(r"divisor may be zero")),
    ("overflow", re.compile(r"INT_MIN|2\^63 bytes")),
    ("poison-branch", re.compile(r"^(br|switch) on poison|^indirectbr")),
    ("bounds", re.compile(r"out-of-bounds")),
    (
        "dead-object",
        re.compile(
            r"use after free|outside its lifetime|lifetime has ended|block that does not exist"
            r"|caller's stack during a tail call|not a live alloca"
        ),
    ),
    ("read-only", re.compile(r"read-only memory")),
    ("alignment", re.compile(r"misaligned|-aligned")),
    (
        "null-provenance",
        re.compile(
            r"null pointer|without provenance|poison pointer|provenance-less|poison or"
        ),
    ),
    (
        "noundef-attribute",
        re.compile(
            r"noundef|dereferenceable|byval|nonnull|noreturn|nounwind|returned|norecurse"
            r"|nofree|willreturn|memory\(\.\.\.\)|which the library function breaks"
        ),
    ),
    ("free", re.compile(r"^free of|^double free|^realloc")),
    ("unreachable-assume", re.compile(r"^unreachable$|assume")),
    (
        "library-call",
        re.compile(
            r"^printf:|^C string:|library|^memcpy|memory intrinsic|^realloc to size 0|^exit"
            r"|exit handler|__cxa|C\+\+ runtime"
        ),
    ),
    (
        "indirect-call",
        re.compile(r"^call through|^call with a calling convention|^call: the callee"),
    ),
]


def ub_kinds(msg: str | None, table: list[tuple[str, re.Pattern]]) -> set[str]:
    kinds = {k for k, rx in table if msg and rx.search(msg)}
    return kinds or {"other"}


def ub_kind_match(orc_msg: str | None, our_msgs: list[str | None]) -> dict:
    """Compare llubi's UB kind with the kinds of our UB outcomes.

    `match` is "match" if the known kinds intersect, "mismatch" if both sides have known
    kinds and they are disjoint, "unknown" if either side is only `other`.
    """
    ko = ub_kinds(orc_msg, LLUBI_KINDS)
    ku: set[str] = set()
    for m in our_msgs:
        ku |= ub_kinds(m, OUR_KINDS)
    known_o, known_u = ko - {"other"}, ku - {"other"}
    if not known_o or not known_u:
        match = "unknown"
    else:
        match = "match" if known_o & known_u else "mismatch"
    return {"oracle": sorted(ko), "ours": sorted(ku), "match": match}


# ---------------------------------------------------------------------------------------------
# The verdict table


@dataclass(frozen=True)
class Judgement:
    verdict: str
    reason: str
    rule: Rule | None = None


# The location segments of an elaborator message (`withCtx` in LLVM2Lean/Frontend/Elab, the block
# and instruction contexts of Elab/Func.lean and Elab/Dead.lean): `function @f`, `block %b`,
# `instruction %i` or `instruction 3`, `global @g`, `declaration @d`, `phi %x`,
# `phi %x in block %b`, `unreachable block %b`, `unreachable code`.
RE_ELAB_LOCATION = re.compile(
    r"^(?:(?:function|global|declaration) @\S+|(?:unreachable )?block %\S+"
    r"|instruction (?:%\S+|\d+)|phi %\S+(?: in block %\S+)?|unreachable code)$"
)
# A name as the elaborator prints it, quoted (`%"a b"`): masked before the message is split.
RE_QUOTED_NAME = re.compile(r'([%@])"[^"]*"')
# A quoted name in an `.ll` file, with LLVM's `\XX` escapes.
RE_LL_QUOTED_NAME = re.compile(r'[%@]"([^"\n]*)"')


@functools.lru_cache(maxsize=None)
def colon_names(path: str) -> bool | None:
    """Whether the `.ll` file at `path` (as given, or relative to the package root) has a
    `%`/`@` name containing `: ` (after LLVM's `\\XX` escapes; comment lines skipped), which
    makes the segments of an elaborator message ambiguous; None if the file cannot be read."""
    for cand in (Path(path), PKG / path):
        try:
            text = cand.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for line in text.splitlines():
            if line.lstrip().startswith(";"):
                continue
            for m in RE_LL_QUOTED_NAME.finditer(line):
                name = re.sub(
                    r"\\([0-9A-Fa-f]{2})",
                    lambda e: chr(int(e.group(1), 16)),
                    m.group(1),
                )
                if ": " in name:
                    return True
        return False
    return None


def unsupported_construct(detail: str, file: str | None = None) -> bool:
    """Our rejection names a construct outside our fragment. Decided by the message's
    structure, not by a substring: the message is the elaborator's (`elaborate: `), and its
    first segment after the location segments starts with the word
    `unsupported` (`elaborate: function @f: block %b: instruction %i: unsupported
    floating-point arithmetic`, `elaborate: unsupported data layout "E": ...`,
    `...: unsupported: %v reads itself`).

    The elaborator prints names unquoted (`showName`), so a name containing `: ` can forge
    segments (`%"b: unsupported x"`). Fail closed (not a construct, so a `rejected-valid`
    candidate) when the message is ambiguous: a location segment follows the cause (the forged
    segment sat in front of the real chain), `file` has a name containing `: `, or `file` is
    missing or cannot be read, so the forged-name check cannot run. Only a
    structured reason from llvm2lean-run would make this exact (scripts/difftest/README.md)."""
    if not detail.startswith("elaborate: "):
        return False
    segs = RE_QUOTED_NAME.sub(r"\1_", detail[len("elaborate: ") :]).split(": ")
    while segs and RE_ELAB_LOCATION.match(segs[0]):
        segs.pop(0)
    if not segs or re.match(r"unsupported\b", segs[0]) is None:
        return False
    if any(RE_ELAB_LOCATION.match(seg) for seg in segs[1:]):
        return False
    return file is not None and colon_names(file) is False


# llubi's command-line spelling of a boolean `cl::opt` (llvm/Support/CommandLine.cpp
# `parser<bool>::parse`): `-name` or `--name`, optionally `=VALUE`.
RE_DISABLE_VERIFY = re.compile(r"^--?disable-verify(?:=(.*))?$")
CL_TRUE = ("", "true", "TRUE", "True", "1")


def verify_disabled(llubi_args: list[str]) -> bool:
    """Whether llubi ran with its verifier off: `-disable-verify`, `--disable-verify`, or
    either with `=true`/`=TRUE`/`=True`/`=1`; the last occurrence wins, as for a `cl::opt`
    (llubi rejects a repeated option anyway)."""
    off = False
    for a in llubi_args:
        m = RE_DISABLE_VERIFY.match(a)
        if m:
            off = (m.group(1) or "") in CL_TRUE
    return off


# llubi's records that it produced after its verifier accepted the module (llubi.cpp: parse,
# then verify, then look up the entry function, initialise globals, build argv, execute).
# `input rejected (parse|verifier)` came before or from the verifier; a watchdog kill
# (`limit` wall-clock, rss or killed) and a crash say nothing about where llubi was.
POST_VERIFY_REJECTS = ("no-entry", "globals", "argv")
POST_VERIFY_LIMITS = ("max-steps", "max-stack-depth", "max-mem")


@dataclass(frozen=True)
class Untestable:
    """A row of corpus/untestable.tsv."""

    feature: str
    llvm: str
    regex: re.Pattern[str]
    where: str


def load_untestable(path: Path) -> list[Untestable]:
    """The rows of `path` (UNTESTABLE's format); a malformed row stops the run."""
    rows = []
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cols = line.split("\t")
        assert len(cols) == 4, f"{path}:{n}: 4 tab-separated columns expected, got {cols}"
        feature, llvm, regex, where = cols
        assert llvm in UNTESTABLE_KINDS, f"{path}:{n}: {llvm!r} is not one of {UNTESTABLE_KINDS}"
        rows.append(Untestable(feature, llvm, re.compile(regex), where))
    return rows


@functools.cache
def untestable_rows() -> tuple[Untestable, ...]:
    """The package's rows; none when the file is absent (a stub package)."""
    return tuple(load_untestable(UNTESTABLE)) if UNTESTABLE.exists() else ()


@functools.cache
def ll_code(path: str) -> str | None:
    """The `.ll` file at `path` (as given, or relative to the package root) without its
    comments; None if it cannot be read."""
    for cand in (Path(path), PKG / path):
        try:
            text = cand.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        return "\n".join(
            RE_LL_COMMENT.sub(lambda m: m.group(1) or "", line) for line in text.splitlines()
        )
    return None


def untestable(orc: dict, rows: tuple[Untestable, ...] | None = None) -> str | None:
    """Why the pairs of llubi's record `orc` cannot be judged on the gate's LLVM release, or
    None: its file uses a feature of a row (`untestable_rows()` by default) that the release
    ignores, or one that it does not parse and that llubi rejected before running the file. A
    release that parses the feature makes the file testable again."""
    rows = untestable_rows() if rows is None else rows
    code = ll_code(orc["file"]) if rows else None
    if code is None:
        return None
    rejected = orc["verdict"] == "unsupported" and bool(
        RE_LLUBI_REJECTED.match(orc.get("detail") or "")
    )
    for row in rows:
        if row.regex.search(code) and (row.llvm == "ignored" or rejected):
            what = "does not parse" if row.llvm == "rejected" else "gives no meaning to"
            return (
                f"untestable on this LLVM release: {row.feature} ({row.where}), LangRef "
                f"at the pin, which the release {what}"
            )
    return None


def verifier_accepted(orc: dict) -> bool:
    """Whether llubi's record shows that LLVM's verifier accepted the file: the verifier was
    on, and llubi got past it: it ran the file to a value or UB, hit one of its own run-time
    limits, reported a run-time `unsupported` (an unrecognised instruction, a printf
    limitation, a run-time `error: ...`), or rejected the input only after the verifier (no
    `main`, globals, argv)."""
    if verify_disabled(orc.get("llubi_args") or []):
        return False
    v, detail = orc["verdict"], orc.get("detail") or ""
    if v in ("ret", "ub"):
        return True
    if v == "timeout":
        return orc.get("limit") in POST_VERIFY_LIMITS
    if v == "unsupported":
        m = re.match(r"^input rejected \(([\w-]+)\)", detail)
        return m is None or m.group(1) in POST_VERIFY_REJECTS
    if v == "crash":  # llubi's "Execution of function failed": it was executing
        return detail.startswith("execution failed")
    return False


def rejects_valid(orc: dict, ours: dict) -> bool:
    """We rejected as invalid a file that LLVM's verifier accepted (`verifier_accepted`):
    our rejection is the checker's (stage `wf`) or the elaborator's for another reason than an
    unsupported construct (stage `elab`). Parse rejections and later `unsupported` records do
    not count: the parser covers a subset of the syntax, and a run-time `unsupported` is a
    construct we do not model."""
    if not verifier_accepted(orc):
        return False
    stage = ours["stage"]  # load() requires it on our `unsupported` records
    if stage == "wf":
        return True
    return stage == "elab" and not unsupported_construct(
        ours.get("detail") or "", ours["file"]
    )


def gate(orc: dict, ours: dict) -> Judgement | None:
    """The rows decided by a verdict alone, before any outcome is compared. Our crash and our
    rejection of verifier-valid IR come first: they are bugs of ours whatever llubi did after
    its verifier."""
    ov, uv = orc["verdict"], ours["verdict"]
    if uv == "crash":
        return Judgement("bug", f"our interpreter crashed: {ours.get('detail') or ''}")
    if uv == "unsupported" and rejects_valid(orc, ours):
        return Judgement(
            "rejected-valid",
            f"llubi {ov} past its verifier, we reject at {ours['stage']}: "
            f"{ours.get('detail') or ''}",
        )
    why = untestable(orc)
    if why:
        return Judgement("untestable", f"{why}; llubi {ov}: {orc.get('detail') or ''}")
    if ov in ("unsupported", "crash"):
        return Judgement("skip-oracle", f"llubi {ov}: {orc.get('detail') or ''}")
    if uv == "unsupported":
        return Judgement("skip-ours", ours.get("detail") or "")
    # Not one of the program's runs (`Outcome.cut`), or a launch whose threads never ran
    # (`launch-failure`): nothing to compare.
    if uv in ("cut", "launch-failure"):
        return Judgement("skip-ours", f"{uv}: {ours.get('detail') or ''}")
    if uv == "resource":
        return Judgement("resource", f"our run died: {ours.get('detail') or ''}")
    if ov == "timeout" or uv == "timeout":
        side = "both" if ov == uv else ("llubi" if ov == "timeout" else "ours")
        return Judgement("inconclusive", f"timeout ({side})")
    return None


def judge_outcomes(
    orc: dict, ours: dict, outs: list[dict], rules: list[Rule]
) -> Judgement:
    """The verdict table (docs: fidelity, "The verdict table") for an oracle `ret`/`ub` against our
    outcome set `outs` (`ret`/`ub` outcomes; `ours` is the record whose file and detail the
    allowlist reads). llubi's UB with no UB of ours is `critical`, or `allowlisted` under a rule 8
    (`stricter`: a reviewed reading where llubi is stricter than LangRef), never `agree`."""
    layout_rules = [r for r in rules if r.rid == LAYOUT_RULE]
    stricter_rules = [r for r in rules if r.rid == STRICTER_RULE]
    rules = [r for r in rules if r.rid not in (LAYOUT_RULE, STRICTER_RULE)]
    our_ub = [o for o in outs if o["verdict"] == "ub"]
    if orc["verdict"] == "ub":
        if our_ub:
            return Judgement("agree", "ub")
        rule = stricter(stricter_rules, orc, ours)
        if rule:
            rets = sorted({str(o["value"]) for o in outs if o["verdict"] == "ret"})
            return Judgement(
                "allowlisted",
                f"#{rule.rid}: llubi UB ({orc['ub_message']}), ours ret {rets} "
                "(llubi is stricter than LangRef)",
                rule,
            )
        return Judgement("critical", f"llubi UB ({orc['ub_message']}), we have no UB")

    v, so = orc["value"], orc["stdout"]
    if any(
        o["verdict"] == "ret" and o["value"] == v and o["stdout"] == so for o in outs
    ):
        return Judgement("agree", f"ret {v}")
    rets = [o for o in outs if o["verdict"] == "ret"]
    values = sorted({str(o["value"]) for o in rets})
    if v == "poison":
        if our_ub or any(o["value"] == "poison" for o in rets):
            return Judgement("agree", "ret poison (ours: deferred UB or poison)")
        return Judgement("critical", f"llubi returns poison, we return {values}")
    if all(o["verdict"] == "ub" or o["value"] == "poison" for o in outs):
        rule = allowlisted(rules, ours, outs)
        what = our_ub[0]["ub_message"] if our_ub else "ret poison"
        if rule:
            return Judgement(
                "allowlisted", f"#{rule.rid}: llubi ret {v}, ours {what}", rule
            )
        return Judgement(
            "bug", f"over-approximation not on allowlist: llubi ret {v}, ours {what}"
        )
    rule = allowlisted(layout_rules, ours, outs)
    if rule:
        return Judgement(
            "allowlisted",
            f"#{LAYOUT_RULE}: llubi ret {v}, ours ret {values} (layout)",
            rule,
        )
    same_val = [o for o in rets if o["value"] == v]
    if same_val:
        return Judgement(
            "bug", f"stdout differs: llubi {so!r}, ours {same_val[0]['stdout']!r}"
        )
    return Judgement("bug", f"llubi ret {v}, ours ret {values}")


def judge(orc: dict, ours: dict, rules: list[Rule]) -> Judgement:
    """The verdict for an oracle record and our record of the same mode. Our record stands for
    its own outcome only, not its `outcomes` list: `det` replays llubi's `det` choices."""
    return gate(orc, ours) or judge_outcomes(orc, ours, [ours], rules)


@dataclass(frozen=True)
class Evidence:
    """Our behaviour set for a seeded comparison: the det record, our `oseed:N` records and
    every `outcomes` list.

    Attributes:
        outs: the union of their `ret`/`ub` behaviours.
        can_fail: whether an unmatched llubi UB fails (`seed-critical`) rather than being
            `inconclusive`: a seeded run of ours exists, some record lists `outcomes`, or the
            det run made no value choice (`internal_choices == 0`: it read only placements and
            allocation successes, which llubi's seeds never vary).
        decisive: whether an unmatched llubi *value* fails (`seed-unmatched`): only when the
            det run made no value choice or some `outcomes` list is complete. A sample of our
            choices (`oseed:N` runs, sampled `outcomes`) rarely contains llubi's value when a
            value choice has many results (`freeze i32 poison & 7` has 8), so a miss there is
            `inconclusive`.
        what: the evidence, for the reason text.
    """

    outs: list[dict]
    can_fail: bool
    decisive: bool
    what: str


def evidence(det: dict, oseeds: list[dict]) -> Evidence:
    runs = [r for r in oseeds if r["verdict"] in ("ret", "ub")]
    recs = [det, *runs]
    lists = [r for r in recs if "outcomes" in r]
    no_choice = det.get("internal_choices") == 0
    parts = ["det"]
    complete = False
    if runs:
        parts.append(f"{len(runs)} oseed")
    if lists:
        complete = all(r.get("outcomes_complete", True) for r in lists)
        parts.append(f"outcomes ({'complete' if complete else 'sampled'})")
    if no_choice:
        parts.append("no value choice")
    return Evidence(
        outs=[o for r in recs for o in behaviours(r)],
        can_fail=bool(runs or lists) or no_choice,
        decisive=no_choice or complete,
        what="+".join(parts),
    )


def judge_seeded(
    orc: dict, det: dict, oseeds: list[dict], rules: list[Rule]
) -> tuple[Judgement, str | None]:
    """A llubi `seed:N` record against our behaviour set (README.md, "Pairing").

    Returns (Judgement, cause), cause "seed" for an inconclusive pair that lacks evidence.
    """
    g = gate(orc, det)
    if g:
        return g, ("timeout" if g.verdict == "inconclusive" else None)
    ev = evidence(det, oseeds)
    j = judge_outcomes(orc, det, ev.outs, rules)
    if j.verdict not in ("bug", "critical"):
        return j, None
    if not ev.can_fail:
        return Judgement(
            "inconclusive", f"seeded choice not replayed ({j.reason})"
        ), "seed"
    if j.verdict == "bug" and not ev.decisive:
        return Judgement(
            "inconclusive", f"value not in our sampled set ({j.reason}; {ev.what})"
        ), "seed"
    verdict = "seed-critical" if j.verdict == "critical" else "seed-unmatched"
    return Judgement(verdict, f"{j.reason}; our set: {ev.what}"), None


def compare(
    orc_recs: list[dict], ours_recs: list[dict], rules: list[Rule]
) -> list[dict]:
    """One result per oracle record, plus one `ours-crash` per crashed seeded run of ours
    (an `oseed:N` or `sched:N` record, or an entry of an `outcomes` list)."""
    ours_by: dict[str, dict[str, dict]] = {}
    for r in ours_recs:
        modes = ours_by.setdefault(file_key(r["file"]), {})
        assert r["mode"] not in modes, f"ours: duplicate record {r['file']} {r['mode']}"
        modes[r["mode"]] = r
    orc_det = {file_key(r["file"]): r for r in orc_recs if r["mode"] == "det"}
    # A duplicate oracle record fails without `--files` too.
    orc_keys = Counter((file_key(r["file"]), r["mode"]) for r in orc_recs)
    dups = sorted(k for k, n in orc_keys.items() if n > 1)
    assert not dups, f"oracle: duplicate records {dups[:5]}"

    results = []
    for orc in orc_recs:
        f, mode = file_key(orc["file"]), orc["mode"]
        mine = ours_by.get(f, {})
        row: dict = {"file": f, "mode": mode, "oracle": orc["verdict"], "ours": None}
        row |= {"rule": None, "cause": None, "ub_kind": None}
        det = mine.get("det")
        exact = mine.get(mode)
        if exact is None and det is None:
            results.append(
                row | {"verdict": "missing-ours", "reason": "no record of ours"}
            )
            continue
        if exact is not None:
            j = judge(orc, exact, rules)
            cause = "timeout" if j.verdict == "inconclusive" else None
            outs = [exact]
        else:
            assert det is not None
            llubi_det = orc_det.get(f)
            if llubi_det is not None and outcome_of(llubi_det) == outcome_of(orc):
                results.append(
                    row
                    | {
                        "verdict": "seed-dup",
                        "reason": "llubi seeded outcome equals its det outcome",
                        "ours": det["verdict"],
                    }
                )
                continue
            oseeds = [r for m, r in mine.items() if m.startswith("oseed:")]
            j, cause = judge_seeded(orc, det, oseeds, rules)
            outs = evidence(det, oseeds).outs
        row |= {"verdict": j.verdict, "reason": j.reason}
        if j.rule:
            row |= {"rule": j.rule.rid, "rule_line": j.rule.line}
        row |= {"ours": (exact or det)["verdict"], "cause": cause}
        if orc["verdict"] == "ub" and j.verdict == "agree":
            our_msgs = [o["ub_message"] for o in outs if o["verdict"] == "ub"]
            row["ub_kind"] = ub_kind_match(orc["ub_message"], our_msgs)
        results.append(row)

    oracle_files = {file_key(r["file"]) for r in orc_recs}
    for f, mine in sorted(ours_by.items()):
        if f not in oracle_files:
            continue
        crashes = []
        for mode, r in sorted(mine.items(), key=lambda kv: mode_order(kv[0])):
            if mode.startswith(OUR_MODES) and r["verdict"] == "crash":
                crashes.append((mode, r.get("detail")))
            for o in r.get("outcomes", []):
                if o["verdict"] == "crash":
                    modes = ",".join(o.get("modes", [])) or mode
                    crashes.append(
                        (f"outcome:{len(crashes)}", f"{modes}: {o.get('detail')}")
                    )
        for mode, detail in crashes:
            results.append(
                {
                    "file": f,
                    "mode": mode,
                    "oracle": None,
                    "ours": "crash",
                    "verdict": "ours-crash",
                    "reason": f"our seeded run crashed: {detail or ''}",
                    "rule": None,
                    "cause": None,
                    "ub_kind": None,
                }
            )
    return results


# ---------------------------------------------------------------------------------------------
# Metrics

RE_LOCATION = re.compile(r"^(function|block|instruction|global|line|declaration) \S+$")
# Masks that merge causes differing only in an operand: quoted strings (data layouts, tokens),
# argument indices, flag values, line and column numbers.
RE_CAUSE_MASKS = [
    (re.compile(r'"[^"]*"'), '"_"'),
    (re.compile(r"'[^']*'"), "'_'"),
    (re.compile(r"\b(argument|line) \d+"), r"\1 N"),
    (re.compile(r"=\d+"), "=N"),
    (re.compile(r":\d+:\d+:"), ":N:N:"),
]


def unsupported_cause(detail: str | None, side: str) -> str:
    """A short, stable cause for an `unsupported` record (identifiers and numbers masked)."""
    d = (detail or "").strip()
    if side == "oracle":
        m = re.match(r"^unrecognized instruction: .*?(@[\w.$]+)", d)
        if m:
            return f"unrecognized instruction: {m.group(1)}"
        m = re.match(r"^(input rejected \([\w-]+\))", d)
        if m:
            return m.group(1)
    segs = [s for s in d.split(": ") if not RE_LOCATION.match(s)]
    cause = ": ".join(segs)
    for rx, repl in RE_CAUSE_MASKS:
        cause = rx.sub(repl, cause)
    return cause[:120]


def metrics(
    orc_recs: list[dict],
    ours_recs: list[dict],
    results: list[dict],
    rules: list[Rule],
) -> dict:
    """The per-run metrics; README.md, "Metrics", defines each."""
    pairs = [r for r in results if r["oracle"] is not None]
    counts = Counter(r["verdict"] for r in results)
    judged = len(pairs) - counts["seed-dup"]
    compared = [r for r in pairs if r["verdict"] in COMPARED]
    files = {r["file"] for r in pairs}
    files_compared = {r["file"] for r in compared}
    kinds = Counter(r["ub_kind"]["match"] for r in pairs if r["ub_kind"])
    ours_files = {file_key(r["file"]) for r in ours_recs}
    resource = [r for r in ours_recs if r["verdict"] == "resource"]
    used = {r.get("rule_line") for r in pairs}
    return {
        "schema": 1,
        "oracle_records": len(orc_recs),
        "ours_records": len(ours_recs),
        "judged": judged,
        "verdicts": {v: counts[v] for v in ORDER if counts[v]},
        "compared": len(compared),
        "compared_by_verdict": {
            v: n for v in COMPARED if (n := sum(r["verdict"] == v for r in compared))
        },
        "compared_over_judged": round(len(compared) / judged, 4) if judged else 0.0,
        "files": len(files),
        "files_compared": len(files_compared),
        "seed_inconclusive": sum(r["cause"] == "seed" for r in pairs),
        "timeout_inconclusive": sum(r["cause"] == "timeout" for r in pairs),
        "ours_unsupported_by_cause": dict(
            Counter(
                unsupported_cause(r.get("detail"), "ours")
                for r in ours_recs
                if r["mode"] == "det" and r["verdict"] == "unsupported"
            ).most_common()
        ),
        "ours_unsupported_by_stage": dict(
            Counter(
                r["stage"]
                for r in ours_recs
                if r["mode"] == "det" and r["verdict"] == "unsupported" and "stage" in r
            ).most_common()
        ),
        "oracle_unsupported_by_cause": dict(
            Counter(
                unsupported_cause(r.get("detail"), "oracle")
                for r in orc_recs
                if r["mode"] == "det" and r["verdict"] in ("unsupported", "crash")
            ).most_common()
        ),
        "resource_deaths": len(resource),
        "resource_by_limit": dict(Counter(r.get("limit") or "?" for r in resource)),
        "ub_kind": {k: kinds[k] for k in ("match", "mismatch", "unknown")},
        "ub_kind_mismatch": kinds["mismatch"],
        "allowlisted_by_rule": dict(
            sorted(
                Counter(
                    r["rule"] for r in pairs if r["verdict"] == "allowlisted"
                ).items()
            )
        ),
        "allowlist_unused": [
            f"line {r.line}: {r.rid} | {r.glob} | {r.regex.pattern}"
            for r in rules
            if r.line not in used
        ],
        "missing_ours": counts["missing-ours"],
        "orphan_ours_files": len(ours_files - files),
        "failing": sum(counts[v] for v in FAILING),
    }


def print_summary(m: dict) -> None:
    print(
        f"\n== summary: {m['oracle_records']} oracle records ({m['judged']} judged, "
        f"{m['files']} files), {m['ours_records']} of ours "
        f"({m['orphan_ours_files']} files with no oracle record) =="
    )
    for v, n in m["verdicts"].items():
        print(f"  {v:<15} {n:5d}")
    print(
        f"  compared pairs: {m['compared']} = {m['compared_by_verdict']}; "
        f"{100 * m['compared_over_judged']:.1f}% of judged runs; "
        f"{m['files_compared']}/{m['files']} files with a compared run"
    )
    print(
        f"  inconclusive: {m['seed_inconclusive']} seed-inconclusive, "
        f"{m['timeout_inconclusive']} timeout; resource deaths: {m['resource_deaths']} "
        f"{m['resource_by_limit'] or ''}"
    )
    k = m["ub_kind"]
    print(
        f"  UB kinds on agreeing UB pairs: {k['match']} match, {k['mismatch']} mismatch "
        f"(soft), {k['unknown']} unknown"
    )
    if m["allowlisted_by_rule"]:
        print(f"  allowlisted by rule: {m['allowlisted_by_rule']}")
    for rule in m["allowlist_unused"]:
        print(f"  allowlist rule matched nothing: {rule}")
    if m["ours_unsupported_by_stage"]:
        print(f"  ours unsupported, files per stage: {m['ours_unsupported_by_stage']}")
    for side in ("ours", "oracle"):
        causes = m[f"{side}_unsupported_by_cause"]
        if causes:
            print(f"  {side} unsupported, files per cause:")
            for c, n in causes.items():
                print(f"    {n:4d}  {c}")
    print(f"  failing: {m['failing']}")
    for why in degenerate(m):
        print(f"  DEGENERATE: {why}")


def record_gaps(
    files: list[str], recs: list[dict], side: str, modes: list[str]
) -> list[str]:
    """How one side's records differ from one record per (listed file, mode): missing,
    duplicate, or for a file or mode that was not requested."""
    want = {(file_key(f), m) for f in files for m in modes}
    got = Counter((file_key(r["file"]), r["mode"]) for r in recs)
    gaps = [f"{side}: no record for {f} {m}" for f, m in sorted(want - got.keys())]
    gaps += [
        f"{side}: {n} records for {f} {m}" for (f, m), n in sorted(got.items()) if n > 1
    ]
    gaps += [
        f"{side}: record for {f} {m}, not requested"
        for f, m in sorted(got.keys() - want)
    ]
    return gaps


def degenerate(m: dict) -> list[str]:
    """Why the run checked too little to pass: no compared pair, oracle records with no record
    of ours (a lost or truncated OURS.jsonl), or, under --files, a side without exactly one
    record per listed (file, mode)."""
    why = []
    if m["compared"] == 0:
        why.append("no compared pair")
    if m["missing_ours"]:
        why.append(f"{m['missing_ours']} oracle records have no record of ours")
    gaps = m.get("record_gaps", [])
    if gaps:
        shown = "; ".join(gaps[:5]) + ("; ..." if len(gaps) > 5 else "")
        why.append(f"{len(gaps)} record gaps against the file list: {shown}")
    return why


def exit_status(m: dict) -> int:
    return 1 if m["failing"] or degenerate(m) else 0


# ---------------------------------------------------------------------------------------------
# Self-test

# testdata/ours-flipped.jsonl: the stage-0 fixture with 9 hand-flipped verdicts.
EXPECT_FLIPPED_COUNTS = {
    "agree": 31,
    "allowlisted": 4,
    "bug": 4,
    "critical": 2,
    "inconclusive": 8,
    "skip-oracle": 6,
    "skip-ours": 1,
    "seed-dup": 132,
}
EXPECT_FLIPPED = {
    ("corpus/stage0/fidelity/divzero.ll", "det"): "critical",
    ("corpus/stage0/fidelity/gcd.ll", "det"): "bug",
    ("corpus/stage0/fidelity/loop.ll", "det"): "inconclusive",
    ("corpus/stage0/fidelity/phi2.ll", "det"): "bug",
    ("corpus/stage0/fidelity/poison_ret.ll", "det"): "critical",
    ("corpus/stage0/fidelity/printf.ll", "det"): "bug",
    ("corpus/stage0/fidelity/ret.ll", "det"): "skip-ours",
    ("corpus/stage0/fidelity/sdivmin.ll", "det"): "bug",
    ("corpus/stage0/fidelity/uninit.ll", "det"): "allowlisted",
    ("corpus/stage0/fidelity/freezepoison.ll", "seed:0"): "inconclusive",
}
# testdata/{oracle,ours}-seeded.jsonl: seeded evidence, resource deaths and UB kinds.
EXPECT_SEEDED = {
    ("corpus/fixture/freeze_sampled.ll", "seed:0"): "agree",
    ("corpus/fixture/freeze_sampled.ll", "seed:1"): "inconclusive",
    ("corpus/fixture/freeze_listed.ll", "seed:0"): "agree",
    ("corpus/fixture/freeze_nochoice.ll", "seed:0"): "seed-unmatched",
    ("corpus/fixture/freeze_none.ll", "seed:0"): "inconclusive",
    ("corpus/fixture/seed_ub.ll", "det"): "agree",
    ("corpus/fixture/seed_ub.ll", "seed:0"): "seed-critical",
    ("corpus/fixture/seed_ub_none.ll", "seed:0"): "inconclusive",
    ("corpus/fixture/seed_uninit.ll", "seed:0"): "allowlisted",
    ("corpus/fixture/seed_dup.ll", "seed:0"): "seed-dup",
    ("corpus/fixture/stack.ll", "det"): "resource",
    ("corpus/fixture/oom.ll", "det"): "resource",
    ("corpus/fixture/kind_mismatch.ll", "det"): "agree",
    ("corpus/fixture/oseed_crash.ll", "oseed:1"): "ours-crash",
    # A det pair is judged on our det record alone, not on its sampled `outcomes`.
    ("corpus/fixture/det_strict.ll", "det"): "bug",
    ("corpus/fixture/outcome_crash.ll", "det"): "agree",
    ("corpus/fixture/outcome_crash.ll", "outcome:0"): "ours-crash",
}
EXPECT_SEEDED_METRICS = {
    "seed_inconclusive": 3,
    "resource_deaths": 2,
    "ub_kind_mismatch": 1,
    "failing": 5,
}
# Kind classification of representative messages (llubi's are its exact wording).
EXPECT_KINDS: list[tuple[str, str, set[str]]] = [
    ("oracle", "Division by zero (refine RHS to 0).", {"division"}),
    ("oracle", "Signed division overflow. LHS: -128, RHS: -1", {"overflow"}),
    ("oracle", "Switch on poison condition.", {"poison-branch"}),
    ("oracle", "Indirect branch on unlisted target BB.", {"poison-branch"}),
    (
        "oracle",
        "Memory access is out of bounds. Accessed size: 4, Address: 0x40",
        {"bounds"},
    ),
    ("oracle", "Try to access a dead memory object at address 0x10.", {"dead-object"}),
    ("oracle", "Try to write to a constant memory object: ptr 0x8.", {"read-only"}),
    (
        "oracle",
        "Misaligned memory access. Address: 0x9, Required alignment: 4.",
        {"alignment"},
    ),
    (
        "oracle",
        "Invalid memory access via a pointer with nullary provenance.",
        {"null-provenance"},
    ),
    ("oracle", "memset called with poison destination pointer.", {"null-provenance"}),
    ("oracle", "The value poison violates noundef attribute.", {"noundef-attribute"}),
    ("oracle", "The value poison violates !noundef metadata.", {"noundef-attribute"}),
    ("oracle", "The value loaded contains undefined bits.", {"noundef-attribute"}),
    (
        "oracle",
        "Mismatched byval attribute between callee and callsite.",
        {"noundef-attribute"},
    ),
    ("oracle", "double-freeing a memory object allocated at 0x10.", {"free"}),
    ("oracle", "Unreachable code.", {"unreachable-assume"}),
    (
        "oracle",
        "The pointer ptr 0x0 [nullary] violates nonnull assumption.",
        {"unreachable-assume"},
    ),
    (
        "oracle",
        "Unknown or unsupported format specifier 'm' in printf.",
        {"library-call"},
    ),
    (
        "oracle",
        "Read uninitialized or poison memory while parsing C-string at offset 0.",
        {"library-call"},
    ),
    ("oracle", "memcpy with overlapping source and destination.", {"library-call"}),
    ("oracle", "Indirect call through poison function pointer.", {"indirect-call"}),
    ("oracle", "Alloca with poison array size.", {"other"}),
    ("ours", "sdiv: divisor may be zero, or INT_MIN / -1", {"division", "overflow"}),
    ("ours", "br on poison", {"poison-branch"}),
    ("ours", "out-of-bounds access", {"bounds"}),
    ("ours", "use after free", {"dead-object"}),
    ("ours", "misaligned access", {"alignment"}),
    (
        "ours",
        "memory access through a pointer without provenance (inttoptr)",
        {"null-provenance"},
    ),
    # Boundary checks name the boundary (`checkAttrs`, `checkAttrsAll` in Sem/Frame.lean); only a
    # load's `!noundef` says "loaded" (`ValMd.apply`).
    ("ours", "argument 0 violates noundef", {"noundef-attribute"}),
    ("ours", "return value of @main violates noundef", {"noundef-attribute"}),
    (
        "ours",
        "call result violates noundef (poison from the call's metadata)",
        {"noundef-attribute"},
    ),
    ("ours", "!noundef: the loaded value is poison", {"noundef-attribute"}),
    (
        "ours",
        "argument 0 violates dereferenceable(8): out-of-bounds access",
        {"noundef-attribute", "bounds"},
    ),
    (
        "ours",
        "argument 0 violates dereferenceable(8): null pointer",
        {"noundef-attribute", "null-provenance"},
    ),
    (
        "ours",
        "argument 0 violates align 8: the pointer is misaligned under some layout",
        {"alignment"},
    ),
    ("ours", "double free", {"free"}),
    ("ours", "unreachable", {"unreachable-assume"}),
    ("ours", "llvm.assume of false or poison", {"unreachable-assume"}),
    ("ours", "printf: poison argument", {"library-call"}),
    ("ours", "call through a poison pointer", {"indirect-call", "null-provenance"}),
    ("ours", "call with a calling convention other than its callee's", {"indirect-call"}),
    ("ours", "mustprogress: a silent cycle in a mustprogress activation", {"other"}),
]


def _rec(file: str, verdict: str = "ret", value: object = 0, mode: str = "det") -> dict:
    return {
        "file": file,
        "mode": mode,
        "verdict": verdict,
        "value": value if verdict == "ret" else None,
        "stdout": "",
        "ub_message": None,
        "detail": None,
        "stage": "run",  # ignored on llubi's side; required on ours
    }


# Degenerate runs: (name, oracle records, our records, expected exit status). A run that
# compared nothing, or lost the records of a file, must not pass.
DEGENERATE: list[tuple[str, list[dict], list[dict], int]] = [
    ("clean", [_rec("a.ll"), _rec("b.ll")], [_rec("a.ll"), _rec("b.ll")], 0),
    ("ours empty", [_rec("a.ll"), _rec("b.ll")], [], 1),
    ("one file lost", [_rec("a.ll"), _rec("b.ll")], [_rec("a.ll")], 1),
    ("both empty", [], [], 1),
    (
        "nothing compared",
        [_rec("a.ll", "unsupported")],
        [_rec("a.ll", "unsupported")],
        1,
    ),
    # A duplicate oracle record fails without --files too.
    (
        "a duplicate oracle record, no --files",
        [_rec("a.ll"), _rec("b.ll"), _rec("b.ll", "ub")],
        [_rec("a.ll"), _rec("b.ll")],
        1,
    ),
    # Our `unsupported` record must say which stage rejected the file.
    (
        "an unsupported record of ours without a stage",
        [_rec("a.ll"), _rec("b.ll")],
        [
            _rec("a.ll"),
            {k: v for k, v in _rec("b.ll", "unsupported").items() if k != "stage"},
        ],
        1,
    ),
    (
        "a record of ours with an unknown stage",
        [_rec("a.ll"), _rec("b.ll")],
        [_rec("a.ll"), _rec("b.ll") | {"stage": "verify"}],
        1,
    ),
    (
        "runner.py's crash record has no stage",
        [_rec("a.ll"), _rec("b.ll")],
        [
            _rec("a.ll"),
            {k: v for k, v in _rec("b.ll", "crash").items() if k != "stage"},
        ],
        1,  # our crash is a bug
    ),
    # `corpus` counts as a whole path component only.
    ("mycorpus/ is not corpus/", [_rec("corpus/x.ll")], [_rec("mycorpus/x.ll")], 1),
    (
        "an absolute path keys as its corpus/ part",
        [_rec("corpus/x.ll")],
        [_rec("/elsewhere/corpus/x.ll")],
        0,
    ),
    # A scheduler seed is ours only: read, paired with no oracle record, reported if it crashed.
    (
        "a sched record of ours",
        [_rec("a.ll"), _rec("b.ll")],
        [_rec("a.ll"), _rec("b.ll"), _rec("a.ll", mode="sched:1")],
        0,
    ),
    (
        "a sched record on llubi's side",
        [_rec("a.ll"), _rec("b.ll"), _rec("a.ll", mode="sched:1")],
        [_rec("a.ll"), _rec("b.ll")],
        1,
    ),
    (
        "a crashed sched run of ours",
        [_rec("a.ll"), _rec("b.ll")],
        [_rec("a.ll"), _rec("b.ll"), _rec("a.ll", "crash", mode="sched:2")],
        1,
    ),
]


def _side(file: str, modes: list[str]) -> list[dict]:
    return [_rec(file, mode=m) for m in modes]


# Record coverage (`--files FILES.txt --seeds 1 --oracle-seeds 1`, files a.ll and b.ll): each
# side must have one record per listed file and mode, and none for another file or mode.
_ORC_AB = _side("a.ll", ["det", "seed:0"]) + _side("b.ll", ["det", "seed:0"])
_OURS_AB = _side("a.ll", ["det", "oseed:0"]) + _side("b.ll", ["det", "oseed:0"])
RECORDS: list[tuple[str, list[dict], list[dict], int]] = [
    ("complete", _ORC_AB, _OURS_AB, 0),
    # List lines are stripped (FILES_TRAILING is the list of this case).
    ("a list line with trailing blanks", _ORC_AB, _OURS_AB, 0),
    ("an oseed record lost", _ORC_AB, _OURS_AB[:-1], 1),
    ("a seed record lost", _ORC_AB[:-1], _OURS_AB, 1),
    ("a file lost on both sides", _ORC_AB[:2], _OURS_AB[:2], 1),
    ("a duplicate oracle record", _ORC_AB + _ORC_AB[:1], _OURS_AB, 1),
    ("a file not listed", _ORC_AB, _OURS_AB + _side("c.ll", ["det"]), 1),
    ("a mode not run", _ORC_AB, _OURS_AB + _side("a.ll", ["oseed:1"]), 1),
    ("a sched mode not run", _ORC_AB, _OURS_AB + _side("a.ll", ["sched:1"]), 1),
]


def _rejected(stage: str, detail: str) -> dict:
    return _rec("x.ll", "unsupported") | {"stage": stage, "detail": detail}


def _timeout(limit: str, detail: str) -> dict:
    return _rec("x.ll", "timeout") | {"limit": limit, "detail": detail}


def _unsup(detail: str) -> dict:
    return _rec("x.ll", "unsupported") | {"detail": detail}


# File keys: (path, key).
FILE_KEYS: list[tuple[str, str]] = [
    ("corpus/x.ll", "corpus/x.ll"),
    ("./corpus/x.ll", "corpus/x.ll"),
    ("mycorpus/x.ll", "mycorpus/x.ll"),
    ("corpus/a/corpus/x.ll", "corpus/a/corpus/x.ll"),
    ("/abs/corpus/x.ll", "corpus/x.ll"),
    ("/x/corpus/stage2/ll/u.O1.m00001.ll", "corpus/stage2/ll/u.O1.m00001.ll"),
    (str(PKG / "corpus/x.ll"), "corpus/x.ll"),
    (str(PKG / "tmp/x.ll"), "tmp/x.ll"),
    ("/tmp/dir with space/x.ll", "/tmp/dir with space/x.ll"),
    (" corpus/x.ll ", "corpus/x.ll"),
]


# Rejected valid IR: (name, llubi's record, ours, expected verdict). llubi ran the file to a value
# or UB, so LLVM's verifier accepted it, unless the file disabled the verifier.
REJECTED: list[tuple[str, dict, dict, str]] = [
    (
        "elab, not an unsupported construct",
        _rec("x.ll"),
        _rejected(
            "elab",
            "elaborate: function @main: phi %x in block %next: one entry per predecessor "
            "is required (LLVM: PHINode should have one entry for each predecessor)",
        ),
        "rejected-valid",
    ),
    (
        "wf, llubi UB",
        _rec("x.ll", "ub"),
        _rejected("wf", "wf: @main: bad"),
        "rejected-valid",
    ),
    (
        "elab, an unsupported construct",
        _rec("x.ll"),
        _rejected(
            "elab",
            "elaborate: function @main: block %0: instruction %add: unsupported "
            "floating-point arithmetic",
        ),
        "skip-ours",
    ),
    (
        "elab, unsupported data layout",
        _rec("x.ll"),
        _rejected(
            "elab", 'elaborate: unsupported data layout "E": the semantics fixes'
        ),
        "skip-ours",
    ),
    (
        "parse",
        _rec("x.ll"),
        _rejected("parse", "parse: line 9: expected a value"),
        "skip-ours",
    ),
    ("run", _rec("x.ll"), _rejected("run", "no function main"), "skip-ours"),
    (
        "llubi ran with --disable-verify",
        _rec("x.ll") | {"llubi_args": ["--deterministic", "--disable-verify"]},
        _rejected(
            "elab", "elaborate: function @main: phi %x: one entry per predecessor"
        ),
        "skip-ours",
    ),
    (
        "llubi's verifier rejected it",
        _rec("x.ll", "unsupported") | {"detail": "input rejected (verifier): broken"},
        _rejected(
            "elab", "elaborate: function @main: phi %x: one entry per predecessor"
        ),
        "skip-oracle",
    ),
    # llubi got past its verifier, then did not finish.
    (
        "wf, llubi hit --max-steps",
        _timeout("max-steps", "Exceeded maximum number of execution steps."),
        _rejected("wf", "wf: @main: bad"),
        "rejected-valid",
    ),
    (
        "wf, llubi hit --max-mem",
        _timeout("max-mem", "Insufficient stack space."),
        _rejected("wf", "wf: @main: bad"),
        "rejected-valid",
    ),
    (
        "wf, llubi: unrecognized instruction (before the skip-oracle row)",
        _unsup("unrecognized instruction: %r = call i32 @rand()"),
        _rejected("wf", "wf: @main: bad"),
        "rejected-valid",
    ),
    (
        "elab, llubi printf limitation",
        _unsup("llubi printf limitation (valid C specifier reported as UB)"),
        _rejected(
            "elab", "elaborate: function @main: phi %x: one entry per predecessor"
        ),
        "rejected-valid",
    ),
    (
        "wf, llubi run-time error",
        _unsup("error: Unsupported constant: x."),
        _rejected("wf", "wf: @main: bad"),
        "rejected-valid",
    ),
    (
        "wf, llubi found no main (after its verifier)",
        _unsup(
            "input rejected (no-entry): error: 'main' function not found in module."
        ),
        _rejected("wf", "wf: @main: bad"),
        "rejected-valid",
    ),
    (
        "wf, llubi's parser rejected it",
        _unsup(
            "input rejected (parse): llubi: x.ll:1:1: error: expected top-level entity"
        ),
        _rejected("wf", "wf: @main: bad"),
        "skip-oracle",
    ),
    (
        "wf, llubi killed by the watchdog (no evidence where)",
        _timeout("wall-clock", "killed by --timeout"),
        _rejected("wf", "wf: @main: bad"),
        "skip-ours",
    ),
    (
        "wf, llubi crashed (no evidence where)",
        _rec("x.ll", "crash") | {"detail": "signal 11"},
        _rejected("wf", "wf: @main: bad"),
        "skip-oracle",
    ),
    # Spellings of llubi's --disable-verify.
    *(
        (
            f"wf, llubi ran with {flag}",
            _rec("x.ll") | {"llubi_args": ["--deterministic", flag]},
            _rejected("wf", "wf: @main: bad"),
            want,
        )
        for flag, want in (
            ("-disable-verify", "skip-ours"),
            ("--disable-verify=true", "skip-ours"),
            ("-disable-verify=1", "skip-ours"),
            ("--disable-verify=True", "skip-ours"),
            ("--disable-verify=false", "rejected-valid"),
            ("-disable-verify=0", "rejected-valid"),
            ("--disable-verify-each", "rejected-valid"),  # another option
        )
    ),
    # Our crash is a bug whatever llubi did.
    *(
        (f"our crash, llubi {what}", orc, _rec("x.ll", "crash"), "bug")
        for what, orc in (
            (
                "timeout",
                _timeout("max-steps", "Exceeded maximum number of execution steps."),
            ),
            ("unsupported", _unsup("unrecognized instruction: call @rand")),
            ("crash", _rec("x.ll", "crash")),
            ("verifier rejection", _unsup("input rejected (verifier): broken")),
        )
    ),
    # The `unsupported` marker by structure, not by substring.
    (
        "elab, a quoted name containing ': unsupported'",
        _rec("x.ll"),
        _rejected(
            "elab",
            'elaborate: function @main: block %"b: unsupported": phi %x: one entry per '
            "predecessor is required",
        ),
        "rejected-valid",
    ),
    (
        "elab, an unquoted name forging a cause in front of the chain",
        _rec("x.ll"),
        _rejected(
            "elab",
            "elaborate: function @main: block %b: unsupported x: instruction %y: "
            "checker: bad",
        ),
        "rejected-valid",
    ),
    (
        "elab, 'unsupported' later in the message only",
        _rec("x.ll"),
        _rejected(
            "elab",
            "elaborate: function @main: phi %x in block %b: one entry per predecessor "
            "(see: unsupported cases)",
        ),
        "rejected-valid",
    ),
    (
        "elab, unsupported at an unreachable block",
        _rec("x.ll"),
        _rejected(
            "elab",
            "elaborate: function @main: unreachable block %u: unsupported: %v reads itself",
        ),
        "skip-ours",
    ),
    (
        "elab, unsupported operand bundle at an unnamed instruction",
        _rec("x.ll"),
        _rejected(
            "elab",
            "elaborate: function @f: block %0: instruction 1: unsupported operand bundle "
            '"nonnull": IR.Call has no field for it',
        ),
        "skip-ours",
    ),
    (
        "elab, a wf-like message (not the elaborator's)",
        _rec("x.ll"),
        _rejected("elab", "wf: unsupported x"),
        "rejected-valid",
    ),
]


# Our `cut` runs (`Outcome.cut`): a run that breaks a named assumption about the environment is
# not one of the program's runs; and our `launch-failure` records, a launch whose threads never
# ran. (name, llubi's records, our record, expected verdict per mode); both sides go through
# `load`, which takes these from our side only, and `launch-failure` from no `outcomes` entry.
_CUT_WHY = (
    "callbacks-within-attributes: a callback frees the object of a nofreeobj argument of the "
    "external"
)
_CUT = _rec("x.ll", "cut") | {"detail": _CUT_WHY}
_OUT_RET = {"verdict": "ret", "value": 0, "stdout": "", "ub_message": None, "modes": ["det"]}
_OUT_CUT = {"verdict": "cut", "value": None, "stdout": "", "ub_message": None}
_LAUNCH = _rec("k.ll", "launch-failure") | {
    "detail": "launch failure: 2048 threads in a group, past the kernel's maxntid 1024"
}
CUT: list[tuple[str, list[dict], dict, dict[str, str]]] = [
    ("a cut record", [_rec("x.ll")], _CUT, {"det": "skip-ours"}),
    ("a cut record, llubi UB", [_rec("x.ll", "ub")], _CUT, {"det": "skip-ours"}),
    ("llubi crashed (skip-oracle first)", [_rec("x.ll", "crash")], _CUT, {"det": "skip-oracle"}),
    (
        "a cut det record, seeded pair",
        [_rec("x.ll"), _rec("x.ll", "ub", mode="seed:0")],
        _CUT,
        {"det": "skip-ours", "seed:0": "skip-ours"},
    ),
    # A `cut` outcome entry is a sample that produced no behaviour: not llubi's seeded UB.
    (
        "a cut outcome entry",
        [_rec("x.ll"), _rec("x.ll", "ub", mode="seed:0")],
        _rec("x.ll")
        | {
            "outcomes": [_OUT_RET, _OUT_CUT | {"modes": ["oseed:1"]}],
            "outcomes_complete": False,
        },
        {"det": "agree", "seed:0": "seed-critical"},
    ),
    ("a launch-failure record", [_rec("k.ll")], _LAUNCH, {"det": "skip-ours"}),
    ("a launch-failure record, llubi UB", [_rec("k.ll", "ub")], _LAUNCH, {"det": "skip-ours"}),
]


def cut_self_test() -> list[str]:
    """Check `CUT` through `load` and `compare`, and that `load` refuses llubi's `cut` and
    `launch-failure`, and a `launch-failure` `outcomes` entry of ours."""
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:

        def loaded(side: str, recs: list[dict]) -> list[dict]:
            path = Path(tmp) / f"{side}.jsonl"
            path.write_text("".join(json.dumps(r) + "\n" for r in recs), encoding="utf-8")
            return load(str(path), side)

        for name, orc, ours, want in CUT:
            try:
                res = compare(loaded("oracle", orc), loaded("ours", [ours]), [])
            except AssertionError as e:  # a record `load` refuses
                errors.append(f"cut {name!r}: {e}")
                continue
            got = {r["mode"]: r["verdict"] for r in res}
            if got != want:
                errors.append(f"cut {name!r}: got {got}, expected {want}")
            for r in res:
                why = f"{ours['verdict']}: {ours['detail']}"
                if r["verdict"] == "skip-ours" and r["reason"] != why:
                    errors.append(f"cut {name!r}: {r['mode']} reason {r['reason']!r}")
        out_launch = _OUT_CUT | {"verdict": "launch-failure"}
        for side, name, recs in (
            ("oracle", "a cut record", [_CUT]),
            ("oracle", "a cut outcome entry", [_rec("x.ll") | {"outcomes": [_OUT_CUT]}]),
            ("oracle", "a launch-failure record", [_LAUNCH]),
            ("ours", "a launch-failure outcome entry", [_rec("k.ll") | {"outcomes": [out_launch]}]),
        ):
            try:
                loaded(side, recs)
                errors.append(f"cut: {name} of {side} was loaded")
            except AssertionError:
                pass
    return errors


# Our run's other input and output (`OUR_IO`): (name, llubi's record, our record, the expected
# verdict, or None when `load` must refuse a side). The verdict reads neither side's `stderr`:
# llubi's is its own diagnostics, ours the program's descriptor 2.
_ASSERT = "x.c:3: int main(void): Assertion `0' failed.\n"
_IO = {"stderr": _ASSERT, "outputs": {"3": "log\n"}, "inputs_used": {"0": "7\n"}}
IO: list[tuple[str, dict, dict, str | None]] = [
    ("ours without the fields (an older interpreter)", _rec("x.ll"), _rec("x.ll"), "agree"),
    ("ours with the fields", _rec("x.ll"), _rec("x.ll") | _IO, "agree"),
    ("llubi's stderr, ours empty", _rec("x.ll") | {"stderr": "Stacktrace:\n"},
     _rec("x.ll") | {"stderr": ""}, "agree"),
    ("llubi's stderr empty, ours not", _rec("x.ll") | {"stderr": ""},
     _rec("x.ll") | {"stderr": _ASSERT}, "agree"),
    ("our UB with a stderr", _rec("x.ll", "ub"), _rec("x.ll", "ub") | _IO, "agree"),
    ("our stderr not a string", _rec("x.ll"), _rec("x.ll") | {"stderr": None}, None),
    ("our outputs a list", _rec("x.ll"), _rec("x.ll") | {"outputs": ["log\n"]}, None),
    ("an output not a string", _rec("x.ll"), _rec("x.ll") | {"outputs": {"3": 1}}, None),
    ("an input from a named descriptor", _rec("x.ll"),
     _rec("x.ll") | {"inputs_used": {"stdin": ""}}, None),
    ("llubi's record with outputs", _rec("x.ll") | {"outputs": {}}, _rec("x.ll"), None),
]


def io_self_test() -> list[str]:
    """Check `IO` through `load` and `compare`, and the defaults of `our_io`."""
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:

        def loaded(side: str, rec: dict) -> list[dict]:
            path = Path(tmp) / f"{side}.jsonl"
            path.write_text(json.dumps(rec) + "\n", encoding="utf-8")
            return load(str(path), side)

        for name, orc, ours, want in IO:
            try:
                got = compare(loaded("oracle", orc), loaded("ours", ours), [])[0]["verdict"]
            except AssertionError as e:  # a record `load` refuses
                if want is not None:
                    errors.append(f"io {name!r}: {e}")
                continue
            if got != want:
                errors.append(f"io {name!r}: got {got}, expected {want or 'refused by load'}")
    if our_io(_rec("x.ll")) != ("", {}, {}) or our_io(_IO) != tuple(_IO.values()):
        errors.append(f"our_io: got {our_io(_rec('x.ll'))} and {our_io(_IO)}")
    return errors


def degenerate_self_test() -> list[str]:
    """Run main() on each DEGENERATE and RECORDS case and check its exit status."""
    errors = []
    cases = [(n, o, u, w, []) for n, o, u, w in DEGENERATE]
    cases += [
        (n, o, u, w, ["--seeds", "1", "--oracle-seeds", "1"]) for n, o, u, w in RECORDS
    ]
    with tempfile.TemporaryDirectory() as tmp:
        files = Path(tmp) / "files.txt"
        files.write_text("a.ll\nb.ll\n", encoding="utf-8")
        trailing = Path(tmp) / "files-trailing.txt"
        trailing.write_text("a.ll \n\tb.ll\t\n  \n", encoding="utf-8")
        for name, orc, ours, want, extra in cases:
            if extra:
                lst = trailing if "trailing" in name else files
                extra = [*extra, "--files", str(lst)]
            paths = []
            for side, recs in (("oracle", orc), ("ours", ours)):
                path = Path(tmp) / f"{side}.jsonl"
                path.write_text(
                    "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in recs),
                    encoding="utf-8",
                )
                paths.append(str(path))
            with contextlib.redirect_stdout(io.StringIO()):
                try:
                    got = main([*paths, "--details", "none", *extra])
                except AssertionError:  # malformed input: Python exits 1
                    got = 1
            if got != want:
                errors.append(f"degenerate {name!r}: exit {got}, expected {want}")
    return errors


# Rule 8 (`STRICTER_RULE`): llubi's UB on a run LangRef defines, reviewed for one file. It makes
# that row (llubi `ub`, no `ub` of ours) `allowlisted` for its exact file and llubi message only.
STRICT_FILE = "corpus/fixture/dead_load.ll"
STRICT_MSG = "Try to access a dead memory object at address 0x8."
STRICT_LINE = (
    f"8 | {STRICT_FILE} | ^Try to access a dead memory object at address 0x[0-9a-f]+\\.$ | "
    "LangRef c46feed:3830-3831: a load from a dead stack object is poison"
)
# (name, rule lines, llubi record fields, our record fields, expected verdict)
STRICTER: list[tuple[str, list[str], dict, dict, str]] = [
    ("matched", [STRICT_LINE], {}, {}, "allowlisted"),
    ("no rule", [], {}, {}, "critical"),
    (
        "another llubi message",  # the rule matches nothing (`allowlist_unused`)
        [STRICT_LINE],
        {"ub_message": "Memory access is out of bounds. Accessed size: 4, Address: 0x8"},
        {},
        "critical",
    ),
    (
        "another file",
        [STRICT_LINE],
        {"file": "corpus/fixture/dead_load2.ll"},
        {"file": "corpus/fixture/dead_load2.ll"},
        "critical",
    ),
    (
        "not for an over-approximation",
        [STRICT_LINE],
        {"verdict": "ret", "value": 0, "ub_message": None},
        {"verdict": "ub", "value": None, "ub_message": "use after free"},
        "bug",
    ),
]
# Rule 8 lines that `load_allowlist` refuses: a glob, a regex not anchored at both ends.
STRICTER_REFUSED = [
    "8 | corpus/fixture/*.ll | ^Try to access a dead memory object.*$ | a glob",
    f"8 | {STRICT_FILE} | Try to access a dead memory object | not anchored",
    f"8 | {STRICT_FILE} | ^Try to access a dead memory object | not anchored at the end",
]


# Untestable files (corpus/untestable.tsv): (name, file text, llubi's verdict and detail,
# whether `untestable` names the row's feature) over UNTESTABLE_ROWS.
_PARSE = "input rejected (parse): x.ll:1:23: error: expected ')' at end of argument list"
UNTESTABLE_ROWS = (
    Untestable("attr", "rejected", re.compile(r"(?<![!\w.])nofreeobj\b"), "c46feed:1"),
    Untestable("md", "ignored", re.compile(r"!nofreeobj\b"), "c46feed:2"),
)
_ATTR = "define void @f(ptr nofreeobj %p) {\n  ret void\n}\n"
_MD = "define ptr @f(i64 %a) {\n  %p = inttoptr i64 %a to ptr, !nofreeobj !0\n  ret ptr %p\n}\n"
UNTESTABLE_CASES: list[tuple[str, str, str, str | None, str | None]] = [
    ("rejected feature, llubi rejected it", _ATTR, "unsupported", _PARSE, "attr"),
    ("rejected feature, llubi ran it", _ATTR, "ret", None, None),
    ("rejected feature, llubi's run-time unsupported", _ATTR, "unsupported", "error: x", None),
    ("in a comment only", "; nofreeobj\n" + _ATTR.replace("nofreeobj ", ""), "unsupported",
     _PARSE, None),
    ("after a string holding ';'", '@s = constant [2 x i8] c";a"\n' + _ATTR, "unsupported",
     _PARSE, "attr"),
    ("ignored feature, llubi ran it", _MD + "!0 = !{}\n", "ret", None, "md"),
    ("no feature", "define i32 @main() {\n  ret i32 0\n}\n", "unsupported", _PARSE, None),
]


def untestable_self_test() -> list[str]:
    """Check `untestable` on UNTESTABLE_CASES, the package's table, and its route in `gate`."""
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        for i, (name, text, ov, detail, want) in enumerate(UNTESTABLE_CASES):
            path = Path(tmp) / f"u{i}.ll"
            path.write_text(text, encoding="utf-8")
            orc = _rec(str(path), ov) | {"detail": detail}
            why = untestable(orc, UNTESTABLE_ROWS)
            got = None if why is None else why.split(": ", 1)[1].split(" (", 1)[0]
            if got != want:
                errors.append(f"untestable {name!r}: got {why!r}, expected {want}")
        bad = Path(tmp) / "bad.tsv"
        bad.write_text("feature\trejected\tx\n", encoding="utf-8")
        try:
            load_untestable(bad)
            errors.append("untestable: a 3-column row was accepted")
        except AssertionError:
            pass
        rows = load_untestable(UNTESTABLE)
        if not rows or any(not r.feature or not r.where for r in rows):
            errors.append(f"untestable: {UNTESTABLE} has no row or an empty column")
        # The package's table, through `gate`: llubi's parse rejection of a file using the
        # `nofreeobj` attribute is untestable; a crash of ours is still a bug.
        path = Path(tmp) / "nofreeobj.ll"
        path.write_text(_ATTR, encoding="utf-8")
        orc = _rec(str(path), "unsupported") | {"detail": _PARSE}
        ours = _rejected("parse", "parse: unknown attribute") | {"file": str(path)}
        for theirs, want_v in ((ours, "untestable"), (_rec(str(path), "crash"), "bug")):
            got_v = compare([orc], [theirs | {"file": str(path)}], [])[0]["verdict"]
            if got_v != want_v:
                errors.append(f"untestable via gate: got {got_v}, expected {want_v}")
    return errors


def stricter_self_test() -> list[str]:
    """Check rule 8's route on one-record runs (`STRICTER`) and its refusals at load."""
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:

        def rules_of(lines: list[str]) -> list[Rule]:
            path = Path(tmp) / "allowlist.txt"
            path.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
            return load_allowlist(str(path))

        for name, lines, orc_fields, ours_fields, want in STRICTER:
            rules = rules_of(lines)
            orc = _rec(STRICT_FILE, "ub") | {"ub_message": STRICT_MSG} | orc_fields
            ours = _rec(STRICT_FILE) | ours_fields
            res = compare([orc], [ours], rules)
            got = res[0]["verdict"]
            if got != want:
                errors.append(f"stricter {name!r}: got {got}, expected {want}")
            unused = metrics([orc], [ours], res, rules)["allowlist_unused"]
            if len(unused) != (1 if lines and want != "allowlisted" else 0):
                errors.append(f"stricter {name!r}: rules unused {unused}")
        for line in STRICTER_REFUSED:
            try:
                rules_of([line])
            except AssertionError:
                continue
            errors.append(f"stricter: rule accepted: {line!r}")
    return errors


def self_test() -> int:
    errors: list[str] = []
    rules = load_allowlist(str(TESTDATA / "allowlist.txt"))

    def check(name: str, results: list[dict], expect: dict) -> None:
        got = {(r["file"], r["mode"]): r["verdict"] for r in results}
        for key, v in expect.items():
            if got.get(key) != v:
                errors.append(f"{name}: {key}: got {got.get(key)}, expected {v}")

    orc = load(str(TESTDATA / "oracle-stage0.jsonl"), "oracle")
    res = compare(orc, load(str(TESTDATA / "ours-flipped.jsonl"), "ours"), rules)
    counts = dict(Counter(r["verdict"] for r in res))
    if counts != EXPECT_FLIPPED_COUNTS:
        errors.append(f"flipped: counts {counts}, expected {EXPECT_FLIPPED_COUNTS}")
    check("flipped", res, EXPECT_FLIPPED)

    orc = load(str(TESTDATA / "oracle-seeded.jsonl"), "oracle")
    ours = load(str(TESTDATA / "ours-seeded.jsonl"), "ours")
    res = compare(orc, ours, rules)
    check("seeded", res, EXPECT_SEEDED)
    m = metrics(orc, ours, res, rules)
    for k, v in EXPECT_SEEDED_METRICS.items():
        if m[k] != v:
            errors.append(f"seeded: metric {k} = {m[k]}, expected {v}")

    errors += degenerate_self_test()
    errors += stricter_self_test()
    errors += untestable_self_test()
    errors += cut_self_test()
    errors += io_self_test()
    # The cases name a readable file without `: ` names, so `unsupported_construct` can run
    # its forged-name check; an unreadable file fails closed (checked below).
    with tempfile.TemporaryDirectory() as tmp:
        plain = Path(tmp) / "x.ll"
        plain.write_text("define i32 @main() {\n  ret i32 0\n}\n")
        for name, orc_rec, ours_rec, want in REJECTED:
            orc_r, ours_r = (r | {"file": str(plain)} for r in (orc_rec, ours_rec))
            got = compare([orc_r], [ours_r], [])[0]["verdict"]
            if got != want:
                errors.append(f"rejected {name!r}: got {got}, expected {want}")
    for name, file in (("unreadable file", "/nonexistent/x.ll"), ("no file", None)):
        if unsupported_construct("elaborate: function @f: unsupported x: bad type", file):
            errors.append(f"unsupported_construct with {name}: not failed closed")

    for path, key in FILE_KEYS:
        if file_key(path) != key:
            errors.append(f"file_key({path!r}) = {file_key(path)!r}, expected {key!r}")
    # A name containing ': ' in the source makes an elaborator message ambiguous.
    with tempfile.TemporaryDirectory() as tmp:
        for name, text, want in (
            (
                "quoted",
                'define i32 @main() {\n%"b: unsupported x":\n  ret i32 0\n}\n',
                True,
            ),
            ("escaped", 'define i32 @"m\\3A\\20x"() {\n  ret i32 0\n}\n', True),
            ("comment", '; @"a: b"\ndefine i32 @main() {\n  ret i32 0\n}\n', False),
            ("plain", "define i32 @main() {\n  ret i32 0\n}\n", False),
        ):
            path = Path(tmp) / f"{name}.ll"
            path.write_text(text, encoding="utf-8")
            if colon_names(str(path)) != want:
                errors.append(
                    f"colon_names {name}: got {colon_names(str(path))}, want {want}"
                )
            rej = _rejected(
                "elab",
                "elaborate: function @main: block %b: unsupported x: one entry per "
                "predecessor is required",
            ) | {"file": str(path)}
            got = compare([_rec(str(path))], [rej], [])[0]["verdict"]
            if got != ("rejected-valid" if want else "skip-ours"):
                errors.append(f"colon-name source {name}: got {got}")
        if colon_names(str(Path(tmp) / "missing.ll")) is not None:
            errors.append("colon_names of a missing file must be None")

    for side, msg, kinds in EXPECT_KINDS:
        got = ub_kinds(msg, LLUBI_KINDS if side == "oracle" else OUR_KINDS)
        if got != kinds:
            errors.append(
                f"kinds: {side} {msg!r}: got {sorted(got)}, expected {sorted(kinds)}"
            )

    for e in errors:
        print("FAIL", e)
    n = len(EXPECT_FLIPPED) + 1 + len(EXPECT_SEEDED) + len(EXPECT_SEEDED_METRICS)
    n += len(EXPECT_KINDS) + len(DEGENERATE) + len(RECORDS) + len(REJECTED)
    n += len(FILE_KEYS) + 4 * 2 + 1
    n += 2 * len(STRICTER) + len(STRICTER_REFUSED)
    n += len(UNTESTABLE_CASES) + 4
    n += len(CUT) + 4
    n += len(IO) + 1
    print(
        f"compare self-test: {'FAILED' if errors else 'ok'} ({len(errors)} errors, {n} checks)"
    )
    return 1 if errors else 0


# ---------------------------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Apply the verdict table to oracle vs ours."
    )
    ap.add_argument("oracle", nargs="?")
    ap.add_argument("ours", nargs="?")
    ap.add_argument("--allowlist", default=None)
    ap.add_argument(
        "--details", choices=("all", "problems", "none"), default="problems"
    )
    ap.add_argument(
        "--jsonl", default=None, help="also write one JSON object per result here"
    )
    ap.add_argument("--summary-json", default=None, help="write the metrics here")
    ap.add_argument(
        "--files",
        default=None,
        help="the file list both sides ran (one path per line): fail unless each side has "
        "exactly one record per listed file and mode",
    )
    ap.add_argument(
        "--seeds", type=int, default=0, help="with --files: llubi's modes seed:0..K-1"
    )
    ap.add_argument(
        "--oracle-seeds",
        type=int,
        default=0,
        help="with --files: our modes oseed:0..K-1",
    )
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if not (opts.oracle and opts.ours):
        ap.error("ORACLE.jsonl and OURS.jsonl are required")

    orc_recs = load(opts.oracle, "oracle")
    ours_recs = load(opts.ours, "ours")
    rules = load_allowlist(opts.allowlist)
    results = compare(orc_recs, ours_recs, rules)
    m = metrics(orc_recs, ours_recs, results, rules)
    if opts.files:
        files = Path(opts.files).read_text(encoding="utf-8").splitlines()
        # List lines are stripped, as oracle.py and runner.py read them.
        files = [f.strip() for f in files if f.strip()]
        m["record_gaps"] = record_gaps(
            files,
            orc_recs,
            "oracle",
            ["det"] + [f"seed:{n}" for n in range(opts.seeds)],
        ) + record_gaps(
            files,
            ours_recs,
            "ours",
            ["det"] + [f"oseed:{n}" for n in range(opts.oracle_seeds)],
        )

    if opts.jsonl:
        with open(opts.jsonl, "w", encoding="utf-8") as fh:
            for r in results:
                fh.write(json.dumps(r, ensure_ascii=False) + "\n")
    if opts.summary_json:
        with open(opts.summary_json, "w", encoding="utf-8") as fh:
            fh.write(json.dumps(m, ensure_ascii=False, indent=1) + "\n")
    quiet = ("agree", "skip-oracle", "skip-ours", "seed-dup")
    if opts.details != "none":
        for r in results:
            mismatch = r["ub_kind"] and r["ub_kind"]["match"] == "mismatch"
            if opts.details == "all" or r["verdict"] not in quiet:
                print(f"{r['verdict']:<14} {r['mode']:<8} {r['file']}: {r['reason']}")
            if mismatch:
                k = r["ub_kind"]
                print(
                    f"{'ub-kind':<14} {r['mode']:<8} {r['file']}: llubi {k['oracle']}, "
                    f"ours {k['ours']} (soft)"
                )
    print_summary(m)
    return exit_status(m)


if __name__ == "__main__":
    sys.exit(main())
