#!/usr/bin/env python3
"""Cards of the validation campaign (`bench/cases/README.md`): parse and validate.

Usage (from the package root, `lean/`):
    python3 -I scripts/cases/card.py validate [--refs DIR] PATH...
    python3 -I scripts/cases/card.py dump CARD.yaml
    python3 -I scripts/cases/card.py --self-test

`validate` takes cards (`*.yaml`) and family directories (every `*.yaml` in them). It prints one
line per problem and exits 1 if there is any. With `--refs DIR` (or `$LLVM2LEAN_REFS`), the directory holding the pinned
`LangRef-c46feed.md`, `UndefinedBehavior-c46feed.md` and `Atomics-c46feed.md`, every citation's
lines must exist in the cited file.

The cards use a YAML subset (README, *The YAML subset*), parsed here without a YAML library.
Python 3 stdlib only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True  # no __pycache__ in scripts/difftest (not ours)
PKG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PKG / "scripts" / "difftest"))
from compare import UB_KINDS  # noqa: E402

LEVELS = ("O0", "O0nfl", "O1", "O2", "O2nv")  # O0nfl: opt-in (README, *Levels*)
# `ret` values besides 0..255: `any` (not compared), `undef` (LangRef's undef: any 0..255; LLVM2Lean's
# poison for it is accepted with a warning, docs: readings of LangRef, "undef read as poison"),
# `poison`, `abort`.
RET_WORDS = ("poison", "abort", "any", "undef")
# The most sampled runs a card may ask for in one mode: `outcomes` K (seeds or schedules 1..K) and
# `oracle_sweep` N (README, *Modes*). Each costs one run of the program, per level.
MAX_SAMPLES = 256
MODULE_CONDITIONS = ("noTags", "noForeignLimits", "noProgressDuties")
VERDICTS = ("ret", "ub", "unsupported", "diverges", "deadlock", "outcomes")
OUTCOME_VERDICTS = ("ret", "ub", "unsupported", "diverges", "deadlock")
ORACLES = ("native", "llubi", "asan", "ubsan", "msan", "tsan", "genmc", "dartagnan", "herd7")
MODE_KEYS = ("det", "outcomes", "oracle_seeds", "fail_seeds", "layout_seeds", "env_seeds", "env_lists", "oracle_lists", "oracle_sweep", "sched_seeds", "races", "race_rule")
INPUT_MECHANISMS = ("constants", "argc", "noinline", "env_list", "harness")
RE_VOLATILE = re.compile(r"\bvolatile\b")
ENTRY_KEYS = ("ir", *LEVELS, "sc", "c")
PROOF_KINDS = (
    "functional", "ub-free", "ub-presence", "termination", "non-termination", "mustprogress",
    "stack-bound", "race-free", "weak-outcome", "deadlock",
)

ASPECTS = frozenset(
    f"{group}.{name}"
    for group, names in {
        "int": "overflow division shift poison undef freeze intrinsic select",
        "memory": "bounds gep provenance alias align uninit padding punning intrinsic stack inttoptr",
        "heap": "malloc free uaf realloc null struct",
        "call": "direct indirect recursion abi variadic libc exit attributes",
        "cxx": "object virtual exceptions static_init",
        "loop": "counted search nested",
        "progress": "termination divergence mustprogress recursion",
        "fp": "arith nan convert fastmath fma libm x87",
        "thread": "create_join mutex condvar deadlock exit tls once barrier",
        "atomics": "relaxed relacq seqcst fence rmw cmpxchg mixed_size litmus",
        "race": "plain atomic_plain free rule",
        "gpu": "barrier shared race",
        "frontend": "rust cxxstdlib",
        "opt": "levels",
    }.items()
    for name in names.split()
)

TOP_KEYS = {
    "id": True, "family": True, "title": True, "src": False, "aspects": True, "levels": True,
    "cflags": False, "expected": True, "modes": True, "fuel": False, "timeout": False,
    "oracles": True, "llvm2lean": False, "proofs": False, "mutants": False, "notes": False,
    "planted": False, "inputs": False, "system_headers": False, "module_conditions": False,
    "link_libc": False,
}
RE_ID = re.compile(r"^[a-z0-9_]+$")
# The forms of a `cite` entry (README, *Expected behaviour*). Where LLVM2Lean departs from LangRef,
# a card cites the manual's section on it, in the manual's form (`docs: <chapter>, "<heading>"`);
# the pattern escapes that colon, so that FVM's scripts/citations.py does not read it as a citation.
RE_CITE = re.compile(
    r"^(?:LangRef c46feed:(?P<lr>\d+(?:-\d+)?)"
    r"|UndefinedBehavior\.md:(?P<ub>\d+(?:-\d+)?)"
    r"|Atomics\.md:(?P<at>\d+(?:-\d+)?)"
    r"|(?:C(?:11|17|23)|C\+\+(?:17|20|23)) \S.*"
    r"|\[[a-z.]+\].*"
    r'|docs\: [^,"]+(?:, "[^"]+")?'
    r"|Interp\.lean .+)$"
)
REF_FILES = {"lr": "LangRef-c46feed.md", "ub": "UndefinedBehavior-c46feed.md", "at": "Atomics-c46feed.md"}
RE_STATUS = re.compile(r"^(todo|proved|proved-with-hyps|blocked:\S.*)$")


# ---------------------------------------------------------------------------------------------
# The YAML subset


class YamlError(Exception):
    pass


def _strip_comment(line: str) -> str:
    """`line` without a trailing `# comment` (a `#` at the start or after a blank, outside quotes)."""
    quote, i = None, 0
    while i < len(line):
        ch = line[i]
        if quote:
            if ch == "\\" and quote == '"':
                i += 1  # skip the escaped character
            elif ch == quote:
                quote = None
        elif ch in "\"'" and (i == 0 or line[i - 1] in " \t[{,:-"):
            quote = ch
        elif ch == "#" and (i == 0 or line[i - 1] in " \t"):
            return line[:i].rstrip()
        i += 1
    return line.rstrip()


def _split_flow(body: str, where: str) -> list[str]:
    """The top-level comma-separated items of a flow collection's body."""
    items, depth, quote, cur, i = [], 0, None, "", 0
    while i < len(body):
        ch = body[i]
        if quote:
            cur += ch
            if ch == "\\" and quote == '"' and i + 1 < len(body):
                cur += body[i + 1]
                i += 1
            elif ch == quote:
                quote = None
        elif ch in "\"'" and (not cur.strip() or cur.rstrip().endswith(":")):  # a value's quote
            quote = ch
            cur += ch
        elif ch in "[{":
            depth += 1
            cur += ch
        elif ch in "]}":
            depth -= 1
            cur += ch
        elif ch == "," and depth == 0:
            items.append(cur.strip())
            cur = ""
        else:
            cur += ch
        i += 1
    if quote or depth:
        raise YamlError(f"{where}: unbalanced flow collection")
    if cur.strip():
        items.append(cur.strip())
    return items


def _unquote_double(s: str, where: str) -> str:
    out, i = [], 0
    esc = {"n": "\n", "t": "\t", "\\": "\\", '"': '"', "r": "\r", "0": "\0"}
    while i < len(s):
        ch = s[i]
        if ch == "\\":
            if i + 1 >= len(s) or s[i + 1] not in esc:
                raise YamlError(f"{where}: unknown escape in {s!r}")
            out.append(esc[s[i + 1]])
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _split_key(text: str) -> tuple[str, str] | None:
    """`key: value` (or `key:`) as (key, value), else None."""
    m = re.match(r"^([A-Za-z_][A-Za-z0-9_.\-]*):(?:\s+(.*))?$", text)
    if not m:
        return None
    return m.group(1), (m.group(2) or "").strip()


def scalar(text: str, where: str) -> object:
    t = text.strip()
    if t == "":
        return None
    if t[0] == '"':
        if len(t) < 2 or t[-1] != '"':
            raise YamlError(f"{where}: unterminated string {t!r}")
        return _unquote_double(t[1:-1], where)
    if t[0] == "'":
        if len(t) < 2 or t[-1] != "'":
            raise YamlError(f"{where}: unterminated string {t!r}")
        return t[1:-1].replace("''", "'")
    if t[0] == "[":
        if t[-1] != "]":
            raise YamlError(f"{where}: a flow sequence must end on its line: {t!r}")
        return [scalar(x, where) for x in _split_flow(t[1:-1], where)]
    if t[0] == "{":
        if t[-1] != "}":
            raise YamlError(f"{where}: a flow mapping must end on its line: {t!r}")
        out: dict = {}
        for item in _split_flow(t[1:-1], where):
            kv = _split_key(item)
            if kv is None:
                raise YamlError(f"{where}: not a `key: value` pair: {item!r}")
            if kv[0] in out:
                raise YamlError(f"{where}: duplicate key {kv[0]!r}")
            out[kv[0]] = scalar(kv[1], where)
        return out
    if t[0] in "&*!|>%@`":
        raise YamlError(f"{where}: unsupported YAML ({t[0]!r}): {t!r}")
    if t in ("null", "~"):
        return None
    if t in ("true", "false"):
        return t == "true"
    if re.fullmatch(r"-?\d+", t):
        return int(t)
    if re.fullmatch(r"-?\d+\.\d+", t):
        return float(t)
    return t


def load_yaml(text: str, name: str = "<string>") -> object:
    """Parse the README's YAML subset."""
    raw = text.split("\n")
    lines = []  # (lineno, indent, content)
    for n, line in enumerate(raw, 1):
        if "\t" in line[: len(line) - len(line.lstrip())]:
            raise YamlError(f"{name}:{n}: tab in indentation")
        content = _strip_comment(line)
        if content.strip():
            lines.append((n, len(content) - len(content.lstrip()), content.strip()))
    pos = 0

    def where() -> str:
        return f"{name}:{lines[pos][0]}" if pos < len(lines) else f"{name}:end"

    def literal(parent_indent: int, after_lineno: int) -> str:
        """A `|` block: the raw lines after `after_lineno` indented deeper than the parent."""
        nonlocal pos
        body, indent = [], None
        n = after_lineno  # 1-based index of the next raw line is n + 1
        while n < len(raw):
            line = raw[n]
            if line.strip() == "":
                body.append("")
                n += 1
                continue
            ind = len(line) - len(line.lstrip())
            if ind <= parent_indent:
                break
            indent = ind if indent is None else indent
            if ind < indent:
                raise YamlError(f"{name}:{n + 1}: block literal dedented")
            body.append(line[indent:].rstrip())
            n += 1
        while pos < len(lines) and lines[pos][0] <= n:
            pos += 1
        while body and body[-1] == "":
            body.pop()
        return "\n".join(body) + "\n"

    def value_after(text: str, indent: int, lineno: int) -> object:
        """The value of `key: text` or `- text`, maybe a nested block on the next lines."""
        nonlocal pos
        if text == "|":
            return literal(indent, lineno)
        if text:
            return scalar(text, f"{name}:{lineno}")
        if pos < len(lines) and lines[pos][1] > indent:
            return block(lines[pos][1])
        if pos < len(lines) and lines[pos][1] == indent and lines[pos][2].startswith("- "):
            return block(indent)  # a sequence at the key's own indentation
        return None

    def block(indent: int) -> object:
        nonlocal pos
        if lines[pos][2] == "-" or lines[pos][2].startswith("- "):
            seq = []
            while pos < len(lines) and lines[pos][1] == indent and (
                lines[pos][2] == "-" or lines[pos][2].startswith("- ")
            ):
                lineno, _, content = lines[pos]
                item = content[1:].strip()
                kv = _split_key(item) if not item.startswith(("{", "[", '"', "'")) else None
                if kv is not None:
                    # `- key: v` opens a mapping whose other keys sit at indent + 2
                    sub = indent + 2
                    lines[pos] = (lineno, sub, item)
                    seq.append(mapping(sub))
                else:
                    pos += 1
                    seq.append(value_after(item, indent, lineno))
            return seq
        return mapping(indent)

    def mapping(indent: int) -> dict:
        nonlocal pos
        out: dict = {}
        while pos < len(lines) and lines[pos][1] == indent:
            lineno, _, content = lines[pos]
            if content.startswith("- "):
                break
            kv = _split_key(content)
            if kv is None:
                raise YamlError(f"{name}:{lineno}: expected `key: value`, got {content!r}")
            key, text = kv
            if key in out:
                raise YamlError(f"{name}:{lineno}: duplicate key {key!r}")
            pos += 1
            out[key] = value_after(text, indent, lineno)
        if pos < len(lines) and lines[pos][1] > indent:
            raise YamlError(f"{where()}: unexpected indentation")
        return out

    if not lines:
        return None
    result = block(lines[0][1])
    if pos < len(lines):
        raise YamlError(f"{where()}: unexpected content {lines[pos][2]!r}")
    return result


# ---------------------------------------------------------------------------------------------
# Cards


def card_source(card_path: Path, card: dict) -> Path:
    d = card_path.parent / "src"
    if card.get("src"):
        return d / card["src"]
    for ext in (".c", ".cpp"):
        if (d / (card["id"] + ext)).exists():
            return d / (card["id"] + ext)
    return d / (card["id"] + ".c")


def load_card(path: Path) -> dict:
    card = load_yaml(path.read_text(encoding="utf-8"), str(path))
    if not isinstance(card, dict):
        raise YamlError(f"{path}: a card is a mapping")
    return card


def _cite_problems(cites: object, where: str, refs: Path | None) -> list[str]:
    if not isinstance(cites, list) or not cites:
        return [f"{where}: `cite` must be a non-empty list"]
    out = []
    for c in cites:
        if not isinstance(c, str):
            out.append(f"{where}: citation {c!r} is not a string")
            continue
        m = RE_CITE.match(c)
        if not m:
            out.append(f"{where}: citation {c!r} has an unknown form (README, *Expected behaviour*)")
            continue
        for g, fname in REF_FILES.items():
            if m.group(g) and refs is not None:
                lo, _, hi = m.group(g).partition("-")
                lo, hi = int(lo), int(hi or lo)
                n = _ref_lines(refs / fname)
                if n is None:
                    out.append(f"{where}: {refs / fname} not found for {c!r}")
                elif not (1 <= lo <= hi <= n):
                    out.append(f"{where}: {c!r} is outside {fname} (1..{n})")
    return out


_REF_CACHE: dict[Path, int | None] = {}


def _ref_lines(p: Path) -> int | None:
    if p not in _REF_CACHE:
        _REF_CACHE[p] = len(p.read_text(encoding="utf-8").split("\n")) if p.exists() else None
    return _REF_CACHE[p]


def _outcome_problems(o: object, where: str) -> list[str]:
    if not isinstance(o, dict):
        return [f"{where}: an outcome is a mapping {{verdict, value, stdout}}"]
    out = []
    extra = set(o) - {"verdict", "value", "stdout", "ub_kind"}
    if extra:
        out.append(f"{where}: unknown outcome fields {sorted(extra)}")
    if o.get("verdict") not in OUTCOME_VERDICTS:
        out.append(f"{where}: outcome verdict {o.get('verdict')!r} not in {OUTCOME_VERDICTS}")
    out += _value_problems(o, where)
    return out


def _value_problems(e: dict, where: str) -> list[str]:
    out = []
    if e.get("verdict") == "ret":
        v = e.get("value")
        if not (isinstance(v, int) and not isinstance(v, bool) and 0 <= v <= 255) and v not in RET_WORDS:
            out.append(f"{where}: `ret` needs `value` 0..255 or one of {RET_WORDS} (got {v!r})")
    elif "value" in e:
        out.append(f"{where}: `value` only goes with verdict `ret`")
    if "stdout" in e and not isinstance(e["stdout"], str):
        out.append(f"{where}: `stdout` must be a string")
    if "ub_kind" in e and (e.get("verdict") != "ub" or e["ub_kind"] not in UB_KINDS):
        out.append(f"{where}: `ub_kind` goes with verdict `ub` and is one of {UB_KINDS}")
    return out


def entry_problems(e: object, where: str, refs: Path | None) -> list[str]:
    if not isinstance(e, dict):
        return [f"{where}: an expected entry is a mapping"]
    out = []
    known = {"verdict", "value", "stdout", "ub_kind", "races", "outcomes", "observe_all",
             "forbidden", "reason", "cite"}
    if set(e) - known:
        out.append(f"{where}: unknown fields {sorted(set(e) - known)}")
    v = e.get("verdict")
    if v not in VERDICTS:
        out.append(f"{where}: verdict {v!r} not in {VERDICTS}")
    out += _value_problems(e, where)
    if v == "outcomes":
        outs = e.get("outcomes")
        if not isinstance(outs, list) or not outs:
            out.append(f"{where}: verdict `outcomes` needs a non-empty `outcomes` list")
        else:
            for i, o in enumerate(outs):
                out += _outcome_problems(o, f"{where}.outcomes[{i}]")
            keys = [json.dumps(o, sort_keys=True, ensure_ascii=False) for o in outs if isinstance(o, dict)]
            if len(set(keys)) != len(keys):
                out.append(f"{where}: duplicate outcomes")
        for i, o in enumerate(e.get("forbidden") or []):
            out += _outcome_problems(o, f"{where}.forbidden[{i}]")
            if isinstance(outs, list) and o in outs:
                out.append(f"{where}: forbidden[{i}] is also allowed")
        if "observe_all" in e and not isinstance(e["observe_all"], bool):
            out.append(f"{where}: `observe_all` is true or false")
    else:
        for k in ("outcomes", "observe_all", "forbidden"):
            if k in e:
                out.append(f"{where}: `{k}` goes with verdict `outcomes`")
    if "races" in e and e["races"] not in ("none", "some"):
        out.append(f"{where}: `races` is `none` or `some`")
    if not isinstance(e.get("reason"), str) or not e["reason"].strip():
        out.append(f"{where}: `reason` is required")
    out += _cite_problems(e.get("cite"), where, refs)
    return out


def _int_list(v: object) -> bool:
    return isinstance(v, list) and bool(v) and all(isinstance(x, int) and not isinstance(x, bool) and x >= 0 for x in v)


def card_problems(path: Path, refs: Path | None = None) -> list[str]:
    try:
        card = load_card(path)
    except (YamlError, OSError, UnicodeDecodeError) as e:
        return [str(e)]
    p = str(path)
    out = []
    for k, req in TOP_KEYS.items():
        if req and k not in card:
            out.append(f"{p}: missing `{k}`")
    for k in card:
        if k not in TOP_KEYS:
            out.append(f"{p}: unknown field `{k}`")
    cid = card.get("id")
    if not isinstance(cid, str) or not RE_ID.match(cid) or cid != path.stem:
        out.append(f"{p}: `id` must be the file stem ({path.stem!r}), [a-z0-9_]+")
    if card.get("family") != path.parent.name:
        out.append(f"{p}: `family` must be the directory name ({path.parent.name!r})")
    if not isinstance(card.get("title"), str) or not card.get("title"):
        out.append(f"{p}: `title` is a non-empty string")
    if isinstance(cid, str):
        src = card_source(path, card)
        if not src.exists():
            out.append(f"{p}: source {src} not found")
        elif src.suffix not in (".c", ".cpp"):
            out.append(f"{p}: source {src} is neither .c nor .cpp")
    asp = card.get("aspects")
    if not isinstance(asp, list) or not asp:
        out.append(f"{p}: `aspects` is a non-empty list")
    else:
        bad = [a for a in asp if a not in ASPECTS]
        if bad:
            out.append(f"{p}: unknown aspects {bad} (README, *Aspects*)")
    lv = card.get("levels")
    if not isinstance(lv, list) or not lv or any(x not in LEVELS for x in lv) or len(set(lv)) != len(lv):
        out.append(f"{p}: `levels` is a non-empty list of distinct {LEVELS}")
        lv = []
    cf = card.get("cflags", [])
    if not isinstance(cf, list) or any(not isinstance(x, str) or not x.startswith("-") for x in cf):
        out.append(f"{p}: `cflags` is a list of flags")
    exp = card.get("expected")
    if not isinstance(exp, dict):
        out.append(f"{p}: `expected` is a mapping")
    else:
        if "ir" not in exp:
            out.append(f"{p}: `expected.ir` is required")
        for k, e in exp.items():
            if k not in ENTRY_KEYS:
                out.append(f"{p}: unknown expected entry `{k}` (one of {ENTRY_KEYS})")
                continue
            if k in LEVELS and k not in lv:
                out.append(f"{p}: expected.{k} overrides a level the card does not run")
            out += entry_problems(e, f"{p}: expected.{k}", refs)
    modes = card.get("modes")
    if not isinstance(modes, dict) or not modes:
        out.append(f"{p}: `modes` is a non-empty mapping")
    else:
        for k, v in modes.items():
            if k not in MODE_KEYS:
                out.append(f"{p}: unknown mode `{k}` (one of {MODE_KEYS})")
            elif k in ("det", "races", "race_rule") and v is not True:
                out.append(f"{p}: modes.{k} is `true` or absent")
            elif k == "oracle_sweep" and not (isinstance(v, int) and not isinstance(v, bool) and 1 <= v <= MAX_SAMPLES):
                out.append(f"{p}: modes.oracle_sweep is N in 1..{MAX_SAMPLES}")
            elif k == "outcomes" and not (isinstance(v, int) and not isinstance(v, bool) and 1 <= v <= MAX_SAMPLES):
                out.append(f"{p}: modes.outcomes is K in 1..{MAX_SAMPLES}")
            elif k.endswith("_seeds") and not _int_list(v):
                out.append(f"{p}: modes.{k} is a non-empty list of seeds >= 0")
            elif k in ("env_lists", "oracle_lists") and not (isinstance(v, list) and v and all(_int_list(x) for x in v)):
                out.append(f"{p}: modes.{k} is a non-empty list of non-empty answer lists")
        if not (set(MODE_KEYS) - {"races"}) & set(modes):
            out.append(f"{p}: `modes` runs nothing")
    for k, lo in (("fuel", 1), ("timeout", 1)):
        if k in card and not (isinstance(card[k], (int, float)) and not isinstance(card[k], bool) and card[k] >= lo):
            out.append(f"{p}: `{k}` is a positive number")
    orc = card.get("oracles")
    if not isinstance(orc, list) or not orc or any(o not in ORACLES for o in orc):
        out.append(f"{p}: `oracles` is a non-empty list from {ORACLES}")
    ll = card.get("llvm2lean")
    if ll is not None:
        a = ll.get("agreement") if isinstance(ll, dict) else None
        if not (a in ("pending", "ok") or (isinstance(a, list) and a and all(isinstance(x, str) for x in a))):
            out.append(f"{p}: llvm2lean.agreement is `pending`, `ok` or a list of finding slugs")
    for i, pr in enumerate(card.get("proofs") or []):
        w = f"{p}: proofs[{i}]"
        if not isinstance(pr, dict):
            out.append(f"{w}: a mapping")
            continue
        miss = {"id", "kind", "level", "priority", "status", "file"} - set(pr)
        if miss:
            out.append(f"{w}: missing {sorted(miss)}")
        if pr.get("kind") not in PROOF_KINDS:
            out.append(f"{w}: kind {pr.get('kind')!r} not in {PROOF_KINDS}")
        if pr.get("level") not in LEVELS:
            out.append(f"{w}: level {pr.get('level')!r} not in {LEVELS}")
        if pr.get("priority") not in ("P1", "P2"):
            out.append(f"{w}: priority is P1 or P2")
        if not RE_STATUS.match(str(pr.get("status"))):
            out.append(f"{w}: status is todo, proved, proved-with-hyps or blocked:<reason>")
    for i, mu in enumerate(card.get("mutants") or []):
        if not isinstance(mu, dict) or {"id", "change", "effect"} - set(mu):
            out.append(f"{p}: mutants[{i}] is {{id, change, effect}}")
    inp = card.get("inputs")
    if inp is not None:
        mech = inp.get("mechanism") if isinstance(inp, dict) else None
        if mech not in INPUT_MECHANISMS:
            out.append(f"{p}: inputs.mechanism is one of {INPUT_MECHANISMS}")
        elif set(inp) - {"mechanism", "harness", "note"}:
            out.append(f"{p}: unknown inputs fields {sorted(set(inp) - {'mechanism', 'harness', 'note'})}")
        h = inp.get("harness") if isinstance(inp, dict) else None
        if mech == "harness" and not (isinstance(h, dict) and isinstance(h.get("function"), str)
                                      and isinstance(h.get("args"), list) and set(h) <= {"function", "args"}):
            out.append(f"{p}: inputs.harness is {{function: f, args: [1, poison, ...]}}")
        if mech != "harness" and h is not None:
            out.append(f"{p}: inputs.harness goes with mechanism `harness`")
        if mech == "env_list" and not (isinstance(modes, dict) and "env_lists" in modes):
            out.append(f"{p}: mechanism `env_list` needs modes.env_lists")
    if isinstance(cid, str) and card_source(path, card).exists():
        text = card_source(path, card).read_text(encoding="utf-8", errors="replace")
        code = re.sub(r"//[^\n]*|/\*.*?\*/", " ", text, flags=re.S)
        if RE_VOLATILE.search(code):
            out.append(f"{p}: the source uses `volatile`, which hides an input from the compiler but "
                       "not from LLVM2Lean (README, *Inputs*)")
    mc = card.get("module_conditions")
    if mc is not None and not (isinstance(mc, dict) and set(mc) <= set(MODULE_CONDITIONS)
                               and all(isinstance(v, bool) for v in mc.values())):
        out.append(f"{p}: module_conditions maps {MODULE_CONDITIONS} to true or false")
    if "system_headers" in card and (card["system_headers"] is not True or card.get("family") not in ("f11", "selftest")):
        out.append(f"{p}: `system_headers: true` only in the f11 census family (README, *Fields*)")
    if "link_libc" in card and card["link_libc"] is not True:
        out.append(f"{p}: `link_libc` is `true` or absent (README, *Fields*)")
    if "planted" in card and (card["planted"] is not True or card.get("family") != "selftest"):
        out.append(f"{p}: `planted: true` only in the selftest family")
    return out


def expand(paths: list[str]) -> list[Path]:
    out = []
    for a in paths:
        q = Path(a)
        if q.is_dir():
            out += sorted(x for x in q.glob("*.yaml"))
        else:
            out.append(q)
    return out


def problems_of(path: Path, refs: Path | None) -> list[str]:
    return card_problems(path, refs)


SELF_TEST_YAML = """\
# comment
id: x   # trailing
list: [a, "b, c", 3, {k: v}]
map: {verdict: ret, value: 0, stdout: "r0=1 \\"q\\"\\n"}
comma: {stdout: "a, b: c", k: 'x, y'}
nested:
  - {a: 1}
  - key: v
    other: [x]
  - plain text with [brackets] and # not a comment? no: comment
seq_at_key:
- one
- two
text: |
  line one
    indented

  after blank
next: 'it''s'
"""


def self_test() -> int:
    got = load_yaml(SELF_TEST_YAML)
    want = {
        "id": "x",
        "list": ["a", "b, c", 3, {"k": "v"}],
        "map": {"verdict": "ret", "value": 0, "stdout": 'r0=1 "q"\n'},
        "comma": {"stdout": "a, b: c", "k": "x, y"},
        "nested": [{"a": 1}, {"key": "v", "other": ["x"]}, "plain text with [brackets] and"],
        "seq_at_key": ["one", "two"],
        "text": "line one\n  indented\n\nafter blank\n",
        "next": "it's",
    }
    ok = got == want
    if not ok:
        print("card.py self-test: parse mismatch\n got  %r\n want %r" % (got, want))
    for bad in ("a: [1, 2\n", "a: *x\n", "a: 1\na: 2\n", "a:\n  b: 1\n   c: 2\n", 'a: "\\q"\n'):
        try:
            load_yaml(bad)
            print("card.py self-test: accepted bad YAML %r" % bad)
            ok = False
        except YamlError:
            pass
    print("card.py self-test: %s" % ("ok" if ok else "FAILED"))
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    v = sub.add_parser("validate")
    v.add_argument("paths", nargs="+")
    v.add_argument("--refs", default=os.environ.get("LLVM2LEAN_REFS"))
    d = sub.add_parser("dump")
    d.add_argument("card")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if opts.cmd == "dump":
        print(json.dumps(load_card(Path(opts.card)), indent=2, ensure_ascii=False))
        return 0
    if opts.cmd != "validate":
        ap.error("a command is required")
    refs = Path(opts.refs) if opts.refs else None
    files = expand(opts.paths)
    bad = 0
    for f in files:
        probs = problems_of(f, refs)
        for pr in probs:
            print(pr)
        bad += bool(probs)
    print(
        "card.py: %d file(s), %d with problems%s"
        % (len(files), bad, "" if refs else " (citations' lines not checked: no --refs)")
    )
    return 1 if bad or not files else 0


if __name__ == "__main__":
    sys.exit(main())
