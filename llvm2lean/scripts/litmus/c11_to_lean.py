"""The test keys and final conditions of C11 litmus tests, for `to_c.py` and `rule.py`.

`to_c.py` and `rule.py` read their helpers from here: where FVM's litmus scripts are
(`fvm_litmus`: in the `fvm` package this one requires, or `--fvm DIR`), the key prefixes and their
directories (`_roots`), a test's key (`_display`) and the file a key names (`_path`), whether a
final condition holds of a run's registers and memory (`_holds`) and its text (`_cond_str`). The
translator to Lean test cases for the model library's decision procedure, with its value domain
("Values read"), its budgets and its commands (`translate`, `probe`, `compare`, `emit`, `sample`,
`key`), is FVM's copy of this file
(`FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py`), whose keys and conditions
these are.

**Keys.** A test is keyed as FVM keys it, so that the recorded results do not depend on where the
tools ran and match FVM's records line for line: `Dat3M:` and its path in a Dat3M checkout, `diy:`
and its path in `gen_diy.sh`'s output, and, for a test of FVM's own suites (`research34`, `eg`), its
path from FVM's `FVM/Validations/Memory/WeakModels/`
(`scripts/litmus/tests/research34/c11/2+2W.litmus`), read from the `fvm` package.
"""

import json
import os
import sys

sys.dont_write_bytecode = True  # no __pycache__ beside the scripts
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from litmus_c import Skip  # noqa: E402


# ---------------------------------------------------------------------------------------------
# Conditions

def _holds(c: tuple, regs: list[dict[str, int]], mem: dict[str, int]) -> bool:
    tag = c[0]
    if tag == "and":
        return _holds(c[1], regs, mem) and _holds(c[2], regs, mem)
    if tag == "or":
        return _holds(c[1], regs, mem) or _holds(c[2], regs, mem)
    if tag == "not":
        return not _holds(c[1], regs, mem)
    if tag == "const":
        return c[1]
    lhs = c[1]
    if lhs[0] == "reg":
        t, r = lhs[1], lhs[2]
        if t >= len(regs):
            raise Skip(f"condition names thread {t}")
        if r not in regs[t]:
            raise Skip(f"condition register {t}:{r} unassigned on a run")
        return regs[t][r] == c[2]
    return mem[lhs[1]] == c[2]


def _cond_str(c: tuple) -> str:
    tag = c[0]
    if tag in ("and", "or"):
        op = " /\\ " if tag == "and" else " \\/ "
        return "(" + _cond_str(c[1]) + op + _cond_str(c[2]) + ")"
    if tag == "not":
        return "~" + _cond_str(c[1])
    if tag == "const":
        return "true" if c[1] else "false"
    lhs = c[1]
    name = f"{lhs[1]}:{lhs[2]}" if lhs[0] == "reg" else lhs[1]
    return f"{name}={c[2]}"


# ---------------------------------------------------------------------------------------------
# Keys

_PKG = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# FVM's litmus scripts, in its package: the weak-model validation's `scripts/litmus/`
_FVM_LITMUS = os.path.join("FVM", "Validations", "Memory", "WeakModels", "scripts", "litmus")
# a test of FVM's suites: its path from the weak-model validation,
# FVM/Validations/Memory/WeakModels/
TESTS_KEY = "scripts/litmus/tests/"


def fvm_litmus(fvm: str | None = None) -> str:
    """FVM's `scripts/litmus/` directory: under `fvm`, FVM's package directory (the one holding
    `FVM/`), else under the `fvm` package of `lake-manifest.json`, where Lake fetches it
    (`<packagesDir>/fvm/<subDir>`, `.lake/packages/fvm/fvm`)"""
    if fvm is None:
        with open(os.path.join(_PKG, "lake-manifest.json"), encoding="utf-8") as f:
            man = json.load(f)
        pkg = [p for p in man["packages"] if p["name"] == "fvm"]
        assert len(pkg) == 1, "lake-manifest.json: no package fvm"
        fvm = os.path.join(_PKG, man["packagesDir"], "fvm", pkg[0].get("subDir") or "")
    d = os.path.join(fvm, _FVM_LITMUS)
    if not os.path.isdir(os.path.join(d, "tests")):
        raise SystemExit(f"{d}: no FVM litmus tests there; fetch the fvm package (`lake build` or "
                         f"`lake update fvm`) or pass --fvm DIR, FVM's package directory")
    return d


def _roots(dat3m: str | None, diy: str | None, fvm: str | None = None) -> dict[str, str]:
    """key prefix -> directory: a Dat3M checkout, `gen_diy.sh`'s output (each when given) and FVM's
    tests"""
    out = {n + ":": d for n, d in (("Dat3M", dat3m), ("diy", diy)) if d}
    out[TESTS_KEY] = os.path.join(fvm_litmus(fvm), "tests")
    return out


def _display(path: str, roots: dict[str, str]) -> str:
    """the test's key: the prefix of the root it is under (`_roots`), and its path from there"""
    real = os.path.realpath(path)
    for prefix, root in roots.items():
        root = os.path.realpath(root)
        if real.startswith(root + os.sep):
            return prefix + os.path.relpath(real, root)
    raise SystemExit(f"{path}: under neither FVM's {TESTS_KEY} nor a --dat3m or --diy directory")


def _path(key: str, roots: dict[str, str]) -> str:
    """the file a key names (`_display`'s inverse)"""
    for prefix, root in roots.items():
        if key.startswith(prefix):
            return os.path.join(root, key[len(prefix):])
    raise SystemExit(f"{key}: a key of no known root ({', '.join(roots)})")
