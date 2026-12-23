#!/usr/bin/env python3
"""The verdict of languages.yml's early warning on a package: compare the failures of its build
against this FVM with those of its build against FVM's base.

Usage:
    python3 -I .github/scripts/early-warning.py --package P --outcome O [--base SHA]
        [--base-outcome O] [--head-log FILE] [--base-log FILE] [--summary FILE]
    python3 -I .github/scripts/early-warning.py --self-test

Why: a package that fails against FVM's base can fail in more places against this change; an
outcome alone (pass or fail) cannot tell, and a new error beside the base's ones would pass as
"already broken there". The builds' logs can: this script reads the failures of each and reports
those the change adds.

Inputs: the outcome of the build against this FVM (`--outcome`, a step's outcome: `success`,
`failure`, `cancelled` or `skipped`), the base's commit (`--base`, empty when there is none) and
the outcome of the build against it (`--base-outcome`), and the logs of the two builds, each the
output of `lake build` with, once the build passed, the line `early-warning: built` (BUILT) and the
output of `lake test`. A log's failures are its keys:
  - `file:line:col` of each line `error: <file>:<line>:<col>: …`;
  - `module <name>` of each item under Lake's `Some required targets logged failures:`;
  - `tests` when the build passed (the BUILT line) and the step failed: the tests failed.
The message after the place is not part of a key: it holds metavariable numbers and names that a
change may alter without a new failure.

Verdict, printed as GitHub annotations, with a line for the step's summary (`--summary`):
  - the build against this FVM passed: ok;
  - it did not run (`--outcome` neither success nor failure), or failed with no base to compare
    with: error;
  - it failed and the base's build passed: error, the change breaks the package;
  - both failed, and the change's keys are not all among the base's: error, the change adds
    failures, listed;
  - both failed, and every key of the change is among the base's: warning, the package fails at
    the base too and the change adds no failure among the modules both builds reached; modules
    downstream of a module that fails at the base are built in neither, so a failure there is
    not seen;
  - both failed and a log has no key (a timeout, Lake stopped, a log missing): warning, the
    failures cannot be compared, and the warning says so;
  - the base's build did not run: error.
Exits 1 on an error verdict, 0 otherwise.

`--self-test` runs the verdict on short made-up logs for llvm2lean and on planted variants, and
checks each verdict. Python 3.11 standard library only; safe under `python3 -I`.
"""

import argparse
import contextlib
import io
import os
import re
import sys
import tempfile
from pathlib import Path

BUILT = "early-warning: built"
RE_ERROR = re.compile(r"^error: (\S+?):(\d+):(\d+):", re.M)
RE_FAILED = re.compile(r"^Some required targets logged failures:\n((?:- .*\n?)*)", re.M)


def keys(log: str, failed: bool) -> set[str]:
    """The failures of a build's log (the module docstring's keys); `failed`: the step failed."""
    out = {f"{f}:{line}:{col}" for f, line, col in RE_ERROR.findall(log)}
    for block in RE_FAILED.findall(log):
        out |= {f"module {item[2:].strip()}" for item in block.splitlines() if item.strip()}
    if failed and BUILT in log.splitlines():
        out.add("tests")
    return out


def read(path: str | None) -> str | None:
    if not path or not os.path.isfile(path):
        return None
    return Path(path).read_text(encoding="utf-8", errors="replace")


def verdict(
    package: str,
    outcome: str,
    base: str,
    base_outcome: str,
    head_log: str | None,
    base_log: str | None,
) -> tuple[str, str, str]:
    """(level, annotation, summary line): level is `ok`, `warning` or `error`."""
    short = base[:12]
    if outcome == "success":
        return "ok", "", f"{package} builds against this FVM."
    if outcome != "failure":
        return "error", f"{package}: the build did not run ({outcome})", ""
    if not base:
        return (
            "error",
            f"{package} does not build against this FVM; see the build step's log",
            f"{package} does not build against this FVM (no base to compare with).",
        )
    if base_outcome == "success":
        return (
            "error",
            f"This change breaks {package}: it builds against FVM's base {short}, not against "
            "this change; see the step 'Build against this FVM'",
            f"This change breaks {package}, which builds against FVM's base {short}.",
        )
    if base_outcome != "failure":
        return (
            "error",
            f"{package} does not build against this FVM, and the build against FVM's base "
            f"{short} did not run ({base_outcome})",
            "",
        )
    head = keys(head_log or "", True)
    old = keys(base_log or "", True)
    if not head or not old:
        which = "this change's" if not head else "the base's"
        return (
            "warning",
            f"{package} does not build against this FVM, nor against FVM's base {short}; "
            f"{which} log names no failure, so the two cannot be compared: see both build steps",
            f"{package} does not build against this FVM, nor against FVM's base {short} "
            "(failures not compared).",
        )
    new = sorted(head - old)
    if new:
        return (
            "error",
            f"This change adds failures to {package}, already broken at FVM's base {short}: "
            + ", ".join(new),
            f"This change adds {len(new)} failures to {package}, already broken at FVM's base "
            f"{short}: {', '.join(new)}.",
        )
    modules = sorted(k.removeprefix("module ") for k in old if k.startswith("module "))
    there = f" (failing there: {', '.join(modules)})" if modules else ""
    return (
        "warning",
        f"{package} also fails against FVM's base {short}{there}; this change adds no failure "
        "among the modules both builds reached, and the modules downstream of those were checked "
        "in neither build",
        f"{package} does not build against this FVM, nor against FVM's base {short}{there}; this "
        "change adds no failure among the modules both builds reached.",
    )


def report(level: str, annotation: str, summary: str, summary_file: str | None) -> int:
    if annotation:
        print(f"::{level}::{annotation}")
    if summary and summary_file:
        with open(summary_file, "a", encoding="utf-8") as f:
            f.write(summary + "\n")
    elif summary:
        print(summary)
    return 1 if level == "error" else 0


# --- self-test --------------------------------------------------------------------------------

# Made-up logs for llvm2lean: the change adds a failure to a package already broken at its base.
HEAD_LOG = """\
✖ [3/9] Building LLVM2Lean (821ms)
trace: .> LEAN_PATH=/x lean LLVM2Lean.lean
error: LLVM2Lean/Tests/New.lean:16:35: Type mismatch
  rfl
has type
  ?m.3 = ?m.3
but is expected to have type
  ExpectedType = "old"
error: LLVM2Lean/Tests/One.lean:20:13: Invalid field `elim`
error: LLVM2Lean/Tests/Two.lean:30:30: Tactic `subst` failed
error: LLVM2Lean/Tests/Two.lean:40:77: Application type mismatch: The argument
error: build failed
Some required targets logged failures:
- LLVM2Lean.Tests.New
- LLVM2Lean.Tests.One
- LLVM2Lean.Tests.Two
"""
BASE_LOG = """\
error: LLVM2Lean/Tests/One.lean:20:13: Invalid field `elim`
error: LLVM2Lean/Tests/Two.lean:30:30: Tactic `subst` failed
error: LLVM2Lean/Tests/Two.lean:40:77: Application type mismatch: The argument
error: build failed
Some required targets logged failures:
- LLVM2Lean.Tests.One
- LLVM2Lean.Tests.Two
"""
SHA = "0123456789abcdef0123456789abcdef01234567"


def self_test() -> int:
    errors: list[str] = []
    checks = 0

    def expect(name: str, got: tuple[str, str, str], level: str, *fragments: str) -> None:
        nonlocal checks
        checks += 1
        if got[0] != level or not all(f in got[1] + got[2] for f in fragments):
            errors.append(f"{name}: got {got!r}, expected {level} with {fragments!r}")

    def v(o: str, b: str, bo: str, h: str | None, bl: str | None) -> tuple[str, str, str]:
        return verdict("pkg", o, b, bo, h, bl)

    expect(
        "keys",
        ("ok", " ".join(sorted(keys(HEAD_LOG, True))), ""),
        "ok",
        "LLVM2Lean/Tests/New.lean:16:35 LLVM2Lean/Tests/One.lean:20:13",
        "module LLVM2Lean.Tests.New module LLVM2Lean.Tests.One module LLVM2Lean.Tests.Two",
    )
    expect(
        "keys: no tests key before the build passed",
        ("ok", str("tests" in keys(HEAD_LOG, True)), ""),
        "ok",
        "False",
    )
    # The class: a new failure in a package that fails at the base.
    expect(
        "a new error at a broken base",
        v("failure", SHA, "failure", HEAD_LOG, BASE_LOG),
        "error",
        "adds failures to pkg",
        "LLVM2Lean/Tests/New.lean:16:35, module LLVM2Lean.Tests.New",
        SHA[:12],
    )
    expect(
        "the same failures",
        v("failure", SHA, "failure", BASE_LOG, BASE_LOG),
        "warning",
        "adds no failure",
        "failing there: LLVM2Lean.Tests.One, LLVM2Lean.Tests.Two",
    )
    expect(
        "fewer failures",
        v("failure", SHA, "failure", BASE_LOG, HEAD_LOG),
        "warning",
        "adds no failure",
    )
    # A failure that moves by a line counts as new: the check fails safe.
    shifted = BASE_LOG.replace("Two.lean:30:30", "Two.lean:31:30")
    expect(
        "a line shifted",
        v("failure", SHA, "failure", shifted, BASE_LOG),
        "error",
        "LLVM2Lean/Tests/Two.lean:31:30",
    )
    expect(
        "a new failing module only",
        v("failure", SHA, "failure", BASE_LOG + "- LLVM2Lean.Tests.New\n", BASE_LOG),
        "error",
        "module LLVM2Lean.Tests.New",
    )
    tests_fail = "✔ [9/9] Built Pkg\n" + BUILT + "\nerror: tests failed\n"
    expect(
        "the build passes and the tests fail, at a base whose build fails",
        v("failure", SHA, "failure", tests_fail, BASE_LOG),
        "error",
        "tests",
    )
    expect(
        "the tests fail in both",
        v("failure", SHA, "failure", tests_fail, tests_fail),
        "warning",
        "adds no failure",
    )
    expect(
        "the base builds",
        v("failure", SHA, "success", HEAD_LOG, ""),
        "error",
        "This change breaks pkg",
    )
    expect("it builds", v("success", "", "", "", None), "ok", "builds against this FVM")
    expect("no base", v("failure", "", "", HEAD_LOG, None), "error", "no base to compare")
    expect("not run", v("cancelled", SHA, "", None, None), "error", "did not run (cancelled)")
    expect(
        "the base's build did not run",
        v("failure", SHA, "skipped", HEAD_LOG, None),
        "error",
        "did not run (skipped)",
    )
    expect(
        "a log without a key",
        v("failure", SHA, "failure", "Error: The operation was canceled.\n", BASE_LOG),
        "warning",
        "cannot be compared",
        "this change's log",
    )
    expect(
        "no base log",
        v("failure", SHA, "failure", HEAD_LOG, None),
        "warning",
        "the base's log",
    )
    # The command line, with the logs in files: the exit status and the summary.
    with tempfile.TemporaryDirectory() as tmp:
        head, base, summary = (os.path.join(tmp, n) for n in ("head.log", "base.log", "summary"))
        Path(head).write_text(HEAD_LOG, encoding="utf-8")
        Path(base).write_text(BASE_LOG, encoding="utf-8")
        args = ["--package", "pkg", "--outcome", "failure", "--base", SHA,
                "--base-outcome", "failure", "--base-log", base, "--summary", summary]
        # The annotations go to a buffer: printed here, they would annotate the self-test's run.
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            new_status = main(args + ["--head-log", head])
            same_status = main(args + ["--head-log", base])
        text = Path(summary).read_text(encoding="utf-8")
        checks += 1
        if new_status != 1 or "adds 2 failures" not in text or "::error::" not in out.getvalue():
            errors.append(f"command line, new failures: status {new_status}, summary {text!r}")
        checks += 1
        if same_status != 0 or "::warning::" not in out.getvalue():
            errors.append(f"command line, the same failures: status {same_status}")
    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"early-warning self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--package")
    ap.add_argument("--outcome", default="")
    ap.add_argument("--base", default="")
    ap.add_argument("--base-outcome", default="")
    ap.add_argument("--head-log")
    ap.add_argument("--base-log")
    ap.add_argument("--summary")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if not a.package:
        ap.error("--package is required")
    level, annotation, summary = verdict(
        a.package, a.outcome, a.base, a.base_outcome, read(a.head_log), read(a.base_log)
    )
    return report(level, annotation, summary, a.summary)


if __name__ == "__main__":
    sys.exit(main())
