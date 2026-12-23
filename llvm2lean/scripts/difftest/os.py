#!/usr/bin/env python3
"""Programs that read standard input and write to file descriptors: compile, run natively
against a standard input, run in `llvm2lean-run`, compare the exit status and each descriptor's
output.

Usage (from the package root):
    python3 -I scripts/difftest/os.py --cases DIR [--llvm BINDIR] [--run EXE] [--fuel N]
        [--timeout S] [--jsonl OUT]
    python3 -I scripts/difftest/os.py --self-test

A case is `DIR/NAME.c`, with its standard input in `DIR/NAME.stdin` (absent: empty). There is no
default directory yet.

* `.ll` files, made as threads.py's `--gen` makes them, into a temporary directory: `NAME.O0.ll`
  (`-O0 -Xclang -disable-O0-optnone`, then `opt -passes=mem2reg`) and `NAME.O2.ll`, for
  `x86_64-unknown-linux-gnu`, with the LLVM of `--llvm` (default `brew --prefix llvm`), the host's
  headers and `-I DIR`.
* Native reference: each `.ll` compiled for the host as it is, so that the native run and ours
  run the same IR. The binary is named NAME, the program name that `__assert_fail`'s message
  shows. It runs once, with the case's standard input, under `--timeout` (default 20 s); its
  outcome is the exit status (negative: the signal that killed it), standard output and
  standard error. Only on x86-64 Linux, the system the `.ll` targets: elsewhere the script
  prints a skip and exits 0.
* Ours: `llvm2lean-run --stdin FILE` on each `.ll`, one record: `verdict`, `value`, `stdout`,
  `stderr`, `outputs` and `inputs_used` (README.md, "JSON Lines schema"). A record without the
  last three, an older interpreter's, has `""`, `{}` and `{}`. No built-in reads standard input,
  and this script does not pass `--os-replay` (the run's answers from the operating system).

Verdicts, per case and level:
* `ret` matches the native run when `value` is the exit status mod 256 (`abort`: death by
  SIGABRT), and `stdout` and `stderr` are the native ones byte for byte (both decoded as UTF-8,
  an invalid byte as U+FFFD). Output to other descriptors (`outputs`) is reported, not compared:
  the native run captures descriptors 1 and 2 only. `main` returning `poison`: the exit status is
  not compared;
* `ub` is reported, not failed: what a native run does on UB is no reference;
* `unsupported`, `timeout`, `cut` and a run of ours past the wall-clock limit (`resource`) are
  reported as such;
* `crash`, a malformed record, a failed run of `llvm2lean-run` and a native run past its time
  limit fail.

Exit status 1 on any failure. `--self-test` judges the recorded pairs of `testdata/os/` (no
compiler, no interpreter, any platform). Python 3 stdlib only.
"""

import argparse
import json
import os
import platform
import signal
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TESTDATA = os.path.join(HERE, "testdata", "os")
TARGET = "--target=x86_64-unknown-linux-gnu"
LEVELS = ("O0", "O2")
STDERR_TAIL = 300
# `python3 -I` leaves the script's directory off sys.path; compare.py sits next to this file.
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True  # no __pycache__ in the source tree
from compare import REQUIRED, io_problems, our_io  # noqa: E402


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def llvm_bindir(arg):
    if arg:
        return arg
    p = run(["brew", "--prefix", "llvm"])
    if p.returncode != 0:
        sys.exit("os.py: no --llvm and `brew --prefix llvm` failed")
    return os.path.join(p.stdout.strip(), "bin")


def gen(llvm, cases, name, out):
    """`NAME.O0.ll` and `NAME.O2.ll` of the case `name` in `out`, as threads.py's `gen`."""
    cc = os.path.join(llvm, "clang")
    common = [TARGET, "-I", cases, "-S", "-emit-llvm", "-fno-discard-value-names"]
    src = os.path.join(cases, name + ".c")
    raw = os.path.join(out, name + ".O0raw.ll")
    lls = {lv: os.path.join(out, "%s.%s.ll" % (name, lv)) for lv in LEVELS}
    for c in (
        [cc] + common + ["-O0", "-Xclang", "-disable-O0-optnone", src, "-o", raw],
        [os.path.join(llvm, "opt"), "-S", "-passes=mem2reg", raw, "-o", lls["O0"]],
        [cc] + common + ["-O2", src, "-o", lls["O2"]],
    ):
        p = run(c, timeout=300)
        if p.returncode != 0:
            sys.exit("os.py: %s failed:\n%s" % (" ".join(c), p.stderr))
    return lls


def build_native(llvm, ll, exe):
    os.makedirs(os.path.dirname(exe), exist_ok=True)
    p = run([os.path.join(llvm, "clang"), ll, "-o", exe], timeout=300)
    if p.returncode != 0:
        sys.exit("os.py: native build of %s failed:\n%s" % (ll, p.stderr))


def decode(b):
    return b.decode("utf-8", errors="replace")


def run_native(exe, stdin, timeout):
    """The native outcome: `status` (None past the time limit), `stdout`, `stderr`."""
    with open(stdin, "rb") as fh:
        try:
            p = subprocess.run([exe], stdin=fh, capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"status": None, "stdout": "", "stderr": ""}
    return {"status": p.returncode, "stdout": decode(p.stdout), "stderr": decode(p.stderr)}


def run_ours(exe, ll, stdin, fuel, timeout):
    """Our record of `ll` against `stdin`; a failed run as a `crash` or `resource` record."""
    try:
        p = run([exe, "--fuel", str(fuel), "--stdin", stdin, ll], timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"verdict": "resource", "detail": "wall-clock limit (%g s) exceeded" % timeout}
    lines = p.stdout.strip().splitlines()
    if p.returncode != 0 or not lines:
        return {"verdict": "crash", "detail": "llvm2lean-run exited with status %d: %s"
                % (p.returncode, p.stderr.strip()[-STDERR_TAIL:])}
    try:
        rec = json.loads(lines[-1])
    except json.JSONDecodeError as e:
        return {"verdict": "crash", "detail": "malformed record: %s" % e}
    missing = [k for k in REQUIRED if k not in rec]
    if missing:
        return {"verdict": "crash", "detail": "bad record (missing %s)" % missing}
    return rec


def native_value(status):
    """The `value` a native exit status stands for: `abort` for SIGABRT, `signal N` for another
    signal, else the status mod 256."""
    if status == -signal.SIGABRT:
        return "abort"
    if status < 0:
        return "signal %d" % -status
    return status % 256


def judge(nat, rec):
    """One record of ours against the native run of the same `.ll`: (status, problems, notes),
    the status `ok`, `FAIL` or the verdict reported (module docstring)."""
    bad = io_problems(rec)
    if bad:
        return "FAIL", ["bad record: " + "; ".join(bad)], []
    v = rec["verdict"]
    if v == "crash":
        return "FAIL", ["crash: %s" % rec.get("detail")], []
    if v == "ub":
        return "ub", [], ["UB (%s), not compared: native status %s, stdout %r, stderr %r"
                          % (rec["ub_message"], nat["status"], nat["stdout"], nat["stderr"])]
    if v != "ret":
        return v, [], ["%s: %s" % (v, rec.get("detail"))]
    if nat["status"] is None:
        return "FAIL", ["the native run went past its time limit"], []
    stderr, outputs, _ = our_io(rec)
    problems, notes = [], []
    want = native_value(nat["status"])
    if rec["value"] == "poison":
        notes.append("main returned poison: the exit status is not compared")
    elif rec["value"] != want:
        problems.append("exit status: ours %r, native %r" % (rec["value"], want))
    for what, ours_s, nat_s in (("stdout", rec["stdout"], nat["stdout"]),
                                ("stderr", stderr, nat["stderr"])):
        if ours_s != nat_s:
            problems.append("%s: ours %r, native %r" % (what, ours_s, nat_s))
    if outputs:
        notes.append("output to descriptors %s not compared (native: 1 and 2 only)"
                     % ", ".join(sorted(outputs, key=int)))
    return ("FAIL" if problems else "ok"), problems, notes


def self_test():
    """Judge each recorded pair of `testdata/os/`: `native`, `ours`, the expected `status` and,
    where given, the numbers of `problems` and `notes`."""
    errors = []
    n = 0
    for f in sorted(os.listdir(TESTDATA)):
        with open(os.path.join(TESTDATA, f), encoding="utf-8") as fh:
            fx = json.load(fh)
        status, problems, notes = judge(fx["native"], fx["ours"])
        n += 1
        got = (status, len(problems), len(notes))
        want = (fx["status"], fx.get("problems", len(problems)), fx.get("notes", len(notes)))
        if got != want:
            errors.append("%s: got %s %s %s, expected %s with %s problem(s), %s note(s)"
                          % (f, status, problems, notes, *want))
    for status, want in ((0, 0), (3, 3), (-signal.SIGABRT, "abort"),
                         (-signal.SIGSEGV, "signal 11")):
        n += 1
        if native_value(status) != want:
            errors.append("native_value(%d) = %r, expected %r"
                          % (status, native_value(status), want))
    for e in errors:
        print("FAIL", e)
    print("os self-test: %s (%d errors, %d checks)" % ("FAILED" if errors else "ok", len(errors), n))
    return 1 if errors else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", help="the directory of NAME.c and NAME.stdin")
    ap.add_argument("--llvm")
    ap.add_argument("--run", default=os.path.join(ROOT, ".lake", "build", "bin", "llvm2lean-run"))
    ap.add_argument("--fuel", type=int, default=10000000)
    ap.add_argument("--timeout", type=float, default=20, help="native runs, in seconds")
    ap.add_argument("--jsonl")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    if a.self_test:
        return self_test()
    if not a.cases:
        ap.error("--cases DIR is required")
    if not (sys.platform.startswith("linux") and platform.machine() == "x86_64"):
        print("os.py: skipped: native runs need x86-64 Linux, this is %s %s"
              % (sys.platform, platform.machine()))
        return 0
    llvm = llvm_bindir(a.llvm)
    names = sorted(f[:-2] for f in os.listdir(a.cases) if f.endswith(".c"))
    failures = 0
    jl = open(a.jsonl, "w", encoding="utf-8") if a.jsonl else None
    with tempfile.TemporaryDirectory() as tmp:
        empty = os.path.join(tmp, "empty.stdin")
        open(empty, "wb").close()
        for name in names:
            stdin = os.path.join(a.cases, name + ".stdin")
            stdin = stdin if os.path.exists(stdin) else empty
            lls = gen(llvm, a.cases, name, tmp)
            for lv in LEVELS:
                exe = os.path.join(tmp, lv, name)
                build_native(llvm, lls[lv], exe)
                nat = run_native(exe, stdin, a.timeout)
                rec = run_ours(a.run, lls[lv], stdin, a.fuel, 600)
                status, problems, notes = judge(nat, rec)
                failures += status == "FAIL"
                print("%-11s %-20s %s" % (status, name, lv))
                for pr in problems:
                    print("     " + pr)
                for nt in notes:
                    print("     note: " + nt)
                if jl:
                    jl.write(json.dumps({"case": name, "level": lv, "status": status, "native": nat,
                                         "ours": rec, "problems": problems, "notes": notes},
                                        ensure_ascii=False) + "\n")
    if jl:
        jl.close()
    print("os.py: %d failure(s)" % failures)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
