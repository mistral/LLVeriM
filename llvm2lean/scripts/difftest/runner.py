#!/usr/bin/env python3
"""Run our interpreter (`llvm2lean-run`) over .ll files under resource caps.

Usage:
    python3 -I runner.py [-o OUT.jsonl] [-j JOBS] [--fuel N] [-t SECS] [--max-rss-mb MB]
                         [--oracle-seeds K] [--outcomes K] [--exe PATH]
                         [--files-from LIST] [FILE.ll...]
    python3 -I runner.py --self-test

One process per (file, mode), JOBS at a time (default 2: parallel runs are bounded by memory,
not by the CPU count). Mode `det` always runs; `--oracle-seeds K` adds modes `oseed:0..K-1`
(`llvm2lean-run --oracle-seed N`); `--outcomes K` is passed to the `det` runs only (llvm2lean-run
takes at most one of the two flags). Every run gets `--max-mem MAX_MEM` (256 MiB), oracle.py's
default for llubi: llvm2lean-run has no heap cap unless asked, and a file's own `--max-mem=N` flag
still overrides it. A binary built before `--max-mem` existed (a pinned older build) reads the flag
as a file name; `accepts_max_mem` probes each binary once, and the flag is left out for such a
build, which caps the heap at MAX_MEM by default: the same run. Any other probe answer keeps the
flag, with a warning if it is not the current build's. Records are written in input order, one
JSON line per run, in the schema of README.md, plus `elapsed_s` and `peak_rss_mb`.

A watchdog kills a run that exceeds the wall-clock limit or `--max-rss-mb` of resident memory.
How a run ends decides its record:
    exit 0, one JSON line          the interpreter's record
    killed by the watchdog         verdict `resource` (`limit`: `wall-clock` or `rss`)
    Lean stack overflow, Lean OOM  verdict `resource` (`limit`: `stack` or `memory`)
    SIGKILL from elsewhere         verdict `resource` (`limit`: `killed`, usually the OS's
                                   out-of-memory killer)
    any other death                verdict `crash` (a bug of ours)
A line that is not a record is a `crash` too: malformed JSON, a required field missing, an
unknown verdict, or a mistyped optional `stderr`, `outputs` or `inputs_used` (`io_ok`). A record
whose `file` or `mode` is not the one requested is a configuration error (for instance a binary
without `--oracle-seed`): the runner stops with exit status 2.

`run_capped` is also used by oracle.py, so llubi runs have the same watchdog.
Python 3 stdlib only.
"""

import argparse
import contextlib
import io
import json
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

REQUIRED = ("file", "mode", "verdict", "value", "stdout", "ub_message")
# `cut`: the run breaks a named assumption about the environment (`Outcome.cut`,
# IR/Outcome.lean), so it is not one of the program's runs: a valid record, which compare.py
# judges `skip-ours`.
OUR_VERDICTS = ("ret", "ub", "unsupported", "timeout", "crash", "cut", "launch-failure", "resource")
STDERR_TAIL = 300
# Lean runtime messages (src/runtime/stack_overflow.cpp, lean_internal_panic_out_of_memory).
LEAN_STACK_OVERFLOW = b"Stack overflow detected"
LEAN_OUT_OF_MEMORY = b"out of memory"
# First RSS sample after this many seconds, then every `poll_s`: most runs end before it, so
# they never pay for a `ps`.
RSS_FIRST_CHECK_S = 0.1
# The heap cap passed to every llvm2lean-run run (bytes): oracle.py's `--max-mem` default for llubi.
MAX_MEM = 256 * 1024 * 1024


@dataclass(frozen=True)
class Finished:
    """How one capped process ended.

    Attributes:
        rc: the exit status if the process exited, else None.
        signal: the terminating signal if it was killed, else None.
        killed: `"wall-clock"` or `"rss"` when the watchdog killed it, else None.
        peak_rss_mb: peak resident memory, from the child's rusage.
    """

    rc: int | None
    signal: int | None
    killed: str | None
    stdout: bytes
    stderr: bytes
    elapsed_s: float
    peak_rss_mb: float


def rss_mb(pid: int) -> float:
    """Current resident memory of `pid` in MiB, 0 if it has exited (macOS has no /proc)."""
    p = subprocess.run(
        ["ps", "-o", "rss=", "-p", str(pid)],
        capture_output=True,
        text=True,
        check=False,
    )
    field = p.stdout.strip()
    return int(field) / 1024 if field else 0.0


def maxrss_mb(ru_maxrss: int) -> float:
    """`ru_maxrss` is in bytes on macOS and in KiB on Linux."""
    return ru_maxrss / (1 << 20) if sys.platform == "darwin" else ru_maxrss / 1024


def run_capped(
    cmd: list[str], timeout_s: float, max_rss_mb: float, poll_s: float = 0.25
) -> Finished:
    """Run `cmd` with stdin closed, killing it past `timeout_s` or `max_rss_mb` of RSS.

    Output goes to temporary files, not pipes, so a large output cannot block the child while
    the watchdog polls. The child is reaped with `wait4` for its own peak RSS.
    """
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        t0 = time.monotonic()
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=err,
            start_new_session=True,
        )
        killed: str | None = None
        next_rss = t0 + RSS_FIRST_CHECK_S
        delay = 0.001
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            now = time.monotonic()
            if killed is None and now - t0 > timeout_s:
                killed = "wall-clock"
            elif killed is None and now >= next_rss:
                next_rss = now + poll_s
                if rss_mb(proc.pid) > max_rss_mb:
                    killed = "rss"
            if killed is not None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    # Exited between wait4 and kill; reaped next turn. macOS
                    # reports a group whose only member is a zombie as EPERM.
                    pass
            time.sleep(delay)
            delay = min(delay * 2, 0.05)
        elapsed = time.monotonic() - t0
        # Reaped by wait4: tell Popen, so that it never waits for the pid again.
        proc.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        return Finished(
            rc=os.WEXITSTATUS(status) if os.WIFEXITED(status) else None,
            signal=os.WTERMSIG(status) if os.WIFSIGNALED(status) else None,
            killed=killed,
            stdout=out.read(),
            stderr=err.read(),
            elapsed_s=round(elapsed, 3),
            peak_rss_mb=round(maxrss_mb(usage.ru_maxrss), 1),
        )


class ConfigError(Exception):
    """The interpreter answered for another file or mode than requested."""


def death_record(file: str, mode: str, fin: Finished, opts: argparse.Namespace) -> dict:
    """The record of a run that did not end with exactly one record of its own."""
    tail = fin.stderr[-STDERR_TAIL:].decode("utf-8", errors="replace").strip()
    limit: str | None = None
    if fin.killed == "wall-clock":
        limit, detail = "wall-clock", f"wall-clock limit ({opts.timeout:g} s) exceeded"
    elif fin.killed == "rss":
        limit, detail = "rss", f"resident memory above {opts.max_rss_mb} MiB"
    elif LEAN_STACK_OVERFLOW in fin.stderr:
        limit, detail = "stack", f"Lean stack overflow: {tail}"
    elif LEAN_OUT_OF_MEMORY in fin.stderr:
        limit, detail = "memory", f"Lean out of memory: {tail}"
    elif fin.signal == signal.SIGKILL:
        limit, detail = "killed", "killed by SIGKILL (out-of-memory killer?)"
    elif fin.signal is not None:
        detail = f"llvm2lean-run died by signal {fin.signal}: {tail}"
    else:
        detail = f"llvm2lean-run exited with status {fin.rc}: {tail}"
    return {
        "file": file,
        "mode": mode,
        "verdict": "crash" if limit is None else "resource",
        "value": None,
        "stdout": "",
        "ub_message": None,
        "detail": detail,
        "limit": limit,
    }


def io_ok(rec: dict) -> bool:
    """Whether a record's optional `stderr`, `outputs` and `inputs_used` have their types, as
    compare.py's `io_problems` checks them: a string, and objects from decimal descriptor numbers
    to strings. Absent fields are fine (an older interpreter emits none); the death records above
    carry none."""
    maps = [rec.get(k, {}) for k in ("outputs", "inputs_used")]
    return isinstance(rec.get("stderr", ""), str) and all(
        isinstance(m, dict)
        and all(
            isinstance(fd, str) and fd.isdecimal() and isinstance(s, str) for fd, s in m.items()
        )
        for m in maps
    )


def interpret(file: str, mode: str, fin: Finished, opts: argparse.Namespace) -> dict:
    """The record of one finished run (see the module docstring)."""
    lines = fin.stdout.decode("utf-8", errors="replace").splitlines()
    if fin.killed is None and fin.rc == 0 and len(lines) == 1:
        try:
            rec = json.loads(lines[0])
        except json.JSONDecodeError as e:  # our tool printed garbage: a bug of ours
            return death_record(file, mode, fin, opts) | {
                "verdict": "crash",
                "detail": f"malformed record: {e}",
            }
        missing = [k for k in REQUIRED if k not in rec]
        if missing or rec["verdict"] not in OUR_VERDICTS:
            return death_record(file, mode, fin, opts) | {
                "verdict": "crash",
                "detail": f"bad record (missing {missing}, verdict {rec.get('verdict')!r})",
            }
        if not io_ok(rec):
            return death_record(file, mode, fin, opts) | {
                "verdict": "crash",
                "detail": "bad record (stderr, outputs or inputs_used mistyped)",
            }
        if (rec["file"], rec["mode"]) != (file, mode):
            raise ConfigError(
                f"asked for ({file}, {mode}), llvm2lean-run answered "
                f"({rec['file']}, {rec['mode']})"
            )
        return rec
    if fin.killed is None and fin.rc == 0 and len(lines) > 1:
        raise ConfigError(
            f"{len(lines)} records for one file ({file}, {mode}): does llvm2lean-run accept "
            f"the flags {interp_flags(mode, opts)}?"
        )
    return death_record(file, mode, fin, opts)


# A module with no heap use, for `accepts_max_mem`'s probe.
PROBE_LL = "define i32 @main() {\n  ret i32 0\n}\n"
_MAX_MEM_LOCK = threading.Lock()
_MAX_MEM_SEEN: dict[str, bool] = {}


def accepts_max_mem(exe: str) -> bool:
    """Whether to pass `--max-mem N` to the llvm2lean-run binary `exe`: probed once per binary
    (cached), on a module with no heap use. False only for a build from before the flag, recognised
    by its own answer: exit 0, not killed, one record per argument, for `--max-mem`, its value and
    the module in that order (it reads the flag as a file name). Such a build caps the heap at
    MAX_MEM by default, so leaving the flag out for it is the same run (`max_mem_flags`). Any other
    answer passes the flag: current builds read it, and run with no heap cap without it. When that
    answer is not the current build's (one record, for the module), a warning names the probe's
    exit, signal, watchdog kill and stderr (a probe killed under memory pressure, a slow start, a
    build that rejects the flag), and the runs that follow show whether the binary took it."""
    with _MAX_MEM_LOCK:
        if exe not in _MAX_MEM_SEEN:
            with tempfile.TemporaryDirectory(prefix="t-max-mem-probe") as d:
                f = Path(d) / "probe.ll"
                f.write_text(PROBE_LL)
                args = ["--max-mem", str(MAX_MEM), str(f)]
                fin = run_capped([exe, *args], 60.0, 4096.0)
                recs = []
                for line in fin.stdout.decode(errors="replace").splitlines():
                    try:
                        recs.append(json.loads(line))
                    except ValueError:
                        recs.append(None)
                files = [r.get("file") if isinstance(r, dict) else None for r in recs]
                clean = fin.rc == 0 and fin.killed is None
                if clean and files == args:
                    _MAX_MEM_SEEN[exe] = False
                else:
                    _MAX_MEM_SEEN[exe] = True
                    if not (clean and files == [str(f)]):
                        tail = fin.stderr.decode(errors="replace").strip()[-300:]
                        print(
                            f"runner.py: warning: the --max-mem probe of {exe} is inconclusive "
                            f"(exit {fin.rc}, signal {fin.signal}, killed {fin.killed}, "
                            f"{len(recs)} line(s); stderr: {tail!r}); passing --max-mem",
                            file=sys.stderr,
                        )
        return _MAX_MEM_SEEN[exe]


def max_mem_flags(exe: str, max_mem: int = MAX_MEM) -> list[str]:
    """`--max-mem max_mem` for a binary that reads it (`accepts_max_mem`), nothing otherwise."""
    return ["--max-mem", str(max_mem)] if accepts_max_mem(exe) else []


def interp_flags(mode: str, opts: argparse.Namespace) -> list[str]:
    exe = getattr(opts, "exe", None)
    cap = max_mem_flags(exe) if exe else ["--max-mem", str(MAX_MEM)]
    flags = ["--fuel", str(opts.fuel), *cap]
    if mode.startswith("oseed:"):
        flags += ["--oracle-seed", mode.split(":", 1)[1]]
    elif opts.outcomes:  # llvm2lean-run takes at most one of the two
        flags += ["--outcomes", str(opts.outcomes)]
    return flags


def run_one(file: str, mode: str, opts: argparse.Namespace) -> dict:
    fin = run_capped(
        [opts.exe, *interp_flags(mode, opts), file], opts.timeout, opts.max_rss_mb
    )
    rec = interpret(file, mode, fin, opts)
    rec["elapsed_s"] = fin.elapsed_s
    rec["peak_rss_mb"] = fin.peak_rss_mb
    return rec


def run_all(
    tasks: list[tuple[str, str]],
    opts: argparse.Namespace,
    one: Callable[[str, str, argparse.Namespace], dict] = run_one,
) -> list[dict]:
    ex = ThreadPoolExecutor(max_workers=opts.jobs)
    try:
        return list(ex.map(lambda t: one(t[0], t[1], opts), tasks))
    finally:  # on a ConfigError, do not start the remaining runs
        ex.shutdown(wait=True, cancel_futures=True)


def self_test() -> int:
    """Check the death classification and the watchdog on small shell commands.

    The cases test how a run's end is classified, not timing. Only the timeout case gets a short
    wall-clock limit; every other case gets a generous one, so that a slow start under load (a
    Python interpreter allocating 200 MiB, a shell on a busy node) is not killed by the clock
    before it shows the behaviour under test. The commands that must be killed sleep longer
    than their limit (60 times the timeout case's, twice the RSS case's): a watchdog that misses
    the kill shows up as another record, not as a pass, and a broken one costs half a minute
    (the timeout case) or two minutes (the RSS case) before the case fails.
    """
    short_s, generous_s = 0.5, 60.0
    sh = "/bin/sh"
    ok = '{"file": "f.ll", "mode": "det", "verdict": "ret", "value": 0, "stdout": "", "ub_message": null}'
    # A run that breaks a named assumption about the environment (`Outcome.cut`): a valid record.
    cut = (
        '{"file": "f.ll", "mode": "det", "verdict": "cut", "value": null, "stdout": "", '
        '"ub_message": null, "detail": "callbacks-within-attributes: x", "stage": "run"}'
    )
    # A launch whose threads never ran (`launchRecord`, Interp.lean): a valid record.
    lf = cut.replace('"cut"', '"launch-failure"')
    # The optional `stderr`, `outputs` and `inputs_used`: absent in `ok`, present, mistyped.
    with_io = ok[:-1] + ', "stderr": "x: Assertion failed.", "outputs": {"3": "log"}}'
    bad_io = ok[:-1] + ', "outputs": {"3": 1}}'
    cases: list[tuple[str, list[str], float, str, str | None]] = [
        ("one record", [sh, "-c", f"echo '{ok}'"], generous_s, "ret", None),
        ("a record with its output", [sh, "-c", f"echo '{with_io}'"], generous_s, "ret", None),
        ("a mistyped output", [sh, "-c", f"echo '{bad_io}'"], generous_s, "crash", None),
        ("a cut record", [sh, "-c", f"echo '{cut}'"], generous_s, "cut", None),
        ("a launch-failure record", [sh, "-c", f"echo '{lf}'"], generous_s, "launch-failure", None),
        ("timeout", [sh, "-c", "sleep 30"], short_s, "resource", "wall-clock"),
        (
            "rss",
            [
                sys.executable,
                "-I",
                "-c",
                "import time; b = b'x' * (200 << 20); time.sleep(120)",
            ],
            generous_s,
            "resource",
            "rss",
        ),
        (
            "lean stack overflow",
            [sh, "-c", "echo 'Stack overflow detected. Aborting.' >&2; kill -ABRT $$"],
            generous_s,
            "resource",
            "stack",
        ),
        ("sigkill", [sh, "-c", "kill -KILL $$"], generous_s, "resource", "killed"),
        ("segfault", [sh, "-c", "kill -SEGV $$"], generous_s, "crash", None),
        ("exit 3", [sh, "-c", "echo boom >&2; exit 3"], generous_s, "crash", None),
        ("garbage", [sh, "-c", "echo '{not json'"], generous_s, "crash", None),
        ("no output", [sh, "-c", "true"], generous_s, "crash", None),
    ]
    bad = 0
    for name, cmd, timeout_s, verdict, limit in cases:
        opts = argparse.Namespace(timeout=timeout_s, max_rss_mb=64, fuel=1, outcomes=0)
        fin = run_capped(cmd, opts.timeout, opts.max_rss_mb, poll_s=0.05)
        rec = interpret("f.ll", "det", fin, opts)
        got = (rec["verdict"], rec.get("limit"))
        if got != (verdict, limit):
            bad += 1
            print(f"FAIL {name}: got {got}, expected {(verdict, limit)}; {rec}")
    opts = argparse.Namespace(timeout=generous_s, max_rss_mb=64, fuel=1, outcomes=0)
    for name, cmd in [
        ("other mode", [sh, "-c", f"echo '{ok.replace('det', 'oseed:1')}'"]),
        ("many records", [sh, "-c", f"echo '{ok}'; echo '{ok}'"]),
    ]:
        fin = run_capped(cmd, opts.timeout, opts.max_rss_mb)
        try:
            interpret("f.ll", "det", fin, opts)
            bad += 1
            print(f"FAIL {name}: no ConfigError")
        except ConfigError:
            pass
    # The `--max-mem` probe: a binary that answers one record for the probe module reads the flag;
    # one that answers a record per argument (a build that takes the flag for a file) does not.
    # Any other answer keeps the flag (an uncapped run of a current build is the worse error),
    # with a warning.
    per_arg = 'for a in "$@"; do echo "{\\"file\\": \\"$a\\", \\"mode\\": \\"det\\"}"; done'
    with tempfile.TemporaryDirectory(prefix="t-runner-self") as d:
        stubs = {  # name: (body, flag passed, warning)
            "reads the flag": ('echo "{\\"file\\": \\"$3\\", \\"mode\\": \\"det\\"}"', True, False),
            "takes it for a file": (per_arg, False, False),
            "killed (as by the OOM killer)": (f"{per_arg}; kill -KILL $$", True, True),
            "takes it for a file, exit 1": (f"{per_arg}; exit 1", True, True),
            "rejects it": ("echo 'unknown flag' >&2; exit 2", True, True),
        }
        for i, (name, (body, want, want_warn)) in enumerate(stubs.items()):
            exe = Path(d) / f"probe{i}"
            exe.write_text(f"#!/bin/sh\n{body}\n")
            exe.chmod(0o755)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                got = accepts_max_mem(str(exe)), max_mem_flags(str(exe))
            warned = "inconclusive" in err.getvalue()
            if got != (want, ["--max-mem", str(MAX_MEM)] if want else []) or warned != want_warn:
                bad += 1
                print(f"FAIL --max-mem probe, {name}: got {got}, warning {warned}")
    total = len(cases) + 2 + len(stubs)
    print(f"runner self-test: {total - bad}/{total} passed")
    return 1 if bad else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Run llvm2lean-run over .ll files under caps; JSON Lines out."
    )
    ap.add_argument("files", nargs="*", metavar="FILE.ll")
    ap.add_argument(
        "--files-from",
        default=None,
        metavar="LIST",
        help="also read input files from LIST, one path per line (no word splitting)",
    )
    ap.add_argument("-o", "--out", default="ours.jsonl")
    ap.add_argument("-j", "--jobs", type=int, default=2)
    ap.add_argument("--fuel", type=int, default=10_000_000, help="machine steps")
    ap.add_argument(
        "-t", "--timeout", type=float, default=60.0, help="wall-clock seconds per run"
    )
    ap.add_argument("--max-rss-mb", type=float, default=2048.0)
    ap.add_argument(
        "--oracle-seeds",
        type=int,
        default=0,
        metavar="K",
        help="also run modes oseed:0..K-1 (llvm2lean-run --oracle-seed N)",
    )
    ap.add_argument(
        "--outcomes",
        type=int,
        default=0,
        metavar="K",
        help="pass --outcomes K to the det runs of llvm2lean-run (0: not passed)",
    )
    ap.add_argument(
        "--exe",
        default=str(
            Path(__file__).resolve().parents[2] / ".lake/build/bin/llvm2lean-run"
        ),
    )
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if opts.files_from:
        with open(opts.files_from, encoding="utf-8") as fh:
            # Stripped, as compare.py reads `--files`.
            opts.files += [ln.strip() for ln in fh if ln.strip()]
    if not opts.files:
        ap.error("no input files")
    if not Path(opts.exe).is_file():
        raise FileNotFoundError(
            f"interpreter not found: {opts.exe} (lake build llvm2lean-run)"
        )
    assert opts.jobs >= 1, f"{opts.jobs=}"

    modes = ["det"] + [f"oseed:{n}" for n in range(opts.oracle_seeds)]
    tasks = [(f, m) for f in opts.files for m in modes]
    try:
        recs = run_all(tasks, opts)
    except ConfigError as e:
        print(f"runner.py: configuration error: {e}", file=sys.stderr)
        return 2
    with open(opts.out, "w", encoding="utf-8") as fh:
        for rec in recs:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    peak = max(r["peak_rss_mb"] for r in recs)
    deaths = sum(r["verdict"] == "resource" for r in recs)
    print(
        f"wrote {len(recs)} records to {opts.out} "
        f"({deaths} resource deaths, peak RSS {peak:g} MiB)",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
