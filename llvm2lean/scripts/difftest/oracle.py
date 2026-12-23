#!/usr/bin/env python3
"""llubi oracle for differential testing (docs: fidelity, "llubi as the reference oracle"; fidelity,
"Deterministic and seeded oracle runs").

Usage:
    python3 -I oracle.py [FILE.ll...] [--files-from LIST] [--seeds K] [--max-steps N]
                         [--max-stack-depth N] [--max-mem BYTES]
                         [--timeout SEC] [--max-rss-mb MB] [--jobs J]
                         [--llubi PATH] [--llubi-arg ARG]... [--no-verbose-rerun]
                         [--check-records ORACLE.jsonl] [--twin-dir NAME]

For each file, runs llubi once with --deterministic (mode "det"), then, if
--seeds K is given, once per seed 0..K-1 without --deterministic (mode
"seed:<n>"). The det run also gets DET_DEFAULTS (`--fuse-fmuladd=false`), so it makes
the choices our det run replays (index 0 of each choice, docs: fidelity, "Deterministic and seeded
oracle runs"): llubi fuses `llvm.fmuladd` by default (llubi.cpp:88-90 at llvmorg-23.1.3), even when
deterministic, and our semantics keeps it unfused at index 0. The seeded runs keep llubi's default
(fused), so the other member of our `fmuladd` choice is exercised there. A --llubi-arg or
per-file flag of the same name replaces a default. Each run is classified by reading
stderr, since exit code 1 is ambiguous (UB, poison return, unsupported construct,
rejected input, or a real return of 1), and printed as one JSON object per line on
stdout, in input order.

Every run is capped: llubi's own --max-steps/--max-stack-depth/--max-mem, plus
runner.py's watchdog, which kills a run past --timeout or --max-rss-mb of resident
memory (--max-mem bounds llubi's modelled memory, not necessarily its process).
A killed run is a `timeout` record with `limit` "wall-clock" or "rss".

Exit code 134 with an empty stderr is also ambiguous: abort()/terminate() and a
plain `ret i32 134` both produce it, because llubi prints "Program aborted." only
in --verbose mode. Such runs are re-run once with --verbose (slow, bounded by the
same --timeout) to tell them apart; --no-verbose-rerun disables that.

--check-records ORACLE.jsonl runs nothing: it checks that every record of that file for the
given files (all of them if none is given) carries the llubi flags this invocation would pass for
its file and mode (`llubi_args`: caps, DET_DEFAULTS, --llubi-arg, per-file flags), and exits 1
with the mismatches otherwise. scripts/corpus/run.sh calls it before reusing an earlier run's
records (ORACLE_JSONL), so records made under other defaults are refused, not compared.

A file without a `target datalayout` line runs as it is: llubi then uses LLVM's default layout
(LangRef "Data Layout"), which is the one `llvm2lean-run` reads for it (the default
specifications, the module refused where a type it lays out in memory depends on them; docs: modules
and global values, "Modules without a data layout or triple"). Each record says so (`layout`:
`as-written`); --check-records refuses a record of such a file without it, made when x86-64's layout
was prepended.

--twin-dir NAME: when a file's directory has NAME/<its name>, llubi runs that twin instead, and the
record keeps the file's path; its `ran` field names the file llubi ran (the twin, or the file).
scripts/corpus/build.py writes such a twin (`oracle/`) for a module that calls a C library
function our interpreter has as a built-in: the twin links the corpus C library's definition of
it, which llubi needs (it has no such function) and llvm2lean-run rejects (a definition under a
recognised library name, docs: library functions, "Functions defined under a C library
name"). --check-records also checks `ran` (a record without it ran its file), so records made
without the twin, or with a twin since removed, are refused.

Record fields and llubi's stderr formats: scripts/difftest/README.md.
Python 3 stdlib only.
"""

import argparse
import json
import os
import re
import shutil
import signal
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# `python3 -I` leaves the script's directory off sys.path; runner.py sits next to this file.
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.dont_write_bytecode = True  # no __pycache__ in the source tree
from runner import run_capped  # noqa: E402

SCHEMA_VERSION = 1
# The `layout` field: llubi ran the file as written (with LLVM's default layout when it states
# none). Records without the field come from runs that prepended x86-64's layout to such files.
LAYOUT_AS_WRITTEN = "as-written"
RE_DATALAYOUT = re.compile(r"^target datalayout\s*=", re.M)


def states_layout(path: str) -> bool:
    """`path` states its `target datalayout` (False when it cannot be read)."""
    try:
        with open(path, encoding="utf-8", errors="replace") as fh:
            return bool(RE_DATALAYOUT.search(fh.read()))
    except OSError:
        return False
STDERR_KEEP = 2000

# llubi stderr formats, from llvm/tools/llubi/{llubi.cpp,lib/*.cpp} at llvmorg-23.1.3.
# Execution diagnostics (NoopEventHandler); each is preceded by "Stacktrace:\n#N ...".
RE_UB = re.compile(r"^Immediate UB detected: (.*)$", re.M)
RE_ERROR = re.compile(r"^Error: (.*)$", re.M)
RE_UNRECOGNIZED = re.compile(r"^Unrecognized instruction: (.*)$", re.M)
# Printed by WithColor::error() in main(); no colour since stderr is a pipe.
RE_POISON_RET = re.compile(
    r"^error: Execution of function '[^']*' resulted in poison return value\.$", re.M
)
RE_FAILED = re.compile(r"^error: Execution of function '[^']*' failed\.$", re.M)
RE_SIG_WARN = re.compile(
    r"^warning: The signature of function '[^']*' does not match", re.M
)
# Input rejected before execution starts.
RE_REJECT = [
    (
        "parse",
        re.compile(r"^\S*llubi: (.*)$", re.M),
    ),  # SMDiagnostic: "<argv0>: <file>:L:C: error: ..."
    ("verifier", re.compile(r"^error: .*: input module is broken!$", re.M)),
    ("no-entry", re.compile(r"^error: '[^']*' function not found in module\.$", re.M)),
    ("globals", re.compile(r"^error: Failed to initialize global values.*$", re.M)),
    ("argv", re.compile(r"^error: Failed to allocate memory for argv.*$", re.M)),
]
# --verbose only (VerboseEventHandler::onProgramExit).
RE_V_EXITED = re.compile(r"^Program exited with code (-?\d+)$", re.M)
RE_V_ABORTED = re.compile(r"^Program aborted\.$", re.M)
RE_V_TERMINATED = re.compile(r"^Program terminated\.$", re.M)
# The tool itself crashed (release builds have no assertions; signals are the usual sign).
RE_CRASH = re.compile(
    r"PLEASE submit a bug report|^Stack dump:|UNREACHABLE executed|Assertion .* failed|LLVM ERROR:",
    re.M,
)

# llubi's printf parser accepts only the flags "-= #0123456789" and the length modifiers "hljzt"
# (Library.cpp). It reports anything else as immediate UB, including valid C: precision '.', '+',
# '*', 'L', 'q'. Those runs are oracle gaps, not UB.
RE_PRINTF_SPEC = re.compile(
    r"^Unknown or unsupported format specifier '(.)' in printf\.$"
)
VALID_C_PRINTF_CHARS = set(".+*'Lq")

# Flags of the det run only, unless a --llubi-arg or per-file flag names them (see the module
# docstring): our det run takes index 0 of every choice, and `fmuladd`'s index 0 is unfused.
DET_DEFAULTS = {"--fuse-fmuladd": "false"}

# "Error: ..." messages that mean a resource bound was hit: verdict "timeout".
LIMIT_ERRORS = {
    "Exceeded maximum number of execution steps.": "max-steps",
    "Maximum stack depth exceeded.": "max-stack-depth",
    "Insufficient stack space.": "max-mem",
    "Insufficient stack space for byval pointer argument.": "max-mem",
    "Insufficient heap space.": "max-mem",  # only new/new[]; malloc returns null instead
}


def classify(
    rc: int | None, stdout: str, stderr: str, killed: str | None = None
) -> dict:
    """Classify one finished llubi run.

    rc is None when the watchdog killed the run (`killed`: "wall-clock" or "rss"), and minus
    the signal number when llubi died of a signal.
    """
    rec: dict = {
        "verdict": None,
        "value": None,
        "stdout": stdout,
        "ub_message": None,
        "limit": None,
        "detail": None,
    }

    def done(**kw: object) -> dict:
        rec.update(kw)
        return rec

    if rc is None:
        why = "--timeout" if killed == "wall-clock" else "--max-rss-mb"
        return done(verdict="timeout", limit=killed, detail=f"killed by {why}")
    m = RE_CRASH.search(stderr)
    if rc == -signal.SIGKILL:  # not ours: the OS's out-of-memory killer, as a rule
        return done(verdict="timeout", limit="killed", detail="killed by SIGKILL")
    if rc < 0:
        return done(verdict="crash", detail="signal %d" % -rc)
    if m:
        return done(verdict="crash", detail=m.group(0))
    for what, regex in RE_REJECT:
        m = regex.search(stderr)
        if m:
            return done(
                verdict="unsupported",
                detail="input rejected (%s): %s" % (what, m.group(0)),
            )

    m = RE_UB.search(stderr)
    if m:
        msg = m.group(1).strip()
        pm = RE_PRINTF_SPEC.match(msg)
        if pm and pm.group(1) in VALID_C_PRINTF_CHARS:
            return done(
                verdict="unsupported",
                ub_message=msg,
                detail="llubi printf limitation (valid C specifier reported as UB)",
            )
        return done(verdict="ub", ub_message=msg)
    errs = [e.strip() for e in RE_ERROR.findall(stderr)]
    for e in errs:
        if e in LIMIT_ERRORS:
            return done(verdict="timeout", limit=LIMIT_ERRORS[e], detail=e)
    m = RE_UNRECOGNIZED.search(stderr)
    if m:
        return done(
            verdict="unsupported",
            detail="unrecognized instruction: " + m.group(1).strip(),
        )
    if errs:
        return done(verdict="unsupported", detail="error: " + errs[0])
    if RE_POISON_RET.search(stderr):
        return done(verdict="ret", value="poison")
    if RE_FAILED.search(stderr):
        return done(
            verdict="crash", detail="execution failed without a recognised diagnostic"
        )

    note = (
        "main signature mismatch: null arguments passed"
        if RE_SIG_WARN.search(stderr)
        else None
    )
    if RE_V_ABORTED.search(stderr) or RE_V_TERMINATED.search(stderr):
        return done(verdict="ret", value="abort", detail=note)
    if 0 <= rc <= 255:
        return done(verdict="ret", value=rc, detail=note)
    return done(verdict="crash", detail="unclassified exit code %d" % rc)


def exec_llubi(
    cmd: list[str], opts: argparse.Namespace
) -> tuple[int | None, str, str, str | None]:
    """Run llubi under the watchdog: (rc or -signal or None if killed, stdout, stderr, killed)."""
    fin = run_capped(cmd, opts.timeout, opts.max_rss_mb)
    if fin.killed:
        rc = None
    else:
        rc = fin.rc if fin.rc is not None else -(fin.signal or 0)
    return (
        rc,
        fin.stdout.decode("utf-8", errors="replace"),
        fin.stderr.decode("utf-8", errors="replace"),
        fin.killed,
    )


RE_ORACLE_ARGS = re.compile(r"^; ORACLE-ARGS:(.*)$", re.M)
def file_args(path: str) -> list[str]:
    """Per-file llubi flags from `; ORACLE-ARGS: ...` lines (see README)."""
    with open(path, encoding="utf-8", errors="replace") as fh:
        head = fh.read(4096)
    return [a for m in RE_ORACLE_ARGS.finditer(head) for a in m.group(1).split()]


def build_cmd(llubi: str, path: str, mode: str, opts: argparse.Namespace) -> list[str]:
    # Each flag is passed once: a per-file flag replaces a --llubi-arg flag of the same name and a
    # per-file --max-* our default, and --deterministic/--seed in the file are dropped (the mode
    # decides them). llubi would accept a repeated cl::opt and keep its last occurrence; passing
    # one keeps the recorded command line (`llubi_args`) unambiguous.
    own = file_args(path)
    own_names = {a.split("=", 1)[0] for a in own}
    extra = [a for a in opts.llubi_arg if a.split("=", 1)[0] not in own_names] + own
    names = {a.split("=", 1)[0] for a in extra}
    extra = [
        a for a in extra if a.split("=", 1)[0] not in ("--deterministic", "--seed")
    ]
    defaults = {
        "--max-steps": opts.max_steps,
        "--max-stack-depth": opts.max_stack_depth,
        "--max-mem": opts.max_mem,
    }
    cmd = [llubi] + ["%s=%d" % (k, v) for k, v in defaults.items() if k not in names]
    if mode == "det":
        cmd += ["--deterministic"]
        cmd += ["%s=%s" % (k, v) for k, v in DET_DEFAULTS.items() if k not in names]
    else:
        cmd += ["--seed=%s" % mode.split(":", 1)[1]]
    return cmd + extra


def twin_of(path: str, twin_dir: str | None) -> str:
    """The file llubi runs for `path`: its twin under `twin_dir` (module docstring), if any."""
    if twin_dir:
        twin = os.path.join(os.path.dirname(path), twin_dir, os.path.basename(path))
        if os.path.isfile(twin):
            return twin
    return path


def run_one(llubi: str, path: str, mode: str, opts: argparse.Namespace) -> dict:
    src = twin_of(path, opts.twin_dir)
    return run_file(llubi, path, src, mode, opts, src)


def run_file(
    llubi: str,
    path: str,
    run_path: str,
    mode: str,
    opts: argparse.Namespace,
    ran: str | None = None,
) -> dict:
    """One llubi run of `run_path`, recorded under `path`; `ran` is the file it comes from (its
    twin, or `path` itself, the default)."""
    base = build_cmd(llubi, path, mode, opts)
    t0 = time.monotonic()
    rc, out, err, killed = exec_llubi(base + [run_path], opts)
    rec = {"schema": SCHEMA_VERSION, "file": path, "mode": mode}
    rec.update(classify(rc, out, err, killed))

    if rec["verdict"] == "ret" and rc == 134 and not opts.no_verbose_rerun:
        vrc, _, verr, _ = exec_llubi(base + ["--verbose", run_path], opts)
        if vrc is None:
            rec["detail"] = (
                "exit 134: abort vs return 134 unresolved (--verbose rerun timed out)"
            )
        elif RE_V_ABORTED.search(verr) or RE_V_TERMINATED.search(verr):
            rec["value"] = "abort"
            rec["detail"] = "abort()/terminate() (confirmed by --verbose rerun)"
        else:
            rec["detail"] = "return/exit 134 (confirmed by --verbose rerun)"

    rec["exit_code"] = rc
    rec["ran"] = ran or path
    rec["llubi_args"] = base[1:]
    rec["layout"] = LAYOUT_AS_WRITTEN
    rec["elapsed_s"] = round(time.monotonic() - t0, 3)
    rec["stderr"] = (
        err if len(err) <= STDERR_KEEP else err[:STDERR_KEEP] + "...[truncated]"
    )
    return rec


def read_list(path: str | None) -> list[str]:
    """The non-empty lines of a file list (`--files-from`), stripped of surrounding blanks as
    compare.py reads `--files`, or [] without one."""
    if path is None:
        return []
    with open(path, encoding="utf-8") as fh:
        return [ln.strip() for ln in fh if ln.strip()]


def find_llubi(explicit: str | None) -> str:
    if explicit:
        return explicit
    for cand in ("/opt/homebrew/opt/llvm/bin/llubi", "/usr/local/opt/llvm/bin/llubi"):
        if os.path.exists(cand):
            return cand
    found = shutil.which("llubi")
    if not found:
        sys.exit("oracle.py: llubi not found; pass --llubi PATH")
    return found


def check_records(path: str, files: list[str], opts: argparse.Namespace) -> list[str]:
    """The records of `path` (for `files`, or all) whose `llubi_args` differ from build_cmd's,
    whose `ran` is not the file this invocation would run (`twin_of`), or that ran a file stating
    no data layout with x86-64's prepended (no `layout` field)."""
    wanted = set(files)
    bad = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            if not line.strip():
                continue
            rec = json.loads(line)
            if wanted and rec["file"] not in wanted:
                continue
            want = build_cmd("llubi", rec["file"], rec["mode"], opts)[1:]
            got = rec.get("llubi_args")
            if got != want:
                bad.append(
                    "%s:%d: %s %s: llubi_args %s, expected %s"
                    % (path, n, rec["file"], rec["mode"], got, want)
                )
            ran, want_ran = rec.get("ran", rec["file"]), twin_of(rec["file"], opts.twin_dir)
            if ran != want_ran:
                bad.append(
                    "%s:%d: %s %s: ran %s, expected %s"
                    % (path, n, rec["file"], rec["mode"], ran, want_ran)
                )
            if rec.get("layout") != LAYOUT_AS_WRITTEN and not states_layout(want_ran):
                bad.append(
                    "%s:%d: %s %s: made with x86-64's layout prepended (no layout field); "
                    "this invocation runs the file as written" % (path, n, rec["file"], rec["mode"])
                )
    return bad


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Run llubi as a differential-testing oracle; JSON Lines on stdout."
    )
    ap.add_argument("files", nargs="*", metavar="FILE.ll")
    ap.add_argument(
        "--files-from",
        default=None,
        metavar="LIST",
        help="also read input files from LIST, one path per line (no word splitting)",
    )
    ap.add_argument(
        "--seeds",
        type=int,
        default=0,
        metavar="K",
        help="also run with --seed=0..K-1 (default: deterministic run only)",
    )
    ap.add_argument(
        "--max-steps",
        type=int,
        default=10_000_000,
        help="instructions executed (llubi default: unlimited)",
    )
    ap.add_argument(
        "--max-stack-depth",
        type=int,
        default=256,
        help="call depth (llubi default 256)",
    )
    ap.add_argument(
        "--max-mem",
        type=int,
        default=256 * 1024 * 1024,
        help="bytes, stack+heap+globals; unsigned 32-bit (llubi default: unlimited)",
    )
    ap.add_argument(
        "--timeout", type=float, default=60.0, help="wall-clock seconds per llubi run"
    )
    ap.add_argument(
        "--max-rss-mb",
        type=float,
        default=2048.0,
        help="kill a llubi process above this resident memory (MiB)",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(4, os.cpu_count() or 4),
        help="parallel llubi runs (default 4: bounded by memory, not by the CPU count)",
    )
    ap.add_argument(
        "--llubi", default=None, help="path to llubi (default: Homebrew LLVM)"
    )
    ap.add_argument(
        "--llubi-arg",
        action="append",
        default=[],
        help="extra llubi flag, e.g. --llubi-arg=--undef-behavior=zero (repeatable)",
    )
    ap.add_argument(
        "--check-records",
        default=None,
        metavar="ORACLE.jsonl",
        help="run nothing; check that these records were made with the flags of this invocation",
    )
    ap.add_argument(
        "--twin-dir",
        default=None,
        metavar="NAME",
        help="run FILE's twin DIR/NAME/BASENAME when it exists, recorded as FILE (module doc)",
    )
    ap.add_argument(
        "--no-verbose-rerun",
        action="store_true",
        help="do not re-run exit-134 cases with --verbose to separate abort from ret 134",
    )
    opts = ap.parse_args(argv)
    assert 0 <= opts.max_mem < 2**32, (
        f"--max-mem must fit llubi's unsigned: {opts.max_mem}"
    )

    opts.files += read_list(opts.files_from)
    if opts.check_records:
        bad = check_records(opts.check_records, opts.files, opts)
        for b in bad[:10]:
            print("oracle.py: " + b, file=sys.stderr)
        if bad:
            print(
                "oracle.py: %d record(s) of %s were made with other llubi flags or ran another file"
                % (len(bad), opts.check_records),
                file=sys.stderr,
            )
        return 1 if bad else 0
    if not opts.files:
        ap.error("no input files")
    llubi = find_llubi(opts.llubi)
    modes = ["det"] + ["seed:%d" % s for s in range(opts.seeds)]
    tasks = [(f, m) for f in opts.files for m in modes]
    with ThreadPoolExecutor(max_workers=opts.jobs) as ex:
        for rec in ex.map(lambda t: run_one(llubi, t[0], t[1], opts), tasks):
            sys.stdout.write(json.dumps(rec, ensure_ascii=False) + "\n")
            sys.stdout.flush()
    return 0


if __name__ == "__main__":
    sys.exit(main())
