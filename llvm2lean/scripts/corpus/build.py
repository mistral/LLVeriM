#!/usr/bin/env python3
"""Common compile path for the differential corpus, stages 3-6 (docs: fidelity, "The staged
corpus").

    python3 -I scripts/corpus/build.py --out DIR [--programs LIST.jsonl] [FILE.c...]
                                       [--levels O0,O1,O2] [--jobs 2] [--cflag=-X]...

A program is one or more C files. For each program and level:
  1. every source is compiled for x86_64-unknown-linux-gnu with the local header set
     (corpus/libc/include, -nostdlibinc: the Linux triple finds no C headers on macOS):
       O0  -O0 -Xclang -disable-O0-optnone, then `opt -passes=mem2reg` (as corpus/stage2/gen.sh)
       O1  -O1        O2  -O2
  2. the sources' modules are linked (llvm-link), so each is optimised alone (YARPGen relies on it);
  3. the C library (corpus/libc/libc.c, built once as IR) is linked with --only-needed, after
     optimisation, so the calls the optimiser introduced resolve to it too. It is built twice:
     whole, for llubi, and without the functions our interpreter has as built-ins (memcpy,
     memmove, memset, strlen, putchar and the string readers memcmp … strpbrk:
     CORPUS_LIBC_OMIT_BUILTINS), whose definitions in the
     module would make llvm2lean-run reject it (a C library function LLVM recognises,
     docs: library functions, "Functions defined under a C library name"). When the module links one
     of those functions (the second link declares it), the kept module is the second link and the
     first is kept beside it as DIR/oracle/<name>.<level>.ll, the module
     scripts/difftest/oracle.py --twin-dir oracle gives llubi in its place (llubi has none of
     them); otherwise the kept module is the first link, and no twin is written (a stale one is
     removed). The kept module's definitions of the library's functions are marked `nobuiltin`
     (`mark_nobuiltin`), so that llvm2lean-run runs them as written rather than refusing a
     definition of a function LLVM recognises;
  4. the linked module is checked with `opt -passes=verify`;
  5. the module is kept only if every remaining `declare` of llubi's module (the twin when there
     is one) is a llubi library function or an intrinsic llubi implements, it has no external
     global and no llvm.global_ctors.
Kept modules go to DIR/<name>.<level>.ll (the library itself to DIR/lib/libc.ll); every (program, level) gets a line in
DIR/build.jsonl: {"name", "level", "status": "kept"|"dropped", "reason", "detail", "declares"}.
A summary of drop reasons is printed on stderr.

--programs: JSON Lines {"name": str, "srcs": [path...], "cflags": [str...]} (cflags optional,
relative srcs are relative to the list's directory). A FILE.c argument is a one-file program
named after its stem.

Tools: $LLVM (default /opt/homebrew/opt/llvm/bin). Python 3 stdlib only.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent.parent
LIBC_DIR = PKG / "corpus" / "libc"
TARGET = "x86_64-unknown-linux-gnu"
LEVELS = ("O0", "O1", "O2")
COMPILE_TIMEOUT = 120.0

# llubi's C library (llvm/tools/llubi/lib/Library.cpp at llvmorg-23.1.3).
LLUBI_LIBC = frozenset(
    "malloc calloc free puts printf exit abort _ZSt9terminatev _Znwm _Znam _ZdlPv _ZdaPv".split()
)
# Intrinsics llubi implements (`Intrinsic::` cases of lib/Interpreter.cpp at llvmorg-23.1.3,
# underscores read as dots). A declaration matches when its name is llvm.<base> followed only
# by type-mangling suffixes.
LLUBI_INTRINSICS = frozenset(
    """abs assume bitreverse bswap clmul copysign ctlz ctpop cttz donothing expect
    expect.with.probability experimental.cttz.elts experimental.get.vector.length
    experimental.noalias.scope.decl experimental.vector.compress
    experimental.vector.extract.last.active experimental.vector.histogram.add
    experimental.vector.histogram.uadd.sat experimental.vector.histogram.umax
    experimental.vector.histogram.umin experimental.vector.match fabs fma fmuladd fptosi.sat
    fptoui.sat fshl fshr is.fpclass lifetime.end lifetime.start maximum maximumnum maxnum memcpy
    memcpy.inline memmove memset memset.inline minimum minimumnum minnum sadd.sat
    sadd.with.overflow scmp smax smin smul.with.overflow ssa.copy sshl.sat ssub.sat
    ssub.with.overflow stepvector uadd.sat uadd.with.overflow ucmp umax umin umul.with.overflow
    ushl.sat usub.sat usub.with.overflow vector.deinterleave2 vector.deinterleave3
    vector.deinterleave4 vector.deinterleave5 vector.deinterleave6 vector.deinterleave7
    vector.deinterleave8 vector.extract vector.insert vector.interleave2 vector.interleave3
    vector.interleave4 vector.interleave5 vector.interleave6 vector.interleave7
    vector.interleave8 vector.reduce.add vector.reduce.and vector.reduce.fadd vector.reduce.fmax
    vector.reduce.fmaximum vector.reduce.fmin vector.reduce.fminimum vector.reduce.fmul
    vector.reduce.mul vector.reduce.or vector.reduce.smax vector.reduce.smin vector.reduce.umax
    vector.reduce.umin vector.reduce.xor vector.reverse vector.splice.left vector.splice.right
    vscale""".split()
)
RE_TYPE_SUFFIX = re.compile(
    r"^(i\d+|f\d+|bf16|x86_fp80|fp128|ppc_fp128|p\d+|v\d+\w+|nxv\d+\w+)$"
)
RE_DECLARE = re.compile(r"^declare\b[^@]*@(\"[^\"]+\"|[-\w$.]+)\(", re.M)
RE_EXT_GLOBAL = re.compile(
    r"^(@[-\w$.\"]+) = (?:\w+ )*external (?:\w+ )*(?:global|constant)\b", re.M
)
RE_DEFINE = re.compile(r"^define\b[^@]*@([-\w$.]+)\(", re.M)
RE_DEFINE_HEAD = re.compile(r"^define\b[^@]*@(\"[^\"]+\"|[-\w$.]+)\(")
# What may come between a definition's parameter list and its function attributes.
RE_AFTER_PARAMS = re.compile(r"(?:\s+(?:local_)?unnamed_addr)?(?:\s+addrspace\(\d+\))?")
RE_NOBUILTIN = re.compile(r"\bnobuiltin\b")


def llubi_intrinsic(name: str) -> bool:
    if not name.startswith("llvm."):
        return False
    parts = name[5:].split(".")
    for i in range(len(parts), 0, -1):
        if ".".join(parts[:i]) in LLUBI_INTRINSICS and all(
            RE_TYPE_SUFFIX.match(p) for p in parts[i:]
        ):
            return True
    return False


def unsupported_declares(ll: str) -> tuple[list[str], list[str]]:
    """(all declared functions, those llubi cannot run)."""
    names = [n.strip('"') for n in RE_DECLARE.findall(ll)]
    bad = [n for n in names if n not in LLUBI_LIBC and not llubi_intrinsic(n)]
    return sorted(names), sorted(bad)


@dataclass
class Program:
    name: str
    srcs: list[Path]
    cflags: list[str] = field(default_factory=list)


@dataclass
class Tools:
    bindir: Path

    def __getitem__(self, tool: str) -> str:
        return str(self.bindir / tool)


def run(cmd: list[str], timeout: float = COMPILE_TIMEOUT) -> tuple[int, str]:
    try:
        p = subprocess.run(
            cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout
        )
    except subprocess.TimeoutExpired:
        return 124, "timeout after %.0f s: %s" % (timeout, " ".join(cmd[:2]))
    return p.returncode, p.stderr.decode("utf-8", "replace")


def first_error(stderr: str) -> str:
    for line in stderr.splitlines():
        if "error:" in line:
            return line.split("error:", 1)[1].strip()[:300]
    return stderr.strip().splitlines()[-1][:300] if stderr.strip() else "(no message)"


def base_cflags(level: str) -> list[str]:
    flags = [
        "--target=" + TARGET,
        "-nostdlibinc",
        "-isystem",
        str(LIBC_DIR / "include"),
        "-S",
        "-emit-llvm",
        "-fno-discard-value-names",
    ]
    if level == "O0":
        return flags + ["-O0", "-Xclang", "-disable-O0-optnone"]
    return flags + ["-" + level]


RE_UNKNOWN_ARG = re.compile(
    r"(?:unknown argument|unsupported option|unknown warning option)[^']*'([^']+)'"
)


def compile_one(
    tools: Tools, src: Path, out: Path, level: str, cflags: list[str]
) -> str | None:
    """Compile src to out (textual IR); None on success, else the error. Flags clang does not
    know (GCC's dg-options) are dropped and the compile retried."""
    flags = list(cflags)
    for _ in range(8):
        cmd = [tools["clang"]] + base_cflags(level) + flags + [str(src), "-o", str(out)]
        rc, err = run(cmd)
        if rc == 0:
            break
        m = RE_UNKNOWN_ARG.search(err)
        if m and any(f == m.group(1) or f.startswith(m.group(1)) for f in flags):
            flags = [
                f for f in flags if not (f == m.group(1) or f.startswith(m.group(1)))
            ]
            continue
        return "compile: " + first_error(err)
    else:
        return "compile: too many unknown flags"
    if level == "O0":
        rc, err = run([tools["opt"], "-S", "-passes=mem2reg", str(out), "-o", str(out)])
        if rc != 0:
            return "mem2reg: " + first_error(err)
    return None


def build_libc(tools: Tools, outdir: Path, omit_builtins: bool = False) -> Path:
    """corpus/libc/libc.c -> OUT/libc.ll, at -O0 + mem2reg (plain IR for both executors); with
    `omit_builtins`, -DCORPUS_LIBC_OMIT_BUILTINS -> OUT/libc-ours.ll, without the functions our
    interpreter has as built-ins (the module docstring, step 3), for llvm2lean-run only.

    Each function the library defines gets -fno-builtin-<name>, so Clang never treats a call
    to it, inside the library, as the builtin (no idiom recognition back into itself). Plain
    -fno-builtin/-ffreestanding would also mark the library's calls to printf and malloc
    `nobuiltin` and its functions "no-builtins", and llubi then refuses those calls
    (Interpreter.cpp: `CB.isNoBuiltin() || !TLI.getLibFunc(...)` -> Unrecognized instruction).
    """
    out = outdir / ("libc-ours.ll" if omit_builtins else "libc.ll")
    src = LIBC_DIR / "libc.c"
    probe = outdir / "libc.probe.ll"
    omit = ["-DCORPUS_LIBC_OMIT_BUILTINS"] if omit_builtins else []
    err = compile_one(tools, src, probe, "O0", ["-std=c11", "-fno-builtin"] + omit)
    assert err is None, f"libc: {err}"
    names = sorted(set(RE_DEFINE.findall(probe.read_text())))
    probe.unlink()
    nb = ["-fno-builtin-" + n for n in names]
    err = compile_one(tools, src, out, "O0", ["-std=c11", "-Wall", "-Werror"] + omit + nb)
    assert err is None, f"libc: {err}"
    rc, verr = run([tools["opt"], "-passes=verify", "-disable-output", str(out)])
    assert rc == 0, f"{out.name} does not verify: {verr}"
    if not omit_builtins:
        _, bad = unsupported_declares(out.read_text())
        assert not bad, f"libc.ll calls functions llubi lacks: {bad}"
    return out


def mark_nobuiltin(ll: str, names: frozenset[str]) -> str:
    """`ll` with each definition of a function in `names` (the C library's, linked in) marked
    `nobuiltin`, a function attribute placed after the parameter list, its `unnamed_addr` and its
    address space. A call to a `nobuiltin` function is not recognised as the library function
    unless the call site is `builtin` (LangRef c46feed:2401-2406), so llvm2lean-run runs the linked
    body exactly, as llubi and the native build do, where a definition at the name and prototype
    of a function LLVM recognises (TargetLibraryInfo's, `qsort` among them) is otherwise refused
    (docs: library functions, "Functions defined under a C library name"). The module is the one
    linked after optimisation: no pass reads the mark."""
    out = []
    for line in ll.splitlines(keepends=True):
        m = RE_DEFINE_HEAD.match(line)
        if m and m.group(1).strip('"') in names:
            depth, i = 1, m.end()
            while i < len(line) and depth:
                depth += {"(": 1, ")": -1}.get(line[i], 0)
                i += 1
            i = RE_AFTER_PARAMS.match(line, i).end()
            if not RE_NOBUILTIN.search(line[i:].split("{", 1)[0]):
                line = line[:i] + " nobuiltin" + line[i:]
        out.append(line)
    return "".join(out)


def needs_twin(ours_ll: str, omitted: frozenset[str]) -> bool:
    """The module linked with the reduced library declares one of the functions it leaves out:
    llvm2lean-run runs it, llubi a twin with the whole library (module docstring, step 3)."""
    return any(n.strip('"') in omitted for n in RE_DECLARE.findall(ours_ll))


def build_program(
    tools: Tools, prog: Program, level: str, libc: Path, outdir: Path,
    libc_ours: Path | None = None,
    omitted: frozenset[str] = frozenset(),
) -> dict:
    """Compile, link and check one program at one level (the module docstring). With
    `libc_ours`, when the program needs one of the `omitted` functions (`libc` defines them,
    `libc_ours` does not), the kept module links `libc_ours` and llubi's twin (`oracle/`) links
    `libc`; otherwise the kept module links `libc`."""
    rec: dict = {
        "name": prog.name,
        "level": level,
        "status": "dropped",
        "reason": None,
        "detail": None,
        "declares": None,
        "oracle_twin": False,
    }
    with tempfile.TemporaryDirectory(prefix="corpus-build-") as tmp:
        parts = []
        for i, src in enumerate(prog.srcs):
            part = Path(tmp) / ("part%d.ll" % i)
            err = compile_one(tools, src, part, level, prog.cflags)
            if err:
                rec["reason"], rec["detail"] = err.split(":", 1)[0], err
                return rec
            parts.append(str(part))
        # llubi's module (`libc` whole) and, with `libc_ours`, ours.
        links = [("linked.ll", libc)] + ([("ours.ll", libc_ours)] if libc_ours else [])
        for name, lib in links:
            rc, err = run(
                [tools["llvm-link"], "-S"]
                + parts
                + ["--only-needed", str(lib), "-o", str(Path(tmp) / name)]
            )
            if rc != 0:
                rec["reason"], rec["detail"] = "link", "link: " + first_error(err)
                return rec
            rc, err = run(
                [tools["opt"], "-passes=verify", "-disable-output", str(Path(tmp) / name)]
            )
            if rc != 0:
                rec["reason"], rec["detail"] = "verify", "verify: " + err.strip()[:300]
                return rec
        linked = Path(tmp) / "linked.ll"
        ll = linked.read_text(encoding="utf-8", errors="replace")
        decls, bad = unsupported_declares(ll)
        rec["declares"] = decls
        ext = RE_EXT_GLOBAL.findall(ll)
        if bad:
            rec["reason"], rec["detail"] = (
                "declare",
                "unsupported declare: " + " ".join("@" + b for b in bad),
            )
            return rec
        if ext:
            rec["reason"], rec["detail"] = (
                "external-global",
                "external global: " + " ".join(ext),
            )
            return rec
        if "@llvm.global_ctors" in ll:
            rec["reason"], rec["detail"] = (
                "global-ctors",
                "llvm.global_ctors: llubi does not run constructors",
            )
            return rec
        if not re.search(r"^define\b[^@]*@main\(", ll, re.M):
            rec["reason"], rec["detail"] = "no-main", "no main"
            return rec
        dest = "%s.%s.ll" % (prog.name, level)
        ours = Path(tmp) / "ours.ll"
        twin = outdir / "oracle" / dest
        # The kept module's linked library definitions run as written (`mark_nobuiltin`); llubi's
        # twin, when there is one, is left as linked.
        lib_names = frozenset(RE_DEFINE.findall(libc.read_text(encoding="utf-8", errors="replace")))
        if libc_ours and needs_twin(ours.read_text(encoding="utf-8", errors="replace"), omitted):
            (outdir / "oracle").mkdir(exist_ok=True)
            shutil.copyfile(linked, twin)
            kept_from = ours
            rec["oracle_twin"] = True
        else:
            twin.unlink(missing_ok=True)  # a stale twin would replace this module for llubi
            kept_from = linked
        (outdir / dest).write_text(
            mark_nobuiltin(kept_from.read_text(encoding="utf-8", errors="replace"), lib_names),
            encoding="utf-8",
        )
        rec["status"] = "kept"
    return rec


def load_programs(path: Path) -> list[Program]:
    progs = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            d = json.loads(line)
            srcs = [Path(s) if os.path.isabs(s) else path.parent / s for s in d["srcs"]]
            progs.append(Program(d["name"], srcs, list(d.get("cflags", []))))
    return progs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("files", nargs="*", metavar="FILE.c")
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--programs", type=Path, action="append", default=[])
    ap.add_argument("--levels", default=",".join(LEVELS))
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument(
        "--clean", action="store_true", help="first delete DIR/*.ll and DIR/oracle/*.ll"
    )
    ap.add_argument(
        "--cflag",
        action="append",
        default=[],
        help="extra clang flag for every program",
    )
    ap.add_argument(
        "--llvm", default=os.environ.get("LLVM", "/opt/homebrew/opt/llvm/bin")
    )
    opts = ap.parse_args(argv)

    tools = Tools(Path(opts.llvm))
    levels = [lv for lv in opts.levels.split(",") if lv]
    assert all(lv in LEVELS for lv in levels), f"--levels must be among {LEVELS}"
    progs = [p for lst in opts.programs for p in load_programs(lst)]
    progs += [Program(Path(f).stem, [Path(f)]) for f in opts.files]
    for p in progs:
        p.cflags = opts.cflag + p.cflags
    names = Counter(p.name for p in progs)
    dup = [n for n, c in names.items() if c > 1]
    assert not dup, f"duplicate program names: {dup[:5]}"

    opts.out.mkdir(parents=True, exist_ok=True)
    if opts.clean:
        for old in [*opts.out.glob("*.ll"), *opts.out.glob("oracle/*.ll")]:
            old.unlink()
    (opts.out / "lib").mkdir(exist_ok=True)
    libc = build_libc(tools, opts.out / "lib")
    libc_ours = build_libc(tools, opts.out / "lib", omit_builtins=True)
    omitted = frozenset(RE_DEFINE.findall(libc.read_text())) - frozenset(
        RE_DEFINE.findall(libc_ours.read_text())
    )

    tasks = [(p, lv) for p in progs for lv in levels]
    reasons: Counter = Counter()
    declares: Counter = Counter()
    kept = 0
    twins = 0
    with (
        open(opts.out / "build.jsonl", "w", encoding="utf-8") as fh,
        ThreadPoolExecutor(opts.jobs) as ex,
    ):
        for rec in ex.map(
            lambda t: build_program(
                tools, t[0], t[1], libc, opts.out, libc_ours, omitted
            ),
            tasks,
        ):
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            if rec["status"] == "kept":
                kept += 1
                twins += rec["oracle_twin"]
            else:
                reasons[rec["reason"]] += 1
                if rec["reason"] == "declare":
                    for d in rec["detail"].split(": ", 1)[1].split():
                        declares[d] += 1
    print(
        "build.py: %d programs x %d levels: %d kept, %d dropped -> %s"
        % (len(progs), len(levels), kept, len(tasks) - kept, opts.out),
        file=sys.stderr,
    )
    print(
        "  kept with an oracle twin (the module calls %s): %d"
        % ("/".join(sorted(omitted)), twins),
        file=sys.stderr,
    )
    for r, c in reasons.most_common():
        print("  dropped %-16s %d" % (r, c), file=sys.stderr)
    if declares:
        print(
            "  unsupported declares (modules): "
            + ", ".join("%s %d" % (d, c) for d, c in declares.most_common(25)),
            file=sys.stderr,
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
