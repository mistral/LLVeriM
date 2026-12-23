#!/usr/bin/env python3
"""Threaded programs (docs: fidelity, "Litmus suites and threaded C programs"): compile, run
natively, run in `llvm2lean-run`, compare.

Usage (from the package root):
    python3 -I scripts/difftest/threads.py [--gen] [--outcomes K] [--fuel N] [--native-runs R]
        [--llvm BINDIR] [--run EXE] [--jsonl OUT] [--races]

The programs are `LLVM2Lean/Tests/IR/Concurrency/threads/src/*.c` and `*.cpp` (C11; C++17 without exceptions
or RTTI, for `clang++`'s thread-safe statics), written against `threads.h` (glibc's x86-64
prototypes and object sizes without system headers; the host's headers under `-DNATIVE`).

* `--gen` regenerates `LLVM2Lean/Tests/IR/Concurrency/threads/ll/` as `corpus/stage2/gen.sh` does:
  `NAME.O0.ll` (`-O0 -Xclang -disable-O0-optnone`, then `opt -passes=mem2reg`) and `NAME.O2.ll`,
  for `x86_64-unknown-linux-gnu`, with the LLVM of `--llvm` (default `brew --prefix llvm`). The
  tools run in `LLVM2Lean/Tests/IR/Concurrency/threads/` on relative paths, so the `ModuleID` and
  `source_filename` the files record are `src/NAME.c` and `ll/NAME.O0raw.ll`, the same from every
  checkout: regenerating changes only what the programs or the LLVM version change.
* Native reference: each program built for the host at `-O0` and `-O2` with `-pthread`, each
  binary run `R` times (default 5); an outcome is the exit status and standard output.
* Ours: `llvm2lean-run --outcomes K` (default 16) on each `.ll`: the pool under `det` and the seeds
  `oseed:1..K`, each the schedule of `sched:i` with every thread at its own seeded oracle, so that
  spurious wake-ups and weak `cmpxchg` failures are sampled too (`Interp.lean`, *Threaded
  modules*). The default run is exact: it judges alias metadata, and refuses a threaded module
  with a statement to judge as a whole (verdict `unsupported`, `alias.verdict` `module`: the
  threads' accesses are not judged yet; `Interp.lean`, *The default run: exact*), as for most
  `-O2` files, which carry TBAA. Each file is first run once at `--fuel 1`: a file the default run
  refuses that way is compared under `--relaxed` (the metadata dropped, as llubi and the native
  build ignore it), and its line says so; any other file under the default run.

Verdicts:
* **race-free** programs (every name not starting with `race_`): the native runs agree, and every
  sampled outcome of ours, at both optimisation levels, is `ret` with the native status (mod 256)
  and standard output;
* **racy** programs (`race_*`): ours show exactly the program's SC outcomes, `SC_OUTCOMES` (every
  sampled outcome is `ret` and among them, and each of them is sampled). The sets are worked out
  by hand from the interleavings of each thread's accesses, which the IR keeps in source order at
  both levels. An SC outcome missing from our sample is a failure, although the sample may be what
  missed it: rerun with a larger `K`. A native outcome outside the set is reported, not failed:
  the race is UB in C, and the hardware (x86's store buffer) or the compiler may show it;
* **deadlocking** programs (`deadlock_*`): not run natively (they hang); ours run once per
  schedule (`--sched-seed 0..K`, since `--outcomes` groups outcomes without their detail), and every
  run is the deadlock record (`timeout`, detail `deadlock: ...`).

With `--races`, each run of ours also asks for the data races of the schedules it runs
(`llvm2lean-run --races`, `Interp.lean`, *Races*), and each program's line is followed by the races
found (`races: N`, each as `thread access mode object+offset/size` for both accesses, with the
schedules that showed it); `--jsonl` records them as `races`. They are samples of schedules, not
proofs: a program with no race found has none in the schedules run. The verdicts above do not read
them, so they change no expectation.

Exit status 1 on any failure. No corpus file uses threads, so the corpus difftest is unaffected.
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TDIR = os.path.join(ROOT, "LLVM2Lean", "Tests", "IR", "Concurrency", "threads")
SRC = os.path.join(TDIR, "src")
LL = os.path.join(TDIR, "ll")
TARGET = "--target=x86_64-unknown-linux-gnu"


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def llvm_bindir(arg):
    if arg:
        return arg
    p = run(["brew", "--prefix", "llvm"])
    if p.returncode != 0:
        sys.exit("threads.py: no --llvm and `brew --prefix llvm` failed")
    return os.path.join(p.stdout.strip(), "bin")


def programs():
    """The programs, as (name, source extension)."""
    return sorted(os.path.splitext(f) for f in os.listdir(SRC) if f.endswith((".c", ".cpp")))


def compiler(llvm, ext):
    """The compiler and language flags of a source extension."""
    if ext == ".cpp":
        return os.path.join(llvm, "clang++"), ["-std=c++17", "-fno-exceptions", "-fno-rtti"]
    return os.path.join(llvm, "clang"), ["-std=c11"]


def gen(llvm):
    os.makedirs(LL, exist_ok=True)
    for name, ext in programs():
        cc, lang = compiler(llvm, ext)
        common = [TARGET] + lang + ["-nostdlibinc", "-S", "-emit-llvm", "-fno-discard-value-names"]
        # Paths relative to TDIR, where the tools run: the files record them.
        src = os.path.join("src", name + ext)
        raw = os.path.join("ll", name + ".O0raw.ll")
        cmds = [
            [cc] + common + ["-O0", "-Xclang", "-disable-O0-optnone", src, "-o", raw],
            [os.path.join(llvm, "opt"), "-S", "-passes=mem2reg", raw, "-o", os.path.join("ll", name + ".O0.ll")],
            [cc] + common + ["-O2", src, "-o", os.path.join("ll", name + ".O2.ll")],
        ]
        for c in cmds:
            p = run(c, cwd=TDIR)
            if p.returncode != 0:
                sys.exit("threads.py: %s failed:\n%s" % (" ".join(c), p.stderr))
        os.remove(os.path.join(TDIR, raw))
    print("threads.py: generated %d programs into %s" % (len(programs()), LL))


def native(llvm, name, ext, runs, tmp):
    """The distinct native outcomes of `name` at O0 and O2: a set of (status, stdout)."""
    outs = set()
    # macOS needs the SDK for the host headers; elsewhere (Linux) the compiler finds them itself
    sdk = run(["xcrun", "--show-sdk-path"]).stdout.strip() if shutil.which("xcrun") else ""
    cc, lang = compiler(llvm, ext)
    for opt in ("-O0", "-O2"):
        exe = os.path.join(tmp, "%s%s" % (name, opt))
        cmd = [cc, "-DNATIVE"] + lang + [opt, "-pthread", os.path.join(SRC, name + ext), "-o", exe]
        if sdk:
            cmd[1:1] = ["-isysroot", sdk]
        p = run(cmd)
        if p.returncode != 0:
            sys.exit("threads.py: native build of %s failed:\n%s" % (name, p.stderr))
        for _ in range(runs):
            r = run([exe], timeout=20)
            outs.add((r.returncode % 256, r.stdout))
    return outs


def alias_refusal(exe, path):
    """The statements with alias metadata for which the default run refuses the threaded module
    `path` as a whole (verdict `unsupported`, `alias.verdict` `module`), or 0 when it runs it; a
    run cut at its first step, so that the answer is static."""
    p = run([exe, "--fuel", "1", path], timeout=600)
    if p.returncode != 0 or not p.stdout.strip():
        return None, "llvm2lean-run failed: %s" % p.stderr.strip()
    rec = json.loads(p.stdout.strip().splitlines()[-1])
    al = rec.get("alias") or {}
    if rec["verdict"] == "unsupported" and al.get("verdict") == "module":
        return al.get("judged") or 0, None
    return 0, None


def ours(exe, path, k, fuel, extra=()):
    p = run([exe, "--fuel", str(fuel), "--outcomes", str(k), *extra, path], timeout=600)
    if p.returncode != 0 or not p.stdout.strip():
        return None, "llvm2lean-run failed: %s" % p.stderr.strip()
    rec = json.loads(p.stdout.strip().splitlines()[-1])
    return rec, None


def ours_each(exe, path, k, fuel, extra=()):
    """`--sched-seed s` for `s = 0..k`, one record each, as the outcomes of `ours`, with their
    detail; with `--races`, the races of the runs merged as `ours` merges them."""
    outs = []
    races = []
    for seed in range(k + 1):
        p = run([exe, "--fuel", str(fuel), "--sched-seed", str(seed), *extra, path], timeout=600)
        if p.returncode != 0 or not p.stdout.strip():
            return None, "llvm2lean-run failed: %s" % p.stderr.strip()
        rec = json.loads(p.stdout.strip().splitlines()[-1])
        outs.append(rec)
        races = merge_races(races, rec.get("races") or [])
    return {"outcomes": outs, "races": races}, None


def race_key(r):
    """What makes two reported races the same: both accesses without their log positions."""
    return json.dumps([{k: v for k, v in a.items() if k != "log_pos"} for a in (r["first"], r["second"])],
                      ensure_ascii=False, sort_keys=True)


def merge_races(acc, new):
    """Races of several records, merged by `race_key`: occurrences added, schedules joined."""
    out = [dict(r) for r in acc]
    for r in new:
        k = race_key(r)
        for o in out:
            if race_key(o) == k:
                o["occurrences"] += r["occurrences"]
                o["modes"] = o["modes"] + [m for m in r["modes"] if m not in o["modes"]]
                break
        else:
            out.append(dict(r))
    return out


def show_access(a):
    """One access of a race, for the summary line."""
    where = a.get("object") or "block %s" % a.get("block")
    return "t%s %s %s %s+%s/%s" % (a["thread"], a["access"], a["mode"], where, a.get("offset"), a.get("size"))


# The SC outcomes of each racy program, as (exit status, standard output), at -O0 and -O2.
SC_OUTCOMES = {
    # two unsynchronised increments: the second load reads the first store, or both read 0
    "race_counter": {(1, "1\n"), (2, "2\n")},
    # store buffering: some store comes first in the interleaving, so r1 = r2 = 0 is not SC
    "race_sb": {(0, "r1=0 r2=1\n"), (0, "r1=1 r2=0\n"), (0, "r1=1 r2=1\n")},
}


def outcome_key(o):
    return (o["verdict"], json.dumps(o["value"], ensure_ascii=False), o["stdout"], o.get("ub_message"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gen", action="store_true")
    ap.add_argument("--outcomes", type=int, default=16)
    ap.add_argument("--fuel", type=int, default=10000000)
    ap.add_argument("--native-runs", type=int, default=5)
    ap.add_argument("--llvm")
    ap.add_argument("--run", default=os.path.join(ROOT, ".lake", "build", "bin", "llvm2lean-run"))
    ap.add_argument("--jsonl")
    ap.add_argument("--races", action="store_true",
                    help="also record the data races of the schedules run (samples, not proofs)")
    a = ap.parse_args()
    run_flags = ["--races"] if a.races else []
    llvm = llvm_bindir(a.llvm)
    if a.gen:
        gen(llvm)
    failures = 0
    jl = open(a.jsonl, "w") if a.jsonl else None
    with tempfile.TemporaryDirectory() as tmp:
        for name, ext in programs():
            racy = name.startswith("race_")
            deadlock = name.startswith("deadlock_")
            nat = set() if deadlock else native(llvm, name, ext, a.native_runs, tmp)
            for opt in ("O0", "O2"):
                path = os.path.join(LL, "%s.%s.ll" % (name, opt))
                problems = []
                notes = []
                judged, err = alias_refusal(a.run, path)
                flags = run_flags + (["--relaxed"] if judged else [])
                if judged:
                    notes.append("the default run refuses it (alias metadata on %d statements of a "
                                 "threaded module, not judged yet): compared under --relaxed" % judged)
                if not err:
                    rec, err = (ours_each if deadlock else ours)(a.run, path, a.outcomes, a.fuel, flags)
                if err:
                    rec = None
                    problems.append(err)
                    outs = []
                else:
                    outs = rec.get("outcomes") or []
                    if not outs and not deadlock:
                        problems.append("no outcome: %s %s" % (rec.get("verdict"), rec.get("detail")))
                ours_set = {(o["value"], o["stdout"]) for o in outs if o["verdict"] == "ret"}
                if deadlock:
                    bad = [o for o in outs if o["verdict"] != "timeout" or
                           not (o.get("detail") or "").startswith("deadlock")]
                    if not outs:
                        problems.append("no outcome")
                    if bad:
                        problems.append("outcomes other than a deadlock: %s" % [(o["verdict"], o.get("detail") or o.get("ub_message")) for o in bad])
                else:
                    bad = [o for o in outs if o["verdict"] != "ret"]
                    if bad:
                        problems.append("non-ret outcomes: %s" % [(o["verdict"], o.get("detail") or o.get("ub_message")) for o in bad])
                if deadlock:
                    pass
                elif not racy:
                    if len(nat) != 1:
                        problems.append("native runs disagree: %s" % sorted(nat))
                    for o in outs:
                        if o["verdict"] == "ret" and (o["value"], o["stdout"]) not in nat:
                            problems.append("outcome %r not native %r" % ((o["value"], o["stdout"]), sorted(nat)))
                else:
                    sc = SC_OUTCOMES.get(name)
                    if sc is None:
                        problems.append("no SC outcome set for this racy program (SC_OUTCOMES)")
                    else:
                        extra = sorted(ours_set - sc, key=str)
                        if extra:
                            problems.append("outcomes outside SC: %s" % extra)
                        missing = sorted(sc - ours_set, key=str)
                        if missing:
                            problems.append("SC outcomes missing from our sample (rerun with a larger --outcomes): %s" % missing)
                        native_extra = sorted(nat - sc, key=str)
                        if native_extra:
                            notes.append("native outcomes outside SC (the race is UB in C): %s" % native_extra)
                status = "FAIL" if problems else "ok"
                failures += bool(problems)
                shown = sorted({(o["verdict"], json.dumps(o["value"], ensure_ascii=False), o["stdout"]) for o in outs})
                print("%-4s %-16s %s  %s outcome(s)%s" % (
                    status, name, opt, len(shown),
                    "" if not racy else ": " + "; ".join("%s %r" % (v, s) for _, v, s in shown)))
                for pr in problems:
                    print("     " + pr)
                for nt in notes:
                    print("     note: " + nt)
                races = (rec or {}).get("races") or []
                if a.races and rec is not None:
                    print("     races: %d (in the schedules run, not proved absent elsewhere)" % len(races))
                    for r in races:
                        print("       %s  <>  %s  x%d in %s" % (show_access(r["first"]), show_access(r["second"]),
                                                            r["occurrences"], ",".join(r["modes"])))
                if jl:
                    row = {"program": name, "opt": opt, "racy": racy, "relaxed": bool(judged),
                           "native": sorted([list(n) for n in nat]),
                           "ours": [dict(o) for o in outs],
                           "problems": problems, "notes": notes}
                    if a.races:
                        row["races"] = races
                    jl.write(json.dumps(row, ensure_ascii=False) + "\n")
    if jl:
        jl.close()
    print("threads.py: %d failure(s)" % failures)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
