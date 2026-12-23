"""Checks the non-local jump twins, corpus/sjlj/, and lists their departures.

  python3 -I scripts/sjlj/manifest.py check [DIR]   the manifest agrees with programs.tsv, src/, ll/
  python3 -I scripts/sjlj/manifest.py diff [DIR]    the rows that differ from C17 or the design
  python3 -I scripts/sjlj/manifest.py twins [--bin BIN | --json FILE] [--write]
  python3 -I scripts/sjlj/manifest.py --self-test

DIR defaults to corpus/sjlj. `check` needs no LLVM tool: corpus/sjlj/gen.sh writes the manifest on a
Linux x86-64 machine, and this script checks what it wrote:
  - programs.tsv: nine cells per line, ids unique, each unit in src/, each source used;
  - manifest.tsv: three rows per program (O0, O1, O2) in programs.tsv's order, its cells copied from
    programs.tsv, `vs_c17` and `vs_jmd` as the status and output give them, every row stable;
  - ll/: exactly one ID.LEVEL.ll per row.
Exit 0 when it all holds, 1 with one line per problem otherwise.

`twins` runs the interpreter (BIN, default .lake/build/bin/llvm2lean-run, its default run) on every
row of corpus/sjlj/manifest.tsv and of corpus/tinygo/manifest.tsv, or reads its records from FILE
(JSON lines, `file` the .ll path), and judges each verdict:
  - vs_c17, against the outcomes C17 allows (corpus/tinygo: the row's `expected`): `allowed`; `ub`
    or `refused` (`unsupported`) where C17 makes the program UB; `missed` where it is UB and the
    run returned; `differs` where C17 fixes an output the run does not print;
  - vs_native, against the native run: `same` or `differs`; `crash` where the native run crashed
    (its buffered output is lost, so nothing is compared).
It compares the judged table with corpus/sjlj/interp.tsv, the recorded one, and fails on any
change; `--write` records it instead. Exit 0 when the table is the recorded one.
"""

import json
import subprocess

import sys
import tempfile
from pathlib import Path

PROGRAMS = ["id", "group", "vary", "o0", "o2", "c17", "jmd", "mark", "row"]
MANIFEST = ["id", "group", "level", "exit", "stdout", "stderr", "stable", "c17", "vs_c17", "mark",
            "jmd", "vs_jmd", "row"]
LEVELS = ["O0", "O1", "O2"]
MARKS = {"-", "D-1", "D-2", "D-3", "D-4", "D-5"}


def table(path, header):
    """The rows of a tab-separated file as dicts, after checking its header."""
    lines = path.read_text().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if not lines or lines[0].split("\t") != header:
        raise ValueError(f"{path.name}: the header is not {' '.join(header)}")
    rows = []
    for k, line in enumerate(lines[1:], 2):
        cells = line.split("\t")
        if len(cells) != len(header):
            raise ValueError(f"{path.name}:{k}: {len(cells)} cells, not {len(header)}")
        rows.append(dict(zip(header, cells)))
    return rows


def units(cell):
    return [] if cell == "-" else cell.split(",")


def check(d):
    """The problems found in the corpus folder d."""
    try:
        progs = table(d / "programs.tsv", PROGRAMS)
        rows = table(d / "manifest.tsv", MANIFEST)
    except (OSError, ValueError) as e:
        return [str(e)]
    errs, used = [], set()
    ids = [p["id"] for p in progs]
    errs += [f"programs.tsv: {i} listed twice" for i in sorted({i for i in ids if ids.count(i) > 1})]
    for p in progs:
        for u in units(p["vary"]) + units(p["o0"]) + units(p["o2"]):
            used.add(u)
            if not (d / "src" / u).is_file():
                errs.append(f"programs.tsv: {p['id']}: no src/{u}")
        if p["group"] not in ("frame", "shape"):
            errs.append(f"programs.tsv: {p['id']}: group {p['group']}")
        if p["mark"] not in MARKS:
            errs.append(f"programs.tsv: {p['id']}: mark {p['mark']}")
        if p["jmd"] != "-" and len(p["jmd"].split("/")) != 3:
            errs.append(f"programs.tsv: {p['id']}: jmd {p['jmd']} is not three values")
    for f in sorted((d / "src").iterdir()):
        if f.name not in used:
            errs.append(f"src/{f.name}: no program uses it")
    want = [(p, lv) for p in progs for lv in LEVELS]
    if [(r["id"], r["level"]) for r in rows] != [(p["id"], lv) for p, lv in want]:
        errs.append("manifest.tsv: its rows are not three per program (O0, O1, O2) in programs.tsv's order")
    for (p, lv), r in zip(want, rows):
        at = f"manifest.tsv: {r['id']}.{r['level']}"
        for c in ("group", "c17", "mark", "row"):
            if r[c] != p[c]:
                errs.append(f"{at}: {c} {r[c]!r}, programs.tsv has {p[c]!r}")
        if not r["exit"].isdigit():
            errs.append(f"{at}: exit {r['exit']!r}")
        if r["stable"] != "yes":
            errs.append(f"{at}: the two native runs differ")
        ok = r["exit"] == "0"
        vc = "-" if p["c17"] in ("indet.", "UB", "unclear") else (
            "same" if ok and r["stdout"] == p["c17"] else "differs")
        jv = "-" if p["jmd"] == "-" else p["jmd"].split("/")[LEVELS.index(lv)]
        vj = "-" if jv == "-" else ("same" if ok and r["stdout"] == jv + "\\n" else "DIFFERS")
        for c, v in (("vs_c17", vc), ("jmd", jv), ("vs_jmd", vj)):
            if r[c] != v:
                errs.append(f"{at}: {c} {r[c]!r}, the outcome gives {v!r}")
    lls = {f.name for f in (d / "ll").glob("*.ll")}
    expect = {f"{r['id']}.{r['level']}.ll" for r in rows}
    errs += [f"ll/{n}: missing" for n in sorted(expect - lls)]
    errs += [f"ll/{n}: no manifest row" for n in sorted(lls - expect)]
    return errs


def diff(d):
    rows = table(d / "manifest.tsv", MANIFEST)
    for r in rows:
        if r["vs_jmd"] == "DIFFERS":
            print(f"differs from the design: {r['id']}.{r['level']}: exit {r['exit']}, "
                  f"stdout {r['stdout']!r}, recorded {r['jmd']!r}")
    for r in rows:
        if r["vs_c17"] == "differs":
            print(f"differs from C17 ({r['mark']}): {r['id']}.{r['level']}: exit {r['exit']}, "
                  f"stdout {r['stdout']!r}, C17 {r['c17']!r}")


INTERP = ["corpus", "id", "level", "verdict", "value", "stdout", "vs_c17", "vs_native"]


def unesc(cell):
    """A manifest cell's text: `\\n` is a newline."""
    return cell.replace("\\n", "\n")


def esc(text):
    return text.replace("\\", "\\\\").replace("\n", "\\n").replace("\t", "\\t")


def judge_c17(c17, rec):
    """The run `rec` (verdict, value, stdout) against what C17 allows: a fixed output, `UB`,
    `indet.` (any output, or a read of an indeterminate value) or `unclear`."""
    v, val, out = rec
    if v == "unsupported":
        return "refused"
    if c17 == "UB":
        return {"ub": "ub", "unsupported": "refused"}.get(v, "missed")
    if c17 in ("indet.", "unclear"):
        return "refused" if v == "unsupported" else ("allowed" if v in ("ret", "ub") else "differs")
    return "allowed" if (v, val, out) == ("ret", 0, unesc(c17)) else "differs"


def judge_expected(exp, rec):
    """The run against a TinyGo row's `expected`: `ret N`, or `ub after OUT`."""
    v, val, out = rec
    if v == "unsupported":
        return "refused"
    if exp.startswith("ub after "):
        return "allowed" if (v, out) == ("ub", unesc(exp[len("ub after "):])) else "differs"
    if exp.startswith("ret "):
        return "allowed" if (v, val) == ("ret", int(exp[4:])) else "differs"
    return "differs"


def judge_native(exit_code, stdout, rec):
    v, val, out = rec
    if exit_code == "139":
        return "crash"
    if exit_code == "0":
        return "same" if (v, val, out) == ("ret", 0, unesc(stdout)) else "differs"
    return "same" if v == "ub" and out == unesc(stdout) else "differs"


def twin_rows(root):
    """(corpus, id, level, .ll path, native exit, native stdout, judge) for every twin row."""
    rows = []
    for r in table(root / "sjlj" / "manifest.tsv", MANIFEST):
        rows.append(("sjlj", r["id"], r["level"], root / "sjlj" / "ll" / f"{r['id']}.{r['level']}.ll",
                     r["exit"], r["stdout"], lambda rec, c=r["c17"]: judge_c17(c, rec)))
    tg = root / "tinygo" / "manifest.tsv"
    if tg.is_file():
        for r in table(tg, ["id", "level", "exit", "stdout", "stderr", "stable", "expected", "row"]):
            rows.append(("tinygo", r["id"], r["level"], root / "tinygo" / f"{r['id']}.ll",
                         r["exit"], r["stdout"], lambda rec, e=r["expected"]: judge_expected(e, rec)))
    return rows


def record_of(js):
    val = js.get("value")
    return (js.get("verdict"), val if isinstance(val, int) else None, js.get("stdout") or "")


def run_bin(binary, path):
    try:
        p = subprocess.run([str(binary), str(path)], capture_output=True, text=True, timeout=900)
        return json.loads(p.stdout.strip().splitlines()[-1])
    except (OSError, ValueError, IndexError, subprocess.TimeoutExpired) as e:
        return {"verdict": "crash", "detail": str(e)}


def twins_table(root, get):
    """The judged table, one row per twin row; `get(path)` is the interpreter's record."""
    out, cache = [], {}
    for corpus, i, lv, path, ex, so, judge in twin_rows(root):
        if path not in cache:
            cache[path] = record_of(get(path))
        rec = cache[path]
        out.append({"corpus": corpus, "id": i, "level": lv, "verdict": rec[0] or "-",
                    "value": "-" if rec[1] is None else str(rec[1]), "stdout": esc(rec[2]),
                    "vs_c17": judge(rec), "vs_native": judge_native(ex, so, rec)})
    return out


def write_interp(path, rows):
    path.write_text("\t".join(INTERP) + "\n" +
                    "".join("\t".join(r[c] for c in INTERP) + "\n" for r in rows))


def twins(argv, root=Path("corpus")):
    binary, jfile, write = Path(".lake/build/bin/llvm2lean-run"), None, False
    k = 0
    while k < len(argv):
        if argv[k] == "--bin" and k + 1 < len(argv):
            binary, k = Path(argv[k + 1]), k + 2
        elif argv[k] == "--json" and k + 1 < len(argv):
            jfile, k = Path(argv[k + 1]), k + 2
        elif argv[k] == "--write":
            write, k = True, k + 1
        else:
            print(__doc__, file=sys.stderr)
            return 2
    if jfile:
        recs = {}
        for line in jfile.read_text().splitlines():
            if line.startswith("{"):
                js = json.loads(line)
                recs[Path(js["file"])] = js
        get = lambda p: recs.get(p, {"verdict": "missing"})
    else:
        get = lambda p: run_bin(binary, p)
    rows = twins_table(root, get)
    rec = root / "sjlj" / "interp.tsv"
    if write:
        write_interp(rec, rows)
        print(f"manifest.py twins: wrote {len(rows)} rows to {rec}")
        return 0
    try:
        old = table(rec, INTERP)
    except (OSError, ValueError) as e:
        print(f"manifest.py twins: {e}")
        return 1
    key = lambda r: (r["corpus"], r["id"], r["level"])
    olds = {key(r): r for r in old}
    errs = [f"{'.'.join(key(r))}: {c} {olds[key(r)][c]!r} recorded, now {r[c]!r}"
            for r in rows if key(r) in olds for c in INTERP[3:] if olds[key(r)][c] != r[c]]
    errs += [f"{'.'.join(key(r))}: not recorded" for r in rows if key(r) not in olds]
    errs += [f"{'.'.join(k)}: recorded, no twin row" for k in olds if k not in {key(r) for r in rows}]
    for e in errs:
        print(e)
    counts = {}
    for r in rows:
        counts[r["vs_c17"]] = counts.get(r["vs_c17"], 0) + 1
    summary = ", ".join(f"{n} {k}" for k, n in sorted(counts.items()))
    print(f"manifest.py twins: {len(rows)} rows ({summary}); "
          f"{'as recorded' if not errs else str(len(errs)) + ' changes'}")
    return 1 if errs else 0


def twins_self_test():
    """The judgements on planted records; the number of cases that fail."""
    cases = [
        (judge_c17("first\\n", ("ret", 0, "first\n")), "allowed"),
        (judge_c17("first\\n", ("ret", 0, "other\n")), "differs"),
        (judge_c17("first\\n", ("ret", 1, "first\n")), "differs"),
        (judge_c17("UB", ("ub", None, "")), "ub"),
        (judge_c17("UB", ("unsupported", None, "")), "refused"),
        (judge_c17("UB", ("ret", 0, "x")), "missed"),
        (judge_c17("indet.", ("ret", 0, "i=7\n")), "allowed"),
        (judge_c17("indet.", ("ub", None, "")), "allowed"),
        (judge_c17("indet.", ("unsupported", None, "")), "refused"),
        (judge_c17("landed=1\\n", ("unsupported", None, "")), "refused"),
        (judge_expected("ret 0", ("ret", 0, "a")), "allowed"),
        (judge_expected("ub after set=0\\n", ("ub", None, "set=0\n")), "allowed"),
        (judge_expected("ub after set=0\\n", ("ub", None, "")), "differs"),
        (judge_native("139", "", ("ret", 0, "")), "crash"),
        (judge_native("0", "i=7\\n", ("ret", 0, "i=7\n")), "same"),
        (judge_native("0", "i=7\\n", ("ret", 0, "i=0\n")), "differs"),
        (judge_native("1", "set=0\\n", ("ub", None, "set=0\n")), "same"),
    ]
    bad = [k for k, (got, want) in enumerate(cases) if got != want]
    for k in bad:
        print(f"self-test: twin judgement {k}: {cases[k][0]!r}, expected {cases[k][1]!r}")
    return len(cases), len(bad)


def self_test():
    """A two-program corpus passes; each planted fault is reported."""
    def build(d):
        (d / "src").mkdir()
        (d / "ll").mkdir()
        for f in ("a.c", "M.c", "g.c", "b.c"):
            (d / "src" / f).write_text("int x;\n")
        (d / "programs.tsv").write_text("\t".join(PROGRAMS) + "\n"
                                        "a\tshape\ta.c\tM.c\tg.c\t1\\n\t1/1/0\tD-1\tP1\n"
                                        "b\tframe\tb.c\t-\t-\tUB\t-\t-\t§6\n")
        rows = ["\t".join(MANIFEST)]
        for lv, out, vc, jv, vj in (("O0", "1\\n", "same", "1", "same"), ("O1", "1\\n", "same", "1", "same"),
                                    ("O2", "0\\n", "differs", "0", "same")):
            rows.append(f"a\tshape\t{lv}\t0\t{out}\t\tyes\t1\\n\t{vc}\tD-1\t{jv}\t{vj}\tP1")
            (d / "ll" / f"a.{lv}.ll").write_text("")
        for lv in LEVELS:
            rows.append(f"b\tframe\t{lv}\t139\t\t\tyes\tUB\t-\t-\t-\t-\t§6")
            (d / "ll" / f"b.{lv}.ll").write_text("")
        (d / "manifest.tsv").write_text("\n".join(rows) + "\n")

    def edit(name, old, new):
        def f(d):
            p = d / name
            p.write_text(p.read_text().replace(old, new, 1))
        return f

    faults = {
        "missing IR": lambda d: (d / "ll" / "a.O1.ll").unlink(),
        "stray IR": lambda d: (d / "ll" / "c.O0.ll").write_text(""),
        "stray source": lambda d: (d / "src" / "z.c").write_text(""),
        "missing source": lambda d: (d / "src" / "g.c").unlink(),
        "wrong vs_jmd": edit("manifest.tsv", "0\\n\t\tyes\t1\\n\tdiffers\tD-1\t0\tsame",
                             "0\\n\t\tyes\t1\\n\tdiffers\tD-1\t0\tDIFFERS"),
        "wrong vs_c17": edit("manifest.tsv", "1\\n\tsame", "1\\n\tdiffers"),
        "unstable run": edit("manifest.tsv", "139\t\t\tyes", "139\t\t\tno"),
        "dropped row": edit("manifest.tsv", "b\tframe\tO2\t139\t\t\tyes\tUB\t-\t-\t-\t-\t§6\n", ""),
        "mark not copied": edit("manifest.tsv", "\tD-1\t1\t", "\tD-2\t1\t"),
        "bad mark": edit("programs.tsv", "\tD-1\t", "\tD-9\t"),
    }
    failed = 0
    with tempfile.TemporaryDirectory() as t:
        base = Path(t) / "ok"
        base.mkdir()
        build(base)
        if check(base):
            print("self-test: the clean corpus fails:", check(base))
            failed += 1
        for name, plant in faults.items():
            d = Path(t) / name.replace(" ", "_")
            d.mkdir()
            build(d)
            plant(d)
            if not check(d):
                print(f"self-test: fault not reported: {name}")
                failed += 1
    n, bad = twins_self_test()
    failed += bad
    total = len(faults) + 1 + n
    print(f"self-test: {total - failed}/{total} cases pass")
    return 1 if failed else 0


def main(argv):
    if argv[1:] == ["--self-test"]:
        return self_test()
    if argv[1:2] == ["twins"]:
        return twins(argv[2:])
    if len(argv) not in (2, 3) or argv[1] not in ("check", "diff"):
        print(__doc__, file=sys.stderr)
        return 2
    d = Path(argv[2] if len(argv) == 3 else "corpus/sjlj")
    if argv[1] == "diff":
        diff(d)
        return 0
    errs = check(d)
    for e in errs:
        print(e)
    n = len(table(d / "manifest.tsv", MANIFEST)) if not errs else 0
    print(f"manifest.py: {'ok, ' + str(n) + ' rows' if not errs else str(len(errs)) + ' problems'}")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
