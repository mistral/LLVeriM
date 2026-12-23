#!/usr/bin/env python3
"""llubi's recorded results for the differential test: the gate reads them, an experiment makes
them.

Usage:
    python3 -I records.py select RECORDS --files LIST [--seeds K] [caps] [-o OUT]
    python3 -I records.py make RAW.jsonl --files LIST --llubi PATH --release V [--seeds K]
                              [caps] [--jobs J] [--into RECORDS [--replace]] [--meta META]
    python3 -I records.py diff RECORDS RAW.jsonl --files LIST [--seeds K]
    python3 -I records.py shard FILE...
    python3 -I records.py version META
    python3 -I records.py --self-test

The records (`corpus/expectations/llubi/`, schema of README.md, "JSON Lines schema") are
llubi's records of every corpus file the gate compares, one per file and mode (`det`,
`seed:0..K-1`), as `oracle.py` wrote them, normalised: sorted by file and mode, without the wall
time (`elapsed_s`), with llubi's own path in `stderr` written `llubi`, and with `sha`, the git
blob SHA (12 hex digits) of the file llubi ran. Their metadata (`llubi.meta.json`, beside the
directory) names llubi's version, the release, the caps, the number of seeds and the date.

They are split into shards by corpus path, so that no file nears a pre-commit check's limit on
added files (500 KB): the records of a file are in `DIR.a-h.jsonl` if its name sorts before
`i`, else in `DIR.i-z.jsonl`, where DIR is its directory under `corpus/` with `/` written `-`
(`corpus/stage2/ll/ub.O0.ll`'s are in `stage2-ll.i-z.jsonl`; `shard` prints it). Each shard is
sorted by file and mode. `make` refuses a shard over 400,000 bytes (then split finer in
`shard_of`), and every reader a record outside its shard. RECORDS is that directory, or one JSON
Lines file (as the tests give it).

`select` is the gate's side: it writes, for the listed files, the records `compare.py` reads as
ORACLE.jsonl, and exits 1 if a listed file has no record for one of its modes, has one made from
other contents (its `sha` differs: the file changed since), or has one made with other llubi
flags than the gate's caps give for it (`oracle.build_cmd`, as `oracle.py --check-records`
checks), and 2 on a malformed or duplicated record. Records of files not listed are left out.
It runs no LLVM tool.

`make` is the experiment's side (`scripts/llvm/llubi-records.sh`): it normalises `oracle.py`'s
output for the listed files (each must have every mode once) and writes the records, replacing
those files' records in `--into` and keeping the others (`--replace`: keeping none), plus the
metadata; a shard left without records is removed. It refuses a record that still names a home
or absolute path, and a llubi whose `--version` is not release V's.

`diff` compares fresh `oracle.py` output with the stored records, file by file, on the short
outcome of `expect.py` (`ret V out=HASH`, `ub MESSAGE` with addresses masked, `timeout LIMIT`,
`unsupported CAUSE`), the flags and `sha`: exit 1 if one differs or a record is missing on either
side. A record's `stderr` is llubi's diagnostics, not the program's output, and no outcome; the
fields only our records hold (`outputs`, `inputs_used`; compare.py's `OUR_IO`) are refused here.

`version` prints the metadata's llubi line (`expect.py build` writes it into the expectations'
header). Python 3 stdlib only.
"""

import argparse
import datetime
import hashlib
import json
import os
import re
import sys
import tempfile
from pathlib import Path

# `python3 -I` leaves the script's directory off sys.path; compare.py, expect.py and oracle.py
# sit next to this file.
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.dont_write_bytecode = True  # no __pycache__ in the source tree
from compare import PKG, file_key, load, mode_order  # noqa: E402
from expect import llubi_version, short  # noqa: E402
from oracle import LAYOUT_AS_WRITTEN, build_cmd, read_list  # noqa: E402

RECORDS = PKG / "corpus/expectations/llubi"
META = PKG / "corpus/expectations/llubi.meta.json"
# The largest shard `make` writes: under a pre-commit check's limit on added files (500 KB),
# with room for the corpus to grow.
SHARD_MAX = 400_000
# Fields that change from one run to the next without a change of outcome.
VOLATILE = ("elapsed_s",)
# llubi's diagnostics start with its own path (`<argv0>: <file>:L:C: error: ...`), which
# `oracle.py` keeps in `stderr` and in a parse rejection's `detail` (after its cause).
RE_ARGV0 = re.compile(r"(^|\s)\S*/llubi:", re.M)
# A path that names a machine's directories: refused in a stored record.
RE_HOST_PATH = re.compile(r"(?:^|[\s\"'(=])/(?:home|Users|mnt|tmp|private|var|opt)/")
META_KEYS = (
    "llubi",
    "release",
    "made",
    "seeds",
    "max_steps",
    "max_stack_depth",
    "max_mem",
    "timeout",
    "max_rss_mb",
    "jobs",
    "files",
    "records",
)


class RecordError(Exception):
    """A malformed, duplicated or misplaced record: the records file itself is wrong."""


def blob_sha(data: bytes) -> str:
    """Git's blob SHA-1 of `data`, 12 hex digits (as corpus/neg/manifest.tsv records it)."""
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()[:12]


def file_sha(path: str) -> str | None:
    """`blob_sha` of the file at `path` (as given, or under the package), or None."""
    for cand in (Path(path), PKG / path):
        if cand.is_file():
            return blob_sha(cand.read_bytes())
    return None


def modes(seeds: int) -> list[str]:
    return ["det"] + [f"seed:{s}" for s in range(seeds)]


def caps(opts: argparse.Namespace) -> argparse.Namespace:
    """The options `oracle.build_cmd` reads: the gate's caps, no extra flag."""
    return argparse.Namespace(
        max_steps=opts.max_steps,
        max_stack_depth=opts.max_stack_depth,
        max_mem=opts.max_mem,
        llubi_arg=[],
        twin_dir=None,
    )


def index(recs: list[dict], where: str) -> dict[tuple[str, str], dict]:
    """The records by (file key, mode); a duplicate is a RecordError."""
    by: dict[tuple[str, str], dict] = {}
    for rec in recs:
        key = (file_key(rec["file"]), rec["mode"])
        if key in by:
            raise RecordError(f"{where}: two records for {key[0]} {key[1]}")
        by[key] = rec
    return by


def shard_of(path: str) -> str:
    """The shard holding the records of the file at `path` (module docstring)."""
    parts = file_key(path).lstrip("/").split("/")
    if parts[0] == "corpus" and len(parts) > 1:
        parts = parts[1:]
    half = "a-h" if parts[-1] < "i" else "i-z"
    return f"{'-'.join(parts[:-1]) or 'corpus'}.{half}.jsonl"


def load_records(records: str) -> list[dict]:
    """The stored records: those of every shard of the directory `records`, in name order, or
    those of the one JSON Lines file `records`. A record outside its shard is a RecordError."""
    if not Path(records).is_dir():
        return load(records, "oracle")
    out: list[dict] = []
    for shard in sorted(Path(records).glob("*.jsonl")):
        for rec in load(str(shard), "oracle"):
            if shard_of(rec["file"]) != shard.name:
                raise RecordError(
                    f"{shard}: the record of {rec['file']} {rec['mode']} belongs in "
                    f"{shard_of(rec['file'])}"
                )
            out.append(rec)
    return out


def write_shards(into: Path, rows: list[dict], limit: int = SHARD_MAX) -> dict[str, int]:
    """Write `rows` (sorted by file and mode) into their shards in the directory `into`, which
    they replace whole (a shard left without records is removed); the shards' sizes. Writes
    nothing if a shard would be over `limit` bytes."""
    lines: dict[str, list[str]] = {}
    for rec in rows:
        lines.setdefault(shard_of(rec["file"]), []).append(json.dumps(rec, ensure_ascii=False))
    data = {name: ("\n".join(ls) + "\n").encode("utf-8") for name, ls in lines.items()}
    big = {name: len(b) for name, b in data.items() if len(b) > limit}
    assert not big, (
        f"shards over {limit} bytes (a pre-commit check refuses added files over 500 KB; "
        f"split them finer in shard_of): {big}"
    )
    into.mkdir(parents=True, exist_ok=True)
    for name, b in sorted(data.items()):
        tmp = into / (name + ".part")
        tmp.write_bytes(b)
        tmp.replace(into / name)
    for old in into.glob("*.jsonl"):
        if old.name not in data:
            old.unlink()
    return {name: len(b) for name, b in data.items()}


def select(
    records: str, files: list[str], opts: argparse.Namespace
) -> tuple[list[dict], list[str]]:
    """The records of `files` in list order, and the problems (missing, stale, other flags)."""
    by = index(load_records(records), records)
    out: list[dict] = []
    problems: list[str] = []
    want_caps = caps(opts)
    for f in files:
        key = file_key(f)
        sha = file_sha(f)
        if sha is None:
            problems.append(f"{f}: file not found")
            continue
        for mode in modes(opts.seeds):
            rec = by.get((key, mode))
            if rec is None:
                problems.append(f"{f} {mode}: no record")
                continue
            if rec.get("sha") != sha:
                problems.append(
                    f"{f} {mode}: recorded for contents {rec.get('sha')}, the file is now {sha}"
                )
                continue
            want = build_cmd("llubi", f, mode, want_caps)[1:]
            if rec.get("llubi_args") != want:
                problems.append(
                    f"{f} {mode}: made with llubi flags {rec.get('llubi_args')}, the gate's "
                    f"are {want}"
                )
                continue
            if file_key(rec.get("ran", rec["file"])) != key:
                problems.append(f"{f} {mode}: llubi ran {rec['ran']}")
                continue
            if rec.get("layout") != LAYOUT_AS_WRITTEN:
                problems.append(f"{f} {mode}: made with x86-64's layout prepended")
                continue
            out.append(rec)
    return out, problems


def normalise(rec: dict) -> dict:
    """One `oracle.py` record as stored: no volatile field, llubi's path dropped, `sha` set."""
    out = {k: v for k, v in rec.items() if k not in VOLATILE}
    for k in ("stderr", "detail"):
        if isinstance(out.get(k), str):
            out[k] = RE_ARGV0.sub(r"\1llubi:", out[k])
    sha = file_sha(rec.get("ran", rec["file"]))
    assert sha is not None, f"{rec['file']}: the file llubi ran is gone"
    out["sha"] = sha
    text = json.dumps(out, ensure_ascii=False)
    m = RE_HOST_PATH.search(text)
    assert m is None, f"{rec['file']} {rec['mode']}: a host path in the record: {text[:300]}"
    return out


def make(opts: argparse.Namespace) -> int:
    version = llubi_version(opts.llubi)
    assert f"LLVM version {opts.release};" in version + ";", (
        f"{opts.llubi} is not release {opts.release}'s llubi: {version}"
    )
    files = read_list(opts.files)
    raw = index([normalise(r) for r in load(opts.raw, "oracle")], opts.raw)
    keys = {file_key(f) for f in files}
    extra = sorted({k for k, _ in raw} - keys)
    assert not extra, f"{opts.raw}: records of files not listed: {extra[:5]}"
    new: dict[tuple[str, str], dict] = {}
    for f in files:
        for mode in modes(opts.seeds):
            rec = raw.get((file_key(f), mode))
            assert rec is not None, f"{opts.raw}: no record for {f} {mode}"
            new[(file_key(f), mode)] = rec
    assert len(new) == len(raw), f"{opts.raw}: modes beyond seed:{opts.seeds - 1}"
    into = Path(opts.into)
    kept: dict[tuple[str, str], dict] = {}
    if into.is_dir() and not opts.replace:
        for key, rec in index(load_records(str(into)), str(into)).items():
            if key[0] not in keys:
                kept[key] = rec
    allrecs = {**kept, **new}
    rows = sorted(allrecs.values(), key=lambda r: (file_key(r["file"]), mode_order(r["mode"])))
    sizes = write_shards(into, rows)
    meta = {
        "llubi": version,
        "release": opts.release,
        "made": opts.date,
        "seeds": opts.seeds,
        "max_steps": opts.max_steps,
        "max_stack_depth": opts.max_stack_depth,
        "max_mem": opts.max_mem,
        "timeout": opts.timeout,
        "max_rss_mb": opts.max_rss_mb,
        "jobs": opts.jobs,
        "files": len({file_key(r["file"]) for r in rows}),
        "records": len(rows),
    }
    Path(opts.meta).write_text(
        json.dumps(meta, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
    )
    print(
        f"records: {len(new)} records of {len(files)} files written, {len(kept)} kept; "
        f"{len(rows)} in {len(sizes)} shards in {into}, the largest {max(sizes.values())} bytes",
        file=sys.stderr,
    )
    return 0


def diff(records: str, raw_path: str, files: list[str], seeds: int) -> list[str]:
    """How fresh `oracle.py` output differs from the stored records on `files`."""
    old = index(load_records(records), records)
    new = index([normalise(r) for r in load(raw_path, "oracle")], raw_path)
    out = []
    for f in files:
        for mode in modes(seeds):
            key = (file_key(f), mode)
            o, n = old.get(key), new.get(key)
            if o is None or n is None:
                out.append(f"{f} {mode}: no {'stored' if o is None else 'fresh'} record")
                continue
            for what, a, b in (
                ("outcome", short(o, "oracle"), short(n, "oracle")),
                ("flags", o.get("llubi_args"), n.get("llubi_args")),
                ("sha", o.get("sha"), n.get("sha")),
            ):
                if a != b:
                    out.append(f"{f} {mode}: {what} {a} stored, {b} now")
    return out


def read_meta(path: str) -> dict:
    meta = json.loads(Path(path).read_text(encoding="utf-8"))
    assert isinstance(meta, dict), f"{path}: not a JSON object"
    missing = [k for k in META_KEYS if k not in meta]
    assert not missing, f"{path}: missing {missing}"
    return meta


# ---------------------------------------------------------------------------------------------
# self-test


def self_test() -> int:
    bad: list[str] = []

    def check(name: str, got: object, want: object) -> None:
        if got != want:
            bad.append(f"{name}: got {got!r}, expected {want!r}")

    # Relative paths, as the gate's lists give them (`normalise` refuses a host path): the
    # fixtures live in a temporary directory that is the current one while the checks run.
    d = Path(tempfile.mkdtemp(prefix="records-selftest."))
    here = Path.cwd()
    os.chdir(d)
    a, b = Path("corpus/selftest/a.ll"), Path("corpus/selftest/m.ll")
    a.parent.mkdir(parents=True)
    a.write_text("define i32 @main() {\n  ret i32 0\n}\n", encoding="utf-8")
    b.write_text("; ORACLE-ARGS: --max-mem=100\ndefine i32 @main() {\n  ret i32 1\n}\n")
    opts = argparse.Namespace(
        seeds=1, max_steps=10_000_000, max_stack_depth=256, max_mem=256 * 1024 * 1024
    )

    def rec(path: Path, mode: str, **kw: object) -> dict:
        r = {
            "schema": 1,
            "file": str(path),
            "mode": mode,
            "verdict": "ret",
            "value": 0 if path == a else 1,
            "stdout": "",
            "ub_message": None,
            "limit": None,
            "detail": None,
            "exit_code": 0,
            "ran": str(path),
            "llubi_args": build_cmd("llubi", str(path), mode, caps(opts))[1:],
            "layout": LAYOUT_AS_WRITTEN,
            "elapsed_s": 0.01,
            "stderr": "",
        }
        r.update(kw)
        return r

    raw = [rec(p, m) for p in (a, b) for m in ("det", "seed:0")]
    raw[0]["stderr"] = "/opt/llvm/bin/llubi: x.ll:1:1: error: bad\n"
    raw[0]["detail"] = "input rejected (parse): /opt/llvm/bin/llubi: x.ll:1:1: error: bad"
    norm = [normalise(r) for r in raw]
    check("normalise: no elapsed_s", any("elapsed_s" in r for r in norm), False)
    check("normalise: llubi's path", norm[0]["stderr"], "llubi: x.ll:1:1: error: bad\n")
    check(
        "normalise: llubi's path in a detail",
        norm[0]["detail"],
        "input rejected (parse): llubi: x.ll:1:1: error: bad",
    )
    check("normalise: sha", norm[0]["sha"], blob_sha(a.read_bytes()))

    def write(name: str, recs: list[dict]) -> str:
        p = Path(name)
        p.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in recs))
        return str(p)

    files = [str(a), str(b)]
    good = write("good.jsonl", norm)
    got, problems = select(good, files, opts)
    check("select: control", (len(got), problems), (4, []))
    check("select: a subset", len(select(good, [str(b)], opts)[0]), 2)
    check(
        "shard_of",
        [shard_of(str(a)), shard_of(str(b)), shard_of("./corpus/stage2/ll/ub.O0.ll")],
        ["selftest.a-h.jsonl", "selftest.i-z.jsonl", "stage2-ll.i-z.jsonl"],
    )
    shards = Path("shards")
    check("write_shards", sorted(write_shards(shards, norm)), [shard_of(str(a)), shard_of(str(b))])
    check(
        "write_shards: the shards in name order are the records",
        b"".join(x.read_bytes() for x in sorted(shards.glob("*.jsonl"))),
        Path(good).read_bytes(),
    )
    check("select: the shards", select(str(shards), files, opts), select(good, files, opts))
    write_shards(shards, norm[2:])
    check("write_shards: a shard without records goes", [x.name for x in shards.iterdir()],
          [shard_of(str(b))])
    check(
        "select: a shard lost",
        select(str(shards), files, opts)[1],
        [f"{a} det: no record", f"{a} seed:0: no record"],
    )
    (shards / shard_of(str(b))).rename(shards / shard_of(str(a)))
    try:
        select(str(shards), files, opts)
        bad.append("select: a record outside its shard was accepted")
    except RecordError:
        pass
    try:
        write_shards(Path("big"), norm, limit=100)
        bad.append("write_shards: a shard over the limit was written")
    except AssertionError:
        pass
    got, problems = select(write("lost.jsonl", norm[:3]), files, opts)
    check("select: a mode lost", problems, [f"{b} seed:0: no record"])
    b.write_text(b.read_text() + "; changed\n")
    check("select: a changed file", len(select(good, files, opts)[1]), 2)
    b.write_text(b.read_text().replace("; changed\n", ""))
    other = [dict(r) for r in norm]
    other[1]["llubi_args"] = [x for x in other[1]["llubi_args"] if "max-steps" not in x]
    check(
        "select: other flags",
        [p.split(":")[0] for p in select(write("flags.jsonl", other), files, opts)[1]],
        [f"{a} seed"],
    )
    try:
        select(write("dup.jsonl", norm + norm[:1]), files, opts)
        bad.append("select: a duplicate record was accepted")
    except RecordError:
        pass
    check(
        "select: a missing file",
        select(good, ["corpus/selftest-c.ll"], opts)[1],
        ["corpus/selftest-c.ll: file not found"],
    )
    flipped = [dict(r) for r in raw]
    flipped[2]["value"] = 7
    check(
        "diff",
        diff(good, write("flipped.jsonl", flipped), files, 1),
        [f"{b} det: outcome ret 1 stored, ret 7 now"],
    )
    check("diff: control", diff(good, write("raw.jsonl", raw), files, 1), [])
    # `stderr` here is llubi's diagnostics, not the program's output (compare.py's `OUR_IO`):
    # `diff` does not read it, and a record carrying our `outputs` or `inputs_used` is refused.
    noisy = [dict(r) for r in raw]
    noisy[2]["stderr"] = "Stacktrace:\n"
    check("diff: llubi's stderr", diff(good, write("noisy.jsonl", noisy), files, 1), [])
    for k in ("outputs", "inputs_used"):
        try:
            select(write("ours.jsonl", [norm[0] | {k: {}}] + norm[1:]), files, opts)
            bad.append(f"select: a record with our {k} was accepted")
        except AssertionError:
            pass
    leaky = dict(raw[0])
    leaky["detail"] = "seen in /home/someone/x.ll"
    try:
        normalise(leaky)
        bad.append("normalise: a home path was accepted")
    except AssertionError:
        pass
    os.chdir(here)
    for x in sorted(d.rglob("*"), reverse=True):
        x.unlink() if x.is_file() else x.rmdir()
    d.rmdir()
    for m in bad:
        print("FAIL " + m)
    print(f"records self-test: {'FAILED' if bad else 'ok'} ({len(bad)} errors)")
    return 1 if bad else 0


def add_caps(p: argparse.ArgumentParser) -> None:
    p.add_argument("--seeds", type=int, default=3)
    p.add_argument("--max-steps", type=int, default=10_000_000)
    p.add_argument("--max-stack-depth", type=int, default=256)
    p.add_argument("--max-mem", type=int, default=256 * 1024 * 1024)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    s = sub.add_parser("select", help="the gate's side: the recorded records of the files")
    s.add_argument("records", help="the records' directory, or one JSON Lines file")
    s.add_argument("--files", required=True, help="the listed files, one per line")
    s.add_argument("-o", "--out", default="-")
    add_caps(s)
    m = sub.add_parser("make", help="the experiment's side: store fresh oracle.py output")
    m.add_argument("raw")
    m.add_argument("--files", required=True)
    m.add_argument("--llubi", required=True, help="the llubi that made RAW")
    m.add_argument("--release", required=True, help="LLVM's release, e.g. 23.1.6")
    m.add_argument("--date", default=datetime.date.today().isoformat())
    m.add_argument("--timeout", type=float, default=60.0)
    m.add_argument("--max-rss-mb", type=float, default=2048.0)
    m.add_argument("--jobs", type=int, default=4)
    m.add_argument("--into", default=str(RECORDS), help="the records' directory")
    m.add_argument("--replace", action="store_true", help="keep no record of --into")
    m.add_argument("--meta", default=str(META))
    add_caps(m)
    df = sub.add_parser("diff", help="fresh oracle.py output against the stored records")
    df.add_argument("records", help="the records' directory, or one JSON Lines file")
    df.add_argument("raw")
    df.add_argument("--files", required=True)
    df.add_argument("--seeds", type=int, default=3)
    sh = sub.add_parser("shard", help="the shard holding each file's records")
    sh.add_argument("file", nargs="+")
    v = sub.add_parser("version", help="the metadata's llubi line")
    v.add_argument("meta", nargs="?", default=str(META))
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    try:
        if opts.cmd == "select":
            recs, problems = select(opts.records, read_list(opts.files), opts)
            for p in problems[:10]:
                print(f"records.py: {p}", file=sys.stderr)
            if problems:
                print(
                    f"records.py: {len(problems)} listed file(s) and mode(s) without a current "
                    f"record in {opts.records}; rerun llubi on them with "
                    "`sh scripts/llvm/llubi-records.sh FILE...` (LLVM's pinned release)",
                    file=sys.stderr,
                )
                return 1
            fh = sys.stdout if opts.out == "-" else open(opts.out, "w", encoding="utf-8")
            with fh:
                for rec in recs:
                    fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            print(f"records: {len(recs)} recorded llubi records selected", file=sys.stderr)
            return 0
        if opts.cmd == "make":
            return make(opts)
        if opts.cmd == "diff":
            out = diff(opts.records, opts.raw, read_list(opts.files), opts.seeds)
            for line in out:
                print(f"records.py: {line}")
            print(f"records: {len(out)} difference(s) from the stored records")
            return 1 if out else 0
        if opts.cmd == "shard":
            for f in opts.file:
                print(shard_of(f))
            return 0
        if opts.cmd == "version":
            print(read_meta(opts.meta)["llubi"])
            return 0
    except (RecordError, AssertionError, json.JSONDecodeError) as e:
        print(f"records.py: {e}", file=sys.stderr)
        return 2
    ap.error("give a command (select, make, diff, shard, version) or --self-test")
    return 2


if __name__ == "__main__":
    sys.exit(main())
