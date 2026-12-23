#!/usr/bin/env python3
"""Compare the two command-line interpreters and check the port against Vellvm.

Set OCAML_ROOT to the extraction directory of evidence/scripts/ocaml_data.py.
Run from the package: python3 -I harness/run_cli.py -j 8 -o records.jsonl --table agreement.tsv
Use --counts agreement.tsv to summarize, or --pair records.jsonl to regenerate the table.
"""

import argparse
import collections
import hashlib
import json
import os
import re
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import acceptance as acc  # noqa: E402  (the corpus list and its front-end data)

ROOT = acc.ROOT
L2L = acc.L2L
VELLVM_EXE = os.environ.get("VELLVM_LEAN", ROOT / ".lake/build/bin/vellvm-lean")
L2L_EXE = os.environ.get("LLVM2LEAN_RUN", acc.LLVM_ROOT / ".lake/build/bin/llvm2lean-run")
LLUBI_DIR = acc.LLVM_ROOT / "corpus/expectations/llubi"
DEFAULT_OUT = ROOT / "records.jsonl"

SCHEMA = 1
FUEL = 10_000_000
MAX_MEM = 268435456
L2L_TIMEOUT_S, L2L_RSS_MB = 60, 2048            # runner.py's caps
OUTCOMES_K, OUTCOMES_TIMEOUT_S = 8, 300
VELLVM_TIMEOUT_S, VELLVM_RSS_MB = 600, 5120
NEAR_CAP_FRACTION = 1 / 3
VELLVM_I_LONG = ROOT / "evidence/data/vellvm-i-long.jsonl"
_long: dict[str, dict] | None = None
STDOUT_CAP = 4096

_runner = None
_runner_lock = threading.Lock()


def runner():
    """LLVM2Lean's scripts/difftest/runner.py (read-only), for `run_capped`."""
    global _runner
    with _runner_lock:
        if _runner is None:
            sys.path.insert(0, str(acc.LLVM_ROOT / "scripts/difftest"))
            import runner as r  # noqa: E402
            _runner = r
    return _runner


def text(b: bytes | str | None) -> str:
    if b is None:
        return ""
    return b.decode("utf-8", "replace") if isinstance(b, bytes) else b


def capped_stdout(s: str) -> dict:
    """`stdout` bounded to STDOUT_CAP characters, with the full text's length and hash."""
    out = {"stdout": s[:STDOUT_CAP]}
    if len(s) > STDOUT_CAP:
        out["stdout_truncated"] = True
        out["stdout_len"] = len(s)
        out["stdout_sha256"] = hashlib.sha256(s.encode()).hexdigest()
    return out


def base(file: str, side: str, mode: str) -> dict:
    return {"schema": SCHEMA, "file": file, "side": side, "mode": mode, "frontend": None,
            "end": None, "value": None, "value_low8": None, "stdout": "", "stderr": "",
            "detail": None, "ub_message": None, "first_construct": None, "seconds": None,
            "ocaml_check": "na", "outcomes": None}


# --- Vellvm ----------------------------------------------------------------------------------

HEADER = "(* -------- Vellvm Test Harness -------- *)"
LOC_LINE = re.compile(r"^\[[^\]]*\]: ")
FAILURE = re.compile(r'Failure\("([A-Za-z ]+):')
KIND_END = {
    "Uninterpreted Call": "noclaim",
    "Failed": "noclaim",
    "Undefined Behavior": "ub",
    "Out Of Memory": "oom",
    "LLVM Level Exception": "exception",
}
TERMINATED = re.compile(r"Program terminated with: ([^\n]*)\n\Z")


def vnorm(out: str, err: str, ocaml: bool) -> tuple[str, str | None]:
    """The normal form of an output: stdout less the header (and on OCaml's side the printer's
    `[loc]: msg` lines), and the kind of `Failure`."""
    if out.startswith("(* --"):
        out = out.split("\n", 1)[1] if "\n" in out else ""
    if ocaml:
        out = "".join(ln for ln in out.splitlines(keepends=True) if not LOC_LINE.match(ln))
    m = FAILURE.search(err)
    return out, (m.group(1) if m else None)


def low8_of_dvalue(v: str) -> int | str:
    """llvm2lean-run's `value` convention (Interp.lean `retValue`) applied to a printed dvalue:
    an integer's low 8 bits, `poison`, or 0 for any other value."""
    m = re.fullmatch(r"i\d+ (-?\d+)", v)
    if m:
        return int(m.group(1)) % 256
    if v == "poison":
        return "poison"
    return 0


def program_output(out: str) -> tuple[str, str | None]:
    """(the program's stdout, the printed dvalue) of a vellvm-lean stdout. The final line is
    printed after the program's output, which need not end with a newline."""
    if out.startswith(HEADER + "\n"):
        out = out[len(HEADER) + 1:]
    elif out.startswith(HEADER):
        out = out[len(HEADER):]
    m = TERMINATED.search(out)
    if m is not None:
        return out[: m.start()], m.group(1)
    return out, None


def ocaml_record(file: str) -> dict | None:
    """The recorded `vellvm -i F` (30 s cap). When it timed out, the longer recorded run
    of it (`evidence/data/vellvm-i-long.jsonl`), if that one ended: `source` says which."""
    global _long
    p = acc.data_dir(file) / (file + ".vellvm-i.json")
    if not p.exists():
        return None
    oc = json.loads(p.read_text())
    if oc.get("exit") is None:
        if _long is None:
            _long = ({r["file"]: r for r in map(json.loads, VELLVM_I_LONG.read_text().splitlines())}
                     if VELLVM_I_LONG.exists() else {})
        lr = _long.get(file)
        if lr is not None:
            if lr.get("exit") in (0, 2):
                return dict(lr, source=f"extended OCaml run ({lr['cap']} s)")
            oc = dict(oc, long=lr)
    return oc


def ocaml_messages(oc: dict | None) -> str | None:
    """The messages of `vellvm -i`'s printer (`[loc]: msg` lines of its stdout), without the
    location, joined by ` | `: the cause of a UB or failure, which `Failure(...)` lacks. The
    port does not print them, so they come from the recorded `vellvm -i`."""
    if not oc:
        return None
    msgs = [LOC_LINE.sub("", ln) for ln in oc.get("stdout", "").splitlines() if LOC_LINE.match(ln)]
    return acc.clean(" | ".join(msgs), 600) if msgs else None


def source_snippet(file: str, err_or_out: str) -> str | None:
    """The source text at the first location `[F:l.c-l.c]` of a Vellvm message (best effort)."""
    m = re.search(r"\[[^\]:]*:(\d+)\.(\d+)-(\d+)\.(\d+)\]", err_or_out)
    if not m:
        return None
    l1, c1, l2, c2 = map(int, m.groups())
    try:
        lines = acc.source(file).read_text("utf-8", "replace").split("\n")
    except OSError:
        return None
    if not 0 < l1 <= len(lines):
        return None
    s = lines[l1 - 1][c1:c2] if l1 == l2 else lines[l1 - 1][c1:]
    return acc.clean(s, 200)


def vellvm_end(rc: int | None, out: str, err: str) -> tuple[str, str | None]:
    """(end, printed dvalue) of a vellvm-lean (or vellvm -i) run that exited."""
    if rc == 0:
        _, v = program_output(out)
        return ("ret", v) if v is not None else ("crash", None)
    m = FAILURE.search(err)
    if rc == 2 and m:
        return KIND_END.get(m.group(1), "crash"), None
    return "crash", None


def fill_vellvm_end(rec: dict, rc: int | None, out: str, err: str) -> None:
    end, v = vellvm_end(rc, out, err)
    prog, _ = program_output(out)
    rec["end"] = end
    rec.update(capped_stdout(prog))
    rec["stderr"] = err.strip()[-600:]
    if end == "ret":
        rec["value"] = v
        rec["value_low8"] = low8_of_dvalue(v)
    m = re.search(r'Failure\("(.*)"\)', err, re.S)
    if m:
        msg = m.group(1)
        if end == "ub":
            rec["ub_message"] = msg
        else:
            rec["detail"] = msg


def run_vellvm(file: str, kind: str, exe: str) -> dict:
    """The `vellvm`/`det` record of `file`; `kind` is the manifest's `parsed`, `parse-failed`
    or None (no Vellvm data)."""
    rec = base(file, "vellvm", "det")
    if kind is None:
        rec.update(frontend="nodata", end="nodata")
        return rec
    oc = ocaml_record(file)
    dump = acc.data_dir(file) / (file + ".v.ast")
    if not dump.exists():
        if kind == "parse-failed":
            pa = json.loads((acc.data_dir(file) / (file + ".print-ast.json")).read_text())
            rec.update(frontend="rejected", end="frontend",
                       detail=acc.clean(text(pa.get("stderr")), 600))
            return rec
        # Parsed but not dumped (yarpgenv1_1.ll, the printer overflows): `vellvm -i`'s record.
        rec["frontend"] = "accepted"
        rec["source"] = "vellvm -i record (no dump)"
        if oc is None or oc.get("exit") is None:
            rec["end"] = "timeout" if oc else "crash"
        else:
            fill_vellvm_end(rec, oc["exit"], oc["stdout"], oc["stderr"])
            rec["stdout"] = program_output(vnorm(oc["stdout"], "", True)[0])[0]
            rec["vellvm_msg"] = ocaml_messages(oc)
            rec["seconds"] = oc.get("seconds")
        return rec
    rec["frontend"] = "accepted"
    cmd = ["sh", "-c", 'ulimit -s 65520 2>/dev/null; exec "$0" --source "$1" "$2"',
           exe, str(acc.source(file)), str(dump)]
    fin = runner().run_capped(cmd, VELLVM_TIMEOUT_S, VELLVM_RSS_MB)
    rec["seconds"] = fin.elapsed_s
    out, err = text(fin.stdout), text(fin.stderr)
    if fin.killed is not None:
        rec["end"] = "timeout" if fin.killed == "wall-clock" else "resource"
        rec["detail"] = (f"wall-clock limit ({VELLVM_TIMEOUT_S} s) exceeded"
                         if fin.killed == "wall-clock" else f"resident memory above "
                         f"{VELLVM_RSS_MB} MiB")
        rec.update(capped_stdout(program_output(out)[0]))
    else:
        fill_vellvm_end(rec, fin.rc, out, err)
        if rec["end"] == "crash":
            rec["detail"] = f"vellvm-lean exited with {fin.rc}, signal {fin.signal}"
    # The check against the recorded `vellvm -i`.
    if oc is None or oc.get("exit") is None or fin.killed is not None:
        rec["ocaml_check"] = "na"
        if oc is not None and oc.get("exit") is None:
            lr = oc.get("long")
            rec["ocaml_note"] = ("vellvm -i timed out (30 s)" if lr is None else
                                 f"vellvm -i timed out (30 s, and {lr['cap']} s)"
                                 if lr["exit"] is None else
                                 f"vellvm -i timed out (30 s), and was killed by signal "
                                 f"{-lr['exit']} after {lr['seconds']} s (memory)")
    else:
        same = vnorm(out, err, False) == vnorm(oc["stdout"], oc["stderr"], True) and \
            (fin.rc == 0) == (oc["exit"] == 0)
        rec["ocaml_check"] = "match" if same else "mismatch"
        if not same:
            rec["ocaml_end"] = vellvm_end(oc["exit"], oc["stdout"], oc["stderr"])[0]
    if oc is not None and oc.get("source"):
        rec["ocaml_source"] = oc["source"]
    if fin.killed is not None:
        substitute_ocaml(rec, oc)
    if fin.killed is None and fin.elapsed_s > NEAR_CAP_FRACTION * VELLVM_TIMEOUT_S:
        rec["near_cap"] = True
    rec["vellvm_msg"] = ocaml_messages(oc)
    if rec["end"] in ("noclaim", "ub", "oom", "exception") and oc is not None:
        rec["first_construct"] = source_snippet(file, oc.get("stderr", "") + oc.get("stdout", ""))
    return rec


SUBSTITUTABLE_ENDS = ("ret", "ub", "oom", "exception", "noclaim")


def substitute_ocaml(rec: dict, oc: dict | None) -> None:
    """Use a recorded OCaml observation after a cap, never as a Lean match.

    Keep the cap reason on the record. This is a substitution, not evidence that
    the port would have produced the same observation with a longer timeout.
    """
    if oc is None or oc.get("exit") not in (0, 2):
        return
    end = vellvm_end(oc["exit"], oc["stdout"], oc["stderr"])[0]
    if end not in SUBSTITUTABLE_ENDS:
        return
    lean_end, lean_detail = rec["end"], rec["detail"]
    rec.update(detail=None, ub_message=None, value=None, value_low8=None)
    rec.pop("stdout_truncated", None), rec.pop("stdout_len", None), rec.pop("stdout_sha256", None)
    fill_vellvm_end(rec, oc["exit"], oc["stdout"], oc["stderr"])
    rec.update(capped_stdout(program_output(vnorm(oc["stdout"], "", True)[0])[0]))
    rec["detail"] = "ocaml-substitute" + (f": {rec['detail']}" if rec["detail"] else "")
    rec.update(from_ocaml=True, lean_end=lean_end, lean_detail=lean_detail)
    rec["ocaml_note"] = (f"vellvm-lean {lean_end} ({lean_detail}); `vellvm -i` ended in "
                         f"{oc.get('seconds')} s: its observation is the record's")


# --- LLVM2Lean -------------------------------------------------------------------------------

def l2l_end(r: dict) -> str:
    """The end of an llvm2lean-run (or runner.py death) record."""
    v, d = r.get("verdict"), r.get("detail") or ""
    if r.get("stage") in acc.FRONT_STAGES:
        return "frontend"
    if v == "ret":
        if r.get("value") == "abort":
            return "exception" if d.startswith("exception unwinding") else "trap"
        return "ret"
    if v == "ub":
        return "ub"
    if v in ("unsupported", "cut"):
        return "noclaim"
    if v == "timeout":
        if d == "out of memory":
            return "oom"
        if d.startswith("stack budget"):
            return "resource"
        return "timeout"
    if v == "resource":
        return "timeout" if r.get("limit") == "wall-clock" else "resource"
    if v == "crash" and d.startswith("ill-formed"):
        return "noclaim"
    return "crash"


def l2l_record(file: str, mode: str, r: dict, seconds: float | None) -> dict:
    rec = base(file, "llvm2lean", mode)
    end = l2l_end(r)
    rec["frontend"] = "rejected" if end == "frontend" else (
        "accepted" if r.get("stage") == "run" else None)
    rec["end"] = end
    val = r.get("value")
    if end == "ret":
        rec["value"] = val
        rec["value_low8"] = val
    rec.update(capped_stdout(text(r.get("stdout"))))
    rec["detail"] = r.get("detail")
    rec["ub_message"] = r.get("ub_message")
    rec["seconds"] = seconds
    rec["stage"] = r.get("stage")
    rec["verdict"] = r.get("verdict")
    rec["signal"] = r.get("signal")
    if r.get("limit"):
        rec["limit"] = r["limit"]
    if end in ("noclaim", "frontend") and r.get("detail"):
        rec["first_construct"] = acc.clean(r["detail"], 200)
    if "outcomes" in r:
        rec["outcomes"] = [{"end": l2l_end(o), "value": o.get("value") if o.get("verdict") == "ret"
                            else None, "stdout": text(o.get("stdout"))[:STDOUT_CAP],
                            "ub_message": o.get("ub_message"), "modes": o.get("modes")}
                           for o in r["outcomes"]]
    return rec


def run_l2l(file: str, exe: str, outcomes: bool) -> list[dict]:
    path = str(acc.source(file))
    rn = runner()
    opts = argparse.Namespace(timeout=L2L_TIMEOUT_S, max_rss_mb=L2L_RSS_MB, fuel=FUEL,
                              outcomes=0)
    cmd = [exe, "--fuel", str(FUEL), "--max-mem", str(MAX_MEM), path]
    fin = rn.run_capped(cmd, L2L_TIMEOUT_S, L2L_RSS_MB)
    det = l2l_record(file, "det", rn.interpret(path, "det", fin, opts), fin.elapsed_s)
    recs = [det]
    if outcomes and det["end"] not in ("frontend", "timeout", "resource", "crash") and \
            det["stage"] == "run":
        opts.timeout = OUTCOMES_TIMEOUT_S
        cmd = [exe, "--fuel", str(FUEL), "--max-mem", str(MAX_MEM),
               "--outcomes", str(OUTCOMES_K), path]
        fin = rn.run_capped(cmd, OUTCOMES_TIMEOUT_S, L2L_RSS_MB)
        recs.append(l2l_record(file, f"outcomes:{OUTCOMES_K}",
                               rn.interpret(path, "det", fin, opts), fin.elapsed_s))
    return recs


# --- llubi (recorded) --------------------------------------------------------------------------

def llubi_records() -> dict[str, list[dict]]:
    out: dict[str, list[dict]] = collections.defaultdict(list)
    for p in sorted(LLUBI_DIR.glob("*.jsonl")):
        for line in p.read_text().splitlines():
            r = json.loads(line)
            file = f"{L2L}/{r['file']}"
            rec = base(file, "llubi", r["mode"])
            v, d = r.get("verdict"), r.get("detail") or ""
            if v == "ret":
                val = r.get("value")
                end = "trap" if val == "abort" else "ret"
            elif v == "ub":
                end = "ub"
            elif v == "unsupported":
                end = "frontend" if d.startswith("input rejected") else "noclaim"
            elif v == "timeout":
                end = "timeout" if r.get("limit") == "max-steps" else "resource"
            else:
                end = "crash"
            rec.update(frontend="rejected" if end == "frontend" else "accepted", end=end,
                       detail=r.get("detail"), ub_message=r.get("ub_message"),
                       stderr=text(r.get("stderr")), limit=r.get("limit"),
                       source=f"corpus/expectations/llubi/{p.name}", sha=r.get("sha"))
            if end == "ret":
                rec["value"] = rec["value_low8"] = r.get("value")
            rec.update(capped_stdout(text(r.get("stdout"))))
            out[file].append(rec)
    return out


# --- The run -----------------------------------------------------------------------------------

def select_files(args: argparse.Namespace, manifest: dict[str, str]) -> list[str]:
    files = sorted(manifest)
    chosen: set[str] | None = None
    if args.files_from:
        lst = Path(args.files_from).read_text().split()
        chosen = set(lst) if chosen is None else chosen & set(lst)
    if args.files:
        chosen = set(args.files) if chosen is None else chosen & set(args.files)
    if chosen is not None:
        unknown = sorted(chosen - set(files))
        if unknown:
            raise SystemExit(f"run_cli.py: not a corpus program: {unknown[0]}")
        files = [f for f in files if f in chosen]
    if args.corpus:
        files = [f for f in files if acc.corpus_of(f) in args.corpus]
    return files


def sort_key(r: dict) -> tuple:
    side = {"vellvm": 0, "llvm2lean": 1, "llubi": 2}[r["side"]]
    return (r["file"], side, r["mode"])


def run(args: argparse.Namespace) -> int:
    for exe in (args.vellvm_exe, args.l2l_exe):
        if not os.access(exe, os.X_OK):
            print(f"run_cli.py: no executable {exe}; run `lake build vellvm-lean "
                  f"llvm2lean-run`", file=sys.stderr)
            return 2
    manifest = acc.read_manifest()
    files = select_files(args, manifest)
    out = Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    partial = out.with_suffix(out.suffix + ".partial")
    done: dict[tuple[str, str], list[dict]] = {}
    jobs = [(f, side) for f in files for side in ("vellvm", "llvm2lean")]
    if not files or any(not acc.source(f).is_file() for f in files):
        raise ValueError("empty selection or missing source; check the corpus inputs")
    partial.write_text("")
    lock = threading.Lock()
    n_done = [0]

    def one(job: tuple[str, str]) -> None:
        f, j = job
        if j == "vellvm":
            recs = [run_vellvm(f, manifest.get(f), str(args.vellvm_exe))]
        else:
            recs = run_l2l(f, str(args.l2l_exe), not args.no_outcomes)
        with lock:
            done[job] = recs
            with partial.open("a") as fh:
                fh.write(json.dumps({"file": f, "job": j, "records": recs}) + "\n")
            n_done[0] += 1
            if n_done[0] % 100 == 0:
                print(f"run_cli.py: {n_done[0]}/{len(jobs)} runs", file=sys.stderr)
            for r in recs:
                if r.get("ocaml_check") == "mismatch":
                    print(f"run_cli.py: PORT-BUG CANDIDATE (vellvm-lean != vellvm -i): {f}",
                          file=sys.stderr)

    # Slow programs first: the llvm2lean side of the benchmarks dominates.
    jobs.sort(key=lambda jb: (jb[1] != "llvm2lean", jb[0]))
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        list(ex.map(one, jobs))
    llubi = llubi_records()
    recs = [r for f in files for j in ("vellvm", "llvm2lean") for r in done[(f, j)]]
    recs += [r for f in files for r in llubi.get(f, [])]
    recs.sort(key=sort_key)
    out.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in recs))
    partial.unlink(missing_ok=True)
    print(f"run_cli.py: {len(files)} programs, {len(recs)} records -> {out}", file=sys.stderr)
    if args.table:
        Path(args.table).write_text(render_table(pair(recs)))
        print(f"run_cli.py: agreement table -> {args.table}", file=sys.stderr)
    return 0


# --- The agreement table -----------------------------------------------------------------------

TABLE_COLUMNS = ("file", "corpus", "vellvm", "vellvm_value", "llvm2lean", "llvm2lean_value",
                 "class", "kind", "outcomes", "llubi", "ocaml_check")
RESOURCE = ("timeout", "resource")


def classify(v: dict, l: dict) -> str:
    """The agreement class of a program's `det` records (evidence/README.md, *The agreement table*)."""
    ve, le = v["end"], l["end"]
    if ve == "nodata":
        return "nodata"
    if "frontend" in (ve, le):
        return "frontend"
    if "crash" in (ve, le):
        return "crash"
    if ve in RESOURCE or le in RESOURCE:
        return "timeout"
    if ve == "noclaim" and le == "noclaim":
        return "scope-both"
    if ve == "noclaim":
        return "scope-vellvm"
    if le == "noclaim":
        return "scope-llvm2lean"
    if v.get("stdout_sha256") != l.get("stdout_sha256"):
        return "differ"
    return agree(ve, v.get("value_low8"), v["stdout"], le, l.get("value_low8"), l["stdout"])


def agree(ve: str, vv, vs: str, le: str, lv, ls: str) -> str:
    if ve != le or vs != ls:
        return "differ"
    if ve == "ret":
        # Only the low 8 bits of llvm2lean-run's result are printed: a weak comparison.
        return "agree-weak" if vv == lv else "differ"
    return "agree"


def kind(cls: str, v: dict, l: dict) -> str:
    """`differ`: what differs (`end`, `stdout`, `value`, comma-separated). `agree-weak`: what was
    compared: `low8` (an integer's low 8 bits), `poison`, or `nonint` (Vellvm's value is not an
    integer, `none` of a void `main` or a float, and LLVM2Lean's 0 stands for it: no value is
    compared). `-` otherwise."""
    if cls == "differ":
        ks = []
        if v["end"] != l["end"]:
            ks.append("end")
        if v["stdout"] != l["stdout"] or v.get("stdout_sha256") != l.get("stdout_sha256"):
            ks.append("stdout")
        if v["end"] == l["end"] == "ret" and v.get("value_low8") != l.get("value_low8"):
            ks.append("value")
        return ",".join(ks)
    if cls == "agree-weak":
        val = v.get("value") or ""
        if val == "poison":
            return "poison"
        return "low8" if re.fullmatch(r"i\d+ -?\d+", val) else "nonint"
    return "-"


def outcomes_note(v: dict, o: dict | None) -> str:
    """Whether some sampled outcome of `--outcomes 8` agrees with Vellvm's (E3, sampled)."""
    if o is None or not o.get("outcomes"):
        return "-"
    if v["end"] in ("nodata", "frontend", "noclaim", "crash") + RESOURCE:
        return "-"
    n = len(o["outcomes"])
    hits = sum(agree(v["end"], v.get("value_low8"), v["stdout"], x["end"], x.get("value"),
                     x.get("stdout") or "").startswith("agree") for x in o["outcomes"])
    return f"{hits}/{n} agree"


def pair(recs: list[dict]) -> list[list[str]]:
    by: dict[str, dict[tuple[str, str], dict]] = collections.defaultdict(dict)
    for r in recs:
        key = (r["side"], r["mode"])
        if key in by[r["file"]]:
            raise ValueError(f"duplicate record for {r['file']}: {key}")
        by[r["file"]][key] = r
    rows = []
    for f in sorted(by):
        d = by[f]
        v, l = d.get(("vellvm", "det")), d.get(("llvm2lean", "det"))
        if v is None or l is None:
            raise ValueError(f"missing deterministic record for {f}")
        o = d.get(("llvm2lean", f"outcomes:{OUTCOMES_K}"))
        u = d.get(("llubi", "det"))
        val = (lambda r: "-" if r.get("value_low8") is None else
               acc.clean(str(r["value"] if r["side"] == "vellvm" else r["value_low8"]), 80))
        cls = classify(v, l)
        rows.append([f, acc.corpus_of(f), v["end"], val(v), l["end"], val(l), cls,
                     kind(cls, v, l), outcomes_note(v, o), u["end"] if u else "-",
                     "ocaml-substitute" if v.get("from_ocaml") else v.get("ocaml_check", "na")])
    return rows


def render_table(rows: list[list[str]]) -> str:
    return "\t".join(TABLE_COLUMNS) + "\n" + "".join("\t".join(r) + "\n" for r in rows)


def read_jsonl(path: str) -> list[dict]:
    return [json.loads(x) for x in Path(path).read_text().splitlines() if x.strip()]


def counts(table: str) -> str:
    """Markdown counts of an agreement table: class by corpus."""
    rows = acc.parse_tsv(table)
    classes = ["agree", "agree-weak", "differ", "scope-vellvm", "scope-llvm2lean", "scope-both",
               "frontend", "timeout", "crash", "nodata"]
    by = collections.defaultdict(collections.Counter)
    for r in rows:
        by[r["corpus"]][r["class"]] += 1
    out = ["| corpus | programs | " + " | ".join(classes) + " |",
           "|---|" + "---:|" * (len(classes) + 1)]
    tot = collections.Counter()
    for c in acc.CORPUS_ORDER:
        if c not in by:
            continue
        k = by[c]
        tot.update(k)
        out.append(f"| {c} | {sum(k.values())} | " + " | ".join(str(k[x]) for x in classes)
                   + " |")
    out.append(f"| **total** | {sum(tot.values())} | "
               + " | ".join(str(tot[x]) for x in classes) + " |")
    out.append("")
    direct = [r for r in rows if r["ocaml_check"] != "ocaml-substitute"]
    for label, group in (("All rows", rows), ("Excluding OCaml substitutions", direct)):
        n = collections.Counter(r["class"] for r in group)
        weak = collections.Counter(r["kind"] for r in group if r["class"] == "agree-weak")
        agreed = n["agree"] + n["agree-weak"]
        compared = agreed + n["differ"]
        out.append(f"- {label}: {compared} compared, {agreed} agreeing "
                   f"({n['agree']} agree, {n['agree-weak']} agree-weak), {n['differ']} differing, "
                   f"{len(group) - compared} not compared. Weak agreements: "
                   f"{weak['low8']} low8, {weak['poison']} poison, {weak['nonint']} nonint.")
    oc = collections.Counter(r["ocaml_check"] for r in rows)
    expected = ("match", "mismatch", "na", "ocaml-substitute")
    if oc.keys() - set(expected):
        raise ValueError("unrecognized OCaml comparison")
    out.append("")
    out.append("`ocaml_check` (vellvm-lean against the recorded `vellvm -i`): "
               + ", ".join(f"{k} {oc[k]}" for k in expected))
    return "\n".join(out) + "\n"


def self_test() -> int:
    fails = []

    def check(name, got, want):
        if got != want:
            fails.append(f"{name}: got {got!r}, want {want!r}")

    check("vnorm lean", vnorm(HEADER + "\nhi\nProgram terminated with: i32 0\n", "", False),
          ("hi\nProgram terminated with: i32 0\n", None))
    check("vnorm ocaml", vnorm(HEADER + "\n[f:1.2-1.3]: msg\n",
                               'Fatal error: exception Failure("Failed: [f:1.2-1.3]")\n', True),
          ("", "Failed"))
    check("program_output", program_output(HEADER + "\nab\nProgram terminated with: i8 -1\n"),
          ("ab\n", "i8 -1"))
    check("program_output no newline",
          program_output(HEADER + "\nabProgram terminated with: i32 0\n"), ("ab", "i32 0"))
    check("program_output none", program_output(HEADER + "\n"), ("", None))
    check("low8 int", low8_of_dvalue("i32 300"), 44)
    check("low8 neg", low8_of_dvalue("i8 -1"), 255)
    check("low8 poison", low8_of_dvalue("poison"), "poison")
    check("low8 double", low8_of_dvalue("double 0x3ff0000000000000"), 0)
    check("vellvm end ub", vellvm_end(2, HEADER + "\n",
                                      'Fatal error: exception Failure("Undefined Behavior: x")'),
          ("ub", None))
    check("vellvm end uc", vellvm_end(2, "", 'Failure("Uninterpreted Call: : Call")')[0],
          "noclaim")
    check("vellvm end ret", vellvm_end(0, HEADER + "\nProgram terminated with: none\n", ""),
          ("ret", "none"))
    check("vellvm end crash", vellvm_end(None, "", "Stack overflow")[0], "crash")
    for r, want in (({"stage": "elab", "verdict": "unsupported"}, "frontend"),
                    ({"stage": "run", "verdict": "ret", "value": 3}, "ret"),
                    ({"stage": "run", "verdict": "ret", "value": "abort"}, "trap"),
                    ({"stage": "run", "verdict": "ret", "value": "abort",
                      "detail": "exception unwinding out of main (std::terminate)"}, "exception"),
                    ({"stage": "run", "verdict": "timeout", "detail": "out of memory"}, "oom"),
                    ({"stage": "run", "verdict": "timeout", "detail": "stack budget exceeded"},
                     "resource"),
                    ({"stage": "run", "verdict": "timeout", "detail": "fuel (1 steps) exhausted"},
                     "timeout"),
                    ({"stage": "run", "verdict": "unsupported"}, "noclaim"),
                    ({"stage": "run", "verdict": "cut"}, "noclaim"),
                    ({"stage": "run", "verdict": "crash", "detail": "ill-formed: x"}, "noclaim"),
                    ({"verdict": "crash", "detail": "llvm2lean-run died"}, "crash"),
                    ({"verdict": "resource", "limit": "wall-clock"}, "timeout"),
                    ({"verdict": "resource", "limit": "rss"}, "resource")):
        check(f"l2l end {r}", l2l_end(r), want)

    def rec(end, low8=None, stdout=""):
        return {"end": end, "value_low8": low8, "stdout": stdout}
    for v, l, want in ((rec("ret", 42), rec("ret", 42), "agree-weak"),
                       (rec("ret", 42), rec("ret", 41), "differ"),
                       (rec("ret", 42, "a"), rec("ret", 42, "b"), "differ"),
                       (rec("ub"), rec("ub"), "agree"),
                       (rec("ub", stdout="x"), rec("ub"), "differ"),
                       (rec("ub"), rec("ret", 0), "differ"),
                       (rec("noclaim"), rec("ret", 0), "scope-vellvm"),
                       (rec("ret", 0), rec("noclaim"), "scope-llvm2lean"),
                       (rec("noclaim"), rec("noclaim"), "scope-both"),
                       (rec("frontend"), rec("noclaim"), "frontend"),
                       (rec("ret", 0), rec("timeout"), "timeout"),
                       (rec("timeout"), rec("frontend"), "frontend"),
                       (rec("nodata"), rec("ret", 0), "nodata"),
                       (rec("crash"), rec("ret", 0), "crash")):
        check(f"classify {v['end']} {l['end']}", classify(v, l), want)
    check("kind end", kind("differ", rec("ub"), rec("ret", 0)), "end")
    check("kind value stdout", kind("differ", rec("ret", 1, "a"), rec("ret", 2, "b")),
          "stdout,value")
    check("kind void", kind("agree-weak", dict(rec("ret", 0), value="none"), rec("ret", 0)),
          "nonint")
    check("kind int", kind("agree-weak", dict(rec("ret", 1), value="i32 1"), rec("ret", 1)),
          "low8")
    check("ocaml messages", ocaml_messages({"stdout": HEADER + "\n[f:1.2-1.3]: Bad.\nx\n"}),
          "Bad.")
    check("outcomes note", outcomes_note(rec("ret", 1), {"outcomes": [
        {"end": "ret", "value": 0, "stdout": ""}, {"end": "ret", "value": 1, "stdout": ""}]}),
        "1/2 agree")
    # The table is deterministic and sorted, whatever the record order.
    rs = [dict(base("b.ll", "vellvm", "det"), end="ub"),
          dict(base("b.ll", "llvm2lean", "det"), end="ub"),
          dict(base(f"{L2L}/corpus/neg/a.ll", "llvm2lean", "det"), end="frontend"),
          dict(base(f"{L2L}/corpus/neg/a.ll", "vellvm", "det"), end="nodata")]
    try:
        pair(rs)
        fails.append("pair: no corpus for b.ll accepted")
    except ValueError:
        pass
    rs[0]["file"] = rs[1]["file"] = "third_party/vellvm/tests/b.ll"
    for bad in (rs + [rs[0]], rs[1:]):
        try:
            pair(bad)
            fails.append("pair: duplicate or incomplete input accepted")
        except ValueError:
            pass
    t1, t2 = render_table(pair(rs)), render_table(pair(list(reversed(rs))))
    check("pair deterministic", t1, t2)
    check("pair rows", [ln.split("\t")[6] for ln in t1.splitlines()[1:]], ["nodata", "agree"])
    # a vellvm-lean cap with a `vellvm -i` that ended takes `vellvm -i`'s observation.
    oc_ok = {"exit": 0, "stdout": HEADER + "\nhi\nProgram terminated with: i64 40000\n",
             "stderr": "", "seconds": 3}
    r5 = dict(base("t.ll", "vellvm", "det"), end="resource", detail="resident memory above 1 MiB")
    substitute_ocaml(r5, oc_ok)
    check("substitution record", (r5["end"], r5["value"], r5["value_low8"], r5["stdout"], r5["detail"],
                        r5.get("from_ocaml"), r5.get("lean_end")),
          ("ret", "i64 40000", 64, "hi\n", "ocaml-substitute", True, "resource"))
    check("substitution class", classify(r5, rec("ret", 64, "hi\n")), "agree-weak")
    for oc_bad in (None, {"exit": None, "stdout": "", "stderr": ""},
                   {"exit": 2, "stdout": HEADER + "\n",
                    "stderr": "Fatal error: exception Stack overflow\n"}):
        r6 = dict(base("t.ll", "vellvm", "det"), end="timeout", detail="wall-clock")
        substitute_ocaml(r6, oc_bad)
        check(f"substitution not moved {oc_bad and oc_bad['exit']}", (r6["end"], r6.get("from_ocaml")),
              ("timeout", None))
    r7 = dict(base("t.ll", "vellvm", "det"), end="timeout", detail="wall-clock")
    substitute_ocaml(r7, {"exit": 2, "stdout": HEADER + "\n[f:1.1-1.2]: Bad.\n",
                      "stderr": 'Fatal error: exception Failure("Undefined Behavior: [f]")\n'})
    check("substitution ub", (r7["end"], r7["ub_message"], r7["detail"], r7["stdout"]),
          ("ub", "Undefined Behavior: [f]", "ocaml-substitute", ""))
    check("substitution table marker", pair([dict(r5, file="third_party/vellvm/tests/t.ll"),
                                   dict(base("third_party/vellvm/tests/t.ll", "llvm2lean", "det"),
                                        end="ret", value=64, value_low8=64, stdout="hi\n")])[0][6:],
          ["agree-weak", "low8", "-", "-", "ocaml-substitute"])
    example = ("corpus\tclass\tkind\tocaml_check\n"
               "S0\tagree\t-\tmatch\n"
               "S0\tagree-weak\tlow8\tocaml-substitute\n"
               "S0\tagree-weak\tpoison\tmatch\n"
               "S0\tagree-weak\tnonint\tmatch\n"
               "S0\tdiffer\tend\tmatch\n"
               "S0\tfrontend\t-\tna\n")
    summary = counts(example)
    check("all comparisons", "All rows: 5 compared, 4 agreeing (1 agree, 3 agree-weak), "
          "1 differing, 1 not compared. Weak agreements: 1 low8, 1 poison, 1 nonint." in summary, True)
    check("without substitutions", "Excluding OCaml substitutions: 4 compared, 3 agreeing "
          "(1 agree, 2 agree-weak), 1 differing, 1 not compared. Weak agreements: "
          "0 low8, 1 poison, 1 nonint." in summary, True)
    check("zero mismatches", "match 4, mismatch 0, na 1, ocaml-substitute 1" in summary, True)
    check("mismatch counted", "match 3, mismatch 1, na 1, ocaml-substitute 1" in
          counts(example.replace("\tmatch", "\tmismatch", 1)), True)
    try:
        counts(example.replace("ocaml-substitute", "unknown"))
    except ValueError:
        pass
    else:
        fails.append("unknown OCaml comparison accepted")
    lu = llubi_records()
    check("llubi files", len(lu), 545)
    check("llubi modes", sorted({r["mode"] for rs_ in lu.values() for r in rs_}),
          ["det", "seed:0", "seed:1", "seed:2"])
    for f in fails:
        print("FAIL " + f, file=sys.stderr)
    print(f"run_cli.py --self-test: {'ok' if not fails else f'{len(fails)} failures'}",
          file=sys.stderr)
    return 1 if fails else 0


def main() -> int:
    global VELLVM_TIMEOUT_S
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="*", help="corpus programs (default: all)")
    ap.add_argument("-j", "--jobs", type=int, default=8)
    ap.add_argument("-o", "--output", default=None)
    ap.add_argument("--table", default=None, help="also write the agreement table here")
    ap.add_argument("--corpus", action="append", choices=acc.CORPUS_ORDER)
    ap.add_argument("--files-from", metavar="LIST")
    ap.add_argument("--no-outcomes", action="store_true", help="skip the --outcomes 8 runs")
    ap.add_argument("--vellvm-cap", type=int, default=None,
                    help=f"vellvm-lean's wall-clock cap in seconds (default {VELLVM_TIMEOUT_S})")
    ap.add_argument("--vellvm-exe", default=str(VELLVM_EXE))
    ap.add_argument("--l2l-exe", default=str(L2L_EXE))
    ap.add_argument("--pair", metavar="RECORDS", help="print the agreement table of RECORDS")
    ap.add_argument("--counts", metavar="TABLE", help="print the class counts of a table")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.vellvm_cap:
        VELLVM_TIMEOUT_S = args.vellvm_cap
    if args.self_test:
        return self_test()
    if args.counts:
        print(counts(Path(args.counts).read_text()), end="")
        return 0
    if args.pair:
        t = render_table(pair(read_jsonl(args.pair)))
        if args.output:
            Path(args.output).write_text(t)
        else:
            sys.stdout.write(t)
        return 0
    args.output = args.output or str(DEFAULT_OUT)
    return run(args)


if __name__ == "__main__":
    sys.exit(main())
