#!/usr/bin/env python3
"""Negative corpus: invalid IR that LLVM rejects and that we must reject too.

Verifier agreement (docs: fidelity, "The negative corpus").

Usage:
    python3 -I scripts/neg/neg.py fetch [--cache DIR] [--tag TAG]
    python3 -I scripts/neg/neg.py build [--cache DIR] [--llvm-bin DIR] [--out DIR]
    python3 -I scripts/neg/neg.py run [--exe PATH] [-j 2] [-t SECS]
                                      [--max-rss-mb MB] [--details new|all] [--jsonl OUT]
                                      [--summary-json OUT]
    python3 -I scripts/neg/neg.py --self-test

`run` is the gate's: it reads only the package (the manifest, the hand-written cases and LLVM's
inputs vendored under `corpus/neg/llvm/`) and runs no LLVM tool. `fetch` and `build` are the
experiment that makes those inputs and the manifest, with LLVM's pinned release
(`scripts/llvm/neg-inputs.sh`).

`fetch` downloads the top-level `.ll` files of `llvm/test/Verifier` at the pinned tag into
`CACHE/TAG/Verifier/` (read-only use; `MANIFEST.json` there records the tree and blob SHAs),
and LLVM's licence, `llvm/LICENSE.TXT` at the tag, into `CACHE/TAG/LICENSE.TXT`.
With `GITHUB_TOKEN` set (`GITHUB_TOKEN=$(gh auth token)`) it uses the authenticated API.

`build` writes `corpus/neg/manifest.tsv` and LLVM's inputs under `corpus/neg/llvm/` (of the
package, or of `--out DIR`, for a comparison): `Verifier/`, the fetched tests that give an
input, unchanged; `Verifier-neg/`, the inputs derived from them; `LICENSE.TXT`, the fetched
licence. A file there that no row names is removed; `README.md` is kept. Its inputs are
  * the fetched Verifier tests, whose `RUN:` lines are interpreted (a small subset of lit:
    `not`, `llvm-as`, `opt`, `sed -e s/../../`, `split-file`, `cp`, `echo >>`, `rm`, `cd`,
    `DEFINE:`); every `not llvm-as`/`not opt` command gives one input, the file itself or a
    derived one (a `split-file` part, a `sed` or `echo` variant) written to
    `corpus/neg/llvm/Verifier-neg/`;
  * the hand-written cases `corpus/neg/cases/*.ll`, through their own `RUN:` lines;
  * the corpus files of `EXTRA`, rejected by llubi's verifier, checked with `llvm-as`.
Each input is confirmed with the pinned tools: the command of its `RUN:` line (`not` dropped,
output to /dev/null) and plain `llvm-as`. The confirmed rejection is the expectation; the
manifest (columns `file sha source command llvm llvm_stage llvm_as error`) records LLVM's
verdict (`rejected`, `accepted`, or `skipped`: no input, e.g. a `.bc` file), where LLVM
rejected (`parse`: LLParser, `verify`: the verifier, `other`: a fatal error), plain
`llvm-as`'s verdict, and LLVM's first error line. Every row names a file of the package, with
its git blob SHA (12 digits).

`run` runs `llvm2lean-run` (mode det, through scripts/difftest/runner.py: 2 jobs, wall-clock and
RSS watchdog) on every input LLVM rejects and classifies our record by its `stage` field:
    rejected-parse, rejected-elab, rejected-wf   rejected statically (agreement)
    rejected-unsupported                         rejected statically, for a construct outside
                                                 our fragment (agreement, weaker)
    accepted                                     stage `run`: we accepted invalid IR (finding)
    crash                                        our tool died (a bug)
    resource                                     our tool died of a resource limit (reported)
It exits 1 if any input is `accepted` or `crash` and not listed in `corpus/neg/known.tsv`
(`file<TAB>class<TAB>reason`, reviewed), 2 on a configuration error (a missing or changed
input, or a manifest naming the tools cache: rerun `fetch` and `build`). A known entry whose
class changed is reported as stale.
Python 3 stdlib only.
"""

import argparse
import hashlib
import json
import os
import re
import shlex
import ssl
import subprocess
import sys
import time
import urllib.error
import urllib.request
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

# `python3 -I` leaves the script's directory off sys.path; runner.py is in scripts/difftest.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "difftest"))
sys.dont_write_bytecode = True  # no __pycache__ in the source tree

import runner  # noqa: E402

TAG = "llvmorg-23.1.6"
UPSTREAM_DIR = "llvm/test/Verifier"
CACHE = Path.home() / ".cache" / "llvm2lean-tools"
# The prefix of a tools-cache path in manifests made before the inputs were vendored.
CACHE_PREFIX = "@cache/"
PKG = Path(__file__).resolve().parents[2]
MANIFEST = Path("corpus/neg/manifest.tsv")
# LLVM's inputs in the package: the Verifier tests that give one, the inputs derived from them,
# LLVM's licence, and a README that says where they come from.
VENDOR = Path("corpus/neg/llvm")
VENDOR_KEEP = ("README.md", "LICENSE.TXT")
LICENSE = "llvm/LICENSE.TXT"
KNOWN = Path("corpus/neg/known.tsv")
CASES = Path("corpus/neg/cases")
# Corpus files that llubi's verifier rejects (corpus/expectations/expectations.tsv: llubi
# `unsupported input rejected (verifier)`).
EXTRA = ("corpus/stage0/fidelity/misc.ll", "corpus/stage1/expanded/verify.r0.ll")
LLVM_BIN = Path("/opt/homebrew/opt/llvm/bin")
API = "https://api.github.com/repos/llvm/llvm-project"
RAW = "https://raw.githubusercontent.com/llvm/llvm-project"

COLUMNS = ("file", "sha", "source", "command", "llvm", "llvm_stage", "llvm_as", "error")
TOOLS = ("llvm-as", "opt")
CLASSES = (
    "rejected-parse",
    "rejected-elab",
    "rejected-wf",
    "rejected-unsupported",
    "accepted",
    "crash",
    "resource",
)
FAILING = ("accepted", "crash")
# Our front end's and checker's out-of-fragment rejections: elaborator `unsupported ...`,
# parser `... is not supported` / `... are not supported`. Not `huge alignments are not
# supported yet`: LLParser's own wording for invalid input, which our parser copies.
RE_UNSUPPORTED = re.compile(r"\bunsupported\b|\bnot supported\b(?! yet)")
# LLParser diagnostics: `TOOL: FILE:LINE:COL: error: MESSAGE`.
RE_PARSE_ERROR = re.compile(r"^(?:.*?: )?(?:.*?):(\d+):(\d+): error: (.*)$")
LLVM_TIMEOUT_S = 60.0


# ---------------------------------------------------------------------------------------------
# fetch


def ssl_context() -> ssl.SSLContext:
    """The default context, or the system bundle when Python ships without one."""
    ctx = ssl.create_default_context()
    if not ctx.get_ca_certs() and Path("/etc/ssl/cert.pem").exists():
        ctx = ssl.create_default_context(cafile="/etc/ssl/cert.pem")
    return ctx


def http_get(url: str, api: bool, accept: str = "application/vnd.github+json") -> bytes:
    """GET with up to 6 retries on HTTP 429/5xx (Retry-After honoured, else 2^k seconds)."""
    req = urllib.request.Request(url, headers={"User-Agent": "llvm2lean-neg"})
    token = os.environ.get("GITHUB_TOKEN")
    if api:
        req.add_header("Accept", accept)
        if token:
            req.add_header("Authorization", "Bearer " + token)
    for attempt in range(7):
        try:
            with urllib.request.urlopen(req, timeout=60, context=ssl_context()) as resp:
                return resp.read()
        except urllib.error.HTTPError as e:
            if attempt == 6 or (e.code != 429 and e.code < 500):
                raise
            time.sleep(float(e.headers.get("Retry-After") or 2**attempt))
    raise AssertionError("unreachable")


def git_blob_sha(data: bytes) -> str:
    """Git's blob SHA-1 of `data` (what MANIFEST.json and the trees API record)."""
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def fetch(cache: Path, tag: str, jobs: int) -> int:
    """Download the top-level `.ll` files of llvm/test/Verifier at `tag` into
    CACHE/TAG/Verifier, with MANIFEST.json (tag, tree SHA, blob SHA per file)."""
    out = cache / tag / Path(UPSTREAM_DIR).name
    out.mkdir(parents=True, exist_ok=True)
    parent, name = UPSTREAM_DIR.rsplit("/", 1)
    entries = json.loads(http_get(f"{API}/contents/{parent}?ref={tag}", api=True))
    sha = next(e["sha"] for e in entries if e["name"] == name and e["type"] == "dir")
    tree = json.loads(http_get(f"{API}/git/trees/{sha}", api=True))
    assert not tree["truncated"], f"tree listing of {UPSTREAM_DIR} truncated"
    blobs = [
        e for e in tree["tree"] if e["type"] == "blob" and e["path"].endswith(".ll")
    ]

    def one(e: dict) -> str:
        dst = out / e["path"]
        if dst.exists() and git_blob_sha(dst.read_bytes()) == e["sha"]:
            return "cached"
        if os.environ.get("GITHUB_TOKEN"):
            data = http_get(
                f"{API}/git/blobs/{e['sha']}",
                api=True,
                accept="application/vnd.github.raw",
            )
        else:
            data = http_get(f"{RAW}/{tag}/{UPSTREAM_DIR}/{e['path']}", api=False)
        assert git_blob_sha(data) == e["sha"], f"{e['path']}: blob SHA mismatch"
        tmp = dst.with_suffix(".part")
        tmp.write_bytes(data)
        tmp.replace(dst)
        return "fetched"

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(one, blobs))
    manifest = {
        "tag": tag,
        "dir": UPSTREAM_DIR,
        "tree_sha": sha,
        "files": {e["path"]: e["sha"] for e in blobs},
    }
    (out / "MANIFEST.json").write_text(
        json.dumps(manifest, indent=1, ensure_ascii=False) + "\n"
    )
    (cache / tag / Path(LICENSE).name).write_bytes(
        http_get(f"{RAW}/{tag}/{LICENSE}", api=False)
    )
    print(
        f"{UPSTREAM_DIR}@{tag}: {len(blobs)} files ({results.count('fetched')} fetched, "
        f"{results.count('cached')} cached) in {out}",
        file=sys.stderr,
    )
    return 0


# ---------------------------------------------------------------------------------------------
# lit RUN lines


@dataclass(frozen=True)
class Case:
    """One negative command of a lit test.

    Attributes:
        part: the input: `""` for the test file itself, a `split-file` part name, or
            `r<N>` for a variant derived by RUN line N (`sed`, `echo >>`).
        content: the input's bytes.
        tool: `llvm-as` or `opt`.
        flags: the command's flags, input and output dropped.
    """

    part: str
    content: bytes
    tool: str
    flags: tuple[str, ...]


@dataclass
class Lit:
    """The negative commands of a lit test, and why others could not be interpreted."""

    cases: list[Case] = field(default_factory=list)
    skipped: list[str] = field(default_factory=list)


def directives(text: str) -> list[tuple[str, str]]:
    """The `RUN:`, `DEFINE:` and `REDEFINE:` directives in order, continuation lines (a
    trailing backslash) joined."""
    out: list[tuple[str, str]] = []
    pending: tuple[str, str] | None = None
    for line in text.splitlines():
        m = re.search(r"\b(RUN|DEFINE|REDEFINE):(.*)$", line)
        if not m:
            continue
        kind, body = m.group(1), m.group(2).strip()
        if pending is not None:
            assert pending[0] == kind, f"continuation of {pending[0]} by {kind}: {line}"
            kind, body = kind, pending[1] + " " + body
        if body.endswith("\\"):
            pending = (kind, body[:-1].rstrip())
        else:
            out.append((kind, body))
            pending = None
    assert pending is None, f"unterminated {pending}"
    return out


def tokenize(cmd: str) -> list[list[list[str]]]:
    """Commands (`&&`) of pipelines (`|`) of shell words."""
    lex = shlex.shlex(cmd, posix=True, punctuation_chars="|&<>")
    lex.whitespace_split = True
    commands: list[list[list[str]]] = [[[]]]
    for tok in lex:
        if tok == "&&":
            commands.append([[]])
        elif tok == "|":
            commands[-1].append([])
        else:
            commands[-1][-1].append(tok)
    return commands


def redirections(words: list[str]) -> tuple[list[str], str | None, str | None, bool]:
    """Split a stage's words into (arguments, stdin file, stdout file, append). Redirections
    of other descriptors (`2>&1`, `2> F`) are dropped."""
    args: list[str] = []
    stdin = stdout = None
    append = False
    i = 0
    while i < len(words):
        w = words[i]
        if w.isdigit() and i + 1 < len(words) and words[i + 1] in (">", ">>", ">&"):
            i += 3
        elif w == "<":
            stdin, i = words[i + 1], i + 2
        elif w in (">", ">>"):
            stdout, append, i = words[i + 1], w == ">>", i + 2
        else:
            args.append(w)
            i += 1
    return args, stdin, stdout, append


def bre_to_re(pat: str) -> str:
    """A POSIX basic regular expression as a Python one (the subset sed scripts in lit tests
    use: `\\(`/`\\)`/`\\{`/`\\}` groups and intervals; `+ ? ( ) { } |` are literal)."""
    out: list[str] = []
    i = 0
    while i < len(pat):
        c = pat[i]
        if c == "\\" and i + 1 < len(pat):
            n = pat[i + 1]
            out.append(n if n in "(){}|+?" else "\\" + n)
            i += 2
            continue
        out.append("\\" + c if c in "+?(){}|" else c)
        i += 1
    return "".join(out)


def sed(exprs: list[str], data: bytes) -> bytes:
    """Apply `s/PAT/REP/[g]` scripts line by line, as sed does."""
    subs: list[tuple[re.Pattern[str], str, int]] = []
    for e in exprs:
        assert len(e) > 1 and e[0] == "s", f"unsupported sed script {e!r}"
        d = e[1]
        parts = e[2:].split(d)
        assert len(parts) == 3 and parts[2] in ("", "g"), (
            f"unsupported sed script {e!r}"
        )
        rep = re.sub(r"\\(\d)", r"\\g<\1>", parts[1].replace("&", r"\g<0>"))
        subs.append((re.compile(bre_to_re(parts[0])), rep, 0 if parts[2] else 1))
    lines = data.decode("utf-8").splitlines(keepends=True)
    out: list[str] = []
    for line in lines:
        body = line.rstrip("\n")
        for rx, rep, count in subs:
            body = rx.sub(rep, body, count=count)
        out.append(body + line[len(line.rstrip("\n")) :])
    return "".join(out).encode("utf-8")


def split_file(data: bytes) -> dict[str, bytes]:
    """The parts of a `split-file` input (llvm/utils/split-file, default options): a line
    `X--- NAME` (`//--- NAME`) starts part NAME, which runs to the next such line."""
    parts: dict[str, list[bytes]] = {}
    cur: str | None = None
    for line in data.splitlines(keepends=True):
        body = line.rstrip(b"\r\n").decode("utf-8")
        n = 6 if body.startswith("//") else 5
        if len(body) >= n and body[n - 4 :].startswith("--- "):
            name = body[n:]
            assert name and name == name.strip(), f"bad split-file part name {name!r}"
            assert name not in parts, f"split-file part {name!r} occurs twice"
            parts[name] = []
            cur = name
        elif cur is not None:
            parts[cur].append(line)
    assert parts, "no split-file part separator"
    return {k: b"".join(v) for k, v in parts.items()}


def lit_cases(text: bytes) -> Lit:
    """Interpret the RUN lines of one lit test. Files are virtual: `%s` is the test, `%t...`
    names come from `split-file`, `cp` and `echo >>`; each entry carries its bytes and its
    `Case.part` label (None once modified by a RUN line)."""
    src = text.decode("utf-8")
    lit = Lit()
    defs: dict[str, str] = {}
    files: dict[str, tuple[bytes, str | None]] = {}
    cwd: str | None = None
    run = -1

    def path(p: str) -> str:
        return p if p.startswith("%") or cwd is None else f"{cwd}/{p}"

    def read(p: str) -> tuple[bytes, str | None] | None:
        if p == "%s":
            return text, ""
        return files.get(path(p))

    for kind, body in directives(src):
        if kind in ("DEFINE", "REDEFINE"):
            m = re.fullmatch(r"(%\{[\w:-]+\})\s*=\s*(.*)", body)
            assert m, f"bad {kind}: {body}"
            defs[m.group(1)] = m.group(2)
            continue
        run += 1
        for k, v in defs.items():
            body = body.replace(k, v)
        for command in tokenize(body):
            piped: tuple[bytes, str | None] | None = None
            for words in command:
                neg = bool(words) and words[0] == "not"
                if neg:
                    words = words[1:]
                    if words and words[0] == "--crash":
                        words = words[1:]
                if not words:
                    continue
                args, stdin, stdout, append = redirections(words[1:])
                prog = Path(words[0]).name
                feed, piped = piped, None
                if prog == "split-file":
                    data = read(args[0])
                    assert data is not None, (
                        f"RUN {run}: split-file of unknown {args[0]}"
                    )
                    for name, part in split_file(data[0]).items():
                        files[f"{path(args[1])}/{name}"] = (part, name)
                elif prog == "rm":
                    target = path(args[-1])
                    files = {
                        k: v
                        for k, v in files.items()
                        if k != target and not k.startswith(target + "/")
                    }
                elif prog == "cd":
                    cwd = path(args[0])
                elif prog == "cp":
                    data = read(args[0])
                    assert data is not None, f"RUN {run}: cp of unknown {args[0]}"
                    files[path(args[1])] = data
                elif prog == "chmod":
                    pass
                elif prog == "echo":
                    out = (" ".join(args) + "\n").encode("utf-8")
                    if stdout is None:
                        piped = (out, None)
                    else:
                        old = files.get(path(stdout), (b"", None))[0] if append else b""
                        files[path(stdout)] = (old + out, None)
                elif prog == "sed":
                    exprs = [args[i + 1] for i, a in enumerate(args) if a == "-e"]
                    rest = [
                        a
                        for i, a in enumerate(args)
                        if a != "-e" and (i == 0 or args[i - 1] != "-e")
                    ]
                    if not exprs and rest:
                        exprs, rest = [rest[0]], rest[1:]
                    data = read(rest[0]) if rest else feed
                    assert data is not None, f"RUN {run}: sed without input"
                    piped = (sed(exprs, data[0]), None)
                elif prog in TOOLS and neg:
                    flags: list[str] = []
                    inputs: list[str] = []
                    i = 0
                    while i < len(args):
                        if args[i] == "-o":
                            i += 2
                            continue
                        (flags if args[i].startswith("-") else inputs).append(args[i])
                        i += 1
                    src_name = stdin if stdin is not None else (inputs or [None])[0]
                    data = read(src_name) if src_name is not None else feed
                    if data is None:
                        lit.skipped.append(
                            f"RUN {run}: input {src_name or 'stdin'} not available"
                        )
                        continue
                    part = data[1] if data[1] is not None else f"r{run}"
                    lit.cases.append(Case(part, data[0], prog, tuple(flags)))
                elif neg:
                    lit.skipped.append(
                        f"RUN {run}: unsupported negative command {prog}"
                    )
    return lit


# ---------------------------------------------------------------------------------------------
# build


@dataclass
class Entry:
    """One input of the negative corpus, before and after LLVM's confirmation."""

    file: str
    path: Path
    content: bytes
    source: str
    commands: list[tuple[str, tuple[str, ...]]]
    skipped: list[str] = field(default_factory=list)
    command: str = "-"
    llvm: str = "skipped"
    llvm_stage: str = "-"
    llvm_as: str = "-"
    error: str = "-"


def llvm_error(stderr: str) -> tuple[str, str]:
    """Where LLVM rejected (`parse`, `verify` or `other`) and its first error line."""
    lines = [ln for ln in stderr.splitlines() if ln.strip() and "warning:" not in ln]
    for ln in lines:
        m = RE_PARSE_ERROR.match(ln)
        if m and "Could not open input file" not in ln:
            return "parse", f"{m.group(1)}:{m.group(2)}: {m.group(3)}"
    for i, ln in enumerate(lines):
        if ln.endswith("does not verify as correct!") and i + 1 < len(lines):
            return "verify", lines[i + 1].strip()
    if any(ln.endswith("input module is broken!") for ln in lines):
        return "verify", lines[0].strip()
    for ln in lines:
        if "LLVM ERROR:" in ln:
            return "other", ln.split("LLVM ERROR:", 1)[1].strip()
    return "other", lines[0].strip() if lines else "(no message)"


def run_llvm(
    bin_dir: Path, tool: str, flags: tuple[str, ...], path: Path
) -> tuple[int, str]:
    """Run a pinned LLVM tool on `path`, output discarded; (exit status, stderr)."""
    out = (
        []
        if {"-disable-output", "--disable-output"} & set(flags)
        else ["-o", "/dev/null"]
    )
    p = subprocess.run(
        [str(bin_dir / tool), *flags, *out, str(path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        timeout=LLVM_TIMEOUT_S,
        check=False,
    )
    return p.returncode, p.stderr.decode("utf-8", errors="replace")


def clean(msg: str, path: Path) -> str:
    """One manifest field: the input's path dropped, tabs and newlines flattened."""
    msg = msg.replace(str(path), path.name)
    return re.sub(r"[\t\n]+", " ", msg).strip()[:300]


def confirm(e: Entry, bin_dir: Path) -> None:
    """Set `e`'s LLVM verdict: rejected if one of its commands fails, with the first one
    that does; `llvm_as` from plain `llvm-as`."""
    if not e.commands:
        e.error = "; ".join(e.skipped) or "no negative command"
        return
    e.llvm = "accepted"
    e.command = " ".join([e.commands[0][0], *e.commands[0][1]])
    for tool, flags in e.commands:
        rc, err = run_llvm(bin_dir, tool, flags, e.path)
        if rc != 0:
            e.llvm, e.command = "rejected", " ".join([tool, *flags])
            stage, msg = llvm_error(err)
            e.llvm_stage, e.error = stage, clean(msg, e.path)
            break
    rc, _ = run_llvm(bin_dir, "llvm-as", ("-disable-output",), e.path)
    e.llvm_as = "rejected" if rc != 0 else "accepted"


def add_lit(
    entries: dict[str, Entry],
    lit: Lit,
    file: str,
    path: Path,
    content: bytes,
    source: str,
    derived: Callable[[str], tuple[str, Path]],
) -> None:
    """Add the inputs of one lit test: the test itself, or `derived(part)` for a part."""
    for c in lit.cases:
        f, p = (file, path) if c.part == "" else derived(c.part)
        e = entries.setdefault(f, Entry(f, p, c.content, source, []))
        assert e.content == c.content, f"{f}: two RUN lines derive different inputs"
        if (c.tool, c.flags) not in e.commands:
            e.commands.append((c.tool, c.flags))
    if lit.skipped and not lit.cases:
        entries[file] = Entry(file, path, content, source, [], skipped=lit.skipped)


def resolve(file: str) -> Path:
    """The path of a manifest `file`, under the package. A manifest made before the inputs
    were vendored names the tools cache (`@cache/...`): a configuration error."""
    if file.startswith(CACHE_PREFIX):
        raise ConfigError(
            f"{file}: the manifest names the tools cache; rebuild it, and the vendored "
            f"inputs, with scripts/llvm/neg-inputs.sh"
        )
    return PKG / file


class ConfigError(Exception):
    """A manifest or input that the gate cannot use as it is."""


def manifest_header(version: list[str], tag: str, tree_sha: str) -> str:
    """The manifest's first line: LLVM's version, the upstream tree, where its inputs are."""
    return (
        f"# Negative corpus (scripts/neg/neg.py build). LLVM: "
        f"{' '.join(v.strip() for v in version[:2])}. Upstream: {UPSTREAM_DIR} at "
        f"{tag}, tree {tree_sha}; its inputs are vendored under {VENDOR}/ (README.md, "
        f"LICENSE.TXT there).\n"
    )


def build(opts: argparse.Namespace) -> int:
    up = opts.cache / opts.tag / Path(UPSTREAM_DIR).name
    meta_file = up / "MANIFEST.json"
    if not meta_file.is_file():
        print(f"neg.py: {meta_file} missing; run `neg.py fetch` first", file=sys.stderr)
        return 2
    meta = json.loads(meta_file.read_text())
    assert meta["tag"] == opts.tag, f"{meta_file}: tag {meta['tag']} != {opts.tag}"
    licence = opts.cache / opts.tag / Path(LICENSE).name
    if not licence.is_file():
        print(f"neg.py: {licence} missing; run `neg.py fetch` first", file=sys.stderr)
        return 2
    vend = opts.out / VENDOR
    up_name, neg_name = up.name, up.name + "-neg"
    entries: dict[str, Entry] = {}
    for name, sha in sorted(meta["files"].items()):
        content = (up / name).read_bytes()
        assert git_blob_sha(content) == sha, f"{up / name}: changed since fetch"
        stem = name.removesuffix(".ll")

        def derived(part: str, stem: str = stem) -> tuple[str, Path]:
            sub = (
                f"{stem}.{part}.ll" if re.fullmatch(r"r\d+", part) else f"{stem}/{part}"
            )
            return f"{VENDOR}/{neg_name}/{sub}", vend / neg_name / sub

        add_lit(
            entries,
            lit_cases(content),
            f"{VENDOR}/{up_name}/{name}",
            vend / up_name / name,
            content,
            "verifier",
            derived,
        )
    for path in sorted((PKG / CASES).glob("*.ll")):
        content = path.read_bytes()
        file = str(path.relative_to(PKG))

        def local(part: str, file: str = file) -> tuple[str, Path]:
            raise AssertionError(
                f"{file}: hand-written cases must test the file itself"
            )

        lit = lit_cases(content)
        assert lit.cases, f"{file}: no `RUN: not llvm-as ...` line"
        add_lit(entries, lit, file, path, content, "hand", local)
    for file in EXTRA:
        path = PKG / file
        entries[file] = Entry(
            file, path, path.read_bytes(), "corpus", [("llvm-as", ("-disable-output",))]
        )
    # LLVM's inputs into the package: every row's file (the tests that give an input, or whose
    # input is skipped, and the derived inputs), LLVM's licence; files no row names go.
    wanted = {e.path for e in entries.values() if e.path.is_relative_to(vend)}
    for e in entries.values():
        if e.path in wanted:
            e.path.parent.mkdir(parents=True, exist_ok=True)
            if not e.path.exists() or e.path.read_bytes() != e.content:
                e.path.write_bytes(e.content)
    (vend / Path(LICENSE).name).write_bytes(licence.read_bytes())
    for p in sorted(vend.rglob("*"), reverse=True):
        if p.is_file() and p not in wanted and p.relative_to(vend).as_posix() not in VENDOR_KEEP:
            p.unlink()
        elif p.is_dir() and not any(p.iterdir()):
            p.rmdir()
    with ThreadPoolExecutor(max_workers=opts.jobs) as ex:
        list(ex.map(lambda e: confirm(e, opts.llvm_bin), entries.values()))
    version = subprocess.run(
        [str(opts.llvm_bin / "llvm-as"), "--version"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    out = opts.out / MANIFEST
    out.parent.mkdir(parents=True, exist_ok=True)
    rows = sorted(entries.values(), key=lambda e: (e.source, e.file))
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(manifest_header(version, opts.tag, meta["tree_sha"]))
        fh.write("\t".join(COLUMNS) + "\n")
        for e in rows:
            fields = (
                e.file,
                git_blob_sha(e.content)[:12],
                e.source,
                e.command,
                e.llvm,
                e.llvm_stage,
                e.llvm_as,
                clean(e.error, e.path),
            )
            fh.write("\t".join(fields) + "\n")
    verdicts = Counter((e.source, e.llvm) for e in rows)
    print(
        f"wrote {len(rows)} inputs to {out}: "
        + ", ".join(f"{s} {v} {n}" for (s, v), n in sorted(verdicts.items())),
        file=sys.stderr,
    )
    return 0


# ---------------------------------------------------------------------------------------------
# run


def read_tsv(path: Path, columns: tuple[str, ...]) -> list[dict[str, str]]:
    """Rows of a tab-separated file with a header line; `#` lines are comments."""
    rows: list[dict[str, str]] = []
    header: list[str] | None = None
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            if line.startswith("#") or not line.strip():
                continue
            cells = line.rstrip("\n").split("\t")
            if header is None:
                header = cells
                assert tuple(header) == columns, (
                    f"{path}:{n}: header {header} != {columns}"
                )
                continue
            assert len(cells) == len(columns), f"{path}:{n}: {len(cells)} fields"
            rows.append(dict(zip(columns, cells, strict=True)))
    assert header is not None, f"{path}: no header"
    return rows


def classify(rec: dict) -> str:
    """Our side's class for one record (module docstring)."""
    stage = rec.get("stage")
    if stage == "run":
        return "accepted"
    if stage in ("parse", "elab", "wf"):
        assert rec["verdict"] == "unsupported", f"stage {stage} with {rec['verdict']}"
        detail = rec["detail"] or ""
        return (
            "rejected-unsupported"
            if RE_UNSUPPORTED.search(detail)
            else f"rejected-{stage}"
        )
    assert stage is None, f"unknown stage {stage!r}"
    if rec["verdict"] in ("crash", "resource"):  # runner.py's record of a dead process
        return rec["verdict"]
    raise AssertionError(f"record without a stage (llvm2lean-run too old?): {rec}")


@dataclass(frozen=True)
class Result:
    row: dict[str, str]
    cls: str
    rec: dict
    known: str | None


def judge(
    results: list[Result],
) -> tuple[list[Result], list[Result], list[Result]]:
    """(failing results, known findings, stale known entries)."""
    failing = [r for r in results if r.cls in FAILING and r.known is None]
    known = [r for r in results if r.cls in FAILING and r.known is not None]
    stale = [r for r in results if r.known is not None and r.cls not in FAILING]
    return failing, known, stale


def report(
    results: list[Result],
    skipped: list[dict[str, str]],
    stale_files: list[str],
    details: str,
) -> dict:
    """Print the classification and return the summary."""
    by_class = Counter(r.cls for r in results)
    print(f"neg: {len(results)} inputs that LLVM rejects; {len(skipped)} not run")
    for c in CLASSES:
        if by_class[c]:
            print(f"  {c:22} {by_class[c]}")
    stages = sorted({r.row["llvm_stage"] for r in results})
    print("  by LLVM's stage:    " + "  ".join(f"{s:>10}" for s in stages))
    for c in CLASSES:
        if by_class[c]:
            cells = Counter(r.row["llvm_stage"] for r in results if r.cls == c)
            print(f"    {c:20} " + "  ".join(f"{cells[s]:>10}" for s in stages))
    sources = sorted({r.row["source"] for r in results})
    print("  by source:          " + "  ".join(f"{s:>10}" for s in sources))
    for c in CLASSES:
        if by_class[c]:
            cells = Counter(r.row["source"] for r in results if r.cls == c)
            print(f"    {c:20} " + "  ".join(f"{cells[s]:>10}" for s in sources))
    failing, known, stale = judge(results)
    for r in failing + (known if details == "all" else []):
        print(f"{'known' if r.known else 'NEW'} {r.cls}: {r.row['file']}")
        print(f"    LLVM ({r.row['command']}, {r.row['llvm_stage']}): {r.row['error']}")
        ours = (r.rec["verdict"], r.rec["value"], r.rec.get("detail"))
        print("    ours: " + " ".join(str(x) for x in ours if x is not None))
        if r.known:
            print(f"    known: {r.known}")
    if known and details != "all":
        print(f"{len(known)} known findings ({KNOWN}; `--details all` lists them)")
    for r in stale:
        print(f"stale known entry (now {r.cls}): {r.row['file']}")
    for f in stale_files:
        print(f"stale known entry (not in the manifest's rejected inputs): {f}")
    for row in skipped:
        print(f"not run ({row['llvm']}): {row['file']}: {row['error']}")
    return {
        "inputs": len(results),
        "not_run": len(skipped),
        "by_class": dict(by_class),
        "by_llvm_stage": {
            c: dict(Counter(r.row["llvm_stage"] for r in results if r.cls == c))
            for c in by_class
        },
        "by_source": {
            c: dict(Counter(r.row["source"] for r in results if r.cls == c))
            for c in by_class
        },
        "failing": [r.row["file"] for r in failing],
        "known": [r.row["file"] for r in known],
        "stale_known": [r.row["file"] for r in stale] + stale_files,
    }


def run(opts: argparse.Namespace) -> int:
    rows = read_tsv(PKG / opts.manifest, COLUMNS)
    known_rows = (
        read_tsv(PKG / opts.known, ("file", "class", "reason"))
        if (PKG / opts.known).is_file()
        else []
    )
    for k in known_rows:
        assert k["class"] in FAILING, f"known.tsv: {k['file']}: class {k['class']!r}"
        assert k["reason"].strip(), f"known.tsv: {k['file']}: no reason"
    known = {k["file"]: f"{k['class']}: {k['reason']}" for k in known_rows}
    todo = [r for r in rows if r["llvm"] == "rejected"]
    skipped = [r for r in rows if r["llvm"] != "rejected"]
    problems: list[str] = []
    try:
        for r in todo:
            p = resolve(r["file"])
            if not p.is_file():
                problems.append(f"{r['file']}: missing ({p})")
            elif git_blob_sha(p.read_bytes())[:12] != r["sha"]:
                problems.append(f"{r['file']}: content differs from the manifest")
    except ConfigError as e:
        print(f"neg.py: {e}", file=sys.stderr)
        return 2
    if problems:
        print("\n".join(problems[:5]), file=sys.stderr)
        print(
            f"neg.py: {len(problems)} inputs missing or changed; rebuild them with "
            f"scripts/llvm/neg-inputs.sh (with the pinned LLVM, nothing should change)",
            file=sys.stderr,
        )
        return 2
    if not Path(opts.exe).is_file():
        raise FileNotFoundError(
            f"interpreter not found: {opts.exe} (lake build llvm2lean-run)"
        )
    ns = argparse.Namespace(
        exe=opts.exe,
        fuel=opts.fuel,
        timeout=opts.timeout,
        max_rss_mb=opts.max_rss_mb,
        outcomes=0,
        jobs=opts.jobs,
    )
    tasks = [(str(resolve(r["file"])), "det") for r in todo]
    try:
        recs = runner.run_all(tasks, ns)
    except runner.ConfigError as e:
        print(f"neg.py: configuration error: {e}", file=sys.stderr)
        return 2
    results = [
        Result(row, classify(rec), rec, known.get(row["file"]))
        for row, rec in zip(todo, recs, strict=True)
    ]
    ran = {r["file"] for r in todo}
    summary = report(results, skipped, sorted(set(known) - ran), opts.details)
    if opts.jsonl:
        with open(opts.jsonl, "w", encoding="utf-8") as fh:
            for r in results:
                line = {**r.row, "class": r.cls, "known": r.known, "ours": r.rec}
                fh.write(json.dumps(line, ensure_ascii=False) + "\n")
    if opts.summary_json:
        Path(opts.summary_json).write_text(
            json.dumps(summary, ensure_ascii=False, indent=1) + "\n"
        )
    failing = summary["failing"]
    print(
        f"neg: {len(failing)} failing (accepted or crash, not in {opts.known})"
        if failing
        else "neg: no unreviewed acceptance"
    )
    return 1 if failing else 0


# ---------------------------------------------------------------------------------------------
# self-test

LIT_FIXTURE = """\
; RUN: llvm-as %s -o /dev/null
; RUN: not llvm-as < %s 2>&1 | FileCheck %s
; RUN: not opt -passes=verify -disable-output %s 2>&1 | FileCheck %s
; RUN: sed -e s/.T1:// %s | not opt -passes=verify -disable-output 2>&1 | FileCheck %s
; RUN: rm -rf %t && split-file %s %t && cd %t
; RUN: not llvm-as a.ll -o /dev/null 2>&1 | FileCheck %s
; RUN: not opt -verify %s.bc -disable-output
; DEFINE: %{RUN} = opt -passes=verify %t.x -disable-output 2>&1 | \\
; DEFINE:   FileCheck %s -check-prefix
; RUN: cp %s %t.x
; RUN: echo '!1 = !{!"x"}' >> %t.x
; RUN: not %{RUN} BAD
;T1: define void @f() {
;--- a.ll
define void @a() {
"""

STDERR_FIXTURES = [
    (
        "llvm-as: /x/t.ll:9:6: error: value doesn't match function result type 'i32'\n"
        "        ret ptr null\n",
        ("parse", "9:6: value doesn't match function result type 'i32'"),
    ),
    (
        "llvm-as: assembly parsed, but does not verify as correct!\n"
        "PHINode should have one entry for each predecessor!\n  %x = phi i32\n",
        ("verify", "PHINode should have one entry for each predecessor!"),
    ),
    (
        "Intrinsic requires elementtype attribute on first argument.\n  %a = call\n"
        "opt: t.ll: error: input module is broken!\n",
        ("verify", "Intrinsic requires elementtype attribute on first argument."),
    ),
    (
        "warning: ignoring debug info\nLLVM ERROR: Broken module found, compilation aborted!\n",
        ("other", "Broken module found, compilation aborted!"),
    ),
]


def self_test() -> int:
    bad: list[str] = []
    checks = 0

    def check(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            bad.append(f"{name}: got {got!r}, expected {want!r}")

    lit = lit_cases(LIT_FIXTURE.encode())
    got = [(c.part, c.tool, c.flags, c.content.splitlines()[-1:]) for c in lit.cases]
    check(
        "lit cases",
        got,
        [
            ("", "llvm-as", (), [b"define void @a() {"]),
            ("", "opt", ("-passes=verify", "-disable-output"), [b"define void @a() {"]),
            (
                "r3",
                "opt",
                ("-passes=verify", "-disable-output"),
                [b"define void @a() {"],
            ),
            ("a.ll", "llvm-as", (), [b"define void @a() {"]),
            ("r9", "opt", ("-passes=verify", "-disable-output"), [b'!1 = !{!"x"}']),
        ],
    )
    check("sed variant", b"\n define void @f() {\n" in lit.cases[2].content, True)
    check("split part", lit.cases[3].content, b"define void @a() {\n")
    check("lit skipped", lit.skipped, ["RUN 6: input %s.bc not available"])
    check("bre", bre_to_re(r"a\(b+\)c."), r"a(b\+)c.")
    check("sed g", sed(["s/a/b/g", "s/x/&&/"], b"aax\nya\n"), b"bbxx\nyb\n")
    check(
        "split", split_file(b"x\n//--- p\n1\n;--- q\n2\n"), {"p": b"1\n", "q": b"2\n"}
    )
    for i, (err, want) in enumerate(STDERR_FIXTURES):
        check(f"llvm_error {i}", llvm_error(err), want)
    base = {"verdict": "unsupported", "detail": "x"}
    for rec, want in [
        (
            {**base, "stage": "parse", "detail": "parse: expected a value"},
            "rejected-parse",
        ),
        (
            {**base, "stage": "elab", "detail": "elaborate: unsupported type token"},
            "rejected-unsupported",
        ),
        (
            {
                **base,
                "stage": "parse",
                "detail": "target extension types are not supported",
            },
            "rejected-unsupported",
        ),
        (
            {
                **base,
                "stage": "parse",
                "detail": "huge alignments are not supported yet",
            },
            "rejected-parse",
        ),
        (
            {**base, "stage": "wf", "detail": "wf: return attributes do not fit"},
            "rejected-wf",
        ),
        (
            {
                **base,
                "stage": "elab",
                "detail": "elaborate: two blocks have the same label",
            },
            "rejected-elab",
        ),
        ({**base, "stage": "run", "detail": "no function main"}, "accepted"),
        ({"verdict": "ret", "detail": None, "stage": "run"}, "accepted"),
        ({"verdict": "crash", "detail": "died"}, "crash"),
        ({"verdict": "resource", "detail": "rss"}, "resource"),
    ]:
        check(f"classify {rec}", classify(rec), want)
    row = {"file": "f", "llvm_stage": "verify", "source": "hand"}
    rs = [
        Result(row, "accepted", {}, None),
        Result(row, "accepted", {}, "accepted: why"),
        Result(row, "rejected-wf", {}, "accepted: why"),
        Result(row, "crash", {}, None),
        Result(row, "rejected-parse", {}, None),
    ]
    failing, known, stale = judge(rs)
    check("judge", (len(failing), len(known), len(stale)), (2, 1, 1))
    check("resolve", resolve("corpus/neg/cases/x.ll"), PKG / "corpus/neg/cases/x.ll")
    try:
        resolve(f"{CACHE_PREFIX}llvmorg-0/Verifier/x.ll")
        check("resolve: a tools-cache row is refused", "accepted", "ConfigError")
    except ConfigError:
        check("resolve: a tools-cache row is refused", "ConfigError", "ConfigError")
    for b in bad:
        print("FAIL " + b)
    print(f"neg self-test: {checks - len(bad)}/{checks} passed")
    return 1 if bad else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("cmd", nargs="?", choices=("fetch", "build", "run"))
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument(
        "--cache", type=Path, default=CACHE, help="tools cache (default %(default)s)"
    )
    ap.add_argument("--tag", default=TAG)
    ap.add_argument("--llvm-bin", type=Path, default=LLVM_BIN)
    ap.add_argument(
        "--out",
        type=Path,
        default=PKG,
        help="build: write the manifest and LLVM's inputs under this directory (default: the "
        "package)",
    )
    ap.add_argument("--manifest", type=Path, default=MANIFEST)
    ap.add_argument("--known", type=Path, default=KNOWN)
    ap.add_argument("-j", "--jobs", type=int, default=2)
    ap.add_argument("--fuel", type=int, default=10_000_000)
    ap.add_argument("-t", "--timeout", type=float, default=60.0)
    ap.add_argument("--max-rss-mb", type=float, default=2048.0)
    ap.add_argument("--exe", default=str(PKG / ".lake/build/bin/llvm2lean-run"))
    ap.add_argument(
        "--details",
        choices=("new", "all"),
        default="new",
        help="run: describe the failing inputs only (default), or the known findings too",
    )
    ap.add_argument("--jsonl", help="run: one JSON line per input")
    ap.add_argument("--summary-json", help="run: the counts as JSON")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if opts.cmd == "fetch":
        return fetch(opts.cache, opts.tag, max(opts.jobs, 4))
    if opts.cmd == "build":
        return build(opts)
    if opts.cmd == "run":
        return run(opts)
    ap.error("give a command (fetch, build, run) or --self-test")
    return 2


if __name__ == "__main__":
    sys.exit(main())
