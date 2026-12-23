"""Join the agreement corpus to the recorded Vellvm front-end decisions."""

import os
import re
from pathlib import Path

import check_corpus as corpus

ROOT = Path(__file__).resolve().parents[1]
LLVM_ROOT = corpus.llvm2lean_root(ROOT)
L2L = "llvm2lean"
EXTRACT = Path(os.environ.get("OCAML_ROOT", ROOT)).resolve()
DATA = EXTRACT / "data/vellvm-ocaml"
DATA_NEG = EXTRACT / "data/vellvm-ocaml-neg"
FRONT_STAGES = ("parse", "elab", "wf")


def source(file: str) -> Path:
    return corpus.resolve_input(ROOT, LLVM_ROOT, file)


def data_dir(file: str) -> Path:
    """The directory of `file`'s Vellvm records."""
    return DATA_NEG if file.startswith(f"{L2L}/corpus/neg/") else DATA


# Corpus of a file, by path prefix (first match). S0-S2 are LLVM2Lean's
# scripts/difftest/corpus-files.sh.
CORPORA = (
    ("third_party/vellvm/tests/", "vellvm"),
    (f"{L2L}/corpus/stage0/", "S0"),
    (f"{L2L}/corpus/stage1/expanded/", "S1"),
    (f"{L2L}/corpus/stage1/upstream/", "S1-upstream"),
    (f"{L2L}/corpus/stage2/", "S2"),
    (f"{L2L}/corpus/llvm-readings/", "llvm-readings"),
    (f"{L2L}/corpus/neg/", "neg"),
    (f"{L2L}/bench/cases/", "bench-cases"),
    (f"{L2L}/bench/b1/", "bench-b1"),
    (f"{L2L}/bench/b2/", "bench-b2"),
)
CORPUS_ORDER = [c for _, c in CORPORA]


def corpus_of(file: str) -> str:
    for prefix, name in CORPORA:
        if file.startswith(prefix):
            return name
    raise ValueError(f"no corpus for {file}")


def clean(s: str, limit: int = 300) -> str:
    """One TSV cell: no tabs or newlines, bounded length, `-` for empty."""
    s = re.sub(r"\s+", " ", s or "").strip()
    if len(s) > limit:
        s = s[: limit - 1] + "…"
    return s or "-"


def parse_tsv(text: str) -> list[dict[str, str]]:
    lines = text.splitlines()
    head = lines[0].split("\t")
    return [dict(zip(head, ln.split("\t"))) for ln in lines[1:]]


def read_manifest() -> dict[str, str]:
    payload = corpus.MANIFEST.read_bytes()
    errors = corpus.validate_manifest(payload)
    if errors:
        raise ValueError(errors[0])
    files = payload.decode().splitlines()
    result = {}
    for folder in (DATA, DATA_NEG):
        for row in parse_tsv((folder / "manifest.tsv").read_text()):
            name, kind = row["file"], row["print-ast"]
            if name in result or data_dir(name) != folder or kind not in ("parsed", "parse-failed"):
                raise ValueError(f"invalid or repeated Vellvm manifest row: {name}")
            result[name] = kind
    if sorted(result) != files:
        raise ValueError("recorded Vellvm population differs from corpus.txt")
    return result
