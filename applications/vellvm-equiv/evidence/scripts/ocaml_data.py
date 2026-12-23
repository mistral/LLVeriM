#!/usr/bin/env python3
"""Check and extract the normalized, recorded Vellvm OCaml text data.

The archives contain one JSON object per line, with ``path``, ``sha256`` and
``text`` fields.  This script uses only the Python standard library and needs
neither a source checkout nor network access.
"""

import argparse
from dataclasses import dataclass
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

EVIDENCE_DIR = Path(__file__).resolve().parent.parent
DATA_DIR = EVIDENCE_DIR / "data"
TOTAL_COUNT = 5998
HEX256 = re.compile(r"[0-9a-f]{64}\Z")
SUM_LINE = re.compile(r"([0-9a-f]{64})  ([^/]+)\Z")


class CheckError(Exception):
    """An archive, record, or extraction failed validation."""


@dataclass(frozen=True)
class ArchiveSpec:
    name: str
    filename: str
    prefix: str
    count: int


SPECS = (
    ArchiveSpec("vellvm-ocaml", "vellvm-ocaml.jsonl.gz", "data/vellvm-ocaml/", 5013),
    ArchiveSpec(
        "vellvm-ocaml-neg", "vellvm-ocaml-neg.jsonl.gz", "data/vellvm-ocaml-neg/", 985
    ),
)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def safe_path(path):
    """Return whether PATH is a relative, portable POSIX file path."""
    if not isinstance(path, str) or not path or path.startswith("/") or path.endswith("/"):
        return False
    if "\\" in path or "\0" in path or "\n" in path or "\r" in path:
        return False
    return all(part not in ("", ".", "..") for part in path.split("/"))


def object_without_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise CheckError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_sums(data_dir, specs):
    expected_names = {spec.filename for spec in specs}
    sums_path = data_dir / "SHA256SUMS"
    try:
        lines = sums_path.read_text(encoding="utf-8").splitlines()
    except OSError as exc:
        raise CheckError(f"cannot read {sums_path}: {exc}") from exc
    sums = {}
    for line_number, line in enumerate(lines, 1):
        match = SUM_LINE.fullmatch(line)
        if match is None:
            raise CheckError(f"SHA256SUMS:{line_number}: malformed line")
        digest, filename = match.groups()
        if filename not in expected_names:
            raise CheckError(f"SHA256SUMS:{line_number}: unexpected file {filename!r}")
        if filename in sums:
            raise CheckError(f"SHA256SUMS:{line_number}: duplicate file {filename!r}")
        sums[filename] = digest
    missing = expected_names - sums.keys()
    if missing:
        raise CheckError(f"SHA256SUMS: missing {sorted(missing)}")
    if len(lines) != len(specs):
        raise CheckError("SHA256SUMS: expected exactly one line per archive")
    return sums


def read_archive(data_dir, spec, expected_archive_hash, seen):
    archive = data_dir / spec.filename
    try:
        archive_bytes = archive.read_bytes()
    except OSError as exc:
        raise CheckError(f"cannot read {archive}: {exc}") from exc
    actual_archive_hash = sha256_bytes(archive_bytes)
    if actual_archive_hash != expected_archive_hash:
        raise CheckError(
            f"{spec.filename}: archive sha256 {actual_archive_hash}, "
            f"SHA256SUMS says {expected_archive_hash}"
        )

    records = []
    previous_path = None
    try:
        with gzip.open(archive, "rb") as stream:
            for line_number, raw in enumerate(stream, 1):
                location = f"{spec.filename}:{line_number}"
                try:
                    line = raw.decode("utf-8")
                    record = json.loads(
                        line, object_pairs_hook=object_without_duplicate_keys
                    )
                except (UnicodeError, json.JSONDecodeError, CheckError) as exc:
                    raise CheckError(f"{location}: invalid JSON: {exc}") from exc
                if not isinstance(record, dict) or set(record) != {"path", "sha256", "text"}:
                    raise CheckError(
                        f"{location}: expected exactly path, sha256 and text fields"
                    )
                path = record["path"]
                digest = record["sha256"]
                text = record["text"]
                if not all(isinstance(value, str) for value in (path, digest, text)):
                    raise CheckError(f"{location}: path, sha256 and text must be strings")
                if not safe_path(path):
                    raise CheckError(f"{location}: unsafe path {path!r}")
                if not path.startswith(spec.prefix) or len(path) == len(spec.prefix):
                    raise CheckError(
                        f"{location}: path {path!r} does not belong under {spec.prefix!r}"
                    )
                if path in seen:
                    raise CheckError(f"{location}: duplicate path {path!r}")
                if previous_path is not None:
                    if path == previous_path:
                        raise CheckError(f"{location}: duplicate path {path!r}")
                    if path < previous_path:
                        raise CheckError(f"{location}: paths are not sorted at {path!r}")
                if HEX256.fullmatch(digest) is None:
                    raise CheckError(f"{location}: malformed payload sha256 {digest!r}")
                try:
                    payload = text.encode("utf-8")
                except UnicodeEncodeError as exc:
                    raise CheckError(f"{location}: text is not valid UTF-8: {exc}") from exc
                actual_payload_hash = sha256_bytes(payload)
                if actual_payload_hash != digest:
                    raise CheckError(
                        f"{location}: payload sha256 {actual_payload_hash}, record says {digest}"
                    )
                seen.add(path)
                records.append((path, payload, digest))
                previous_path = path
    except (OSError, EOFError, gzip.BadGzipFile) as exc:
        raise CheckError(f"{spec.filename}: invalid gzip stream: {exc}") from exc

    if len(records) != spec.count:
        raise CheckError(f"{spec.filename}: {len(records)} records, want {spec.count}")
    return records


def load_all(data_dir=DATA_DIR, specs=SPECS):
    """Verify archive hashes and every record; return validated payload bytes."""
    sums = read_sums(data_dir, specs)
    seen = set()
    archives = {}
    for spec in specs:
        archives[spec.name] = read_archive(
            data_dir, spec, sums[spec.filename], seen
        )
    total = sum(len(records) for records in archives.values())
    expected_total = sum(spec.count for spec in specs)
    if total != expected_total:
        raise CheckError(f"{total} total records, want {expected_total}")
    if specs == SPECS and total != TOTAL_COUNT:
        raise CheckError(f"{total} total records, want {TOTAL_COUNT}")
    return archives


def check():
    load_all()
    print(f"OCAML-DATA-CHECK-OK: {TOTAL_COUNT}")
    return 0


def extract(dest):
    archives = load_all()
    destination = Path(dest)
    if destination.exists():
        if not destination.is_dir():
            raise CheckError(f"extraction destination is not a directory: {destination}")
        if any(destination.iterdir()):
            raise CheckError(f"extraction destination is not empty: {destination}")
    else:
        destination.mkdir(parents=True)

    expected_paths = set()
    total = 0
    for spec in SPECS:
        for path, payload, digest in archives[spec.name]:
            target = destination.joinpath(*path.split("/"))
            target.parent.mkdir(parents=True, exist_ok=True)
            try:
                with target.open("xb") as stream:
                    stream.write(payload)
            except OSError as exc:
                raise CheckError(f"cannot extract {target}: {exc}") from exc
            extracted = target.read_bytes()
            if sha256_bytes(extracted) != digest or extracted != payload:
                raise CheckError(f"extracted payload hash mismatch: {path}")
            expected_paths.add(path)
            total += 1

    actual_paths = {
        path.relative_to(destination).as_posix()
        for path in destination.rglob("*") if path.is_file()
    }
    if actual_paths != expected_paths or total != TOTAL_COUNT:
        raise CheckError(
            f"extraction produced {len(actual_paths)} files and {total} records; "
            f"want {TOTAL_COUNT} identical paths"
        )
    print(f"OCAML-DATA-EXTRACT-OK: {total}")
    return 0


def write_test_archive(data_dir, spec, record, archive_digest=None):
    archive = data_dir / spec.filename
    with archive.open("wb") as raw:
        with gzip.GzipFile(
            filename="", mode="wb", fileobj=raw, compresslevel=9, mtime=0
        ) as stream:
            stream.write(
                (json.dumps(record, separators=(",", ":")) + "\n").encode("utf-8")
            )
    digest = archive_digest or sha256_bytes(archive.read_bytes())
    (data_dir / "SHA256SUMS").write_text(
        f"{digest}  {spec.filename}\n", encoding="utf-8"
    )


def self_test():
    """A control passes; planted payload/archive hashes and a path are rejected."""
    spec = ArchiveSpec("control", "control.jsonl.gz", "data/vellvm-ocaml/", 1)
    text = "control\n"
    control = {
        "path": "data/vellvm-ocaml/control.txt",
        "sha256": sha256_bytes(text.encode("utf-8")),
        "text": text,
    }
    with tempfile.TemporaryDirectory(prefix="ocaml-data-self-test-") as temporary:
        data_dir = Path(temporary)
        write_test_archive(data_dir, spec, control)
        load_all(data_dir, (spec,))

        bad_payload = dict(control, sha256="0" * 64)
        write_test_archive(data_dir, spec, bad_payload)
        try:
            load_all(data_dir, (spec,))
        except CheckError as exc:
            if "payload sha256" not in str(exc):
                raise
        else:
            raise CheckError("self-test: planted bad payload hash was accepted")

        write_test_archive(data_dir, spec, control, archive_digest="0" * 64)
        try:
            load_all(data_dir, (spec,))
        except CheckError as exc:
            if "archive sha256" not in str(exc):
                raise
        else:
            raise CheckError("self-test: planted bad archive hash was accepted")

        bad_path = dict(control, path="../escape")
        write_test_archive(data_dir, spec, bad_path)
        try:
            load_all(data_dir, (spec,))
        except CheckError as exc:
            if "unsafe path" not in str(exc):
                raise
        else:
            raise CheckError("self-test: planted unsafe path was accepted")
    print("OCAML-DATA-SELF-TEST-OK: control passed; bad hashes/path rejected")
    return check()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", nargs="?", choices=("extract",))
    parser.add_argument("--dest", help="empty destination directory for extract")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="verify both archives")
    modes.add_argument(
        "--self-test", action="store_true", help="run planted-failure tests, then verify"
    )
    args = parser.parse_args(argv)
    selected = int(args.command is not None) + int(args.check) + int(args.self_test)
    if selected != 1 or (args.command == "extract") != (args.dest is not None):
        parser.error("choose exactly one of --check, --self-test, or extract --dest DIR")
    try:
        if args.self_test:
            return self_test()
        if args.check:
            return check()
        return extract(args.dest)
    except (CheckError, OSError) as exc:
        print(f"OCAML-DATA-CHECK-FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
