#!/usr/bin/env python3
"""Validate the differential-test corpus manifest and optionally resolve its inputs.

Run from any directory:
  python3 -I applications/vellvm-equiv/harness/check_corpus.py --manifest-only
  python3 -I applications/vellvm-equiv/harness/check_corpus.py --self-test
  python3 -I applications/vellvm-equiv/harness/check_corpus.py

The default mode lists every input that is not a file and exits 1. One coherent LLVM2Lean
source root is selected by its lakefile.toml and Interp.lean identity markers: a configured local
path override is exclusive, otherwise the first valid flat pinned, nested pinned, or adjacent
checkout root wins. Every LLVM2Lean input uses that selected root without per-input fallback.
Package third-party inputs are resolved relative to this package. Only the Python standard library
is used.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys
import tempfile

EXPECTED_COUNT = 2998
EXPECTED_SHA256 = "826340dc93ffa269f6d2eb65ddeb79c0d13134d40c2dfeaf3bbdffd427238c2a"
MANIFEST = Path(__file__).resolve().with_name("corpus.txt")
PACKAGE = Path(__file__).resolve().parent.parent


def path_problem(path):
    """Return why a manifest path is unsafe or unsupported, or None."""
    if not path:
        return "empty path"
    if path.startswith("/") or "\\" in path or "\0" in path:
        return "must be a relative POSIX path"
    parts = path.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return "empty, current-directory, and parent-directory components are forbidden"
    if not (path.startswith("llvm2lean/") or path.startswith("third_party/")):
        return "must start with llvm2lean/ or third_party/"
    return None


def validate_manifest(payload, expected_hash=EXPECTED_SHA256):
    """Return all manifest violations; the hash covers the exact input bytes."""
    errors = []
    actual_hash = hashlib.sha256(payload).hexdigest()
    if not payload.endswith(b"\n"):
        errors.append("newline: exactly one final newline is required")
    try:
        text = payload.decode("utf-8")
    except UnicodeDecodeError as exc:
        return errors + [f"utf8: {exc}"]

    lines = text[:-1].split("\n") if text.endswith("\n") else text.split("\n")
    if len(lines) != EXPECTED_COUNT:
        errors.append(f"count: expected {EXPECTED_COUNT}, got {len(lines)}")
    if len(set(lines)) != len(lines):
        errors.append("unique: paths must be unique")
    if lines != sorted(lines):
        errors.append("sort: paths must be in ascending order")
    for path in lines:
        problem = path_problem(path)
        if problem is not None:
            errors.append(f"path: {path!r}: {problem}")
    if actual_hash != expected_hash:
        errors.append(f"sha256: expected {expected_hash}, got {actual_hash}")
    return errors


def _valid_source_root(path):
    """Return whether path has both identity markers of an LLVM2Lean source root."""
    return (
        path.is_dir()
        and (path / "lakefile.toml").is_file()
        and (path / "Interp.lean").is_file()
    )


def _llvm2lean_override(package):
    """Return the configured local LLVM2Lean directory, or None."""
    override_file = package / ".lake" / "package-overrides.json"
    if override_file.is_file():
        with override_file.open(encoding="utf-8") as stream:
            override = json.load(stream)
        entries = override.get("packages", [])
        if not isinstance(entries, list):
            raise ValueError("package overrides: packages must be a list")
        for entry in entries:
            if not isinstance(entry, dict) or entry.get("name") != "llvm2lean":
                continue
            if entry.get("type") == "path":
                directory = entry.get("dir")
                if not isinstance(directory, str) or not directory:
                    raise ValueError("package overrides: llvm2lean path has no directory")
                return (package / directory).resolve()
    return None


def _checkout_root(package):
    """Return the adjacent checkout's LLVM2Lean source directory."""
    return (package / ".." / ".." / "llvm2lean").resolve()


def llvm2lean_root(package):
    """Select exactly one coherent LLVM2Lean source root for this invocation.

    A configured override is exclusive and must be valid. Otherwise the first flat, nested, or
    adjacent-checkout candidate with both source identity markers wins. Input existence never
    participates in selection.
    """
    override = _llvm2lean_override(package)
    if override is not None:
        if not _valid_source_root(override):
            raise ValueError(
                "configured LLVM2Lean override is not a valid source root; "
                f"need lakefile.toml and Interp.lean: {override}"
            )
        return override

    pinned = package / ".lake" / "packages" / "llvm2lean"
    candidates = [pinned, pinned / "llvm2lean", _checkout_root(package)]
    for candidate in candidates:
        if _valid_source_root(candidate):
            return candidate
    listing = ", ".join(str(candidate) for candidate in candidates)
    raise ValueError(
        "no valid LLVM2Lean source root; need lakefile.toml and Interp.lean; "
        f"candidates: {listing}"
    )


def resolve_input(package, llvm2lean_root, path):
    """Map one logical path strictly under the supplied root, without fallback."""
    problem = path_problem(path)
    if problem is not None:
        raise ValueError(f"invalid manifest path {path!r}: {problem}")
    if path.startswith("llvm2lean/"):
        return llvm2lean_root / path[len("llvm2lean/"):]
    return package / path


def missing_inputs(package, paths, llvm2lean_root):
    """Report every input absent from the one supplied LLVM2Lean root or the package."""
    return [
        path for path in paths
        if not resolve_input(package, llvm2lean_root, path).is_file()
    ]


def resolver_self_test():
    """Exercise coherent source selection, strict resolution, and refusal controls."""
    llvm_path = "llvm2lean/corpus/ret1.ll"
    third_party_path = "third_party/vellvm/tests/ret1.ll"
    failures = []
    completed = []
    with tempfile.TemporaryDirectory() as directory:
        base = Path(directory)

        def layout(name):
            package = base / name / "applications" / "vellvm-equiv"
            package.mkdir(parents=True)
            return package

        def pinned(package):
            return package / ".lake" / "packages" / "llvm2lean"

        def checkout(package):
            return (package / ".." / ".." / "llvm2lean").resolve()

        def valid(root):
            root.mkdir(parents=True, exist_ok=True)
            (root / "lakefile.toml").write_text("fixture\n", encoding="utf-8")
            (root / "Interp.lean").write_text("fixture\n", encoding="utf-8")
            return root

        def put(root, relative, content):
            target = root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
            return target

        def write_override(package, directory):
            target = package / ".lake" / "package-overrides.json"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(json.dumps({"packages": [
                {"type": "path", "name": "llvm2lean", "dir": directory},
            ]}), encoding="utf-8")

        def selection_error(package):
            try:
                llvm2lean_root(package)
            except ValueError as exc:
                return str(exc)
            return None

        def check(name, condition, detail):
            completed.append(name)
            if not condition:
                failures.append(f"{name}: {detail}")

        try:
            package = layout("flat-precedence")
            flat = valid(pinned(package))
            valid(pinned(package) / "llvm2lean")
            valid(checkout(package))
            selected = llvm2lean_root(package)
            check("first valid flat root wins", selected == flat,
                  f"selected {selected}, want {flat}")

            package = layout("invalid-flat-valid-nested")
            flat = pinned(package)
            flat.mkdir(parents=True)
            (flat / "lakefile.toml").write_text("parent\n", encoding="utf-8")
            nested = valid(flat / "llvm2lean")
            put(nested, "corpus/ret1.ll", "nested")
            selected = llvm2lean_root(package)
            resolved = resolve_input(package, selected, llvm_path)
            check("invalid flat parent selects valid nested package",
                  selected == nested and resolved.is_file(),
                  f"selected {selected}, resolved {resolved}; want {nested}")

            package = layout("checkout-fallback")
            adjacent = valid(checkout(package))
            put(adjacent, "corpus/ret1.ll", "checkout")
            selected = llvm2lean_root(package)
            resolved = resolve_input(package, selected, llvm_path)
            check("valid adjacent checkout is the final candidate",
                  selected == adjacent and resolved.is_file(),
                  f"selected {selected}, resolved {resolved}; want {adjacent}")

            package = layout("override-precedence")
            override = valid(package.parent.parent / "override-source")
            valid(pinned(package))
            valid(pinned(package) / "llvm2lean")
            valid(checkout(package))
            write_override(package, "../../override-source")
            selected = llvm2lean_root(package)
            check("valid override is exclusive and wins",
                  selected == override.resolve(),
                  f"selected {selected}, want {override.resolve()}")

            package = layout("missing-override")
            override = package.parent.parent / "missing-override"
            valid(pinned(package))
            write_override(package, "../../missing-override")
            message = selection_error(package)
            check("missing override root is refused without fallback",
                  message is not None and str(override.resolve()) in message,
                  f"error {message!r}; valid flat fallback was not allowed")

            package = layout("override-missing-input")
            override = valid(package.parent.parent / "override-source")
            flat = valid(pinned(package))
            put(flat, "corpus/ret1.ll", "flat")
            write_override(package, "../../override-source")
            selected = llvm2lean_root(package)
            strict = resolve_input(package, selected, llvm_path)
            missing = missing_inputs(package, [llvm_path], selected)
            check("valid override with missing input never falls back",
                  selected == override.resolve()
                  and strict == override.resolve() / "corpus/ret1.ll"
                  and not strict.is_file() and missing == [llvm_path],
                  f"selected {selected}, strict {strict}, missing {missing}")

            package = layout("split-layout")
            flat = valid(pinned(package))
            nested = valid(pinned(package) / "llvm2lean")
            put(flat, "corpus/shared.ll", "flat")
            put(nested, "corpus/shared.ll", "nested")
            nested_only = "llvm2lean/corpus/nested-only.ll"
            put(nested, "corpus/nested-only.ll", "nested")
            selected = llvm2lean_root(package)
            shared = resolve_input(package, selected, "llvm2lean/corpus/shared.ll")
            strict = resolve_input(package, selected, nested_only)
            missing = missing_inputs(package, [nested_only], selected)
            check("split layout never mixes roots",
                  selected == flat and shared.read_text(encoding="utf-8") == "flat"
                  and strict == flat / "corpus/nested-only.ll" and not strict.is_file()
                  and missing == [nested_only],
                  f"selected {selected}, shared {shared}, strict {strict}, missing {missing}")

            package = layout("no-valid-root")
            flat = pinned(package)
            nested = flat / "llvm2lean"
            adjacent = checkout(package)
            flat.mkdir(parents=True)
            nested.mkdir()
            adjacent.mkdir()
            (flat / "lakefile.toml").write_text("parent\n", encoding="utf-8")
            (nested / "Interp.lean").write_text("incomplete\n", encoding="utf-8")
            message = selection_error(package)
            check("no valid root refuses and lists every candidate",
                  message is not None
                  and all(str(candidate) in message for candidate in (flat, nested, adjacent))
                  and "lakefile.toml" in message and "Interp.lean" in message,
                  f"error {message!r}")

            package = layout("planted-missing")
            flat = valid(pinned(package))
            selected = llvm2lean_root(package)
            strict = resolve_input(package, selected, llvm_path)
            missing = missing_inputs(package, [llvm_path], selected)
            check("planted missing input is refused",
                  strict == flat / "corpus/ret1.ll" and not strict.is_file()
                  and missing == [llvm_path],
                  f"strict {strict}, missing {missing}")

            package = layout("third-party-control")
            selected = valid(pinned(package))
            third_party = put(package, third_party_path, "third-party")
            resolved = resolve_input(package, selected, third_party_path)
            check("third-party resolution remains package-relative",
                  resolved == third_party and resolved.is_file(),
                  f"resolved {resolved}, want {third_party}")

            package = layout("logical-path-validation")
            selected = valid(pinned(package))
            path_errors = []
            for candidate in ("../escape.ll", "/absolute.ll", "other/file.ll"):
                try:
                    resolve_input(package, selected, candidate)
                except ValueError as exc:
                    path_errors.append(str(exc))
            check("unsafe or unsupported logical paths are refused",
                  len(path_errors) == 3,
                  f"only {len(path_errors)} of 3 invalid paths were refused")
        except (OSError, ValueError) as exc:
            failures.append(f"resolver self-test raised {type(exc).__name__}: {exc}")

    for failure in failures:
        print(f"CORPUS-RESOLVER-SELF-TEST-ERROR: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"CORPUS-RESOLVER-SELF-TEST-OK: {len(completed)}")
    return 0


def self_test(payload):
    """Accept the control and reject isolated hash, count, and path violations."""
    lines = payload.decode("utf-8").splitlines()

    def encode(rows):
        return ("\n".join(rows) + "\n").encode("utf-8")

    hash_bad = payload.replace(b".ll\n", b".lm\n", 1)
    count_bad = encode(lines[:-1])
    duplicate = lines.copy()
    duplicate[1] = duplicate[0]
    duplicate_bad = encode(duplicate)
    unsorted = lines.copy()
    unsorted[0], unsorted[1] = unsorted[1], unsorted[0]
    unsorted_bad = encode(unsorted)
    unsafe = lines.copy()
    unsafe[0] = "../escape.ll"
    unsafe_bad = encode(unsafe)

    cases = [
        ("control", payload, EXPECTED_SHA256, set()),
        ("planted hash failure", hash_bad, EXPECTED_SHA256, {"sha256"}),
        ("planted count failure", count_bad, hashlib.sha256(count_bad).hexdigest(), {"count"}),
        ("planted duplicate", duplicate_bad, hashlib.sha256(duplicate_bad).hexdigest(), {"unique"}),
        ("planted unsorted paths", unsorted_bad, hashlib.sha256(unsorted_bad).hexdigest(), {"sort"}),
        ("planted unsafe path", unsafe_bad, hashlib.sha256(unsafe_bad).hexdigest(), {"path"}),
    ]
    failures = []
    for name, candidate, expected_hash, wanted in cases:
        errors = validate_manifest(candidate, expected_hash)
        got = {error.split(":", 1)[0] for error in errors}
        if got != wanted:
            failures.append(f"{name}: got {sorted(got)}, want {sorted(wanted)}; {errors}")
    for failure in failures:
        print(f"CORPUS-SELF-TEST-ERROR: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"CORPUS-SELF-TEST-OK: {len(cases)}")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--manifest-only", action="store_true", help="check only the manifest")
    mode.add_argument("--self-test", action="store_true", help="run planted-failure self-tests")
    args = parser.parse_args(argv)

    try:
        payload = MANIFEST.read_bytes()
    except OSError as exc:
        print(f"CORPUS-ERROR: cannot read {MANIFEST.name}: {exc}", file=sys.stderr)
        return 1
    if args.self_test:
        manifest_result = self_test(payload)
        resolver_result = resolver_self_test()
        return int(bool(manifest_result or resolver_result))

    errors = validate_manifest(payload)
    if errors:
        for error in errors:
            print(f"CORPUS-MANIFEST-ERROR: {error}", file=sys.stderr)
        return 1
    paths = payload.decode("utf-8").splitlines()
    if args.manifest_only:
        print(f"CORPUS-MANIFEST-OK: {len(paths)}")
        return 0

    try:
        selected_root = llvm2lean_root(PACKAGE)
    except (OSError, ValueError) as exc:
        print(f"CORPUS-ERROR: cannot select LLVM2Lean source: {exc}", file=sys.stderr)
        return 1
    print(f"CORPUS-LLVM2LEAN-ROOT: {selected_root}", file=sys.stderr)
    missing = missing_inputs(PACKAGE, paths, selected_root)
    for path in missing:
        print(f"MISSING: {path}", file=sys.stderr)
    if missing:
        print(f"CORPUS-MISSING: {len(missing)}", file=sys.stderr)
        return 1
    print(f"CORPUS-OK: {len(paths)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
