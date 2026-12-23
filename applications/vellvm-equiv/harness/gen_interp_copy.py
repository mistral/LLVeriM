#!/usr/bin/env python3
"""Generate EquivHarness/Interp.lean from the pinned LLVM2Lean interpreter.

The interpreter root defines Lean's root ``main``. The harness needs to import the
same implementation without declaring another root ``main`` or adding declarations to
LLVM2Lean's namespace. This script copies the source and changes only its namespace,
entry-point, and citation-qualifier lines/tokens. It uses the checkout's path override
when present, and otherwise the Lake-pinned package (with the checkout as a fallback).

Regenerate:  python3 -I harness/gen_interp_copy.py
Check:       python3 -I harness/gen_interp_copy.py --check
Self-test:   python3 -I harness/gen_interp_copy.py --self-test
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PACKAGE = Path(__file__).resolve().parents[1]
CHECKOUT = PACKAGE.parent.parent
DST = PACKAGE / "EquivHarness" / "Interp.lean"
PIN = "llvm2lean-v0.4.1"

# Each key and value is a complete source line, without its line ending. Keeping the
# replacements line-based preserves every other byte of the source, including its
# original line endings.
REPLACEMENTS = {
    "namespace LLVM2Lean.Interp": "namespace EquivHarness.Interp",
    "end LLVM2Lean.Interp": "end EquivHarness.Interp",
    "open LLVM2Lean.Interp in": "open EquivHarness.Interp in",
    "def main (argv : List String) : IO UInt32 := do":
        "def EquivHarness.Interp.cliMain (argv : List String) : IO UInt32 := do",
}

# Construct the citation marker in two pieces so this generator's own text is not
# mistaken for a citation by the repository's textual citation gate. The expression
# is the same package-aware citation recognizer used by that gate.
MARKER = "docs" + ":"
CITATION = re.compile(
    r"(?:\b(?P<package>[A-Za-z_][\w-]*)(?:[ \t]+|[ \t]*\n[ \t]*(?:--|#+)?[ \t]*))?\b"
    + re.escape(MARKER)
)


def unqualified_citations(text: str) -> list[int]:
    """Line numbers of citation markers with no package qualifier."""
    return [
        text.count("\n", 0, match.start()) + 1
        for match in CITATION.finditer(text)
        if match.group("package") is None
    ]


def qualify_citations(source: str) -> tuple[str, int]:
    """Prefix each unqualified LLVM2Lean manual citation with its package name."""
    count = 0

    def qualify(match: re.Match[str]) -> str:
        nonlocal count
        if match.group("package") is not None:
            return match.group(0)
        count += 1
        return "llvm2lean " + MARKER

    transformed = CITATION.sub(qualify, source)
    remaining = unqualified_citations(transformed)
    if remaining:
        raise SystemExit(f"unqualified manual citations remain at lines {remaining}")
    return transformed, count


def _override_source() -> Path | None:
    """Return the llvm2lean path in package-overrides.json, if it names one."""
    override = PACKAGE / ".lake" / "package-overrides.json"
    try:
        data = json.loads(override.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return None
    for package in data.get("packages", []):
        if package.get("name") == "llvm2lean" and package.get("type") == "path":
            directory = package.get("dir")
            if isinstance(directory, str):
                path = Path(directory)
                if not path.is_absolute():
                    path = PACKAGE / path
                return path / "Interp.lean"
    return None


def source_candidates() -> list[Path]:
    """Possible sources, in priority order, without accessing the network."""
    local = CHECKOUT / "llvm2lean" / "Interp.lean"
    pinned_root = PACKAGE / ".lake" / "packages" / "llvm2lean"
    pinned = pinned_root / "Interp.lean"
    pinned_subdir = pinned_root / "llvm2lean" / "Interp.lean"
    override = _override_source()
    if override is not None:
        candidates = [override, pinned, pinned_subdir, local]
    else:
        # With no path override, the committed Lake package is authoritative. The
        # checkout fallback also lets the generator run before Lake has fetched it.
        # A requirement with `subDir = "llvm2lean"` keeps that directory below
        # Lake's package checkout; also accept a flat package copy.
        candidates = [pinned, pinned_subdir, local]
    # Preserve order while removing duplicate paths (which are common in a checkout).
    return list(dict.fromkeys(candidates))


def read_source() -> bytes:
    candidates = source_candidates()
    for candidate in candidates:
        if candidate.is_file():
            return candidate.read_bytes()
    readable = ", ".join(str(path) for path in candidates)
    raise SystemExit(f"LLVM2Lean Interp.lean not found; tried: {readable}")


def generate() -> str:
    raw = read_source()
    digest = hashlib.sha256(raw).hexdigest()
    source = raw.decode("utf-8")
    lines = source.splitlines(keepends=True)
    counts = {old: 0 for old in REPLACEMENTS}
    transformed: list[str] = []
    for line in lines:
        if line.endswith("\r\n"):
            body, ending = line[:-2], "\r\n"
        elif line.endswith(("\n", "\r")):
            body, ending = line[:-1], line[-1:]
        else:
            body, ending = line, ""
        if body in REPLACEMENTS:
            counts[body] += 1
            transformed.append(REPLACEMENTS[body] + ending)
        else:
            transformed.append(line)
    wrong = {old: count for old, count in counts.items() if count != 1}
    if wrong:
        details = ", ".join(f"{old!r}: {count}" for old, count in sorted(wrong.items()))
        raise SystemExit(f"expected exactly one of each transformation line ({details})")

    body, citation_count = qualify_citations("".join(transformed))
    header = (
        "/- SPDX-License-Identifier: Apache-2.0\n"
        "LLVM2Lean interpreter copy; see THIRD-PARTY.md and ../../LICENSE. -/\n"
        "-- GENERATED by harness/gen_interp_copy.py; do not edit.\n"
        f"-- Source: llvm2lean/Interp.lean at {PIN}.\n"
        f"-- Source SHA-256: {digest}.\n"
        "-- Transformations; no other content is changed:\n"
        "--   namespace/end LLVM2Lean.Interp -> namespace/end EquivHarness.Interp\n"
        "--   open LLVM2Lean.Interp in -> open EquivHarness.Interp in\n"
        "--   root def main -> def EquivHarness.Interp.cliMain\n"
        "--   citation marker `docs` + `:` -> `llvm2lean docs` + `:`\n"
        f"--   ({citation_count} LLVM2Lean manual citations qualified).\n"
        "-- Regenerate: python3 -I harness/gen_interp_copy.py\n"
    )
    result = header + body
    remaining = unqualified_citations(result)
    if remaining:
        raise SystemExit(f"generated header/body has unqualified citations at lines {remaining}")
    return result


def self_test() -> int:
    """Exercise both Lake layouts, the control, citation refusal, and override priority."""
    raw = read_source()
    expected = generate().encode("utf-8")
    script = Path(__file__).resolve().read_bytes()

    def require(condition: bool, message: str) -> None:
        if not condition:
            raise SystemExit(f"self-test: {message}")

    for layout in ("flat", "subdir"):
        with tempfile.TemporaryDirectory(prefix="gen-interp-copy-") as temporary:
            package = Path(temporary) / "applications" / "vellvm-equiv"
            harness = package / "harness"
            harness.mkdir(parents=True)
            (harness / "gen_interp_copy.py").write_bytes(script)
            pinned = package / ".lake" / "packages" / "llvm2lean"
            relative = "Interp.lean" if layout == "flat" else "llvm2lean/Interp.lean"
            source = pinned / relative
            source.parent.mkdir(parents=True)
            source.write_bytes(raw)

            def run(*args: str) -> subprocess.CompletedProcess[str]:
                return subprocess.run(
                    [sys.executable, "-I", "harness/gen_interp_copy.py", *args],
                    cwd=package,
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    check=False,
                )

            made = run()
            require(
                made.returncode == 0, f"{layout} generation failed: {made.stderr.strip()}"
            )
            generated = package / "EquivHarness" / "Interp.lean"
            require(generated.read_bytes() == expected, f"{layout} generated different bytes")
            control = run("--check")
            require(
                control.returncode == 0, f"{layout} control failed: {control.stderr.strip()}"
            )

            planted_text = f'\n-- planted ({MARKER} fidelity, "llubi as the reference oracle")\n'
            with generated.open("ab") as out:
                out.write(planted_text.encode("utf-8"))
            planted = run("--check")
            require(planted.returncode == 1, f"{layout} planted citation was accepted")
            require(
                "unqualified manual citations at lines" in planted.stderr
                and "stale" not in planted.stderr,
                f"{layout} citation refusal was masked: {planted.stderr.strip()}",
            )

            override_raw = raw + b"\n"
            override = package / "override" / "Interp.lean"
            override.parent.mkdir()
            override.write_bytes(override_raw)
            (package / ".lake" / "package-overrides.json").write_text(
                json.dumps(
                    {
                        "schemaVersion": "1.3.0",
                        "packages": [
                            {"type": "path", "name": "llvm2lean", "dir": "override"}
                        ],
                    }
                ),
                encoding="utf-8",
            )
            overridden = run()
            require(
                overridden.returncode == 0, f"{layout} override failed: {overridden.stderr.strip()}"
            )
            digest = hashlib.sha256(override_raw).hexdigest()
            require(
                f"-- Source SHA-256: {digest}.".encode() in generated.read_bytes(),
                f"{layout} pinned source took precedence over the override",
            )

    print("self-test: ok (flat/subDir controls; planted citations refused; override precedence)")
    return 0


def main(argv: list[str]) -> int:
    if argv not in ([], ["--check"], ["--self-test"]):
        print("usage: gen_interp_copy.py [--check | --self-test]", file=sys.stderr)
        return 2
    if argv == ["--self-test"]:
        return self_test()
    if argv == ["--check"]:
        if not DST.is_file():
            print(f"{DST} is stale: run python3 -I harness/gen_interp_copy.py", file=sys.stderr)
            return 1
        existing = DST.read_bytes()
        try:
            existing_text = existing.decode("utf-8")
        except UnicodeDecodeError:
            existing_text = ""
        # Refuse a citation in the existing file before regeneration can hide it
        # behind the more general stale-byte comparison.
        remaining = unqualified_citations(existing_text)
        if remaining:
            print(f"unqualified manual citations at lines {remaining}", file=sys.stderr)
            return 1
        if existing != generate().encode("utf-8"):
            print(f"{DST} is stale: run python3 -I harness/gen_interp_copy.py", file=sys.stderr)
            return 1
        return 0
    text = generate()
    DST.parent.mkdir(parents=True, exist_ok=True)
    DST.write_bytes(text.encode("utf-8"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
