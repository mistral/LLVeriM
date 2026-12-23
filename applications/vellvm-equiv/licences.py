#!/usr/bin/env python3
"""The licence check of vellvm-equiv: every licence text is in place, and every ported file says
its licence.

  python3 -I licences.py [DIR]      DIR is the vellvm-equiv folder (default: this file's directory)
  python3 -I licences.py --self-test

The Vellvm libraries of this folder translate Rocq developments file by file, and each translated
file keeps its source's licence (THIRD-PARTY.md). Two checks, each a list of problems:

- The licence texts: every `LICENSES/...` file that THIRD-PARTY.md names exists, every file under
  LICENSES/ is named and has a sha256 row there, and every sha256 is the file's.
- The notices: every `.lean` file under a ported library's folder (NOTICES: the folder and the
  SPDX identifier its source's licence gives) starts with `/- SPDX-License-Identifier: ID`, ID that
  identifier, and its notice names a licence text that exists. VellvmDriver/, original to this
  package, is under the repository's licence and has no notice.

It exits 1 if a check finds a problem, so the folder cannot ship without a licence text or a
notice. Needs only python3.
"""
import hashlib
import os
import re
import shutil
import sys
import tempfile

NOTICES = [
    ("Vellvm/Numeric/", "LGPL-2.1-or-later"),
    ("Vellvm/", "MIT"),
    ("ITree/", "MIT"),
    ("Corelib/", "LGPL-2.1-only"),
    ("Stdlib/", "LGPL-2.1-only"),
    ("Flocq/", "LGPL-3.0-or-later"),
    ("ExtLib/", "BSD-2-Clause"),
    ("Coinductive/", "Apache-2.0"),
]
SPDX = re.compile(r"\A/- SPDX-License-Identifier: (\S+)")


def licence_texts(folder):
    """THIRD-PARTY.md against LICENSES/: a list of problems."""
    problems = []
    tp = os.path.join(folder, "THIRD-PARTY.md")
    if not os.path.isfile(tp):
        return ["THIRD-PARTY.md is missing"]
    with open(tp, encoding="utf-8") as f:
        text = f.read()
    named = set(re.findall(r"`(LICENSES/[^`]+)`", text))
    for rel in sorted(named):
        if not os.path.isfile(os.path.join(folder, rel)):
            problems.append(f"{rel}: named in THIRD-PARTY.md, not a file")
    ldir = os.path.join(folder, "LICENSES")
    on_disk = {"LICENSES/" + n for n in os.listdir(ldir)} if os.path.isdir(ldir) else set()
    for rel in sorted(on_disk - named):
        problems.append(f"{rel}: not named in THIRD-PARTY.md")
    sums = dict(re.findall(r"^\| `(LICENSES/[^`]+)` \|.*\| `([0-9a-f]{64})` \|$", text, re.M))
    for rel in sorted(on_disk):
        if rel not in sums:
            problems.append(f"{rel}: no sha256 row in THIRD-PARTY.md")
    for rel, want in sorted(sums.items()):
        p = os.path.join(folder, rel)
        if os.path.isfile(p):
            with open(p, "rb") as f:
                got = hashlib.sha256(f.read()).hexdigest()
            if got != want:
                problems.append(f"{rel}: sha256 {got[:16]}, THIRD-PARTY.md says {want[:16]}")
    return problems


def notices(folder):
    """The SPDX notice of every ported file: a list of problems."""
    problems = []
    for dirpath, _, files in os.walk(folder):
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            rel = os.path.relpath(path, folder).replace(os.sep, "/")
            want = next((lic for pre, lic in NOTICES if rel.startswith(pre)), None)
            if want is None:
                continue
            with open(path, encoding="utf-8") as f:
                head = f.read(2000)
            m = SPDX.match(head)
            if not m:
                problems.append(f"{rel}: no SPDX notice at the top (want {want})")
                continue
            if m.group(1) != want:
                problems.append(f"{rel}: SPDX {m.group(1)}, want {want}")
            notice = head[: head.find("-/") + 2]
            for text in re.findall(r"(?:LICENSES/[\w.-]+|Coinductive/LICENSE)", notice):
                if not os.path.isfile(os.path.join(folder, text)):
                    problems.append(f"{rel}: its notice names {text}, not a file")
    return problems


def check(folder, out=sys.stdout):
    problems = [f"LICENCE   {p}" for p in licence_texts(folder)]
    problems += [f"NOTICE    {p}" for p in notices(folder)]
    for p in problems:
        print(p, file=out)
    print(f"licences: {folder}: {'PASS' if not problems else f'FAIL ({len(problems)} problems)'}",
          file=out)
    return not problems


def self_test():
    """Planted problems are found, and a clean copy passes."""
    here = os.path.dirname(os.path.abspath(__file__))
    failures = []
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copy(os.path.join(here, "THIRD-PARTY.md"), tmp)
        shutil.copytree(os.path.join(here, "LICENSES"), os.path.join(tmp, "LICENSES"))
        os.makedirs(os.path.join(tmp, "Flocq"))
        ok_file = os.path.join(tmp, "Flocq", "A.lean")
        with open(ok_file, "w") as f:
            f.write("/- SPDX-License-Identifier: LGPL-3.0-or-later\n(LICENSES/LGPL-3.0.txt) -/\n")
        os.makedirs(os.path.join(tmp, "VellvmDriver"))
        with open(os.path.join(tmp, "VellvmDriver", "B.lean"), "w") as f:
            f.write("def b := 1\n")
        cases = []
        cases.append(("a clean copy passes", lambda: None, True))

        def no_notice():
            with open(ok_file, "w") as f:
                f.write("def a := 1\n")
        cases.append(("a ported file without a notice", no_notice, False))

        def wrong_id():
            with open(ok_file, "w") as f:
                f.write("/- SPDX-License-Identifier: MIT\n(LICENSES/LGPL-3.0.txt) -/\n")
        cases.append(("a notice with another licence", wrong_id, False))

        def wrong_text():
            with open(ok_file, "w") as f:
                f.write("/- SPDX-License-Identifier: LGPL-3.0-or-later\n(LICENSES/LGPL-9.txt) -/\n")
        cases.append(("a notice naming a missing licence text", wrong_text, False))

        def changed_text():
            with open(os.path.join(tmp, "LICENSES", "LGPL-3.0.txt"), "ab") as f:
                f.write(b"\n")
        cases.append(("a changed licence text", changed_text, False))

        def unnamed_text():
            with open(os.path.join(tmp, "LICENSES", "Extra.txt"), "w") as f:
                f.write("x\n")
        cases.append(("a licence text THIRD-PARTY.md does not name", unnamed_text, False))

        for name, plant, want in cases:
            snapshot = os.path.join(tmp + "-snap")
            shutil.copytree(tmp, snapshot)
            plant()
            got = check(tmp, out=open(os.devnull, "w"))
            if got != want:
                failures.append(name)
            shutil.rmtree(tmp)
            shutil.copytree(snapshot, tmp)
            shutil.rmtree(snapshot)
    for name in failures:
        print(f"self-test FAILED: {name}")
    print(f"licences self-test: {'ok' if not failures else 'FAILED'} ({len(cases)} cases)")
    return not failures


def main(argv):
    if argv[1:2] == ["--self-test"]:
        return 0 if self_test() else 1
    folder = argv[1] if len(argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    return 0 if check(folder) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
