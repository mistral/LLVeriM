"""Stub of every Python script that scripts/check.sh runs, for its fault cases in
scripts/difftest/faults.sh (copied to each script's path in a stub package). `--self-test` passes unless FAIL_SELFTEST
names the script; `expect.py build` writes new expectations; every other run passes. Python 3
stdlib only."""

import os
import sys

name = os.path.basename(sys.argv[0])
if "--self-test" in sys.argv:
    bad = os.environ.get("FAIL_SELFTEST", "") == name
    print(f"stub self-test {name}: {'FAILED' if bad else 'ok'}")
    sys.exit(1 if bad else 0)
if name == "oracle.py":
    print('{"stub": "oracle"}')
elif name == "expect.py" and sys.argv[1:2] == ["build"]:
    with open(sys.argv[sys.argv.index("-o") + 1], "w", encoding="utf-8") as fh:
        fh.write("# stub expectations (new)\nnew\n")
print(f"stub {name}: ok")
