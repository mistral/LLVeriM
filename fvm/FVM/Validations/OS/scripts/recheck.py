"""Recheck the OS library's x86-64 constants and kernel readings against Linux's source at a tag.

Two checks, each printed one line per item, `ok` or `FAIL`, with an exit status of 1 on a failure:

* **Constants.** Every constant of `FVM/Libraries/OS/Linux/X86_64.lean` against the kernel's
  definition: the system-call numbers (`SystemCall`, and its table `all`) against
  `arch/x86/entry/syscalls/syscall_64.tbl`; the error numbers (`ErrorNumber`, and `all`, which
  must hold every error number of the generic headers but the aliases) and `MAX_ERRNO`; the clock
  ids, `lseek`'s origins, `getrandom`'s flags, `AT_FDCWD`, `AT_EMPTY_PATH` and the file-type bits
  against their headers; the layouts `stat` and `timespec` against the records' definitions,
  their offsets computed with x86-64's natural alignment; `MAX_RW_COUNT` against its definition
  and x86-64's 4096-byte pages.
* **Readings.** Each reading's anchors (`READINGS`): a line of the cited code that the reading
  rests on, which must still be in its file, whitespace aside. An anchor is the hash of its line
  (`line_hash`), with the line's place at the pin beside it, so that the script holds no line of
  the kernel's code. A missing anchor means that the code changed: read the reading's cited code
  again at the new tag, and update the reading, its anchor and the manual's row together (docs:
  operating system, "Kernel readings").

The kernel's files come from `--src DIR`, a Linux source tree checked out at the tag, or else
from kernel.org's stable tree at `--tag` (network, 30 s per file). The library's file is read from
this checkout.

Usage, from FVM's folder, `fvm/`:

    python3 -I FVM/Validations/OS/scripts/recheck.py [--tag v6.18.66]
        [--src DIR] [ROW ...]
    python3 -I FVM/Validations/OS/scripts/recheck.py --self-test

ROW limits the readings checked (`K03 K09`); the constants are always checked. `--self-test`
runs the parsers on fixtures, offline, and parses the library's file.
"""

import hashlib
import re
import sys
import urllib.request
from pathlib import Path

PIN = "v6.18.66"
URL = "https://git.kernel.org/pub/scm/linux/kernel/git/stable/linux.git/plain/{path}?h={tag}"
LEAN = Path(__file__).resolve().parents[4] / "FVM/Libraries/OS/Linux/X86_64.lean"

# The headers of each group of named values: Lean namespace, kernel file.
HEADERS = {
    "Clock": "include/uapi/linux/time.h",
    "Seek": "include/uapi/linux/fs.h",
    "GetRandom": "include/uapi/linux/random.h",
    "At": "include/uapi/linux/fcntl.h",
    "FileType": "include/uapi/linux/stat.h",
}
ERRNO_FILES = ["include/uapi/asm-generic/errno-base.h", "include/uapi/asm-generic/errno.h"]
TABLE = "arch/x86/entry/syscalls/syscall_64.tbl"
STAT = "arch/x86/include/uapi/asm/stat.h"
TIMESPEC = "include/uapi/linux/time_types.h"

# The `line_hash` of the line of `include/linux/fs.h` that defines `MAX_RW_COUNT`.
MAX_RW_LINE = "1a92eae0f1dd37e4"

# Each reading's anchors: (row, file, the `line_hash` of a line of the code the reading rests on),
# the line's place at the pin beside it. The hashes stand for the lines so that this file holds
# none of the kernel's code; a new anchor's hash is `line_hash` of the line, read at the tag.
READINGS = [
    ("K01", "fs/open.c", "7fe1184a4b27362d"),  # :1580
    ("K01", "fs/open.c", "2141426269b63d76"),  # :1596
    ("K03", "fs/read_write.c", "34940a4bcacb9e44"),  # :562, :676
    ("K03", "fs/read_write.c", "1fffa3a8d160ef49"),  # :458
    ("K03", "fs/read_write.c", "e4a29ad4c8735672"),  # :569, :683, :1333
    ("K03", "include/linux/fs.h", MAX_RW_LINE),  # :2922
    ("K04", "fs/read_write.c", "598b9d93dc9cf607"),  # :389
    ("K04", "fs/read_write.c", "ab109db9e5a6d635"),  # :403
    ("K09", "kernel/time/posix-timers.c", "ccf41abcaa907fa2"),  # :1147
    ("K09", "kernel/time/posix-timers.c", "8a8c057d5bc780ea"),  # :1529
    ("K09", "kernel/time/posix-timers.c", "ff548265d588fd12"),  # :1540
    ("K10", "drivers/char/random.c", "21f8a3ea17499811"),  # :1390
    ("K10", "drivers/char/random.c", "db87f875a42eea60"),  # :1307
    ("K11", "kernel/exit.c", "930463d902a5de0f"),  # :1137
    ("K11", "kernel/exit.c", "42c979412e8f8272"),  # :1093
    ("K14", "fs/stat.c", "5abf43efec7a1567"),  # :554
    ("K14", "fs/stat.c", "e162deb32920f5ad"),  # :487
    ("K15", "kernel/sys.c", "e905adbdb956be6a"),  # :999
    ("K15", "kernel/sys.c", "37d570978705ff02"),  # :994
    ("K15", "kernel/sys.c", "73edd06546f5d023"),  # :1005
    ("K15", "kernel/sys.c", "586e6f538b5808b1"),  # :1021
    ("K16", "kernel/exit.c", "0abfa504f2a1bb4d"),  # :1114
    ("K16", "kernel/exit.c", "26cf435b7f0cac6c"),  # :1121
]

# Sizes of the kernel's scalar types on x86-64, for the layouts.
SIZES = {"__kernel_ulong_t": 8, "__kernel_long_t": 8, "__kernel_time64_t": 8, "long long": 8,
         "unsigned long": 8, "long": 8, "unsigned int": 4, "int": 4, "unsigned short": 2}


def norm(s: str) -> str:
    return " ".join(s.split())


def line_hash(line: str) -> str:
    """A line's anchor: the first 16 hex digits of the SHA-256 of the line, whitespace collapsed."""
    return hashlib.sha256(norm(line).encode()).hexdigest()[:16]


def lines_with(text: str, digest: str) -> list[int]:
    """The numbers of the lines of `text` whose `line_hash` is `digest`."""
    return [i + 1 for i, ln in enumerate(text.splitlines()) if line_hash(ln) == digest]


def num(s: str) -> int:
    """A Lean or kernel numeral: decimal, 0x, 0o, or a kernel octal with a leading 0."""
    s = s.strip().rstrip("UuLl")
    neg = s.startswith("-")
    s = s.lstrip("-")
    if s.startswith(("0x", "0X")):
        v = int(s, 16)
    elif s.startswith("0o"):
        v = int(s[2:], 8)
    elif len(s) > 1 and s.startswith("0"):
        v = int(s, 8)
    else:
        v = int(s)
    return -v if neg else v


# ---- The library's file ----

def lean_constants(text: str) -> tuple[dict[str, int], dict[str, list[tuple[str, int]]],
                                       dict[str, tuple[int, list[tuple[str, int, int]]]]]:
    """The defs `Ns.NAME := numeral`, the tables `Ns.all`, and the layouts, of the Lean file."""
    defs: dict[str, int] = {}
    tables: dict[str, list[tuple[str, int]]] = {}
    layouts: dict[str, tuple[int, list[tuple[str, int, int]]]] = {}
    ns: list[str] = []
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if m := re.match(r"namespace (\S+)$", line):
            ns.append(m[1])
        elif re.match(r"end \S+$", line) and ns:
            ns.pop()
        inner = ".".join(ns[1:])
        q = f"{inner}.{{}}" if inner else "{}"
        if m := re.match(r"def (\w+) : (?:Nat|Int) := (-?[0-9a-fA-Fxo]+)\s*$", line):
            defs[q.format(m[1])] = num(m[2])
        elif m := re.match(r"def (all|\w+) : (List \(String × Nat\)|Layout)", line):
            block = []
            for nxt in lines[i + 1:]:
                if not nxt.strip() or nxt.startswith(("/--", "def ", "end ")):
                    break
                block.append(nxt)
            body = " ".join(block)
            if m[2] == "Layout":
                size = int(re.search(r"size := (\d+)", body)[1])
                fields = [(n, int(o), int(s)) for n, o, s in
                          re.findall(r'⟨"(\w+)", (\d+), (\d+)⟩', body)]
                layouts[m[1]] = (size, fields)
            else:
                entries = []
                for name, v in re.findall(r'\("(\w+)", (\w+)\)', body):
                    entries.append((name, num(v) if v[0].isdigit() else defs[q.format(v)]))
                tables[q.format(m[1])] = entries
    return defs, tables, layouts


# ---- The kernel's files ----

def syscall_table(text: str) -> dict[str, int]:
    """name -> number for the 64-bit ABI's rows (`common` and `64`)."""
    out = {}
    for line in text.splitlines():
        f = line.split()
        if len(f) >= 3 and f[0].isdigit() and f[1] in ("common", "64"):
            out[f[2]] = int(f[0])
    return out


def defines(text: str) -> dict[str, int]:
    """`#define NAME value` with a numeral, or with the name of an earlier define."""
    out: dict[str, int] = {}
    for m in re.finditer(r"^#define\s+(\w+)\s+(\(?-?\w+\)?)", text, re.M):
        v = m[2].strip("()")
        try:
            out[m[1]] = num(v)
        except ValueError:
            if v in out:
                out[m[1]] = out[v]
    return out


def errno_names(texts: list[str]) -> tuple[dict[str, int], set[str]]:
    """The error numbers by name, and the aliases (a define whose value is another name)."""
    allv: dict[str, int] = {}
    aliases = set()
    for t in texts:
        for m in re.finditer(r"^#define\s+(E\w+)\s+(\w+)", t, re.M):
            if m[2].isdigit():
                allv[m[1]] = int(m[2])
            else:
                aliases.add(m[1])
    return allv, aliases


def struct_layout(text: str, name: str, after: str | None = None) -> tuple[int, list]:
    """The fields of `struct name { ... };` (the first after the line `after`, if given), with
    offsets by natural alignment."""
    start = text.index(after) if after else 0
    body = text[text.index(f"struct {name} {{", start):]
    body = body[body.index("{") + 1:body.index("};")]
    fields, off, align = [], 0, 1
    for line in body.splitlines():
        line = re.sub(r"/\*.*?\*/", "", line).strip()
        if not line.endswith(";"):
            continue
        m = re.match(r"(.+?)\s+(\w+)(?:\[(\d+)\])?;$", line)
        ty, fname, count = norm(m[1]), m[2], int(m[3] or 1)
        size = SIZES[ty]
        off = (off + size - 1) // size * size
        fields.append((fname, off, size * count))
        off += size * count
        align = max(align, size)
    return (off + align - 1) // align * align, fields


# ---- Checks ----

class Report:
    def __init__(self) -> None:
        self.failed = 0

    def check(self, ok: bool, what: str) -> None:
        print(("ok    " if ok else "FAIL  ") + what)
        self.failed += not ok


def check_constants(get, lean_text: str, r: Report) -> None:
    defs, tables, layouts = lean_constants(lean_text)
    table = syscall_table(get(TABLE))
    for name, nr in tables["SystemCall.all"]:
        r.check(table.get(name) == nr == defs.get(f"SystemCall.{name}"),
                f"system call {name} = {nr} ({TABLE}: {table.get(name)})")
    errs, aliases = errno_names([get(f) for f in ERRNO_FILES])
    lean_errs = dict(tables["ErrorNumber.all"])
    r.check(lean_errs == {k: v for k, v in errs.items() if k not in aliases},
            f"ErrorNumber.all: {len(lean_errs)} numbers, the headers' {len(errs)} without the "
            f"aliases {sorted(aliases)}")
    for q, v in defs.items():
        ns, _, name = q.rpartition(".")
        if ns == "ErrorNumber" and name != "MAX_ERRNO":
            r.check(errs.get(name) == v, f"{q} = {v}")
    max_errno = defines(get("include/linux/err.h")).get("MAX_ERRNO")
    r.check(max_errno == defs["ErrorNumber.MAX_ERRNO"], f"MAX_ERRNO = {max_errno}")
    for ns, path in HEADERS.items():
        kernel = defines(get(path))
        for q, v in defs.items():
            if q.startswith(ns + "."):
                name = q.split(".", 1)[1]
                r.check(kernel.get(name) == v, f"{q} = {v} ({path}: {kernel.get(name)})")
    for lean_name, (path, struct, after) in {
            "stat": (STAT, "stat", "#else /* __i386__ */"),
            "timespec": (TIMESPEC, "__kernel_timespec", None)}.items():
        kernel = struct_layout(get(path), struct, after)
        r.check(kernel == layouts[lean_name], f"layout {lean_name}: {kernel[0]} bytes, "
                f"{len(kernel[1])} fields ({path})")
    # MAX_RW_COUNT is the largest int with the page bits cleared, on x86-64's 4096-byte pages.
    defined = bool(lines_with(get("include/linux/fs.h"), MAX_RW_LINE))
    four_k = "select HAVE_PAGE_SIZE_4KB" in get("arch/x86/Kconfig")
    rw = (2**31 - 1) & ~(4096 - 1)
    r.check(defined and four_k and defs["MAX_RW_COUNT"] == rw, f"MAX_RW_COUNT = {rw:#x}")


def check_readings(get, rows: list[str], r: Report) -> None:
    for row, path, anchor in READINGS:
        if rows and row not in rows:
            continue
        lines = lines_with(get(path), anchor)
        r.check(bool(lines), f"{row} {path}:{','.join(map(str, lines)) or '?'}: line {anchor}")


def fetcher(tag: str, src: str | None):
    cache: dict[str, str] = {}

    def get(path: str) -> str:
        if path not in cache:
            if src:
                cache[path] = (Path(src) / path).read_text(errors="replace")
            else:
                # kernel.org refuses urllib's default User-Agent with 403.
                req = urllib.request.Request(URL.format(path=path, tag=tag),
                                             headers={"User-Agent": "fvm-os-recheck"})
                with urllib.request.urlopen(req, timeout=30) as f:
                    cache[path] = f.read().decode(errors="replace")
        return cache[path]
    return get


# ---- Self-test ----

# Made-up files in the shape of the kernel's, none of their lines the kernel's own.
FIXTURES = {
    TABLE: "0\tcommon\talpha\t\tsys_alpha\n13\t64\tbeta\tsys_beta\n"
           "512\tx32\tbeta\tcompat_sys_beta\n",
    ERRNO_FILES[0]: "#define\tEFIRST\t\t 1\t/* a comment */\n#define\tESECOND\t\t11\n",
    ERRNO_FILES[1]: "#define\tEALIAS\tESECOND\t/* another name */\n",
    STAT: "struct stat {\n\tunsigned short st_dev;\n};\n#else /* __i386__ */\n\nstruct stat {\n"
          "\t__kernel_ulong_t\tst_dev;\n\tunsigned int\t\tst_mode;\n\tunsigned int\t\t__pad0;\n"
          "\t__kernel_long_t\t\t__unused[3];\n};\n",
    "include/uapi/linux/time.h": "#define LIMIT\t\t\t16\n#define SAME\t\t\tLIMIT\n",
    "include/uapi/linux/stat.h": "#define MASK  00170000\n",
}

LEAN_FIXTURE = """namespace FVM.OS.Linux.X86_64
namespace SystemCall
def read : Nat := 0
def all : List (String × Nat) :=
  [("read", read)]

end SystemCall
namespace FileType
def S_IFMT : Nat := 0o170000
end FileType
def stat : Layout where
  size := 32
  fields := [⟨"st_dev", 0, 8⟩, ⟨"st_mode", 8, 4⟩, ⟨"__pad0", 12, 4⟩,
    ⟨"__unused", 16, 24⟩]

def MAX_RW_COUNT : Nat := 0x7ffff000
end FVM.OS.Linux.X86_64
"""


def self_test() -> None:
    assert num("00170000") == 0o170000 and num("0x1000") == 4096 and num("-100") == -100
    assert num("0o170000") == 0o170000 and num("4095") == 4095
    assert syscall_table(FIXTURES[TABLE]) == {"alpha": 0, "beta": 13}
    errs, aliases = errno_names([FIXTURES[f] for f in ERRNO_FILES])
    assert errs == {"EFIRST": 1, "ESECOND": 11} and aliases == {"EALIAS"}
    assert defines(FIXTURES["include/uapi/linux/time.h"]) == {"LIMIT": 16, "SAME": 16}
    assert defines(FIXTURES["include/uapi/linux/stat.h"]) == {"MASK": 0o170000}
    size, fields = struct_layout(FIXTURES[STAT], "stat", "#else /* __i386__ */")
    assert size == 40, size
    assert fields == [("st_dev", 0, 8), ("st_mode", 8, 4), ("__pad0", 12, 4),
                      ("__unused", 16, 24)], fields
    defs, tables, layouts = lean_constants(LEAN_FIXTURE)
    assert defs == {"SystemCall.read": 0, "FileType.S_IFMT": 0o170000,
                    "MAX_RW_COUNT": 0x7ffff000}, defs
    assert tables == {"SystemCall.all": [("read", 0)]}, tables
    # The fixture's Lean layout is 32 bytes where the header's is 40: the comparison sees it.
    assert layouts["stat"] != (size, fields) and layouts["stat"][1] == fields
    # A reading's anchor found, whitespace aside, and one missing.
    r = Report()
    get = {"a.c": "\tvalue =  example(x);\n"}.__getitem__
    saved = READINGS[:]
    READINGS[:] = [("K00", "a.c", line_hash("value = example(x);")),
                   ("K00", "a.c", line_hash("gone();"))]
    try:
        check_readings(get, [], r)
    finally:
        READINGS[:] = saved
    assert r.failed == 1
    # The library's own file parses whole.
    defs, tables, layouts = lean_constants(LEAN.read_text())
    assert len(tables["SystemCall.all"]) == 13 and len(tables["ErrorNumber.all"]) == 131
    assert set(layouts) == {"stat", "timespec"} and layouts["stat"][0] == 144
    assert defs["ErrorNumber.EBADF"] == 9 and defs["At.AT_FDCWD"] == -100
    assert all(r[0] in {"K01", "K03", "K04", "K09", "K10", "K11", "K14", "K15", "K16"}
               for r in READINGS)
    print("recheck.py: self-test passed")


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        self_test()
        return 0
    tag, src, rows = PIN, None, []
    it = iter(argv)
    for a in it:
        if a == "--tag":
            tag = next(it)
        elif a == "--src":
            src = next(it)
        else:
            rows.append(a)
    get = fetcher(tag, src)
    r = Report()
    print(f"Linux {tag}" + (f" from {src}" if src else " from kernel.org"))
    check_constants(get, LEAN.read_text(), r)
    check_readings(get, rows, r)
    print(f"{r.failed} failed" if r.failed else "all passed")
    return 1 if r.failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
