#!/usr/bin/env python3
"""Wrap an LLVM function in a llubi-friendly `main` (docs: fidelity, "A main that exposes poison").

Usage:
    python3 -I harness.py FILE.ll FUNC ARG... [-o OUT.ll] [--rename-main] [--verify]

Emits FILE.ll plus:

    define i32 @main() {
      %r = call iN @FUNC(iN ARG, ...)
      %f = freeze iN %r
      printf("%lld\\n", ext(%f))     ; N <= 64: sext (zext for i1)
                                    ; N > 64: "0x" + 64-bit hex chunks, high first
      %z = xor iN %r, %r            ; 0, or poison exactly when %r is poison
      ret i32 trunc/zext(%z)        ; llubi reports "poison return value"
    }

Printing `%r` itself would be UB in llubi (poison argument to a library call), and
`--verbose` is about 500x slower, hence the freeze/xor pair. ARG is a decimal or 0x
integer (reduced mod 2^N), `poison` or `undef`. Only integer parameters and integer
or void return types are supported. Python 3 stdlib only.
"""

import argparse
import re
import shutil
import subprocess
import sys

RE_INT_TY = re.compile(r"^i(\d+)$")


def split_params(s: str) -> list[str]:
    """Split a parameter list on top-level commas (attributes may contain parens)."""
    out, depth = [], 0
    cur: list[str] = []
    for ch in s:
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        out.append("".join(cur).strip())
    return out


def find_signature(src: str, func: str) -> tuple[str, list[str]]:
    """Return (return type, [param types]) of `define ... @func(...)`."""
    name = re.escape(func)
    m = re.search(r'^define\b([^\n]*?)@(?:%s|"%s")\s*\(' % (name, name), src, re.M)
    if not m:
        sys.exit("harness.py: no definition of @%s" % func)
    i, depth = m.end(), 1
    while depth:
        depth += {"(": 1, ")": -1}.get(src[i], 0)
        i += 1
    params = split_params(src[m.end() : i - 1])
    if params and params[-1] == "...":
        sys.exit("harness.py: variadic @%s is not supported" % func)
    head = m.group(1).split()
    ret = next((t for t in reversed(head) if RE_INT_TY.match(t) or t == "void"), None)
    if ret is None:
        sys.exit(
            "harness.py: @%s must return an integer or void (got %r)"
            % (func, m.group(1).strip())
        )
    tys = [p.split()[0] for p in params]
    for t in tys:
        if not RE_INT_TY.match(t):
            sys.exit(
                "harness.py: parameter type %s of @%s is not an integer" % (t, func)
            )
    return ret, tys


def operand(ty: str, arg: str) -> str:
    m = RE_INT_TY.match(ty)
    assert m, f"parameter type {ty} is not an integer (find_signature checks this)"
    n = int(m.group(1))
    if arg in ("poison", "undef"):
        return arg
    try:
        v = int(arg, 0)
    except ValueError:
        sys.exit("harness.py: bad argument %r (want an integer, poison or undef)" % arg)
    v &= (1 << n) - 1
    if n == 1:
        return "true" if v else "false"
    return str(v - (1 << n) if v >> (n - 1) else v)


def harness(src: str, func: str, args: list[str], rename_main: bool) -> str:
    if re.search(r"^define\b[^\n]*@main\s*\(", src, re.M):
        if not rename_main:
            sys.exit("harness.py: module already defines @main (use --rename-main)")
        if func == "main":
            func = "__orig_main"
        src = re.sub(r"@main(?![\w.$-])", "@__orig_main", src)
    ret, tys = find_signature(src, func)
    if len(args) != len(tys):
        sys.exit(
            "harness.py: @%s takes %d arguments, %d given" % (func, len(tys), len(args))
        )
    call_args = ", ".join(
        "%s %s" % (t, operand(t, a)) for t, a in zip(tys, args, strict=True)
    )
    callee = "@%s" % func if re.match(r"^[A-Za-z_$.][\w$.]*$", func) else '@"%s"' % func

    lines = []
    if not re.search(r"^(declare|define)\b[^\n]*@printf\s*\(", src, re.M):
        lines.append("declare i32 @printf(ptr, ...)")
    lines.append("define i32 @main() {")
    if ret == "void":
        lines += ["  call void %s(%s)" % (callee, call_args), "  ret i32 0", "}"]
    else:
        n = int(ret[1:])
        lines.append("  %%r = call %s %s(%s)" % (ret, callee, call_args))
        lines.append("  %%f = freeze %s %%r" % ret)
        if n <= 64:
            fmt = "%lld\\0A\\00"
            if n == 64:
                lines.append("  %p = add i64 %f, 0")
            else:
                lines.append(
                    "  %%p = %s %s %%f to i64" % ("zext" if n == 1 else "sext", ret)
                )
            lines.append(
                "  %c = call i32 (ptr, ...) @printf(ptr @__harness_fmt, i64 %p)"
            )
        else:
            k = (n + 63) // 64
            fmt = "0x" + "%016llx" * k + "\\0A\\00"
            w = 64 * k
            wide = "i%d" % w
            if w > n:
                lines.append("  %%fw = zext %s %%f to %s" % (ret, wide))
            else:
                lines.append("  %%fw = add %s %%f, 0" % wide)
            chunk_args = []
            for j in reversed(range(k)):
                lines.append("  %%s%d = lshr %s %%fw, %d" % (j, wide, 64 * j))
                lines.append("  %%c%d = trunc %s %%s%d to i64" % (j, wide, j))
                chunk_args.append("i64 %%c%d" % j)
            lines.append(
                "  %%c = call i32 (ptr, ...) @printf(ptr @__harness_fmt, %s)"
                % ", ".join(chunk_args)
            )
        lines.append("  %%z = xor %s %%r, %%r" % ret)
        if n == 32:
            lines.append("  ret i32 %z")
        else:
            lines.append(
                "  %%t = %s %s %%z to i32" % ("trunc" if n > 32 else "zext", ret)
            )
            lines.append("  ret i32 %t")
        lines.append("}")
        fmt_len = len(re.sub(r"\\[0-9A-Fa-f]{2}", "x", fmt))
        lines.insert(
            0,
            '@__harness_fmt = private unnamed_addr constant [%d x i8] c"%s"'
            % (fmt_len, fmt),
        )
    return (
        src.rstrip("\n")
        + "\n\n; --- harness.py: main calls @%s(%s) ---\n" % (func, ", ".join(args))
        + "\n".join(lines)
        + "\n"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Emit a .ll whose main calls FUNC on integer arguments."
    )
    ap.add_argument("file", metavar="FILE.ll")
    ap.add_argument("func", metavar="FUNC")
    ap.add_argument("args", nargs="*", metavar="ARG")
    ap.add_argument("-o", "--output", default="-")
    ap.add_argument(
        "--rename-main",
        action="store_true",
        help="rename an existing @main to @__orig_main instead of failing",
    )
    ap.add_argument(
        "--verify", action="store_true", help="check the result with llvm-as"
    )
    opts = ap.parse_args(argv)

    with open(opts.file, encoding="utf-8") as fh:
        src = fh.read()
    out = harness(src, opts.func.lstrip("@"), opts.args, opts.rename_main)
    if opts.verify:
        llvm_as = shutil.which("llvm-as") or "/opt/homebrew/opt/llvm/bin/llvm-as"
        p = subprocess.run(
            [llvm_as, "-o", "/dev/null", "-"], input=out.encode(), capture_output=True
        )
        if p.returncode:
            sys.stderr.write(p.stderr.decode(errors="replace"))
            return 1
    if opts.output == "-":
        sys.stdout.write(out)
    else:
        with open(opts.output, "w", encoding="utf-8") as fh:
            fh.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
