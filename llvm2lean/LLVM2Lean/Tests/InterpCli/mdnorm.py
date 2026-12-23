#!/usr/bin/env python3
"""Normalise `opt -S` text so that two modules compare equal exactly when they have the same code
and the same metadata contents, whatever the numbering of the metadata (`emit.sh`, check 4).

    python3 -I LLVM2Lean/Tests/InterpCli/mdnorm.py [--strip] < opt-output.ll > normalised

* `--strip` first removes, textually, what `Frontend.strip` removes (the source side of check 4):
  the attachments `, !k !N` of the kinds `tbaa`, `tbaa.struct`, `alias.scope`, `noalias`,
  `llvm.access.group`; the named metadata `!llvm.errno.tbaa`; and the elements of numbered
  tuples that are `llvm.loop.parallel_accesses` properties. It is an independent implementation
  of the same contract, so check 4 compares Lean's `strip` with it.
* Then every numbered metadata node gets the number of its first reference in a depth-first walk
  from the code lines, in order, then the named metadata, in order; references are renamed, and
  the definitions are printed in that order. A node no line reaches is dropped (`opt -S` keeps
  none anyway; after `--strip` the TBAA type nodes become such nodes).

Reads `opt -S` output only: every metadata node is numbered (AsmWriter prints no inline tuple),
one definition per line, and a string never contains `"` (it is escaped `\\22`), so text between
quotes is skipped when looking for references. Python 3 stdlib only.
"""

import re
import sys

STRIPPED = r"tbaa|tbaa\.struct|alias\.scope|noalias|llvm\.access\.group"
ATTACH = re.compile(r", !(?:" + STRIPPED + r") !\d+")
REF = re.compile(r"!(\d+)")
NUMBERED = re.compile(r"^!(\d+) = (.*)$")
NAMED = re.compile(r"^!([-a-zA-Z$._\\][-a-zA-Z$._0-9\\]*) = (.*)$")


def outside_strings(text, fn):
    """Apply `fn` to the parts of `text` outside double quotes."""
    parts = text.split('"')
    return '"'.join(fn(p) if i % 2 == 0 else p for i, p in enumerate(parts))


def refs(text):
    """The numbered references of `text`, in order, outside strings."""
    found = []
    outside_strings(text, lambda p: found.extend(int(m) for m in REF.findall(p)) or p)
    return found


def tuple_elements(body):
    """`(prefix, elements)` of a tuple body `[distinct ]!{a, b}`, or `None`."""
    m = re.match(r"^((?:distinct )?!\{)(.*)\}$", body)
    if not m:
        return None
    elems, depth, cur, quoted = [], 0, "", False
    for ch in m.group(2):
        if ch == '"':
            quoted = not quoted
        elif not quoted and ch in "({[<":
            depth += 1
        elif not quoted and ch in ")}]>":
            depth -= 1
        if ch == "," and depth == 0 and not quoted:
            elems.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        elems.append(cur.strip())
    return m.group(1), elems


def strip(code, named, nodes):
    """Remove what `Frontend.strip` removes (module docstring)."""
    code = [outside_strings(line, lambda p: ATTACH.sub("", p)) for line in code]
    named = [(n, b) for n, b in named if n != "llvm.errno.tbaa"]

    def parallel(elem):
        m = re.fullmatch(r"!(\d+)", elem)
        body = nodes.get(int(m.group(1)), "") if m else ""
        return body.startswith('!{!"llvm.loop.parallel_accesses"')

    for n, body in list(nodes.items()):
        t = tuple_elements(body)
        if t and any(parallel(e) for e in t[1]):
            nodes[n] = t[0] + ", ".join(e for e in t[1] if not parallel(e)) + "}"
    return code, named, nodes


def main():
    do_strip = "--strip" in sys.argv[1:]
    sys.setrecursionlimit(1000000)
    code, named, nodes = [], [], {}
    for line in sys.stdin.read().splitlines():
        m = NUMBERED.match(line)
        if m:
            nodes[int(m.group(1))] = m.group(2)
            continue
        m = NAMED.match(line)
        if m:
            named.append((m.group(1), m.group(2)))
            continue
        if line.strip():
            code.append(line)
    if do_strip:
        code, named, nodes = strip(code, named, nodes)
    order = {}

    def visit(n):
        if n in order:
            return
        order[n] = len(order)
        for r in refs(nodes.get(n, "")):
            visit(r)

    for text in code + [b for _, b in named]:
        for r in refs(text):
            visit(r)

    def rename(text):
        return outside_strings(text, lambda p: REF.sub(lambda m: "!" + str(order[int(m.group(1))]), p))

    out = [rename(line) for line in code]
    out += ["!%s = %s" % (n, rename(b)) for n, b in named]
    out += ["!%d = %s" % (order[n], rename(nodes.get(n, "<undefined>")))
            for n in sorted(order, key=order.get)]
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
