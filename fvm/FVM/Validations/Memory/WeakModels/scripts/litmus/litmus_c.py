"""C11 litmus tests: a parser, and a thread interpreter that enumerates the values reads return.

Used by `c11_to_lean.py`. The fragment is the one of herd7's and Dat3M's C litmus format:

* a header `C <name>`, optional generator lines (diy7's quoted cycle and `Key=Value` lines);
* an initial state `{ [x] = 0; y = 1; atomic_int z = 2; }` (missing locations start at 0);
* threads `P<k> (atomic_int* x, int* y, ...) { ... }`: declarations and assignments of registers,
  `if`/`else`, blocks, `atomic_load[_explicit]`, `atomic_store[_explicit]`,
  `atomic_fetch_{add,sub,and,or,xor}[_explicit]`, `atomic_exchange[_explicit]`,
  `atomic_compare_exchange_{strong,weak}[_explicit]`, `atomic_thread_fence`, and plain
  (non-atomic) accesses `*x`;
* a final condition `exists`, `~exists` or `forall`, over `t:r = v` and `x = v`.

What the library cannot express, or the translator does not handle, raises `Skip(reason)`.

The accesses mirror Dat3M's front end (`VisitorLitmusC.java`, `compilation/VisitorC11.java` at
the pinned revision; Dat3M is under the MIT licence, `fvm/LICENSES/Dat3M-MIT.txt`), so that the
library and the tool judge the same events:
* `*x` is a non-atomic access whatever the pointer's type;
* a compare-exchange is a plain load of `*expected`, then an atomic read of the location; on
  success an update, on failure a plain store of the value read to `*expected`. A failed
  compare-exchange reads with the load part of the *success* order (Dat3M ignores the failure
  order; C11 uses it): `failure_order_differs` records the tests where the two disagree. A weak
  compare-exchange is strong (Dat3M has no spurious failure on its C11 target);
* the operand of a store or an update is evaluated before the access; operands evaluate left to
  right;
* a relaxed fence has no event.
"""

import re
from dataclasses import dataclass, field


class Skip(Exception):
    """the test is outside the translated fragment; the message is the reason"""


# ---------------------------------------------------------------------------------------------
# Lexing

_TOKEN = re.compile(
    r"\s+|(?P<num>0x[0-9a-fA-F]+|\d+)|(?P<id>[A-Za-z_][A-Za-z_0-9]*)|"
    r"(?P<op>/\\|\\/|==|!=|<=|>=|&&|\|\||<<|>>|->|[-+*/%&|^!~<>=(){}\[\];,:.?])"
)


def _strip_comments(text: str) -> str:
    text = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", " ", text)


def _tokens(text: str) -> list[str]:
    out, pos = [], 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise Skip(f"lexing: unexpected {text[pos:pos + 10]!r}")
        pos = m.end()
        if m.lastgroup:
            out.append(m.group(m.lastgroup))
    return out


class _Toks:
    def __init__(self, toks: list[str]) -> None:
        self.t, self.i = toks, 0

    def peek(self, k: int = 0) -> str | None:
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def next(self) -> str:
        if self.i >= len(self.t):
            raise Skip("parsing: unexpected end")
        self.i += 1
        return self.t[self.i - 1]

    def eat(self, tok: str) -> bool:
        if self.peek() == tok:
            self.i += 1
            return True
        return False

    def want(self, tok: str) -> None:
        got = self.next()
        if got != tok:
            raise Skip(f"parsing: expected {tok!r}, got {got!r}")


# ---------------------------------------------------------------------------------------------
# Abstract syntax

_TYPE_WORDS = {"int", "atomic_int", "volatile", "const", "unsigned", "signed", "long", "short",
               "char", "bool", "_Bool", "intptr_t", "uintptr_t", "atomic_long", "_Atomic",
               "int32_t", "int64_t", "uint32_t", "uint64_t", "atomic_bool"}

_ORDERS = {"memory_order_relaxed": "rlx", "memory_order_consume": "con",
           "memory_order_acquire": "acq", "memory_order_release": "rel",
           "memory_order_acq_rel": "ar", "memory_order_seq_cst": "sc"}

_FETCH = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "and": lambda a, b: a & b,
          "or": lambda a, b: a | b, "xor": lambda a, b: a ^ b}

_BIN = {
    "+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
    "&": lambda a, b: a & b, "|": lambda a, b: a | b, "^": lambda a, b: a ^ b,
    "==": lambda a, b: int(a == b), "!=": lambda a, b: int(a != b),
    "<": lambda a, b: int(a < b), ">": lambda a, b: int(a > b),
    "<=": lambda a, b: int(a <= b), ">=": lambda a, b: int(a >= b),
    "<<": lambda a, b: a << b, ">>": lambda a, b: a >> b,
}
_PREC = [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"],
         ["+", "-"], ["*", "/", "%"]]


@dataclass
class Thread:
    tid: int
    params: list[str]
    body: list


@dataclass
class Test:
    name: str
    init: dict[str, int]
    nonatomic: set[str]
    locs: list[str]
    threads: list[Thread]
    kind: str  # exists, ~exists, forall
    cond: tuple
    notes: set[str] = field(default_factory=set)


def _parse_expr(ts: _Toks, level: int = 0) -> tuple:
    if level == len(_PREC):
        return _parse_unary(ts)
    lhs = _parse_expr(ts, level + 1)
    while ts.peek() in _PREC[level]:
        op = ts.next()
        rhs = _parse_expr(ts, level + 1)
        lhs = ("bin", op, lhs, rhs)
    return lhs


def _parse_unary(ts: _Toks) -> tuple:
    tok = ts.peek()
    if tok in ("!", "-", "~"):
        ts.next()
        return ("un", tok, _parse_unary(ts))
    if tok == "*":
        ts.next()
        return ("deref", _parse_unary(ts))
    if tok == "&":
        ts.next()
        return ("addr", _parse_unary(ts))
    if tok == "(":
        # a cast `(int) e`, or a parenthesised expression
        if ts.peek(1) in _TYPE_WORDS:
            ts.next()
            while ts.peek() != ")":
                ts.next()
            ts.next()
            return _parse_unary(ts)
        ts.next()
        e = _parse_expr(ts)
        ts.want(")")
        return e
    tok = ts.next()
    if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", tok):
        return ("num", int(tok, 0))
    if tok in ("true", "false"):
        return ("num", int(tok == "true"))
    if not re.fullmatch(r"[A-Za-z_]\w*", tok):
        raise Skip(f"parsing: unexpected {tok!r} in an expression")
    if ts.eat("("):
        args = []
        if not ts.eat(")"):
            while True:
                args.append(_parse_expr(ts))
                if ts.eat(")"):
                    break
                ts.want(",")
        return ("call", tok, args)
    return ("var", tok)


def _parse_block(ts: _Toks) -> list:
    ts.want("{")
    out = []
    while not ts.eat("}"):
        out.append(_parse_stmt(ts))
    return out


def _parse_stmt(ts: _Toks) -> tuple:
    tok = ts.peek()
    if tok == "{":
        return ("block", _parse_block(ts))
    if tok == ";":
        ts.next()
        return ("block", [])
    if tok == "if":
        ts.next()
        ts.want("(")
        c = _parse_expr(ts)
        ts.want(")")
        th = _parse_stmt(ts)
        el = _parse_stmt(ts) if ts.eat("else") else ("block", [])
        return ("if", c, th, el)
    if tok in ("while", "for", "do", "goto", "return", "switch"):
        raise Skip(f"loop or jump ({tok})")
    if tok in _TYPE_WORDS:
        while ts.peek() in _TYPE_WORDS:
            ts.next()
        if ts.peek() == "*":
            raise Skip("local pointer variable")
        name = ts.next()
        e = _parse_expr(ts) if ts.eat("=") else None
        ts.want(";")
        return ("decl", name, e)
    if tok == "*":
        lhs = _parse_unary(ts)
        ts.want("=")
        e = _parse_expr(ts)
        ts.want(";")
        return ("store_na", lhs, e)
    if re.fullmatch(r"[A-Za-z_]\w*", tok or "") and ts.peek(1) == "=":
        name = ts.next()
        ts.next()
        e = _parse_expr(ts)
        ts.want(";")
        return ("assign", name, e)
    e = _parse_expr(ts)
    ts.want(";")
    return ("expr", e)


def _parse_cond(ts: _Toks, level: int = 0) -> tuple:
    if level == 0:
        lhs = _parse_cond(ts, 1)
        while ts.peek() in ("\\/", "||"):
            ts.next()
            lhs = ("or", lhs, _parse_cond(ts, 1))
        return lhs
    if level == 1:
        lhs = _parse_cond(ts, 2)
        while ts.peek() in ("/\\", "&&"):
            ts.next()
            lhs = ("and", lhs, _parse_cond(ts, 2))
        return lhs
    tok = ts.peek()
    if tok in ("~", "!", "not"):
        ts.next()
        return ("not", _parse_cond(ts, 2))
    if tok == "(":
        ts.next()
        c = _parse_cond(ts)
        ts.want(")")
        return c
    if tok in ("true", "false"):
        ts.next()
        return ("const", tok == "true")
    # an atom: `t:r op v`, `x op v`, `[x] op v`, `*x op v`
    if tok == "[":
        ts.next()
        lhs = ("mem", ts.next())
        ts.want("]")
    elif tok == "*":
        ts.next()
        lhs = ("mem", ts.next())
    elif re.fullmatch(r"\d+", tok or "") and ts.peek(1) == ":":
        t = int(ts.next())
        ts.next()
        lhs = ("reg", t, ts.next())
    else:
        lhs = ("mem", ts.next())
    op = ts.next()
    if op not in ("=", "==", "!="):
        raise Skip(f"condition operator {op!r}")
    neg = ts.eat("-")
    v = ts.next()
    if not re.fullmatch(r"0x[0-9a-fA-F]+|\d+", v):
        raise Skip(f"condition value {v!r}")
    val = -int(v, 0) if neg else int(v, 0)
    atom = ("eq", lhs, val)
    return ("not", atom) if op == "!=" else atom


def parse(text: str) -> Test:
    """the test in `text`, or `Skip`"""
    text = _strip_comments(text)
    lines = text.split("\n")
    while lines and not lines[0].strip():
        lines.pop(0)
    head = lines[0].split()
    if not head or head[0] != "C":
        raise Skip(f"not a C litmus test ({head[0] if head else 'empty'})")
    name = head[1] if len(head) > 1 else "?"
    rest = "\n".join(lines[1:])
    # generator lines before the initial state: a quoted string, `Key=Value` lines
    brace = rest.find("{")
    if brace < 0:
        raise Skip("parsing: no initial state")
    ts = _Toks(_tokens(rest[brace:]))
    test = Test(name, {}, set(), [], [], "exists", ("const", True))
    _parse_init(ts, test)
    while ts.peek() and re.fullmatch(r"P\d+", ts.peek()):
        tid = int(ts.next()[1:])
        ts.want("(")
        params: list[str] = []
        while not ts.eat(")"):
            words = []
            while ts.peek() not in (",", ")"):
                words.append(ts.next())
            ts.eat(",")
            if not words or words.count("*") != 1 or words[-2] != "*":
                raise Skip(f"thread parameter {' '.join(words)!r}")
            pname = words[-1]
            params.append(pname)
            if pname not in test.locs:
                test.locs.append(pname)
            if not any("atomic" in w or w == "_Atomic" for w in words[:-2]):
                test.nonatomic.add(pname)
        test.threads.append(Thread(tid, params, _parse_block(ts)))
    if [t.tid for t in test.threads] != list(range(len(test.threads))):
        raise Skip("threads not numbered P0, P1, ...")
    kw = ts.next() if ts.peek() else None
    if kw == "locations":
        ts.want("[")
        while not ts.eat("]"):
            ts.next()
        kw = ts.next() if ts.peek() else None
    if kw == "filter":
        raise Skip("filter clause")
    if kw == "~":
        ts.want("exists")
        test.kind = "~exists"
    elif kw in ("exists", "forall"):
        test.kind = kw
    else:
        raise Skip(f"final condition keyword {kw!r}")
    test.cond = _parse_cond(ts)
    if ts.peek() is not None:
        raise Skip(f"parsing: trailing {ts.peek()!r}")
    for x in test.locs:
        test.init.setdefault(x, 0)
    return test


def _parse_init(ts: _Toks, test: Test) -> None:
    ts.want("{")
    while not ts.eat("}"):
        if ts.eat(";"):
            continue
        words = []
        while ts.peek() not in (";", "}"):
            words.append(ts.next())
        ts.eat(";")
        if "&" in words or "*" in words:
            raise Skip("pointer in the initial state")
        if len(words) >= 3 and words[1] == ":":
            raise Skip("register in the initial state")
        if "=" in words:
            lhs, rhs = words[:words.index("=")], words[words.index("=") + 1:]
        else:
            lhs, rhs = words, ["0"]
        lhs = [w for w in lhs if w not in _TYPE_WORDS and w not in ("[", "]")]
        neg = rhs[:1] == ["-"]
        rhs = rhs[1:] if neg else rhs
        if len(lhs) != 1 or len(rhs) != 1 or not re.fullmatch(r"0x[0-9a-fA-F]+|\d+", rhs[0]):
            raise Skip(f"initial state item {' '.join(words)!r}")
        if neg and int(rhs[0], 0) != 0:
            raise Skip("negative initial value")
        x = lhs[0]
        test.init[x] = int(rhs[0], 0)
        if x not in test.locs:
            test.locs.append(x)


# ---------------------------------------------------------------------------------------------
# Writes that depend on values read

_READ_CALL = re.compile(r"atomic_(load|exchange|fetch_\w+|compare_exchange_\w+)(_explicit)?")
_WRITE_CALL = re.compile(r"atomic_(store|exchange|fetch_\w+|compare_exchange_\w+)(_explicit)?")


def _uses_read(e: tuple, params: list[str]) -> bool:
    """`e` mentions a register or reads memory"""
    tag = e[0]
    if tag == "num" or tag == "addr":
        return False
    if tag == "var":
        return e[1] not in params and e[1] not in _ORDERS
    if tag == "un":
        return _uses_read(e[2], params)
    if tag == "bin":
        return _uses_read(e[2], params) or _uses_read(e[3], params)
    if tag == "call":
        return bool(_READ_CALL.fullmatch(e[1])) or any(_uses_read(a, params) for a in e[2])
    return True  # a dereference


def _has_write(s: tuple) -> bool:
    """the statement or expression `s` may write memory"""
    tag = s[0]
    if tag == "store_na":
        return True
    if tag == "call" and _WRITE_CALL.fullmatch(s[1]):
        return True
    return any(isinstance(c, tuple) and _has_write(c) for c in s[1:]) or any(
        isinstance(c, list) and any(isinstance(x, tuple) and _has_write(x) for x in c)
        for c in s[1:])


def _dep_expr(e: tuple, params: list[str]) -> bool:
    tag = e[0]
    if tag == "un":
        return _dep_expr(e[2], params)
    if tag == "deref":
        return _dep_expr(e[1], params)
    if tag == "bin":
        if e[1] in ("&&", "||") and _has_write(e[3]):
            return True
        return _dep_expr(e[2], params) or _dep_expr(e[3], params)
    if tag == "call":
        if e[1].startswith("atomic_compare_exchange"):
            return True
        if _WRITE_CALL.fullmatch(e[1]) and len(e[2]) > 1 and _uses_read(e[2][1], params):
            return True
        return any(_dep_expr(a, params) for a in e[2])
    return False


def _dep_stmt(s: tuple, params: list[str]) -> bool:
    tag = s[0]
    if tag == "block":
        return any(_dep_stmt(t, params) for t in s[1])
    if tag in ("decl", "assign"):
        return s[2] is not None and _dep_expr(s[2], params)
    if tag == "store_na":
        return _uses_read(s[2], params) or _dep_expr(s[2], params)
    if tag == "expr":
        return _dep_expr(s[1], params)
    if tag == "if":
        guarded = _has_write(s[2]) or _has_write(s[3])
        return (guarded and _uses_read(s[1], params)) or _dep_expr(s[1], params) or \
            _dep_stmt(s[2], params) or _dep_stmt(s[3], params)
    return True


def read_dependent(test: Test) -> bool:
    """some write's value, or whether it happens, may depend on a value read (conservative).

    A write whose operand mentions a register or a read, a branch on a register or a read that
    contains a write, a write under `&&` or `||`, and every compare-exchange (its failure writes
    the value read to `*expected`) count. An update's own read does not: its value follows the
    coherence order of its location from the initial write (atomicity). Without such a write
    every value a run writes is a constant of the program or an update's, so a read of any other
    value has no write to read from: the translator's value domain is then complete under every
    model, the coherence-only one included (`c11_to_lean.py`, "Values read")."""
    return any(_dep_stmt(s, th.params) for th in test.threads for s in th.body)


# ---------------------------------------------------------------------------------------------
# Running a thread on chosen read values

MAX_VALUE = 2 ** 31


class NeedValue(Exception):
    """the run reached a read beyond the chosen values: `loc` is the location read"""

    def __init__(self, loc: str) -> None:
        self.loc = loc


@dataclass
class Run:
    labels: list  # ("rd"|"wr"|"upd"|"fence", mode, loc, value(s)) tuples
    regs: dict[str, int]


class _Runner:
    def __init__(self, test: Test, th: Thread, choices: list[int]) -> None:
        self.test, self.th, self.choices = test, th, choices
        self.k = 0
        self.labels: list = []
        self.regs: dict[str, int] = {}
        self.notes: set[str] = set()

    def read_value(self, loc: str) -> int:
        if self.k >= len(self.choices):
            raise NeedValue(loc)
        self.k += 1
        return self.choices[self.k - 1]

    def loc_of(self, e: tuple) -> str:
        if e[0] == "var" and e[1] in self.th.params:
            return e[1]
        if e[0] == "addr" and e[1][0] == "var" and e[1][1] in self.test.locs:
            return e[1][1]
        raise Skip(f"address expression {e!r}")

    @staticmethod
    def order(e: tuple) -> str:
        if e[0] != "var" or e[1] not in _ORDERS:
            raise Skip(f"memory order {e!r}")
        mo = _ORDERS[e[1]]
        if mo == "con":
            raise Skip("consume order")
        return mo

    def write(self, mode: str, loc: str, v: int) -> None:
        if not 0 <= v < MAX_VALUE:
            raise Skip(f"value {v} written outside 0..2^31")
        self.labels.append(("wr", mode, loc, v))

    def call(self, name: str, args: list) -> int:
        m = re.fullmatch(r"atomic_(load|store|exchange|fetch_(add|sub|and|or|xor)|"
                         r"compare_exchange_(strong|weak)|thread_fence)(_explicit)?", name)
        if not m:
            raise Skip(f"call {name}")
        op, explicit = m.group(1), m.group(4) is not None
        nargs = {"load": 1, "store": 2, "exchange": 2, "thread_fence": 0}.get(
            op, 3 if op.startswith("compare") else 2)
        if op == "thread_fence":
            if len(args) != 1:
                raise Skip("fence arity")
            mo = self.order(args[0])
            if mo != "rlx":
                self.labels.append(("fence", mo))
            return 0
        n_orders = (2 if op.startswith("compare") else 1) if explicit else 0
        if len(args) != nargs + n_orders:
            raise Skip(f"{name} arity")
        orders = [self.order(a) for a in args[nargs:]]
        mo = orders[0] if orders else "sc"
        loc = self.loc_of(args[0])
        if op == "load":
            if mo in ("rel", "ar"):
                raise Skip("release order on a load")
            v = self.read_value(loc)
            self.labels.append(("rd", mo, loc, v))
            return v
        if op == "store":
            v = self.eval(args[1])
            if mo in ("acq", "ar"):
                raise Skip("acquire order on a store")
            self.write(mo, loc, v)
            return 0
        if op == "exchange" or op.startswith("fetch"):
            d = self.eval(args[1])
            old = self.read_value(loc)
            new = d if op == "exchange" else _FETCH[m.group(2)](old, d)
            if not 0 <= new < MAX_VALUE:
                raise Skip(f"value {new} written outside 0..2^31")
            self.labels.append(("upd", mo, loc, old, new))
            return old
        # compare-exchange: the desired value, `*expected`, then the location
        d = self.eval(args[2])
        eloc = self.loc_of(args[1])
        expected = self.read_value(eloc)
        self.labels.append(("rd", "na", eloc, expected))
        old = self.read_value(loc)
        if not 0 <= d < MAX_VALUE:
            raise Skip(f"value {d} written outside 0..2^31")
        if old == expected:
            self.labels.append(("upd", mo, loc, old, d))
            return 1
        fmo = {"acq": "acq", "ar": "acq", "sc": "sc"}.get(mo, "rlx")
        if len(orders) == 2 and orders[1] != fmo:
            self.notes.add("failure_order_differs")
        self.labels.append(("rd", fmo, loc, old))
        self.write("na", eloc, old)
        return 0

    def eval(self, e: tuple) -> int:
        tag = e[0]
        if tag == "num":
            return e[1]
        if tag == "var":
            if e[1] in self.regs:
                return self.regs[e[1]]
            if e[1] in self.th.params or e[1] in _ORDERS:
                raise Skip(f"location or order {e[1]} used as a value")
            raise Skip(f"unassigned register {e[1]}")
        if tag == "deref":
            loc = self.loc_of(e[1])
            v = self.read_value(loc)
            self.labels.append(("rd", "na", loc, v))
            return v
        if tag == "un":
            v = self.eval(e[2])
            return {"!": int(v == 0), "-": -v, "~": ~v}[e[1]]
        if tag == "bin":
            if e[1] in ("&&", "||"):
                a = self.eval(e[2])
                if (a != 0) == (e[1] == "||"):
                    return int(a != 0)
                return int(self.eval(e[3]) != 0)
            a, b = self.eval(e[2]), self.eval(e[3])
            if e[1] in ("/", "%"):
                if b == 0:
                    raise Skip("division by zero")
                q = abs(a) // abs(b) * (1 if (a >= 0) == (b >= 0) else -1)
                return q if e[1] == "/" else a - b * q
            return _BIN[e[1]](a, b)
        if tag == "call":
            return self.call(e[1], e[2])
        raise Skip(f"expression {tag}")

    def stmt(self, s: tuple) -> None:
        tag = s[0]
        if tag == "block":
            for t in s[1]:
                self.stmt(t)
        elif tag in ("decl", "assign"):
            if s[2] is not None:
                self.regs[s[1]] = self.eval(s[2])
        elif tag == "store_na":
            v = self.eval(s[2])
            self.write("na", self.loc_of(s[1][1]) if s[1][0] == "deref" else "?", v)
        elif tag == "expr":
            self.eval(s[1])
        elif tag == "if":
            if self.eval(s[1]) != 0:
                self.stmt(s[2])
            else:
                self.stmt(s[3])
        else:
            raise Skip(f"statement {tag}")


def runs(test: Test, th: Thread, dom: dict[str, list[int]], cap: int) -> tuple[list[Run], set]:
    """every run of `th` whose reads return values of `dom`, and the runs' notes"""
    out: list[Run] = []
    notes: set[str] = set()
    stack: list[list[int]] = [[]]
    while stack:
        ch = stack.pop()
        r = _Runner(test, th, ch)
        try:
            for s in th.body:
                r.stmt(s)
        except NeedValue as nv:
            for v in reversed(dom[nv.loc]):
                stack.append(ch + [v])
            continue
        notes |= r.notes
        out.append(Run(r.labels, r.regs))
        if len(out) > cap:
            raise Skip(f"more than {cap} runs of a thread")
    return out, notes
