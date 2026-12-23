# SPDX-License-Identifier: MIT
# A model of Vellvm's front end at commit 7f0610c, whose material is copyright the Vellvm
# developers and distributed under the MIT licence (LICENSES/Vellvm-MIT.md); the model is
# distributed under the same licence. THIRD-PARTY.md lists the source.
"""Deterministic Vellvm AST-dump compatibility for a subset of LLVM IR.

This module is a Python behavioral-compatibility model of the public Vellvm
commit `7f0610c` lexer/parser, anonymous-identifier numbering, source-position
metadata, and AST printer.  The referenced Vellvm material is under MIT; see
`LICENSES/Vellvm-MIT.md`.  This model is not the Vellvm executable: a generated
dump is a compatibility artifact, not a new front-end or differential-testing
result.  Constructs outside the modeled subset raise `Unsupported`; malformed
input raises `ParseError`.

The command-line interface writes the same bytes as the modeled printer.  The
source name supplied with `--name` is retained in `METADATA_File_info`.
`--check-corpus` discovers the current public source/recorded-dump pairs,
uses each recording's canonical source name, and compares raw bytes.  It
reports every unsupported or malformed input and every unpaired input artifact.
An available public ret1 smoke pair must match byte-for-byte; every available
non-match is fatal, while a genuinely absent pair is reported as unavailable.
`--self-test` uses only temporary, synthetic inputs, including empty-pair and
smoke failure controls.  Those controls also invoke the actual CLI in
subprocesses and assert its process exit statuses.

Usage:
  python3 -I applications/vellvm-equiv/harness/vast.py FILE.ll [--name PATH] [-o OUT.v.ast]
  python3 -I applications/vellvm-equiv/harness/vast.py --check-corpus [--verbose]
  python3 -I applications/vellvm-equiv/harness/vast.py --self-test
"""
import re
import sys

__all__ = ["Unsupported", "ParseError", "dump", "parse"]


class Unsupported(Exception):
    """The program uses a construct outside the subset this module clones."""


class ParseError(Exception):
    """The program is not in LLVM's syntax as Vellvm's parser reads it."""


# --------------------------------------------------------------------------------------------
# Lexer (llvm_lexer.mll)

# The reserved words that this subset uses or must recognise as keywords (`create_token`); any
# other word is KW_UNKNOWN, which the subset rejects where it matters.
KEYWORDS = set("""
target datalayout source_filename triple define declare private internal external dso_local
dso_preemptable unnamed_addr local_unnamed_addr type global constant addrspace align
zeroext signext inreg noalias nocapture readonly nonnull noundef returned
alwaysinline cold hot noinline noreturn norecurse willreturn nosync nounwind nofree optnone
readnone writeonly argmemonly speculatable ssp sspstrong uwtable mustprogress memory
add sub mul udiv sdiv urem srem shl lshr ashr and or xor nuw nsw exact disjoint
icmp samesign eq ne ugt uge ult ule sgt sge slt sle
trunc zext sext nneg bitcast inttoptr ptrtoint select freeze
extractelement insertelement shufflevector extractvalue insertvalue getelementptr inbounds nusw
alloca load store call tail musttail notail volatile
phi ret br switch unreachable label void ptr to
true false null undef poison zeroinitializer c x attributes
float double fadd fsub fmul fdiv frem fneg fcmp fptrunc fpext uitofp sitofp fptoui fptosi
nnan ninf nsz arcp contract afn reassoc fast oeq ogt oge olt ole one ord uno ueq une
""".split())

# Keywords that this subset does not handle but whose presence must not be read as names.
OTHER_KEYWORDS = set("""
half bfloat x86_fp80 fp128 ppc_fp128 x86_mmx metadata opaque iptr
addrspacecast ptrtoaddr
invoke resume indirectbr landingpad va_arg fence atomicrmw cmpxchg atomic splat asm blockaddress
weak linkonce linkonce_odr weak_odr common appending extern_weak available_externally
hidden protected default dllimport dllexport thread_local section comdat partition alias
externally_initialized byval byref sret inalloca preallocated elementtype captures range
initializes nofpclass dereferenceable dereferenceable_or_null allocsize allockind
ccc fastcc coldcc cc tailcc swiftcc gc prefix prologue personality
""".split())

_TOKEN_RE = re.compile(r"""
  (?P<ws>[ \t]+)
| (?P<eol>\r\n|\n\r|\n|\r)
| (?P<comment>;[^\r\n]*)
| (?P<attrgrp>\#[0-9]+)
| (?P<dbg>\#dbg)
| (?P<meta>!)
| (?P<gid>@)
| (?P<lid>%)
| (?P<punct>\.\.\.|<\{|\}>|[=,(){}\[\]<>:*])
| (?P<str>")
""", re.X)

_IDENT_RE = re.compile(r"[A-Za-z\-$._][A-Za-z0-9\-$._]*")
_DIGITS_RE = re.compile(r"[0-9]+")
_INT_RE = re.compile(r"([+-]?)([0-9]+)")
_DECFLOAT_RE = re.compile(r"([+-]?)([0-9]+)\.([0-9]*)(?:[eE]([+-]?)([0-9]+))?")
_HEXFLOAT_RE = re.compile(r"0x([0-9A-Fa-f]+)")
_HEXFLOAT_OTHER_RE = re.compile(r"0x[KLMHR][0-9A-Fa-f]")
_HEXINT_RE = re.compile(r"([su])0x([0-9A-Fa-f]+)")
_ITYPE_RE = re.compile(r"i([0-9]+)")
_BTYPE_RE = re.compile(r"b([0-9]+)")
_LABEL_RE = re.compile(r"([A-Za-z0-9\-$._]+):")
_KW_RE = re.compile(r"[A-Za-z0-9_$.]+")


class Tok:
    __slots__ = ("kind", "val", "start", "end")

    def __init__(self, kind, val, start, end):
        self.kind, self.val, self.start, self.end = kind, val, start, end

    def __repr__(self):
        return f"Tok({self.kind},{self.val!r},{self.start},{self.end})"


def lex(text):
    """Tokens with Menhir-style positions (line from 1, column in bytes from 0)."""
    data = text.encode("utf-8") if isinstance(text, str) else text
    s = data.decode("latin-1")  # one char per byte, so columns count bytes as OCaml does
    toks = []
    i, n = 0, len(s)
    line, bol = 1, 0

    def pos(k):
        return (line, k - bol)

    while i < n:
        m = _TOKEN_RE.match(s, i)
        if m:
            g = m.lastgroup
            j = m.end()
            if g == "ws" or g == "comment":
                i = j
                continue
            if g == "eol":
                line, bol = line + 1, j
                i = j
                continue
            if g == "attrgrp":
                toks.append(Tok("ATTR_GRP_ID", int(m.group()[1:]), pos(i), pos(j)))
                i = j
                continue
            if g in ("dbg", "meta"):
                raise Unsupported("metadata")
            if g in ("gid", "lid"):
                kind = "GLOBAL" if g == "gid" else "LOCAL"
                k = j
                if k < n and s[k] == '"':
                    e = s.find('"', k + 1)
                    if e < 0:
                        raise ParseError("unterminated string")
                    val = ("named", '"' + s[k + 1:e] + '"')
                    k = e + 1
                else:
                    mi = _IDENT_RE.match(s, k)
                    md = _DIGITS_RE.match(s, k)
                    if mi:
                        val = ("named", mi.group())
                        k = mi.end()
                    elif md:
                        val = ("anon", int(md.group()))
                        k = md.end()
                    else:
                        raise ParseError(f"bad identifier at line {line}")
                toks.append(Tok(kind, val, pos(i), pos(k)))
                i = k
                continue
            if g == "punct":
                # a label of digits ("1:") is lexed before ':' alone; handled below
                p = m.group()
                if p == ":":
                    toks.append(Tok("COLON", p, pos(i), pos(j)))
                else:
                    toks.append(Tok(p, p, pos(i), pos(j)))
                i = j
                continue
            if g == "str":
                e = s.find('"', i + 1)
                if e < 0:
                    raise ParseError("unterminated string")
                if "\n" in s[i:e] or "\r" in s[i:e]:
                    raise Unsupported("newline in a string")
                # a quoted label "name":
                if e + 1 < n and s[e + 1] == ":":
                    toks.append(Tok("STRLABEL", s[i + 1:e], pos(i), pos(e + 2)))
                    i = e + 2
                    continue
                toks.append(Tok("STRING", s[i + 1:e], pos(i), pos(e + 1)))
                i = e + 1
                continue
        # longest match among: integers, hex integers, floats, iN, labels, keywords
        cands = []
        c0 = s[i]
        numeric = not c0.isalpha()  # integers and floats start with a digit or a sign
        mm = numeric and _INT_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 0, "INT", mm))
        mm = c0 in "su" and _HEXINT_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 1, "HEXINT", mm))
        mm = c0 == "i" and _ITYPE_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 2, "I", mm))
        mm = c0 == "b" and _BTYPE_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 2, "B", mm))
        mm = _LABEL_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 3, "LABEL", mm))
        mm = _KW_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 4, "KW", mm))
        # the float rules come after the integer rules and before the keyword rule
        mm = numeric and _DECFLOAT_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 0.5, "DECFLOAT", mm))
        mm = numeric and _HEXFLOAT_RE.match(s, i)
        if mm:
            cands.append((mm.end(), 1.5, "HEXFLOAT", mm))
        if numeric and _HEXFLOAT_OTHER_RE.match(s, i):
            raise Unsupported("0xK/L/M/H/R floating-point literal")
        if not cands:
            raise ParseError(f"unexpected character {s[i]!r} at line {line}")
        end = max(c[0] for c in cands)
        _, _, kind, mm = min((c for c in cands if c[0] == end), key=lambda c: c[1])
        if kind == "INT":
            toks.append(Tok("INTEGER", ("dec", mm.group(1), mm.group(2)), pos(i), pos(end)))
        elif kind == "HEXINT":
            toks.append(Tok("INTEGER", ("hex", mm.group(1) == "s", mm.group(2)), pos(i), pos(end)))
        elif kind == "DECFLOAT":
            toks.append(Tok("FLOAT", ("dec",) + mm.groups(), pos(i), pos(end)))
        elif kind == "HEXFLOAT":
            toks.append(Tok("FLOAT", ("hex", mm.group(1)), pos(i), pos(end)))
        elif kind == "I":
            toks.append(Tok("I", int(mm.group(1)), pos(i), pos(end)))
        elif kind == "B":
            raise Unsupported("byte type")
        elif kind == "LABEL":
            lab = mm.group(1)
            if lab in ("default", "argmem", "inaccessiblemem", "errnomem", "ret"):
                if lab != "default" and lab != "ret":
                    raise Unsupported("memory-location label")
            toks.append(Tok("LABEL", lab, pos(i), pos(end)))
        else:
            w = mm.group()
            if w in KEYWORDS:
                toks.append(Tok("KW", w, pos(i), pos(end)))
            elif w in OTHER_KEYWORDS:
                raise Unsupported(f"keyword {w}")
            else:
                toks.append(Tok("UNKNOWN", w, pos(i), pos(end)))
        i = end
    toks.append(Tok("EOF", None, (line, n - bol), (line, n - bol)))
    return toks


# --------------------------------------------------------------------------------------------
# Printing helpers (ReprAST.v)

def show_string(s):
    """`show` of a Rocq string (StringUtil.show_quoted_string)."""
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch == "\t":
            out.append("\\t")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif c < 32 or c > 126:
            out.append("\\%03d" % c)
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def r_list(items):
    return "[" + "; ".join(items) + "]"


def r_z(n):
    return f"({n})%Z"


def r_dec_uint(digits):
    out = "Decimal.Nil"
    for d in reversed(digits):
        out = f"(Decimal.D{d} {out})"
    return out


def r_hex_uint(digits):
    out = "Hexadecimal.Nil"
    for d in reversed(digits):
        dd = d if d.isdigit() else d.lower()
        out = f"(Hexadecimal.D{dd} {out})"
    return out


def r_int_syntax(tok_val):
    """`repr_Number_signed_int` of an INTEGER token's value."""
    if tok_val[0] == "dec":
        _, sign, digits = tok_val
        sgn = "Neg" if sign == "-" else "Pos"
        return f"(Number.IntDecimal (Decimal.{sgn} {r_dec_uint(digits)}))"
    _, neg, digits = tok_val
    return f"(Number.IntHexadecimal (Hexadecimal.{'Neg' if neg else 'Pos'} {r_hex_uint(digits)}))"


def r_float_syntax(tok_val):
    """`repr` of a FLOAT token's float_syntax (FS_decimal / FS_hex FH_X)."""
    if tok_val[0] == "hex":
        return f"(FS_hex FH_X {r_hex_uint(tok_val[1])})"
    _, sign, intpart, frac, esign, exp = tok_val
    ip = f"(Decimal.{'Neg' if sign == '-' else 'Pos'} {r_dec_uint(intpart)})"
    if exp is None:
        return f"(FS_decimal (Decimal.Decimal {ip} {r_dec_uint(frac)}))"
    ep = f"(Decimal.{'Neg' if esign == '-' else 'Pos'} {r_dec_uint(exp)})"
    return f"(FS_decimal (Decimal.DecimalExp {ip} {r_dec_uint(frac)} {ep}))"


FAST_MATH = {"nnan": "Nnan", "ninf": "Ninf", "nsz": "Nsz", "arcp": "Arcp",
             "contract": "Contract", "afn": "Afn", "reassoc": "Reassoc", "fast": "Fast"}
FBINOP = {"fadd": "FAdd", "fsub": "FSub", "fmul": "FMul", "fdiv": "FDiv", "frem": "FRem"}
FCMP = {"false": "FFalse", "oeq": "FOeq", "ogt": "FOgt", "oge": "FOge", "olt": "FOlt",
        "ole": "FOle", "one": "FOne", "ord": "FOrd", "uno": "FUno", "ueq": "FUeq",
        "ugt": "FUgt", "uge": "FUge", "ult": "FUlt", "ule": "FUle", "une": "FUne",
        "true": "FTrue"}
FP_CONV = ("fptrunc", "fpext", "uitofp", "sitofp", "fptoui", "fptosi")


def show_int_syntax(tok_val):
    if tok_val[0] == "dec":
        _, sign, digits = tok_val
        return ("-" if sign == "-" else "") + digits
    _, neg, digits = tok_val
    return ("s0x" if neg else "u0x") + digits


def int_value(tok_val):
    if tok_val[0] == "dec":
        return int(tok_val[1] + tok_val[2])
    v = int(tok_val[2], 16)
    return -v if tok_val[1] else v


def r_raw_id(rid):
    kind, v = rid
    if kind == "named":
        return f"(Name {show_string(v)})"
    return f"(Anon {r_z(v)})"


def r_ident(glob, rid):
    return f"({'ID_Global' if glob else 'ID_Local'} {r_raw_id(rid)})"


def int_dec(n):
    s = str(n)
    if s.startswith("-"):
        return ("dec", "-", s[1:])
    return ("dec", "", s)


# --------------------------------------------------------------------------------------------
# Parser (llvm_parser.mly), producing printed strings directly

FNATTR_KW = {
    "alwaysinline": "FNATTR_Alwaysinline", "cold": "FNATTR_Cold", "hot": "FNATTR_Hot",
    "noinline": "FNATTR_Noinline", "noreturn": "FNATTR_Noreturn", "norecurse": "FNATTR_Norecurse",
    "willreturn": "FNATTR_Willreturn", "nosync": "FNATTR_Nosync", "nounwind": "FNATTR_Nounwind",
    "nofree": "FNATTR_Nofree", "optnone": "FNATTR_Optnone", "readnone": "FNATTR_Readnone",
    "readonly": "FNATTR_Readonly", "writeonly": "FNATTR_Writeonly",
    "argmemonly": "FNATTR_Argmemonly", "speculatable": "FNATTR_Speculatable",
    "ssp": "FNATTR_Ssp", "sspstrong": "FNATTR_Sspstrong", "mustprogress": "FNATTR_Mustprogress",
}
PARAMATTR_KW = {
    "zeroext": "PARAMATTR_Zeroext", "signext": "PARAMATTR_Signext", "inreg": "PARAMATTR_Inreg",
    "noalias": "PARAMATTR_Noalias", "nocapture": "PARAMATTR_Nocapture",
    "readonly": "PARAMATTR_Readonly", "nonnull": "PARAMATTR_Nonnull",
    "noundef": "PARAMATTR_Noundef", "returned": "PARAMATTR_Returned",
    "nofree": "PARAMATTR_Nofree", "readnone": "PARAMATTR_Readnone",
    "writeonly": "PARAMATTR_Writeonly",
}
ICMP = {"eq": "Eq", "ne": "Ne", "ugt": "Ugt", "uge": "Uge", "ult": "Ult", "ule": "Ule",
        "sgt": "Sgt", "sge": "Sge", "slt": "Slt", "sle": "Sle"}
BINOP_NUW_NSW = {"add": "LLVMAst.Add", "sub": "Sub", "mul": "Mul", "shl": "Shl"}
BINOP_EXACT = {"udiv": "UDiv", "sdiv": "SDiv", "lshr": "LShr", "ashr": "AShr"}
BINOP_NO = {"urem": "URem", "srem": "SRem", "and": "And", "xor": "Xor"}


class Parser:
    def __init__(self, text, filename):
        self.toks = lex(text)
        self.i = 0
        self.filename = filename
        self.prev_end = (1, 0)

    # token helpers
    def peek(self, k=0):
        return self.toks[self.i + k]

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        self.prev_end = t.end
        return t

    def is_kw(self, w, k=0):
        t = self.peek(k)
        return t.kind == "KW" and t.val == w

    def is_p(self, p, k=0):
        return self.peek(k).kind == p

    def accept_kw(self, w):
        if self.is_kw(w):
            return self.next()
        return None

    def expect_kw(self, w):
        t = self.next()
        if not (t.kind == "KW" and t.val == w):
            raise ParseError(f"expected {w}, got {t}")
        return t

    def expect(self, p):
        t = self.next()
        if t.kind != p:
            raise ParseError(f"expected {p}, got {t}")
        return t

    def file_info(self, start, end):
        return (f"(METADATA_File_info (mk_file_info \"{self.filename}\" {r_z(start[0])} "
                f"{r_z(start[1])} {r_z(end[0])} {r_z(end[1])}))")

    # ---------------------------------------------------------------- types
    def typ(self):
        t = self.non_function_type()
        while True:
            if self.is_p("*"):
                self.next()
                t = f"(TYPE_Pointer (Some {t}))"
            elif self.is_p("("):
                t = self.function_args_type(t)
            else:
                return t

    def function_args_type(self, ret):
        self.expect("(")
        args, va = [], False
        if not self.is_p(")"):
            while True:
                if self.is_p("..."):
                    self.next()
                    va = True
                    break
                args.append(self.typ())
                if self.is_p(","):
                    self.next()
                    continue
                break
        self.expect(")")
        return f"(TYPE_Function ({ret})\n        {r_list(args)} {'true' if va else 'false'})"

    def non_function_type(self):
        t = self.peek()
        if t.kind == "I":
            self.next()
            return f"(TYPE_I {t.val})"
        if t.kind == "KW" and t.val in ("float", "double"):
            self.next()
            return f"(TYPE_FP FP_{t.val})"
        if t.kind == "KW" and t.val == "ptr":
            self.next()
            if self.is_kw("addrspace"):
                raise Unsupported("addrspace")
            return "(TYPE_Pointer None)"
        if t.kind == "KW" and t.val == "void":
            self.next()
            if not self.is_p("("):
                raise ParseError("void outside a function type")
            return self.function_args_type("TYPE_Void")
        if t.kind == "[":
            self.next()
            n = self.expect("INTEGER").val
            self.expect_kw("x")
            et = self.typ()
            self.expect("]")
            return f"(TYPE_Array ({int_value(n)}) ({et}))"
        if t.kind == "<":
            self.next()
            n = self.expect("INTEGER").val
            self.expect_kw("x")
            et = self.typ()
            self.expect(">")
            return f"(TYPE_Vector ({int_value(n)}) ({et}))"
        if t.kind == "{":
            self.next()
            fs = []
            if not self.is_p("}"):
                fs.append(self.typ())
                while self.is_p(","):
                    self.next()
                    fs.append(self.typ())
            self.expect("}")
            return f"(TYPE_Struct {r_list(fs)})"
        if t.kind == "<{":
            self.next()
            fs = []
            if not self.is_p("}>"):
                fs.append(self.typ())
                while self.is_p(","):
                    self.next()
                    fs.append(self.typ())
            self.expect("}>")
            return f"(TYPE_Packed_struct {r_list(fs)})"
        if t.kind == "LOCAL":
            self.next()
            return f"(TYPE_Identified {r_ident(False, t.val)})"
        raise Unsupported(f"type {t}")

    def ret_typ(self):
        if self.is_kw("void"):
            self.next()
            return "TYPE_Void"
        return self.non_function_type_star()

    def non_function_type_star(self):
        t = self.non_function_type()
        while self.is_p("*"):
            self.next()
            t = f"(TYPE_Pointer (Some {t}))"
        return t

    # ---------------------------------------------------------------- expressions
    def texp(self):
        t = self.typ()
        e = self.exp()
        return t, e

    @staticmethod
    def r_texp(te):
        return f"({te[0]}, {te[1]})"

    def exp(self):
        t = self.peek()
        if t.kind == "INTEGER":
            self.next()
            return f"(EXP_Integer {r_int_syntax(t.val)})"
        if t.kind == "FLOAT":
            self.next()
            return f"(EXP_Float {r_float_syntax(t.val)})"
        if t.kind == "LOCAL":
            self.next()
            return f"(EXP_Ident {r_ident(False, t.val)})"
        if t.kind == "GLOBAL":
            self.next()
            return f"(EXP_Ident {r_ident(True, t.val)})"
        if t.kind == "KW":
            w = t.val
            simple = {"true": "(EXP_Bool true)", "false": "(EXP_Bool false)", "null": "EXP_Null",
                      "undef": "EXP_Undef", "poison": "EXP_Poison",
                      "zeroinitializer": "EXP_Zero_initializer"}
            if w in simple:
                self.next()
                return simple[w]
            if w == "c":
                self.next()
                s = self.expect("STRING").val
                return "(EXP_Cstring " + r_list(
                    [f"((TYPE_I 8), (EXP_Integer (Number.IntHexadecimal (Hexadecimal.Pos "
                     f"{r_hex_uint('%02X' % b)}))))" for b in unescape(s)]) + ")"
            return self.expr_op()
        if t.kind in ("{", "[", "<", "<{"):
            close = {"{": "}", "[": "]", "<": ">", "<{": "}>"}[t.kind]
            name = {"{": "EXP_Struct", "[": "EXP_Array", "<": "EXP_vector",
                    "<{": "EXP_Packed_struct"}[t.kind]
            self.next()
            fs = []
            if not self.is_p(close):
                fs.append(self.r_texp(self.texp()))
                while self.is_p(","):
                    self.next()
                    fs.append(self.r_texp(self.texp()))
            self.expect(close)
            return f"({name} {r_list(fs)})"
        raise Unsupported(f"expression {t}")

    def expr_op(self):
        """Constant expressions (expr_op): the parenthesised forms."""
        t = self.peek()
        w = t.val
        if w == "getelementptr":
            self.next()
            flags = self.gep_flags()
            self.expect("(")
            ty = self.typ()
            self.expect(",")
            ptr = self.texp()
            idx = []
            while self.is_p(","):
                self.next()
                idx.append(self.r_texp(self.texp()))
            self.expect(")")
            return (f"(OP_GetElementPtr {flags} {ty}({self.r_texp(ptr)}) {r_list(idx)})")
        if w in ("trunc", "zext", "sext", "bitcast", "inttoptr", "ptrtoint"):
            conv = self.conversion()
            self.expect("(")
            t1, v = self.texp()
            self.expect_kw("to")
            t2 = self.typ()
            self.expect(")")
            return f"(OP_Conversion {conv} {t1} {v} {t2})"
        raise Unsupported(f"constant expression {w}")

    def gep_flags(self):
        f = {"inbounds": False, "nusw": False, "nuw": False}
        while self.peek().kind == "KW" and self.peek().val in f:
            f[self.next().val] = True
        return (f"(mk_gep_flags {str(f['inbounds']).lower()} {str(f['nusw']).lower()} "
                f"{str(f['nuw']).lower()})")

    def conversion(self):
        w = self.next().val
        if w == "trunc":
            nuw = nsw = False
            while self.peek().kind == "KW" and self.peek().val in ("nuw", "nsw"):
                if self.next().val == "nuw":
                    nuw = True
                else:
                    nsw = True
            return f"(CONV_Pure (Trunc {str(nuw).lower()} {str(nsw).lower()}))"
        if w == "zext":
            nn = bool(self.accept_kw("nneg"))
            return f"(CONV_Pure (Zext {str(nn).lower()}))"
        if w == "sext":
            return "(CONV_Pure Sext)"
        if w == "bitcast":
            return "CONV_Bitcast"
        if w == "inttoptr":
            return "(CONV_Impure Inttoptr )"
        if w == "ptrtoint":
            return "(CONV_Impure Ptrtoint)"
        if w in ("fptrunc", "fpext"):
            return f"(CONV_Pure ({w.capitalize()} {self.fast_math()}))"
        if w == "uitofp":
            nn = bool(self.accept_kw("nneg"))
            return f"(CONV_Pure (Uitofp {str(nn).lower()}))"
        if w in ("sitofp", "fptoui", "fptosi"):
            return f"(CONV_Pure {w.capitalize()})"
        raise Unsupported(w)

    def fast_math(self):
        """`fast_math*` as a printed list."""
        fs = []
        while self.peek().kind == "KW" and self.peek().val in FAST_MATH:
            fs.append(FAST_MATH[self.next().val])
        return r_list(fs)

    # ---------------------------------------------------------------- instructions
    def ibinop(self):
        w = self.next().val
        if w in BINOP_NUW_NSW:
            nuw = nsw = False
            # the grammar allows "nuw", "nsw", "nuw nsw", "nsw nuw"
            for _ in range(2):
                if self.is_kw("nuw") and not nuw:
                    self.next()
                    nuw = True
                elif self.is_kw("nsw") and not nsw:
                    self.next()
                    nsw = True
            return f"({BINOP_NUW_NSW[w]} {str(nuw).lower()} {str(nsw).lower()})"
        if w in BINOP_EXACT:
            ex = bool(self.accept_kw("exact"))
            return f"({BINOP_EXACT[w]} {str(ex).lower()})"
        if w == "or":
            dj = bool(self.accept_kw("disjoint"))
            return f"(Or {str(dj).lower()})"
        return BINOP_NO[w]

    def instr_metadata(self):
        if self.is_p(","):
            raise Unsupported("instruction metadata")

    def comma_align(self):
        """`, align N` as an annotation list."""
        if self.is_p(",") and self.is_kw("align", 1):
            self.next()
            self.next()
            n = self.expect("INTEGER").val
            return [f"ANN_align {r_int_syntax(n)}"]
        return []

    def instr(self):
        """Returns (instr string, is_void, metadata list)."""
        t = self.peek()
        start_tok = t.start
        if t.kind != "KW":
            raise ParseError(f"expected an instruction, got {t}")
        w = t.val
        if w in BINOP_NUW_NSW or w in BINOP_EXACT or w in BINOP_NO or w == "or":
            op = self.ibinop()
            ty = self.typ()
            a = self.exp()
            self.expect(",")
            b = self.exp()
            res = f"(INSTR_Op (OP_IBinop {op} {ty} {a} {b}))"
        elif w == "icmp":
            self.next()
            ss = bool(self.accept_kw("samesign"))
            c = self.next()
            if c.kind != "KW" or c.val not in ICMP:
                raise ParseError("icmp predicate")
            ty = self.typ()
            a = self.exp()
            self.expect(",")
            b = self.exp()
            res = f"(INSTR_Op (OP_ICmp {str(ss).lower()} {ICMP[c.val]} {ty} {a} {b}))"
        elif w in FBINOP:
            self.next()
            fm = self.fast_math()
            ty = self.typ()
            a = self.exp()
            self.expect(",")
            b = self.exp()
            res = f"(INSTR_Op (OP_FBinop {FBINOP[w]} {fm} {ty} {a} {b}))"
        elif w == "fneg":
            self.next()
            fm = self.fast_math()
            ty = self.typ()
            a = self.exp()
            res = f"(INSTR_Op (OP_Fneg {fm} ({ty}, {a})))"
        elif w == "fcmp":
            self.next()
            fm = self.fast_math()
            c = self.next()
            if c.kind != "KW" or c.val not in FCMP:
                raise ParseError("fcmp predicate")
            ty = self.typ()
            a = self.exp()
            self.expect(",")
            b = self.exp()
            res = f"(INSTR_Op (OP_FCmp {FCMP[c.val]} {fm} {ty} {a} {b}))"
        elif w in ("trunc", "zext", "sext", "bitcast", "inttoptr", "ptrtoint") + FP_CONV:
            conv = self.conversion()
            t1 = self.typ()
            v = self.exp()
            self.expect_kw("to")
            t2 = self.typ()
            res = f"(INSTR_Op (OP_Conversion {conv} {t1} {v} {t2}))"
        elif w == "select":
            self.next()
            fm = self.fast_math()
            c = self.texp()
            self.expect(",")
            a = self.texp()
            self.expect(",")
            b = self.texp()
            res = (f"(INSTR_Op (OP_Select {fm} {self.r_texp(c)} {self.r_texp(a)} "
                   f"{self.r_texp(b)}))")
        elif w == "freeze":
            self.next()
            res = f"(INSTR_Op (OP_Freeze {self.r_texp(self.texp())}))"
        elif w == "extractelement":
            self.next()
            v = self.texp()
            self.expect(",")
            i = self.texp()
            res = f"(INSTR_Op (OP_ExtractElement {self.r_texp(v)} {self.r_texp(i)}))"
        elif w == "insertelement":
            self.next()
            v = self.texp()
            self.expect(",")
            e = self.texp()
            self.expect(",")
            i = self.texp()
            res = (f"(INSTR_Op (OP_ExtractElement {self.r_texp(v)} {self.r_texp(e)} "
                   f"{self.r_texp(i)}))")
        elif w == "shufflevector":
            self.next()
            a = self.texp()
            self.expect(",")
            b = self.texp()
            self.expect(",")
            m = self.texp()
            res = (f"(INSTR_Op (OP_ShuffleVector {self.r_texp(a)} {self.r_texp(b)} "
                   f"{self.r_texp(m)}))")
        elif w in ("extractvalue", "insertvalue"):
            self.next()
            agg = self.texp()
            new = None
            if w == "insertvalue":
                self.expect(",")
                new = self.texp()
            idx = []
            while self.is_p(","):
                self.next()
                if not self.is_p("INTEGER"):
                    raise Unsupported("metadata after a path")
                idx.append(show_int_syntax(self.next().val))
            mid = f" {self.r_texp(new)}" if new else ""
            res = f"(INSTR_Op (OP_ExtractValue {self.r_texp(agg)}{mid} {r_list(idx)}))"
        elif w == "getelementptr":
            self.next()
            flags = self.gep_flags()
            ty = self.typ()
            self.expect(",")
            ptr = self.texp()
            idx = []
            while self.is_p(","):
                self.next()
                idx.append(self.r_texp(self.texp()))
            res = f"(INSTR_Op (OP_GetElementPtr {flags} {ty}({self.r_texp(ptr)}) {r_list(idx)}))"
        elif w == "alloca":
            self.next()
            ty = self.typ()
            anns = []
            if self.is_p(",") and not self.is_kw("align", 1):
                self.next()
                anns.append(f"ANN_num_elements {self.r_texp(self.texp())}")
            anns += self.comma_align()
            res = f"(INSTR_Alloca {ty} {r_list(anns)})"
        elif w == "load":
            self.next()
            anns = []
            if self.accept_kw("volatile"):
                anns.append("ANN_volatile")
            ty = self.typ()
            self.expect(",")
            p = self.texp()
            anns += self.comma_align()
            res = f"(INSTR_Load {ty} {self.r_texp(p)} {r_list(anns)})"
        elif w == "store":
            self.next()
            anns = []
            if self.accept_kw("volatile"):
                anns.append("ANN_volatile")
            v = self.texp()
            self.expect(",")
            p = self.texp()
            anns += self.comma_align()
            self.instr_metadata()
            return (f"(INSTR_Store {self.r_texp(v)} {self.r_texp(p)} {r_list(anns)})", True,
                    [self.file_info(start_tok, self.prev_end)])
        elif w in ("call", "tail", "musttail", "notail"):
            # `t=tailcall? KW_CALL ...`: without a tail marker, the production starts with an
            # empty symbol, whose position is the end of the previous token (Menhir).
            start = start_tok if w != "call" else self.prev_end
            anns = []
            if w != "call":
                self.next()
                anns.append("ANN_tail " + w)
            self.expect_kw("call")
            ret_attrs = []
            while self.peek().kind == "KW" and self.peek().val in PARAMATTR_KW:
                ret_attrs.append("ANN_ret_attribute " + PARAMATTR_KW[self.next().val])
            if self.is_kw("void"):
                self.next()
                if self.is_p("("):
                    ft = self.function_args_type("TYPE_Void")
                    rt, is_void = ft, True
                else:
                    rt, is_void = "TYPE_Void", True
            else:
                rt = self.typ()
                is_void = False
            fn = self.exp()
            self.expect("(")
            args = []
            if not self.is_p(")"):
                while True:
                    at = self.non_function_type_star()
                    pa = self.param_attrs()
                    ae = self.exp()
                    args.append(f"(({at}, {ae}), {r_list(pa)})")
                    if self.is_p(","):
                        self.next()
                        continue
                    break
            self.expect(")")
            fattrs = self.fn_attrs()
            if self.is_p("["):
                raise Unsupported("operand bundles")
            self.instr_metadata()
            anns = anns + ret_attrs + ["ANN_fun_attribute " + a for a in fattrs]
            return (f"(INSTR_Call ({rt}, {fn}) {r_list(args)} {r_list(anns)}[])", is_void,
                    [self.file_info(start, self.prev_end)])
        else:
            raise Unsupported(f"instruction {w}")
        self.instr_metadata()
        return res, False, [self.file_info(start_tok, self.prev_end)]

    def param_attrs(self):
        out = []
        while True:
            t = self.peek()
            if t.kind == "KW" and t.val in PARAMATTR_KW:
                self.next()
                out.append(PARAMATTR_KW[t.val])
            elif t.kind == "KW" and t.val == "align":
                self.next()
                if self.is_p("("):
                    raise Unsupported("align(N)")
                out.append(f"(PARAMATTR_Align {r_int_syntax(self.expect('INTEGER').val)})")
            elif t.kind == "UNKNOWN":
                raise Unsupported(f"parameter attribute {t.val}")
            else:
                return out

    def fn_attrs(self):
        out = []
        while True:
            t = self.peek()
            if t.kind == "KW" and t.val in FNATTR_KW:
                self.next()
                out.append(FNATTR_KW[t.val])
            elif t.kind == "ATTR_GRP_ID":
                self.next()
                out.append(f"(FNATTR_Attr_grp {r_z(t.val)})")
            elif t.kind == "KW" and t.val in ("uwtable", "memory"):
                raise Unsupported(t.val)
            elif t.kind == "UNKNOWN":
                raise Unsupported(f"function attribute {t.val}")
            else:
                return out

    def terminator(self):
        t = self.peek()
        start = t.start
        w = t.val if t.kind == "KW" else None
        if w == "ret":
            self.next()
            if self.is_kw("void"):
                self.next()
                res = "TERM_Ret_void"
            else:
                res = f"(TERM_Ret {self.r_texp(self.texp())})"
        elif w == "br":
            self.next()
            if self.is_kw("label"):
                self.next()
                res = f"(TERM_Br_1 {r_raw_id(self.expect('LOCAL').val)})"
            else:
                c = self.texp()
                self.expect(",")
                self.expect_kw("label")
                a = self.expect("LOCAL").val
                self.expect(",")
                self.expect_kw("label")
                b = self.expect("LOCAL").val
                res = f"(TERM_Br {self.r_texp(c)} {r_raw_id(a)} {r_raw_id(b)})"
        elif w == "switch":
            self.next()
            c = self.texp()
            self.expect(",")
            self.expect_kw("label")
            d = self.expect("LOCAL").val
            self.expect("[")
            cases = []
            while not self.is_p("]"):
                sz = self.expect("I").val
                v = self.next()
                if v.kind == "INTEGER":
                    lit = r_int_syntax(v.val)
                elif v.kind == "KW" and v.val in ("true", "false"):
                    lit = r_int_syntax(("dec", "", "1" if v.val == "true" else "0"))
                else:
                    raise ParseError("switch case")
                self.expect(",")
                self.expect_kw("label")
                lab = self.expect("LOCAL").val
                cases.append(f"((TInt_Literal {sz} {lit}), {r_raw_id(lab)})")
            self.expect("]")
            res = f"(TERM_Switch {self.r_texp(c)} {r_raw_id(d)}{r_list(cases)})"
        elif w == "unreachable":
            self.next()
            res = "TERM_Unreachable"
        else:
            return None
        self.instr_metadata()
        return res, [self.file_info(start, self.prev_end)]

    # ---------------------------------------------------------------- functions
    def block(self):
        t = self.peek()
        label = None
        if t.kind == "LABEL":
            self.next()
            label = t.val
        elif t.kind == "STRLABEL":
            self.next()
            label = '"' + t.val + '"'
        phis, instrs = [], []
        while True:
            # phis: `%x = phi ...` before any other instruction
            lhs = None
            if self.is_p("LOCAL") and self.is_p("=", 1):
                lhs = self.next().val
                self.next()
            if self.is_kw("phi") and not instrs:
                if lhs is None:
                    raise ParseError("phi without a name")
                start = self.peek().start
                self.next()
                fm = self.fast_math()
                ty = self.typ()
                entries = []
                while True:
                    self.expect("[")
                    v = self.exp()
                    self.expect(",")
                    lab = self.expect("LOCAL").val
                    self.expect("]")
                    entries.append(f"({r_raw_id(lab)}, {v})")
                    if self.is_p(",") and self.is_p("[", 1):
                        self.next()
                        continue
                    break
                self.instr_metadata()
                phis.append((lhs, f"(Phi {fm} {ty}{r_list(entries)})",
                             [self.file_info(start, self.prev_end)]))
                continue
            term = self.terminator()
            if term is not None:
                if lhs is not None:
                    raise Unsupported("named terminator")
                return label, phis, instrs, term
            ins, is_void, md = self.instr()
            instrs.append((lhs, ins, is_void, md))

    def definition(self):
        self.expect_kw("define")
        anns = self.header_annotations()
        ret_attrs = self.param_attrs()
        rt = self.ret_typ()
        name = self.expect("GLOBAL").val
        self.expect("(")
        args, va = [], False
        if not self.is_p(")"):
            while True:
                if self.is_p("..."):
                    self.next()
                    va = True
                    break
                at = self.typ()
                pa = self.param_attrs()
                an = self.next().val if self.is_p("LOCAL") else None
                args.append((at, pa, an))
                if self.is_p(","):
                    self.next()
                    continue
                break
        self.expect(")")
        if self.is_kw("unnamed_addr") or self.is_kw("local_unnamed_addr"):
            w = self.next().val
            anns.append("ANN_unnamed_addr " + ("Unnamed_addr" if w == "unnamed_addr"
                                               else "Local_Unnamed_addr"))
        fattrs = self.fn_attrs()
        if self.is_kw("align"):
            self.next()
            anns.append(f"ANN_align {r_int_syntax(self.expect('INTEGER').val)}")
        self.expect("{")
        blocks = []
        while not self.is_p("}"):
            blocks.append(self.block())
        self.expect("}")
        if not blocks:
            raise ParseError("empty function")
        # anonymous-identifier numbering (parse_util.ml)
        anon = [0]
        void = [0]

        def gen_anon():
            v = anon[0]
            anon[0] += 1
            return ("anon", v)

        def check_or_gen(lexed):
            if lexed is None:
                return gen_anon()
            if lexed[0] == "anon":
                if lexed[1] < anon[0]:
                    raise ParseError("unexpected sequential id")
                anon[0] = lexed[1] + 1
            return lexed

        def gen_void():
            v = void[0]
            void[0] += 1
            return f"(IVoid {r_z(v)})"

        arg_ids = [r_raw_id(check_or_gen(a[2])) for a in args]
        out_blocks = []
        for label, phis, instrs, term in blocks:
            if label is None:
                bid = gen_anon()
            elif label.isdigit():
                bid = check_or_gen(("anon", int(label)))
            else:
                bid = ("named", label)
            ph = [f"(({r_raw_id(check_or_gen(l))}, {p}), {r_list(md)})" for l, p, md in phis]
            code = []
            for lhs, ins, is_void, md in instrs:
                if is_void:
                    if lhs is not None:
                        raise ParseError("void instruction has a name")
                    iid = gen_void()
                else:
                    iid = f"(IId {r_raw_id(check_or_gen(lhs))})"
                code.append(f"(({iid}, {ins}), {r_list(md)})")
            tstr, tmd = term
            out_blocks.append(f"(mk_block {r_raw_id(bid)} {r_list(ph)} {r_list(code)} "
                              f"(({gen_void()}, {tstr}), {r_list(tmd)}) None)")
        ftype = (f"(TYPE_Function ({rt})\n        {r_list([a[0] for a in args])} "
                 f"{'true' if va else 'false'})")
        pattrs = f"({r_list(ret_attrs)}, {r_list([r_list(a[1]) for a in args])})"
        decl = (f"(mk_declaration {r_raw_id(name)} {ftype} {pattrs} {r_list(fattrs)} "
                f"{r_list(anns)})")
        return (f"(TLE_Definition (mk_definition {decl} {r_list(arg_ids)} "
                f"({out_blocks[0]}, {r_list(out_blocks[1:])})))")

    def header_annotations(self):
        anns = []
        if self.is_kw("private") or self.is_kw("internal") or self.is_kw("external"):
            w = self.next().val
            anns.append("ANN_linkage LINKAGE_" + w.capitalize())
        if self.is_kw("dso_local") or self.is_kw("dso_preemptable"):
            w = self.next().val
            anns.append("ANN_preemption_specifier PREEMPTION_" + w.capitalize())
        return anns

    def declaration(self):
        self.expect_kw("declare")
        anns = self.header_annotations()
        ret_attrs = self.param_attrs()
        rt = self.ret_typ()
        name = self.expect("GLOBAL").val
        self.expect("(")
        args, va = [], False
        if not self.is_p(")"):
            while True:
                if self.is_p("..."):
                    self.next()
                    va = True
                    break
                at = self.typ()
                pa = self.param_attrs()
                if self.is_p("LOCAL"):
                    self.next()
                args.append((at, pa))
                if self.is_p(","):
                    self.next()
                    continue
                break
        self.expect(")")
        if self.is_kw("unnamed_addr") or self.is_kw("local_unnamed_addr"):
            w = self.next().val
            anns.append("ANN_unnamed_addr " + ("Unnamed_addr" if w == "unnamed_addr"
                                               else "Local_Unnamed_addr"))
        fattrs = self.fn_attrs()
        if self.is_kw("align"):
            raise Unsupported("declaration align")
        ftype = (f"(TYPE_Function ({rt})\n        {r_list([a[0] for a in args])} "
                 f"{'true' if va else 'false'})")
        pattrs = f"({r_list(ret_attrs)}, {r_list([r_list(a[1]) for a in args])})"
        return (f"(TLE_Declaration (mk_declaration {r_raw_id(name)} {ftype} {pattrs} "
                f"{r_list(fattrs)} {r_list(anns)}))")

    def global_decl(self):
        name = self.expect("GLOBAL").val
        self.expect("=")
        anns = []
        if self.is_kw("private") or self.is_kw("internal"):
            anns.append("ANN_linkage LINKAGE_" + self.next().val.capitalize())
        elif self.is_kw("external"):
            raise Unsupported("external global")
        if self.is_kw("dso_local") or self.is_kw("dso_preemptable"):
            anns.append("ANN_preemption_specifier PREEMPTION_" + self.next().val.capitalize())
        if self.is_kw("unnamed_addr") or self.is_kw("local_unnamed_addr"):
            w = self.next().val
            anns.append("ANN_unnamed_addr " + ("Unnamed_addr" if w == "unnamed_addr"
                                               else "Local_Unnamed_addr"))
        if self.is_kw("addrspace"):
            raise Unsupported("addrspace")
        if self.is_kw("global"):
            const = "false"
        elif self.is_kw("constant"):
            const = "true"
        else:
            raise Unsupported(f"global {self.peek()}")
        self.next()
        ty = self.typ()
        e = self.exp()
        if self.is_p(","):
            if self.is_kw("align", 1):
                self.next()
                self.next()
                anns.append(f"ANN_align {r_int_syntax(self.expect('INTEGER').val)}")
            if self.is_p(","):
                raise Unsupported("global annotations")
        return (f"(TLE_Global (mk_global {r_raw_id(name)} {ty} {const} (Some {e}) false false "
                f"{r_list(anns)}))")

    def toplevel(self):
        out = []
        while not self.is_p("EOF"):
            t = self.peek()
            if t.kind == "KW" and t.val == "define":
                out.append(self.definition())
            elif t.kind == "KW" and t.val == "declare":
                out.append(self.declaration())
            elif t.kind == "KW" and t.val == "target":
                self.next()
                w = self.next()
                self.expect("=")
                s = self.expect("STRING").val
                if w.val == "datalayout":
                    out.append(f"(TLE_Datalayout {show_string(s)})")
                elif w.val == "triple":
                    out.append(f"(TLE_Target {show_string(s)})")
                else:
                    raise ParseError("target")
            elif t.kind == "KW" and t.val == "source_filename":
                self.next()
                self.expect("=")
                out.append(f"(TLE_Source_filename {show_string(self.expect('STRING').val)})")
            elif t.kind == "GLOBAL":
                out.append(self.global_decl())
            elif t.kind == "LOCAL" and self.is_p("=", 1) and self.is_kw("type", 2):
                name = self.next().val
                self.next()
                self.next()
                if self.is_kw("opaque"):
                    raise Unsupported("opaque type")
                out.append(f"(TLE_Type_decl {r_ident(False, name)} {self.typ()})")
            elif t.kind == "KW" and t.val == "attributes":
                self.next()
                g = self.expect("ATTR_GRP_ID").val
                self.expect("=")
                self.expect("{")
                attrs = []
                while not self.is_p("}"):
                    tt = self.peek()
                    if tt.kind == "KW" and tt.val in FNATTR_KW:
                        self.next()
                        attrs.append(FNATTR_KW[tt.val])
                    elif tt.kind == "STRING":
                        self.next()
                        if self.is_p("="):
                            self.next()
                            v = self.expect("STRING").val
                            attrs.append(f"(FNATTR_Key_value ({show_string(tt.val)}, "
                                         f"{show_string(v)}))")
                        else:
                            attrs.append(f"(FNATTR_String {show_string(tt.val)})")
                    else:
                        raise Unsupported(f"attribute {tt.val}")
                self.expect("}")
                out.append(f"(TLE_Attribute_group {r_z(g)} {r_list(attrs)})")
            else:
                raise Unsupported(f"top-level entity {t}")
        return out


def unescape(s):
    """`Parse_util.unescape` of a c"..." string, as bytes."""
    b = s.encode("latin-1")
    out = bytearray()
    i = 0
    hexd = b"0123456789abcdefABCDEF"
    while i < len(b):
        c = b[i]
        if c == 0x5C:  # backslash
            if i + 1 < len(b) and b[i + 1] == 0x5C:
                out.append(0x5C)
                i += 2
                continue
            if i + 2 < len(b) + 0 and i + 2 <= len(b) - 1 + 1 and i + 2 < len(b) + 1 \
                    and i + 2 <= len(b) and len(b) - i >= 3 and b[i + 1] in hexd \
                    and b[i + 2] in hexd:
                out.append(int(b[i + 1:i + 3], 16))
                i += 3
                continue
            out.append(0x5C)
            i += 1
            continue
        out.append(c)
        i += 1
    return bytes(out)


def parse(text, filename):
    """The printed top-level entities of `text`, as Vellvm's parser would read them."""
    return Parser(text, filename).toplevel()


def dump(text, filename):
    """The `.v.ast` text of a program, as `vellvm -print-ast filename` writes it."""
    return "[" + ";".join(parse(text, filename)) + "]"


# --------------------------------------------------------------------------------------------
# Recorded-pair checking and command line

from collections import Counter
from pathlib import Path
import io
import subprocess
import tempfile


_COUNT_NAMES = ("match", "mismatch", "unsupported", "parse-error")
_PARSE_FAILURES = (ParseError, ValueError, KeyError, IndexError)
_FILE_INFO_RE = re.compile(rb'mk_file_info[ \t\r\n]+"((?:\\.|[^"\\])*)"')


class RecordedDumpError(Exception):
    """A recording cannot provide one unambiguous canonical source name."""


class RecordedPair:
    """One current source and its recorded AST dump."""

    __slots__ = ("source", "recorded", "label", "fallback_name")

    def __init__(self, source, recorded, label, fallback_name=None):
        self.source = Path(source)
        self.recorded = Path(recorded)
        self.label = label
        self.fallback_name = fallback_name


def _package_root():
    """The package containing this file, independent of the caller's cwd."""
    return Path(__file__).resolve().parent.parent


def _path_key(path):
    return str(Path(path).resolve())


def _label(path, package):
    path = Path(path)
    try:
        return path.resolve().relative_to(Path(package).resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def _input_roots(package):
    return (Path(package) / "data", Path(package) / "third_party")


def _artifact_count(package):
    """Count source and recording artifacts independently of the pairing pass."""
    total = 0
    for root in _input_roots(package):
        if not root.is_dir():
            continue
        for pattern in ("*.ll", "*.ll.v.ast"):
            total += sum(1 for path in root.rglob(pattern) if path.is_file())
    return total


def _source_for_dump(recorded, package):
    """Resolve the current source layout for a recorded dump, if it has one."""
    package = Path(package)
    recorded = Path(recorded)
    try:
        rel = recorded.resolve().relative_to(package.resolve())
    except ValueError:
        return None
    if not rel.parts:
        return None
    if rel.parts[0] == "data":
        data_rel = Path(*rel.parts[1:])
        if data_rel.parts and data_rel.parts[0] == "vellvm-ocaml":
            # Recorded OCaml-era dumps live below data/vellvm-ocaml, while
            # their public sources live beside the package's third_party tree.
            source = package / Path(*data_rel.parts[1:])
        else:
            source = package / rel
    elif rel.parts[0] == "third_party":
        source = package / rel
    else:
        return None
    suffix = ".v.ast"
    text = str(source)
    if not text.endswith(suffix):
        return None
    return Path(text[:-len(suffix)])


def _fallback_name(source, package):
    """A name for dumps without file-info metadata (where it cannot affect bytes)."""
    return _label(source, package)


def discover_pairs(package=None):
    """Return (pairs, dump-only artifacts, source-only artifacts).

    Only the package's public data and third_party roots are enumerated.  A
    dump without its current source, and a source without a recording, are
    returned explicitly; neither is silently treated as a compatibility result.
    """
    package = Path(package) if package is not None else _package_root()
    roots = _input_roots(package)
    sources = []
    dumps = []
    for root in roots:
        if not root.is_dir():
            continue
        sources.extend(p for p in root.rglob("*.ll") if p.is_file())
        dumps.extend(p for p in root.rglob("*.ll.v.ast") if p.is_file())
    sources = sorted(set(sources), key=lambda p: _label(p, package))
    dumps = sorted(set(dumps), key=lambda p: _label(p, package))
    source_keys = {_path_key(p) for p in sources}
    pairs = []
    dump_only = []
    paired_sources = set()
    for recorded in dumps:
        source = _source_for_dump(recorded, package)
        if source is None or _path_key(source) not in source_keys or not source.is_file():
            if source is None:
                reason = "no current-source layout mapping"
            else:
                reason = "no current source at " + _label(source, package)
            dump_only.append((recorded, reason))
            continue
        label = _label(recorded, package)
        pairs.append(RecordedPair(source, recorded, label, _fallback_name(source, package)))
        paired_sources.add(_path_key(source))
    source_only = [p for p in sources if _path_key(p) not in paired_sources]
    return pairs, dump_only, source_only


def _decode_recorded_string(raw):
    """Decode the printed Rocq string escapes used in file-info metadata."""
    text = raw.decode("utf-8")
    out = []
    i = 0
    escapes = {"t": "\t", "n": "\n", "r": "\r", '"': '"', "\\": "\\"}
    while i < len(text):
        ch = text[i]
        if ch != "\\":
            out.append(ch)
            i += 1
            continue
        if i + 1 >= len(text):
            out.append("\\")
            i += 1
            continue
        if i + 3 < len(text) and text[i + 1:i + 4].isdigit():
            out.append(chr(int(text[i + 1:i + 4], 10)))
            i += 4
            continue
        nxt = text[i + 1]
        if nxt in escapes:
            out.append(escapes[nxt])
        else:
            # Keep an unknown escape verbatim rather than changing a name.
            out.append("\\" + nxt)
        i += 2
    return "".join(out)


def _canonical_name(recorded_bytes, pair):
    """Extract the single source name recorded in file-info metadata."""
    names = []
    for match in _FILE_INFO_RE.finditer(recorded_bytes):
        try:
            name = _decode_recorded_string(match.group(1))
        except (UnicodeError, ValueError) as exc:
            raise RecordedDumpError("invalid recorded source-name escape: " + str(exc)) from exc
        if name not in names:
            names.append(name)
    if len(names) > 1:
        raise RecordedDumpError("inconsistent recorded source names: " + repr(names))
    if names:
        return names[0]
    # A dump with no instruction metadata has no filename-dependent bytes.
    # The fallback also gives malformed/unsupported synthetic inputs a stable
    # name without consulting the checkout or an external tool.
    return pair.fallback_name if pair.fallback_name is not None else pair.label


def _issue_text(category, pair, reason):
    return category + "\t" + pair.label + "\t" + reason


def _first_difference(got, want):
    limit = min(len(got), len(want))
    for i in range(limit):
        if got[i] != want[i]:
            return i
    return limit


def _compare_pairs(pairs, verbose=False, out=None, emit=True):
    """Compare pairs, returning (four counts, fatal mismatch labels, issues).

    Unsupported and source ParseError outcomes are compatibility categories,
    not hidden skips.  Recorded-byte mismatches and unreadable/invalid pair
    artifacts are fatal and are included in the returned mismatch labels.
    """
    out = out if out is not None else sys.stdout
    counts = Counter({name: 0 for name in _COUNT_NAMES})
    mismatches = []
    issues = []

    def report(category, pair, reason, fatal=False, mismatch=False):
        counts[category] += 1
        item = (category, pair.label, reason, fatal)
        issues.append(item)
        if emit:
            print(_issue_text(category, pair, reason), file=out)
        if mismatch or fatal:
            mismatches.append(pair.label)

    for pair in pairs:
        try:
            source_bytes = pair.source.read_bytes()
            recorded_bytes = pair.recorded.read_bytes()
        except OSError as exc:
            report("parse-error", pair, "unreadable recorded pair: " + str(exc), fatal=True)
            continue
        try:
            name = _canonical_name(recorded_bytes, pair)
        except RecordedDumpError as exc:
            report("mismatch", pair, "invalid recorded source-name metadata: " + str(exc),
                   fatal=True, mismatch=True)
            continue
        try:
            got = dump(source_bytes, name).encode("utf-8")
        except Unsupported as exc:
            report("unsupported", pair, str(exc) or "construct outside the modeled subset")
            continue
        except _PARSE_FAILURES as exc:
            report("parse-error", pair, str(exc) or exc.__class__.__name__)
            continue
        except UnicodeError as exc:
            report("mismatch", pair, "cannot encode generated dump: " + str(exc),
                   fatal=True, mismatch=True)
            continue
        if got == recorded_bytes:
            counts["match"] += 1
            if verbose and emit:
                print("match\t" + pair.label, file=out)
            continue
        k = _first_difference(got, recorded_bytes)
        reason = (f"byte {k}: got {got[max(0, k - 48):k + 96]!r} "
                  f"want {recorded_bytes[max(0, k - 48):k + 96]!r}")
        report("mismatch", pair, reason, fatal=True, mismatch=True)
    return counts, mismatches, issues


def _print_unpaired(dump_only, source_only, package, out):
    for recorded, reason in dump_only:
        print("unpaired-dump\t" + _label(recorded, package) + "\t" + reason +
              "; recorded bytes were not changed or compared", file=out)
    for source in source_only:
        print("unpaired-source\t" + _label(source, package) +
              "\tno recorded .ll.v.ast pair in the current input roots; not compared", file=out)


def _smoke_pair(package):
    """Find the public ret1 source/recording pair without using another tool."""
    package = Path(package)
    rel = Path("third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll")
    candidates = [
        (package / rel, package / "data" / "vellvm-ocaml" / Path(str(rel) + ".v.ast")),
        (package / rel, Path(str(package / rel) + ".v.ast")),
    ]
    # Also accept a checkout-level public third_party tree when present.
    repo = package.parent.parent
    candidates.append((repo / rel, package / "data" / "vellvm-ocaml" / Path(str(rel) + ".v.ast")))
    for source, recorded in candidates:
        if source.is_file() and recorded.is_file():
            return RecordedPair(source, recorded, "smoke:" + _label(recorded, package),
                                _fallback_name(source, package))
    return None


def check_corpus(verbose=False, package=None, smoke=True, out=None):
    """Check all current recorded pairs and return (counts, fatal mismatch labels)."""
    out = out if out is not None else sys.stdout
    package = Path(package) if package is not None else _package_root()
    pairs, dump_only, source_only = discover_pairs(package)
    artifact_count = _artifact_count(package)
    accounted = 2 * len(pairs) + len(dump_only) + len(source_only)
    counts, mismatches, _ = _compare_pairs(pairs, verbose=verbose, out=out)
    if not pairs:
        print("corpus-error\tno current source/recorded-dump pairs found", file=out)
        mismatches.append("<empty-corpus>")
    _print_unpaired(dump_only, source_only, package, out)
    if accounted != artifact_count:
        print(f"corpus-error\tinput-accounting\tdiscovered {artifact_count} artifacts but "
              f"accounted for {accounted}", file=out)
        mismatches.append("<input-accounting>")
    smoke_status = "not-requested"
    if smoke:
        smoke_pair = _smoke_pair(package)
        if smoke_pair is None:
            smoke_status = "unavailable"
            print("smoke=unavailable\tpublic ret1.ll source/recorded pair not present", file=out)
        else:
            smoke_counts, smoke_mismatches, smoke_issues = _compare_pairs(
                [smoke_pair], verbose=False, out=out, emit=False)
            if smoke_counts["match"] == 1 and not smoke_issues and not smoke_mismatches:
                smoke_status = "match"
                print("smoke=match\t" + smoke_pair.label +
                      "\tdirect regeneration is byte-identical", file=out)
            else:
                if smoke_counts["unsupported"]:
                    smoke_status = "unsupported"
                elif smoke_counts["parse-error"]:
                    smoke_status = "parse-error"
                else:
                    smoke_status = "mismatch"
                mismatches.extend(smoke_mismatches)
                if not smoke_mismatches:
                    # Unlike general corpus compatibility categories, every
                    # available smoke non-match violates the direct comparison.
                    mismatches.append(smoke_pair.label)
                for category, label, reason, fatal in smoke_issues:
                    print("smoke-" + category + "\t" + label + "\t" + reason, file=out)
    print(" ".join(f"{name}={counts[name]}" for name in _COUNT_NAMES), file=out)
    print(f"pairs={len(pairs)} unpaired-dumps={len(dump_only)} "
          f"unpaired-sources={len(source_only)} artifacts={artifact_count} "
          f"accounted={accounted} smoke={smoke_status}", file=out)
    return counts, mismatches


# A small independent byte control.  The name intentionally differs from the
# temporary filename used by the self-test, so the check must honor metadata.
_SELF_TEST_SOURCE = b"define i32 @main() {\n  ret i32 1\n}\n"
_SELF_TEST_NAME = "canonical/control.ll"


def _self_test_dump_literal():
    return (
        b'[(TLE_Definition (mk_definition (mk_declaration (Name "main") '
        b'(TYPE_Function ((TYPE_I 32))\n        [] false) ([], []) [] []) [] '
        b'((mk_block (Anon (0)%Z) [] [] (((IVoid (0)%Z), (TERM_Ret ((TYPE_I 32), '
        b'(EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))))))), '
        b'[(METADATA_File_info (mk_file_info "canonical/control.ll" (2)%Z (2)%Z '
        b'(2)%Z (11)%Z))]) None), [])))]'
    )


def self_test():
    """Run hermetic controls and planted-failure tests of the corpus checker."""
    expected = _self_test_dump_literal()
    failures = []
    if dump(_SELF_TEST_SOURCE, _SELF_TEST_NAME).encode("utf-8") != expected:
        failures.append("byte-identical control does not match its independent literal")
    with tempfile.TemporaryDirectory(prefix="vast-self-test-") as temporary:
        root = Path(temporary)
        (root / "data").mkdir()
        (root / "third_party").mkdir()
        cases = {
            "control": (_SELF_TEST_SOURCE, expected),
            "malformed": (b"define i32 @main() {\n  ret i32 1\n", b"[]"),
            "unsupported": (b"define half @main() {\n  ret half 0.0\n}\n", b"[]"),
            "planted": (_SELF_TEST_SOURCE, expected + b"\n"),
        }
        for name, (source, recorded) in cases.items():
            (root / "data" / (name + ".ll")).write_bytes(source)
            (root / "data" / (name + ".ll.v.ast")).write_bytes(recorded)
        (root / "data" / "dump-only.ll.v.ast").write_bytes(b"[]")
        (root / "third_party" / "source-only.ll").write_bytes(_SELF_TEST_SOURCE)
        capture = io.StringIO()
        counts, mismatches = check_corpus(package=root, smoke=False, out=capture)
        wanted = {"match": 1, "mismatch": 1, "unsupported": 1, "parse-error": 1}
        for name, value in wanted.items():
            if counts[name] != value:
                failures.append(f"self-test {name} count {counts[name]} != {value}")
        if mismatches != ["data/planted.ll.v.ast"]:
            failures.append("planted recorded-dump mismatch was not rejected: " + repr(mismatches))
        text = capture.getvalue()
        for required in ("data/malformed.ll.v.ast", "data/unsupported.ll.v.ast",
                         "data/planted.ll.v.ast", "data/dump-only.ll.v.ast",
                         "third_party/source-only.ll", "pairs=4", "unpaired-dumps=1",
                         "unpaired-sources=1", "artifacts=10 accounted=10"):
            if required not in text:
                failures.append("self-test output hid " + required)

    cli_statuses = {}

    def run_cli(root):
        """Invoke a copied real CLI against one temporary package root."""
        script = root / "harness" / "vast.py"
        script.parent.mkdir(parents=True, exist_ok=True)
        script.write_bytes(Path(__file__).resolve().read_bytes())
        return subprocess.run(
            [sys.executable, "-I", str(script), "--check-corpus"],
            cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, check=False)

    def check_cli(label, result, expected_status, required=()):
        """Assert actual process status and deciding output for one control."""
        cli_statuses[label] = result.returncode
        text = result.stdout + result.stderr
        if result.returncode != expected_status:
            failures.append(f"{label} CLI exit {result.returncode} != {expected_status}: {text!r}")
        if result.stderr:
            failures.append(f"{label} CLI wrote stderr: {result.stderr!r}")
        for item in required:
            if item not in text:
                failures.append(f"{label} CLI output hid {item!r}: {text!r}")
        return text

    with tempfile.TemporaryDirectory(prefix="vast-self-test-empty-") as temporary:
        root = Path(temporary)
        (root / "data").mkdir()
        (root / "third_party").mkdir()
        (root / "data" / "dump-only.ll.v.ast").write_bytes(b"[]")
        (root / "third_party" / "source-only.ll").write_bytes(_SELF_TEST_SOURCE)
        capture = io.StringIO()
        counts, mismatches = check_corpus(package=root, smoke=False, out=capture)
        if any(counts[name] != 0 for name in _COUNT_NAMES):
            failures.append("empty-pair control had nonzero counts: " + repr(dict(counts)))
        if mismatches != ["<empty-corpus>"]:
            failures.append("empty pair set was not rejected: " + repr(mismatches))
        text = capture.getvalue()
        for required in ("corpus-error\tno current source/recorded-dump pairs found",
                         "unpaired-dump\tdata/dump-only.ll.v.ast",
                         "unpaired-source\tthird_party/source-only.ll",
                         "pairs=0 unpaired-dumps=1 unpaired-sources=1",
                         "artifacts=2 accounted=2"):
            if required not in text:
                failures.append("empty-pair control output hid " + required)
        result = run_cli(root)
        check_cli("empty-pair", result, 1, (
            "corpus-error\tno current source/recorded-dump pairs found",
            "unpaired-dump\tdata/dump-only.ll.v.ast",
            "unpaired-source\tthird_party/source-only.ll",
            "pairs=0 unpaired-dumps=1 unpaired-sources=1 artifacts=2 accounted=2 smoke=unavailable"))

    def smoke_case(source, recorded):
        """Run a real discovered ret1 pair as both general and smoke input."""
        with tempfile.TemporaryDirectory(prefix="vast-self-test-smoke-") as temporary:
            root = Path(temporary)
            rel = Path("third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll")
            source_path = root / rel
            recorded_path = root / "data" / "vellvm-ocaml" / Path(str(rel) + ".v.ast")
            source_path.parent.mkdir(parents=True)
            recorded_path.parent.mkdir(parents=True)
            source_path.write_bytes(source)
            recorded_path.write_bytes(recorded)
            capture = io.StringIO()
            counts, mismatches = check_corpus(package=root, smoke=True, out=capture)
            return counts, mismatches, capture.getvalue()

    counts, mismatches, text = smoke_case(_SELF_TEST_SOURCE, expected)
    if counts["match"] != 1 or mismatches or "smoke=match" not in text:
        failures.append("available matching smoke control was not clean: " +
                        repr((dict(counts), mismatches)))

    with tempfile.TemporaryDirectory(prefix="vast-self-test-no-smoke-") as temporary:
        root = Path(temporary)
        (root / "data").mkdir()
        (root / "third_party").mkdir()
        (root / "data" / "control.ll").write_bytes(_SELF_TEST_SOURCE)
        (root / "data" / "control.ll.v.ast").write_bytes(expected)
        capture = io.StringIO()
        counts, mismatches = check_corpus(package=root, smoke=True, out=capture)
        if counts["match"] != 1 or mismatches or "smoke=unavailable" not in capture.getvalue():
            failures.append("genuinely unavailable smoke control was not nonfatal: " +
                            repr((dict(counts), mismatches)))

    counts, mismatches, text = smoke_case(
        b"define half @main() {\n  ret half 0.0\n}\n", b"[]")
    if counts["unsupported"] != 1 or counts["mismatch"] != 0:
        failures.append("general unsupported classification changed: " + repr(dict(counts)))
    if len(mismatches) != 1 or not mismatches[0].startswith("smoke:"):
        failures.append("available unsupported smoke was not fatal: " + repr(mismatches))
    for required in ("smoke-unsupported\t", "smoke=unsupported"):
        if required not in text:
            failures.append("unsupported smoke output hid " + required)

    counts, mismatches, text = smoke_case(
        b"define i32 @main() {\n  ret i32 1\n", b"[]")
    if counts["parse-error"] != 1 or counts["mismatch"] != 0:
        failures.append("general parse-error classification changed: " + repr(dict(counts)))
    if len(mismatches) != 1 or not mismatches[0].startswith("smoke:"):
        failures.append("available parse-error smoke was not fatal: " + repr(mismatches))
    for required in ("smoke-parse-error\t", "smoke=parse-error"):
        if required not in text:
            failures.append("parse-error smoke output hid " + required)

    counts, mismatches, text = smoke_case(_SELF_TEST_SOURCE, expected + b"\n")
    if counts["mismatch"] != 1:
        failures.append("general smoke mismatch classification changed: " + repr(dict(counts)))
    if len(mismatches) != 2 or not any(label.startswith("smoke:") for label in mismatches):
        failures.append("available mismatched smoke was not fatal: " + repr(mismatches))
    if "smoke=mismatch" not in text:
        failures.append("mismatched smoke output hid smoke=mismatch")

    # Independently exercise the actual command-line process, not just the
    # internal return values above.  The copied script resolves its package
    # root to the temporary directory, so every input remains hermetic.
    def cli_smoke_case(source, recorded):
        with tempfile.TemporaryDirectory(prefix="vast-self-test-cli-smoke-") as temporary:
            root = Path(temporary)
            rel = Path("third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll")
            source_path = root / rel
            recorded_path = root / "data" / "vellvm-ocaml" / Path(str(rel) + ".v.ast")
            source_path.parent.mkdir(parents=True)
            recorded_path.parent.mkdir(parents=True)
            source_path.write_bytes(source)
            recorded_path.write_bytes(recorded)
            return run_cli(root)

    result = cli_smoke_case(_SELF_TEST_SOURCE, expected)
    check_cli("smoke-match", result, 0, (
        "smoke=match\tsmoke:data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast",
        "match=1 mismatch=0 unsupported=0 parse-error=0",
        "pairs=1 unpaired-dumps=0 unpaired-sources=0 artifacts=2 accounted=2 smoke=match"))

    with tempfile.TemporaryDirectory(prefix="vast-self-test-cli-no-smoke-") as temporary:
        root = Path(temporary)
        (root / "data").mkdir()
        (root / "third_party").mkdir()
        (root / "data" / "control.ll").write_bytes(_SELF_TEST_SOURCE)
        (root / "data" / "control.ll.v.ast").write_bytes(expected)
        result = run_cli(root)
        check_cli("smoke-unavailable", result, 0, (
            "smoke=unavailable\tpublic ret1.ll source/recorded pair not present",
            "match=1 mismatch=0 unsupported=0 parse-error=0",
            "pairs=1 unpaired-dumps=0 unpaired-sources=0 artifacts=2 accounted=2 smoke=unavailable"))

    with tempfile.TemporaryDirectory(prefix="vast-self-test-cli-general-") as temporary:
        root = Path(temporary)
        (root / "data").mkdir()
        (root / "third_party").mkdir()
        general_cases = {
            "control": (_SELF_TEST_SOURCE, expected),
            "malformed": (b"define i32 @main() {\n  ret i32 1\n", b"[]"),
            "unsupported": (b"define half @main() {\n  ret half 0.0\n}\n", b"[]"),
        }
        for name, (source, recorded) in general_cases.items():
            (root / "data" / (name + ".ll")).write_bytes(source)
            (root / "data" / (name + ".ll.v.ast")).write_bytes(recorded)
        result = run_cli(root)
        general_text = check_cli("general-nonfatal", result, 0, (
            "unsupported\tdata/unsupported.ll.v.ast\t",
            "parse-error\tdata/malformed.ll.v.ast\t",
            "match=1 mismatch=0 unsupported=1 parse-error=1",
            "pairs=3 unpaired-dumps=0 unpaired-sources=0 artifacts=6 accounted=6 smoke=unavailable"))
        for category, name in (("unsupported", "unsupported"), ("parse-error", "malformed")):
            prefix = category + "\tdata/" + name + ".ll.v.ast\t"
            line = next((line for line in general_text.splitlines() if line.startswith(prefix)), "")
            if not line.startswith(prefix) or not line[len(prefix):]:
                failures.append("general CLI control lacked a stated reason for " + category)

    result = cli_smoke_case(b"define half @main() {\n  ret half 0.0\n}\n", b"[]")
    check_cli("smoke-unsupported", result, 1, (
        "unsupported\tdata/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast\t",
        "smoke-unsupported\tsmoke:data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast\t",
        "match=0 mismatch=0 unsupported=1 parse-error=0",
        "pairs=1 unpaired-dumps=0 unpaired-sources=0 artifacts=2 accounted=2 smoke=unsupported"))

    result = cli_smoke_case(b"define i32 @main() {\n  ret i32 1\n", b"[]")
    check_cli("smoke-parse-error", result, 1, (
        "parse-error\tdata/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast\t",
        "smoke-parse-error\tsmoke:data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast\t",
        "match=0 mismatch=0 unsupported=0 parse-error=1",
        "pairs=1 unpaired-dumps=0 unpaired-sources=0 artifacts=2 accounted=2 smoke=parse-error"))

    result = cli_smoke_case(_SELF_TEST_SOURCE, expected + b"\n")
    check_cli("smoke-mismatch", result, 1, (
        "mismatch\tdata/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast\t",
        "smoke-mismatch\tsmoke:data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast\t",
        "match=0 mismatch=1 unsupported=0 parse-error=0",
        "pairs=1 unpaired-dumps=0 unpaired-sources=0 artifacts=2 accounted=2 smoke=mismatch"))

    if failures:
        for failure in failures:
            print("VAST-SELF-TEST-FAILED: " + failure, file=sys.stderr)
        return 1
    print("VAST-SELF-TEST-OK: byte-control=match malformed=parse-error "
          "unsupported=unsupported planted-mismatch=rejected")
    print("VAST-SELF-TEST-OK: empty-pair=rejected "
          "unpaired-dump=data/dump-only.ll.v.ast "
          "unpaired-source=third_party/source-only.ll pairs=0 unpaired-dumps=1 "
          "unpaired-sources=1 artifacts=2 accounted=2")
    print("VAST-SELF-TEST-OK: smoke-match=match smoke-unavailable=nonfatal "
          "smoke-unsupported=rejected smoke-parse-error=rejected "
          "smoke-mismatch=rejected")
    print(f"VAST-SELF-TEST-OK: actual-cli empty-pair=exit-{cli_statuses['empty-pair']} "
          f"general-nonfatal=exit-{cli_statuses['general-nonfatal']} "
          f"smoke-match=exit-{cli_statuses['smoke-match']} "
          f"smoke-unavailable=exit-{cli_statuses['smoke-unavailable']} "
          f"smoke-unsupported=exit-{cli_statuses['smoke-unsupported']} "
          f"smoke-parse-error=exit-{cli_statuses['smoke-parse-error']} "
          f"smoke-mismatch=exit-{cli_statuses['smoke-mismatch']}")
    return 0


def main(argv):
    if "--self-test" in argv:
        return self_test()
    if "--check-corpus" in argv:
        counts, mismatches = check_corpus("--verbose" in argv)
        return 1 if mismatches else 0
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0 if argv else 2
    path = argv[0]
    name = path
    out = None
    rest = argv[1:]
    while rest:
        option = rest[0]
        if option in ("--name", "-o"):
            if len(rest) < 2:
                print(f"{option} needs a path", file=sys.stderr)
                return 2
            if option == "--name":
                name = rest[1]
            else:
                out = rest[1]
            rest = rest[2:]
        else:
            print(f"unknown option {option}", file=sys.stderr)
            return 2
    try:
        with open(path, "rb") as handle:
            src = handle.read()
        text = dump(src, name)
    except Unsupported as exc:
        print(f"unsupported: {exc}", file=sys.stderr)
        return 3
    except _PARSE_FAILURES as exc:
        print(f"parse error: {exc}", file=sys.stderr)
        return 4
    except OSError as exc:
        print(f"I/O error: {exc}", file=sys.stderr)
        return 2
    data = text.encode("utf-8")
    if out:
        try:
            with open(out, "wb") as handle:
                handle.write(data)
        except OSError as exc:
            print(f"I/O error: {exc}", file=sys.stderr)
            return 2
    else:
        sys.stdout.buffer.write(data)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
