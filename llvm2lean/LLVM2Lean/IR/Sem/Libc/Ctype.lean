import LLVM2Lean.IR.Sem.Libc.Base
import LLVM2Lean.IR.Sem.Havoc

/-!
# `<ctype.h>`'s built-ins and tables (C17 7.4, `CtypeFn`)

(docs: library functions, "Character classes")

The C locale's character classes and case maps, as glibc's inline code reads them and as the
out-of-line functions compute them. Only the C locale exists: no built-in sets another one.

* **The domain** (C17 7.4p1: "In all cases the argument is an `int`, the value of which shall be
  representable as an `unsigned char` or shall equal the value of the macro `EOF`. If the argument
  has any other value, the behavior is undefined"): `[-1, 255]` by default, glibc's `[-128, 255]`
  under the opt-in target fact `ctype-signed-char` (`SemCfg.ctypeSignedChar`). Glibc's tables
  have 384 entries from index `-128` so that a `signed char` passed unconverted reads an entry
  (`glibc-2.35:ctype/ctype.h:68-78`); C leaves that call undefined, and the fact states glibc's
  answer.
* **The tables** (`CtypeTab.table`): three constant link objects, which the start link
  (`Start.link`) appends when the module declares the matching `__ctype_*_loc` built-in. Each
  holds the domain's entries in order, so an index outside it falls outside the block: an inline
  class test of glibc on `-2` is UB by default, and one on `-129` UB under both extents. The class
  entries use glibc's bit encoding (`CClass.bit`, `_ISbit`, `ctype/ctype.h:39-60`), which musl's
  `__ctype_b_loc` table copies, so that glibc's inline masks test them; they are generated from
  the C locale's classes (`CClass.holds`) and checked against glibc's table
  (`locale/C-ctype.c:33-288`) by a test. EOF is in no class and both case maps give EOF; a
  `signed char` index `i < -1` gives the entry of `i + 256` (glibc's 384-entry layout).
* **The cells** (`CtypeTab.cell`): one constant pointer per table, to its entry `0`, one entry
  into the block by default and 128 under the fact. Both libraries declare the result of
  `__ctype_*_loc` a pointer to `const` (`ctype/ctype.h:79-84`; musl's cell is `static const
  unsigned short *const ptable`, `src/ctype/__ctype_b_loc.c:36`): a write through it or into a
  table is UB here, the side of the code that leaves it undefined; glibc's cell is a writable
  per-thread variable (`ctype/ctype-info.c:22`), whose value is the same in every thread with one
  locale.
* **`__ctype_b_loc`, `__ctype_tolower_loc`, `__ctype_toupper_loc`** return their cell's address and
  access nothing, as their declarations `__attribute__ ((__const__))` require. On a module the
  start link has not made there is no cell: the call is `unsupported`.
* **The out-of-line functions.** `isalnum` … `isxdigit`, `isblank`, `tolower` and `toupper` read
  their argument in the domain, UB outside it, and compute their result from the classes, accessing
  no memory. A class test that holds returns a nonzero `int`, an environment choice at each call
  (`truthVal`): C17 7.4.1 fixes only "nonzero", glibc returns the class bit (`isalpha('A')` is
  1024) and LLVM's SimplifyLibCalls folds `isdigit` to `0` or `1` (ledger row L13), so both values
  meet in one run. `tolower` and `toupper` return the case map's entry: the argument unchanged
  outside the letters (C17 7.4.2.1p3, 7.4.2.2p3), EOF for EOF, and under the fact glibc's `i +
  256` for a negative `i` (`tolower(-2)` is 254, ledger row L13). `isascii` and `toascii`, which
  XSI defines on every `int`, have no domain.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

/-! ## The C locale -/

/-- The position of class `c`'s bit in glibc's `_ISbit` numbering (`ctype/ctype.h:48-59`). -/
def CClass.index : CClass → Nat
  | .upper => 0 | .lower => 1 | .alpha => 2 | .digit => 3 | .xdigit => 4 | .space => 5
  | .print => 6 | .graph => 7 | .blank => 8 | .cntrl => 9 | .punct => 10 | .alnum => 11

/-- Every class, in glibc's order. -/
def CClass.all : List CClass :=
  [.upper, .lower, .alpha, .digit, .xdigit, .space, .print, .graph, .blank, .cntrl, .punct, .alnum]

/-- **Class `c`'s bit in a class-table entry**: glibc's `_ISbit` on a little-endian target,
`(bit) < 8 ? ((1 << (bit)) << 8) : ((1 << (bit)) >> 8)` (`ctype/ctype.h:43`), so that the byte
order of the 16-bit entry puts the first eight classes in its high byte. -/
def CClass.bit (c : CClass) : Nat :=
  if c.index < 8 then 2 ^ c.index * 256 else 2 ^ c.index / 256

/-- A letter of the C locale's upper case, `A` … `Z`. -/
def upperC (c : Nat) : Bool := 65 ≤ c && c ≤ 90

/-- A letter of the C locale's lower case, `a` … `z`. -/
def lowerC (c : Nat) : Bool := 97 ≤ c && c ≤ 122

/-- A decimal digit, `0` … `9`. -/
def digitC (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- A printing character of the C locale: space to `~` (C17 7.4p3). -/
def printC (c : Nat) : Bool := 32 ≤ c && c ≤ 126

/-- **The C locale's classes** of the `unsigned char` value `c` (C17 7.4.1, with POSIX's "POSIX
Locale" for the classes C17 leaves to the locale): letters and digits are ASCII's, the standard
white-space characters are space and `\t \n \v \f \r` (7.4.1.10p2), the blank ones space and `\t`
(7.4.1.3p2), the control characters `0` … `31` and `127`; no value from 128 to 255 is in a class
(ledger row L16). -/
def CClass.holds : CClass → Nat → Bool
  | .upper, c => upperC c
  | .lower, c => lowerC c
  | .alpha, c => upperC c || lowerC c
  | .digit, c => digitC c
  | .xdigit, c => digitC c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
  | .space, c => c == 32 || (9 ≤ c && c ≤ 13)
  | .print, c => printC c
  | .graph, c => printC c && c != 32
  | .blank, c => c == 32 || c == 9
  | .cntrl, c => c < 32 || c == 127
  | .punct, c => printC c && c != 32 && !(upperC c || lowerC c || digitC c)
  | .alnum, c => upperC c || lowerC c || digitC c

/-- The class-table entry of the `unsigned char` value `c`: the bits of its classes. -/
def classBits (c : Nat) : Nat :=
  ((CClass.all.filter (·.holds c)).map CClass.bit).sum

/-- The C locale's lower-case map (C17 7.4.2.1). -/
def toLowerC (c : Nat) : Nat := if upperC c then c + 32 else c

/-- The C locale's upper-case map (C17 7.4.2.2). -/
def toUpperC (c : Nat) : Nat := if lowerC c then c - 32 else c

/-! ## The tables and their cells -/

/-- **The lowest index of the tables' domain**: `EOF` (`-1`), or `-128` under the target fact
`ctype-signed-char` (`sc`). -/
def ctypeLow (sc : Bool) : Int := if sc then -128 else -1

/-- The number of entries of a table: 257, or 384 under the target fact. -/
def ctypeSize (sc : Bool) : Nat := (256 - ctypeLow sc).toNat

/-- **The entry of table `t` at index `i`** of the domain: no class and EOF for EOF (`-1`); for a
`signed char` index `i < -1`, the entry of `i + 256`; otherwise the class bits or the case map of
`i`. -/
def CtypeTab.entry (t : CtypeTab) (i : Int) : Int :=
  if i = -1 then (match t with | .cls => 0 | _ => -1)
  else
    let c := (i % 256).toNat
    match t with
    | .cls => classBits c
    | .lower => toLowerC c
    | .upper => toUpperC c

/-- The width of a table's entries: glibc's `unsigned short` classes and `int32_t` case maps. -/
def CtypeTab.width : CtypeTab → Nat
  | .cls => 16
  | _ => 32

/-- The name of a table's link object. -/
def CtypeTab.name : CtypeTab → String
  | .cls => "__llvm2lean.ctype_b"
  | .lower => "__llvm2lean.ctype_tolower"
  | .upper => "__llvm2lean.ctype_toupper"

/-- The name of a table's cell. -/
def CtypeTab.cellName (t : CtypeTab) : String := t.name ++ ".cell"

/-- The three tables. -/
def CtypeTab.all : List CtypeTab := [.cls, .lower, .upper]

/-- **Table `t`** as a link object: a constant array of the domain's entries, in order. -/
def CtypeTab.table (sc : Bool) (t : CtypeTab) : Global :=
  let w := t.width
  let idx := (List.range (ctypeSize sc)).map fun (k : Nat) => ctypeLow sc + (k : Int)
  { name := t.name, ty := .arr (ctypeSize sc) (.int w), isConst := true,
    init := some (.arr (.int w) (idx.map fun i => .int w (BitVec.ofInt w (t.entry i)))),
    align := some (w / 8) }

/-- **Table `t`'s cell**, the table being global `g`: a constant pointer to its entry `0`. -/
def CtypeTab.cell (sc : Bool) (t : CtypeTab) (g : GlobalId) : Global :=
  { name := t.cellName, ty := .ptr, isConst := true,
    init := some (.gep { inbounds := true } (.int t.width) (.global g)
      [.int 64 (BitVec.ofInt 64 (-ctypeLow sc))]),
    align := some 8 }

/-- The tables the module asks for: those whose `__ctype_*_loc` it declares at the built-in's
prototype (`Decl.builtin?`). -/
def ctypeTabs (m : Module) : List CtypeTab :=
  CtypeTab.all.filter fun t => m.decls.any (·.builtin? == some (.ctype (.loc t)))

/-- **The ctype objects the start link appends**, the first at global index `base`: each table the
module asks for (`ctypeTabs`), then its cell. -/
def ctypeObjects (sc : Bool) (m : Module) (base : Nat) : List Global :=
  (ctypeTabs m).zipIdx.flatMap fun (t, k) => [t.table sc, t.cell sc (base + 2 * k)]

/-- The global of table `t`'s cell in `m`, if the start link added it. -/
def ctypeCell? (m : Module) (t : CtypeTab) : Option GlobalId :=
  m.globals.findIdx? (·.name == t.cellName)

/-! ## The built-ins -/

/-- The C name of a ctype built-in, for messages. -/
def CtypeFn.cName : CtypeFn → String
  | .loc .cls => "__ctype_b_loc"
  | .loc .lower => "__ctype_tolower_loc"
  | .loc .upper => "__ctype_toupper_loc"
  | .is c => "is" ++ (match c with
    | .upper => "upper" | .lower => "lower" | .alpha => "alpha" | .digit => "digit"
    | .xdigit => "xdigit" | .space => "space" | .print => "print" | .graph => "graph"
    | .blank => "blank" | .cntrl => "cntrl" | .punct => "punct" | .alnum => "alnum")
  | .tolower => "tolower"
  | .toupper => "toupper"
  | .isascii => "isascii"
  | .toascii => "toascii"

/-- **A class test's result** from the environment answer `k`: `0` when it fails, otherwise any
nonzero `int` as `k` varies, `1` at the zero oracle. -/
def truthVal (b : Bool) (k : Nat) : Val :=
  .int 32 (.val (if b then BitVec.ofNat 32 (k % (2 ^ 32 - 1) + 1) else 0))

/-- An `int` result. -/
def intVal (x : Int) : Val := .int 32 (.val (BitVec.ofInt 32 x))

/-- **The domain of a ctype function's argument** (C17 7.4p1): `[-1, 255]`, or `[-128, 255]` under
the target fact `ctype-signed-char`. -/
def ctypeDom (cfg : SemCfg) (x : Int) : Bool :=
  decide (ctypeLow cfg.ctypeSignedChar ≤ x) && decide (x ≤ 255)

/-- Why a ctype function's argument `x` outside the domain is UB. -/
def ctypeWhy (op : CtypeFn) (x : Int) : String :=
  s!"{op.cName}({x}): an argument neither an unsigned char value nor EOF (C17 7.4p1)"

/-- An `int` argument, read as signed. -/
def sint (n : Nat) : Int := (BitVec.ofNat 32 n).toInt

variable {H : Type} [LHeap H] [Who]

/-- **Run the ctype built-in `op`** of the module `m` on its arguments (module docstring): a
`__ctype_*_loc` returns its cell's address, `unsupported` when `m` has none; the class tests and
case maps compute from their argument, UB outside the domain (`ctypeDom`). -/
def execCtype (cfg : SemCfg) (m : Module) (op : CtypeFn) (args : List Val) : MG H Res := do
  match op, args with
  | .loc t, [] =>
    match ctypeCell? m t with
    | some g =>
      match (← getAddrs).globals[g]? with
      | some p => return .ret (.ptr (.val p))
      | none => throwIllFormed "library call: no address for a ctype cell"
    | none =>
      unsupported s!"{op.cName}: the module is not linked with the C library's ctype tables \
        (Start.link)"
  | .is c, [a] => do
    let x := sint (← natArg 32 a)
    if !ctypeDom cfg x then ub (ctypeWhy op x)
    return .ret (truthVal ((CtypeTab.cls.entry x).toNat &&& c.bit != 0) (← chooseEnv))
  | .tolower, [a] => do
    let x := sint (← natArg 32 a)
    if !ctypeDom cfg x then ub (ctypeWhy op x)
    return .ret (intVal (CtypeTab.lower.entry x))
  | .toupper, [a] => do
    let x := sint (← natArg 32 a)
    if !ctypeDom cfg x then ub (ctypeWhy op x)
    return .ret (intVal (CtypeTab.upper.entry x))
  | .isascii, [a] => return .ret (truthVal ((← natArg 32 a) < 128) (← chooseEnv))
  | .toascii, [a] => return .ret (.int 32 (.val (BitVec.ofNat 32 ((← natArg 32 a) % 128))))
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
