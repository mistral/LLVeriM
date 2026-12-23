import LLVM2Lean.IR.Sem.Step

/-!
# `printf`'s format (C17 7.21.6.1)

The conversion specifications `printf` accepts, their rendering on the fixed target, and `format`,
which formats a whole format string against the call site's arguments; `puts`'s output
(`putsOut`). Pure functions on the memory: the step that runs them is `Libc.execStdio`
(`IR/Sem/Libc/Stdio.lean`), and the rules they follow are listed in `IR/Sem/Libc.lean`'s module
documentation.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

/-! ## `printf` conversion specifications (C11 §7.21.6.1) -/

/-- Length modifiers. -/
inductive Len where
  | none | hh | h | l | ll | j | z | t | L
  deriving DecidableEq, Repr

/-- The width of an integer argument of a conversion with this length: `int` after the default
argument promotions for none/`hh`/`h`, 64 bits for the others on the fixed target. -/
def Len.argWidth : Len → Option Nat
  | .none | .hh | .h => some 32
  | .l | .ll | .j | .z | .t => some 64
  | .L => Option.none

/-- The width an integer argument is converted to before it is printed (`hh`: `char`, `h`:
`short`). -/
def Len.convWidth : Len → Nat
  | .hh => 8
  | .h => 16
  | .none => 32
  | _ => 64

/-- A conversion specification. -/
structure Spec where
  minus : Bool := false
  plus : Bool := false
  space : Bool := false
  alt : Bool := false
  zero : Bool := false
  width : Option Nat := none
  prec : Option Nat := none
  len : Len := .none
  conv : Char := ' '

/-- Flags, in any order. -/
def flags (s : Spec) : List Char → Spec × List Char
  | '-' :: cs => flags { s with minus := true } cs
  | '+' :: cs => flags { s with plus := true } cs
  | ' ' :: cs => flags { s with space := true } cs
  | '#' :: cs => flags { s with alt := true } cs
  | '0' :: cs => flags { s with zero := true } cs
  | cs => (s, cs)

/-- A decimal number, and the rest. -/
def number (n : Nat) : List Char → Nat × List Char
  | c :: cs => if c.isDigit then number (10 * n + (c.toNat - '0'.toNat)) cs else (n, c :: cs)
  | [] => (n, [])

/-- A length modifier. -/
def length : List Char → Len × List Char
  | 'h' :: 'h' :: cs => (.hh, cs)
  | 'h' :: cs => (.h, cs)
  | 'l' :: 'l' :: cs => (.ll, cs)
  | 'l' :: cs => (.l, cs)
  | 'j' :: cs => (.j, cs)
  | 'z' :: cs => (.z, cs)
  | 't' :: cs => (.t, cs)
  | 'L' :: cs => (.L, cs)
  | cs => (.none, cs)

/-- Parse a conversion specification after its `%`. -/
def parseSpec (cs : List Char) : Except Outcome (Spec × List Char) := do
  let (s, cs) := flags {} cs
  if cs.head? = some '*' then throw (.unsupported "printf: `*` field width")
  let (s, cs) := match cs with
    | c :: _ => if c.isDigit then let (w, cs) := number 0 cs; ({ s with width := some w }, cs)
                else (s, cs)
    | [] => (s, cs)
  let (s, cs) ← match cs with
    | '.' :: '*' :: _ => throw (.unsupported "printf: `*` precision")
    | '.' :: cs => let (p, cs) := number 0 cs; pure ({ s with prec := some p }, cs)
    | cs => pure (s, cs)
  let (len, cs) := length cs
  match cs with
  | c :: cs => return ({ s with len, conv := c }, cs)
  | [] => Mem.ub "printf: incomplete conversion specification"

/-! ## Rendering -/

/-- Pad to the field width: on the right with `-`, with zeros between prefix and digits with `0`
(when the conversion allows it), else with spaces on the left. -/
def pad (s : Spec) (zeroOk : Bool) (pre body : List Char) : List Char :=
  let n := pre.length + body.length
  let w := s.width.getD 0
  if w ≤ n then pre ++ body
  else if s.minus then pre ++ body ++ List.replicate (w - n) ' '
  else if s.zero && zeroOk then pre ++ List.replicate (w - n) '0' ++ body
  else List.replicate (w - n) ' ' ++ pre ++ body

/-- The digits of `n` in `base`. -/
def digits (base : Nat) (upper : Bool) (n : Nat) : List Char :=
  let ds := Nat.toDigits base n
  if upper then ds.map Char.toUpper else ds

/-- The sign prefix of a signed conversion. -/
def signOf (s : Spec) (neg : Bool) : List Char :=
  if neg then ['-'] else if s.plus then ['+'] else if s.space then [' '] else []

/-- An integer conversion of magnitude `mag` (§7.21.6.1p8 `d i o u x X`): the precision is the
minimum number of digits (precision 0 of 0 prints no digit), `#` forces a leading `0` (`o`) or
prefixes `0x` to a nonzero value (`x`), and `0` is ignored when a precision is given. -/
def fmtInt (s : Spec) (signed neg : Bool) (mag base : Nat) (upper : Bool) : List Char :=
  let ds := if s.prec = some 0 && mag = 0 then [] else digits base upper mag
  let ds := List.replicate (s.prec.getD 1 - ds.length) '0' ++ ds
  let ds := if s.alt && base = 8 && ds.head? != some '0' then '0' :: ds else ds
  let pre := (if signed then signOf s neg else []) ++
    (if s.alt && base = 16 && mag != 0 then ['0', if upper then 'X' else 'x'] else [])
  pad s s.prec.isNone pre ds

/-- `a / b` rounded to nearest, ties to even. -/
def divRound (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2 * r > b || (2 * r = b && q % 2 = 1) then q + 1 else q

/-- `num / den · 10^k` rounded to nearest, ties to even. -/
def scaleRound (num den : Nat) (k : Int) : Nat :=
  if 0 ≤ k then divRound (num * 10 ^ k.toNat) den else divRound num (den * 10 ^ (-k).toNat)

/-- The decimal exponent `X` of `num / den > 0`: `10^X ≤ num / den < 10^(X+1)`. -/
def expOf (num den : Nat) : Int :=
  let x0 : Int := (toString num).length - (toString den).length
  let ge (x : Int) : Bool :=
    if 0 ≤ x then num ≥ den * 10 ^ x.toNat else num * 10 ^ (-x).toNat ≥ den
  if ge x0 then x0 else x0 - 1

/-- `%f` of `num / den` with precision `p`. -/
def fixed (num den p : Nat) (alt : Bool) : List Char :=
  let n := divRound (num * 10 ^ p) den
  let frac := digits 10 false (n % 10 ^ p)
  digits 10 false (n / 10 ^ p) ++
    (if p > 0 || alt then '.' :: (List.replicate (p - frac.length) '0' ++ frac) else [])

/-- The digits of `num / den` rounded to `p + 1` significant digits, and its decimal exponent
after rounding. -/
def sciDigits (num den p : Nat) : Nat × Int :=
  if num = 0 then (0, 0) else
  let x := expOf num den
  let n := scaleRound num den (p - x)
  if n ≥ 10 ^ (p + 1) then (n / 10, x + 1) else (n, x)

/-- `%e` of `num / den` with precision `p`. -/
def sci (num den p : Nat) (alt upper : Bool) : List Char :=
  let (n, x) := sciDigits num den p
  let ds := digits 10 false n
  let ds := List.replicate (p + 1 - ds.length) '0' ++ ds
  let ex := digits 10 false x.natAbs
  ds.take 1 ++ (if p > 0 || alt then '.' :: ds.drop 1 else []) ++
    [if upper then 'E' else 'e', if x < 0 then '-' else '+'] ++
    List.replicate (2 - ex.length) '0' ++ ex

/-- Drop the trailing zeros of a fraction, and its point if nothing is left (`%g` without `#`). -/
def stripZeros (cs : List Char) : List Char :=
  if '.' ∈ cs then
    let r := (cs.reverse.dropWhile (· == '0'))
    (if r.head? = some '.' then r.tail else r).reverse
  else cs

/-- `%g` of `num / den` with precision `p` (§7.21.6.1p8: `%e` style if the exponent is below `-4`
or at least the precision, else `%f` style; trailing zeros removed unless `#`). -/
def general (num den p : Nat) (alt upper : Bool) : List Char :=
  let p := if p = 0 then 1 else p
  let x := (sciDigits num den (p - 1)).2
  if x < p && -4 ≤ x then
    let r := fixed num den (p - 1 - x).toNat alt
    if alt then r else stripZeros r
  else
    let r := sci num den (p - 1) alt upper
    if alt then r else
      let (m, e) := r.span (fun c => c != 'e' && c != 'E')
      stripZeros m ++ e

/-- A floating-point conversion of a `double` given by its bits. -/
def fmtFloat (s : Spec) (bits : BitVec 64) : List Char :=
  let v := bits.toNat
  let neg := v ≥ 2 ^ 63
  let e := (v / 2 ^ 52) % 2 ^ 11
  let f := v % 2 ^ 52
  let upper := s.conv.isUpper
  let sign := signOf s neg
  if e = 2047 then
    let w := if f = 0 then "inf" else "nan"
    pad s false sign (if upper then w.toUpper.toList else w.toList)
  else
    let (num, den) :=
      if e = 0 then (f, 2 ^ 1074)
      else if 1075 ≤ e then ((2 ^ 52 + f) * 2 ^ (e - 1075), 1)
      else (2 ^ 52 + f, 2 ^ (1075 - e))
    let p := s.prec.getD 6
    let body := match s.conv.toLower with
      | 'f' => fixed num den p s.alt
      | 'e' => sci num den p s.alt upper
      | _ => general num den p s.alt upper
    pad s true sign body

/-- A variadic argument of `printf`: its call-site type and its value. The type is needed because
an FP value is represented as `Val.int` (`EnvFrame.argTys`). -/
abbrev Arg := Ty × Val

/-- The UB of an argument whose type is not the one its conversion requires (§7.21.6.1p9). -/
def wrongTy {α : Type} : Except Outcome α :=
  Mem.ub "printf: an argument does not have the type its conversion requires"

/-- An integer argument of a conversion with length `len`, converted to `len.convWidth` bits
(unsigned; `hh` and `h` by §7.21.6.1p7). Its IR width must be the promoted width the conversion
reads: a C type of another width is the wrong type (§7.21.6.1p9), so `%d` of an `i64` and `%ld` of
an `i32` are UB. Its signedness is not checked, because the IR has none: clang emits the same
`i32 -1` for the defined `printf("%u", 4294967295u)` as for the undefined `printf("%u", -1)`, so the
call is defined and its bits are read as the conversion's type, as llubi reads them. The C
library's UB is the IR's where the IR shows it (`LangRef c46feed:14373-14377`), and no LLVM pass
reads the argument (`SimplifyLibCalls.cpp:3342-3421` at `llvmorg-23.1.6` folds a format's text,
`%s` and `%c`). That the argument has the C type its conversion reads is the C-level assumption
`format-signedness` (docs: library functions, "Built-in calls and their C types"). -/
def intArg (len : Len) : Arg → Except Outcome Nat
  | (.int w, .int _ (.val x)) =>
    if len.argWidth = some w then .ok (x.toNat % 2 ^ len.convWidth) else wrongTy
  | _ => wrongTy

/-- A pointer value. -/
def ptrVal : Val → Except Outcome PPtr
  | .ptr p => .ok p
  | _ => wrongTy

/-- A pointer argument. -/
def ptrArg : Arg → Except Outcome PPtr
  | (.ptr, v) => ptrVal v
  | _ => wrongTy

/-- A `double` argument, by its bits (`float` is promoted to `double`, §7.21.6.1p8). -/
def doubleArg : Arg → Except Outcome (BitVec 64)
  | (.fp .double, .int 64 (.val x)) => .ok x
  | _ => wrongTy

/-- A byte as a character (Latin-1): output is a byte string. -/
def byteChar (b : UInt8) : Char := Char.ofNat b.toNat

/-- Whether a pointer value is null (with provenance or not). -/
def isNullPtr : PPtr → Bool
  | .val q => decide (q = Ptr.null)
  | .noprov x .. => decide (x = 0)
  | .poison => false

/-- The text of one conversion (not `%n`) with argument `a`. -/
def conv (mem : Mem) (s : Spec) (a : Arg) : Except Outcome (List Char) := do
  let noAlt := do if s.alt then Mem.ub s!"printf: `#` flag with %{s.conv}"
  let noZero := do if s.zero then Mem.ub s!"printf: `0` flag with %{s.conv}"
  let noPrec := do if s.prec.isSome then Mem.ub s!"printf: a precision with %{s.conv}"
  match s.conv with
  | 'd' | 'i' | 'u' | 'o' | 'x' | 'X' => do
    if s.len = .L then Mem.ub "printf: `L` with an integer conversion"
    let n ← intArg s.len a
    let w := s.len.convWidth
    match s.conv with
    | 'd' | 'i' =>
      noAlt
      let neg := n ≥ 2 ^ (w - 1)
      return fmtInt s true neg (if neg then 2 ^ w - n else n) 10 false
    | 'u' => noAlt; return fmtInt s false false n 10 false
    | 'o' => return fmtInt s false false n 8 false
    | c => return fmtInt s false false n 16 (c = 'X')
  | 'c' => do
    noAlt; noZero; noPrec
    -- `%lc`: deferred (`deferredConv`), after its argument's kind (an integer, `wint_t`'s width the
    -- target's).
    if s.len = .l then
      match a with
      | (.int _, _) => return []
      | _ => wrongTy
    unless s.len = .none do Mem.ub "printf: a length modifier with %c"
    return pad s false [] [Char.ofNat ((← intArg .none a) % 256)]
  | 's' => do
    noAlt; noZero
    -- `%ls`: deferred (`deferredConv`), after its argument's kind (a non-null pointer).
    if s.len = .l then
      if isNullPtr (← ptrArg a) then Mem.ub "printf: %ls of a null pointer"
      return []
    unless s.len = .none do Mem.ub "printf: a length modifier with %s"
    let bs ← mem.readCStr (← ptrArg a) s.prec
    return pad s false [] (bs.map byteChar)
  | 'p' => do
    noAlt; noZero; noPrec
    unless s.len = .none do Mem.ub "printf: a length modifier with %p"
    match ← ptrArg a with
    | .val q =>
      -- glibc's form (the `printf-pointer-form` target fact): `(nil)` for null; with provenance:
      -- deferred (`deferredConv`).
      if q = Ptr.null then return pad s false [] "(nil)".toList
      else return []
    | .noprov x .. =>
      if x = 0 then return pad s false [] "(nil)".toList
      else return pad s false [] ("0x".toList ++ digits 16 false x.toNat)
    | .poison => Mem.ub "printf: poison argument"
  | 'f' | 'F' | 'e' | 'E' | 'g' | 'G' | 'a' | 'A' => do
    -- `long double`: deferred (`deferredConv`), after its argument's kind (floating-point, of the
    -- target's width).
    if s.len = .L then
      match a with
      | (.fp _, _) => return []
      | _ => wrongTy
    unless s.len = .none || s.len = .l do Mem.ub "printf: a length modifier with a float conversion"
    let x ← doubleArg a
    if s.conv.toLower = 'a' then return []  -- `%a`: deferred (`deferredConv`)
    return fmtFloat s x
  | c => Mem.ub s!"printf: invalid conversion specifier '{c}'"

/-- `%n`: store the number of bytes written so far into the object `a` points to, of the type the
length modifier names (`int` by default). Flags, width or precision on `%n` are UB. -/
def storeCount (mem : Mem) (s : Spec) (a : Arg) (count : Nat) : Except Outcome Mem := do
  if s.minus || s.plus || s.space || s.alt || s.zero || s.width.isSome || s.prec.isSome then
    Mem.ub "printf: flags, width or precision with %n"
  if s.len = .L then Mem.ub "printf: `L` with %n"
  let w := s.len.convWidth
  mem.store (.int w) (← ptrArg a) (.int w (.val (BitVec.ofNat w count))) (w / 8)

/-- One access a conversion makes through its argument (`%s` reads, `%n` writes): the pointer, the
number of bytes, and whether it is a write. -/
abbrev Acc := PPtr × Nat × Bool

/-- `%s`'s checks that read no memory, in `conv`'s order (C17 7.21.6.1p6, p8-9): no `#` or `0`
flag; with the length modifier `l` (`%ls`) a non-null pointer, else no length modifier and a
pointer. `format` runs them in place of `conv` for a `%s` after a `%n` that follows a conversion the
semantics does not run (`blind`), whose read could see the count that `%n` stored, which is no
standard's. -/
def strKind (s : Spec) (a : Arg) : Except Outcome Unit := do
  if s.alt then Mem.ub s!"printf: `#` flag with %{s.conv}"
  if s.zero then Mem.ub s!"printf: `0` flag with %{s.conv}"
  if s.len = .l then
    if isNullPtr (← ptrArg a) then Mem.ub "printf: %ls of a null pointer"
  else
    unless s.len = .none do Mem.ub "printf: a length modifier with %s"
    let _ ← ptrArg a

/-- Whether conversion `s` is over the interpreter-only cap `bulk` (`SemCfg.bulkLimit`, `none` in
the reference semantics): its field width or its precision exceeds it. Padding and digits are built
eagerly, so such a conversion is one the semantics does not run (`deferredWhy?`). -/
def Spec.overCap (bulk : Option Nat) (s : Spec) : Bool :=
  bulk.any fun b => b < s.width.getD 0 || b < s.prec.getD 0

/-- Conversion `s` without what makes it costly: no field width, and precision `0` in place of a
precision, except `%s`'s, which bounds its read (§7.21.6.1p8) and builds nothing. `conv` decides
the same UB for it as for `s`: no check reads the width, and those that read the precision only
test whether there is one (a precision with `%c` or `%p`). -/
def Spec.capped (s : Spec) : Spec :=
  { s with width := none, prec := if s.conv = 's' then s.prec else s.prec.map fun _ => 0 }

/-- The text of one conversion (not `%n`) with argument `a`, as `format` makes it: `conv`'s, but
for a `%s` after a `%n` that follows a deferred conversion (`blind`), whose argument's kind alone is
checked (`strKind`) and which renders as nothing, and for a conversion over the cap `bulk`
(`Spec.overCap`), checked and read without its width and precision (`Spec.capped`) and rendered as
nothing (`deferredWhy?`). -/
def convAt (mem : Mem) (s : Spec) (a : Arg) (blind : Bool) (bulk : Option Nat := none) :
    Except Outcome (List Char) :=
  if blind && s.conv = 's' then strKind s a >>= fun _ => pure []
  else if s.overCap bulk then conv mem s.capped a >>= fun _ => pure []
  else conv mem s a

/-- **Whether a conversion is one the semantics does not run**, of specification `s` and argument
value `v`: its reason, and whether it prints something (all but `%ls`, and a `%s` over the cap by
its precision alone, which may print nothing). A conversion but `%n` over the interpreter-only cap
`bulk` (`Spec.overCap`; `%n` with a width or a precision is UB, `storeCount`), `%p` of a pointer
with provenance, `%lc`, `%ls` (wide characters), `L` (`long double`)
and `%a`. -/
def deferredWhy? (s : Spec) (v : Val) (bulk : Option Nat := none) : Option (String × Bool) :=
  if s.conv != 'n' && s.overCap bulk then
    some ("printf: a field width or precision too large for the interpreter",
      s.conv != 's' || 0 < s.width.getD 0)
  else if s.conv == 'p' then
    match v with
    | .ptr (.val q) => if q = Ptr.null then none else
        some ("printf: %p of a pointer with provenance (addresses not modelled)", true)
    | _ => none
  else if (s.conv == 'c' || s.conv == 's') && s.len == .l then
    some (s!"printf: %l{s.conv}", s.conv == 'c')
  else if ['f', 'F', 'e', 'E', 'g', 'G', 'a', 'A'].contains s.conv && s.len == .L then
    some ("printf: long double (`L`)", true)
  else if s.conv.toLower == 'a' then some ("printf: %a", true)
  else none

/-- The bytes `readCStr` read for a string of length `len` at most `max`: the string and its NUL,
or `max` bytes when the read stopped there (`%.Ns`). -/
def cStrBytes (len : Nat) (max : Option Nat) : Nat := if max.any (· ≤ len) then len else len + 1

/-- Format `fmt` with `args`: the bytes written (as Latin-1 characters), the memory after the
`%n` stores, and the accesses the conversions made through their arguments, in order (`Acc`; the
effect check `checkEffect` replays them, `exec`). `fuel` bounds the iterations (each consumes at
least one character). After a `%n` that follows a conversion the semantics does not run
(`deferredWhy?`), the count it stored is no standard's: a later `%s` is not read (`strKind`, no
access), so that what `format` decides depends on no such count (the format's syntax, every
argument's kind, each `%n`'s target, the reads before), and the step refuses after the accesses'
checks (`deferredConv`'s `nAfter`, `execStdio`). `bulk` is the interpreter-only cap
`SemCfg.bulkLimit`: a conversion over it is one the semantics does not run (`convAt`). -/
def format (mem : Mem) (fmt : List Char) (args : List Arg) (bulk : Option Nat := none) :
    Except Outcome (Array Char × Mem × List Acc) :=
  go (fmt.length + 1) fmt args #[] mem [] false false
where
  /-- `dfr`: a conversion the semantics does not run came before; `blind`: a `%n` came after
  one. -/
  go : Nat → List Char → List Arg → Array Char → Mem → List Acc → Bool → Bool →
      Except Outcome (Array Char × Mem × List Acc)
    | 0, _, _, _, _, _, _, _ => .error (.illFormed "printf: format loop out of fuel")
    | _ + 1, [], _, out, mem, acc, _, _ => .ok (out, mem, acc.reverse)
    | n + 1, '%' :: '%' :: cs, args, out, mem, acc, dfr, blind =>
      go n cs args (out.push '%') mem acc dfr blind
    | n + 1, '%' :: cs, args, out, mem, acc, dfr, blind => do
      let (s, cs) ← parseSpec cs
      match args with
      | [] => Mem.ub "printf: fewer arguments than conversions"
      | a :: args =>
        if s.conv = 'n' then
          let mem' ← storeCount mem s a out.size
          go n cs args out mem' ((← ptrArg a, s.len.convWidth / 8, true) :: acc) dfr
            (blind || dfr)
        else
          let txt ← convAt mem s a blind bulk
          let acc ← if s.conv = 's' && !blind then do
              let p ← ptrArg a
              pure ((p, cStrBytes (← mem.readCStr p s.prec).length s.prec, false) :: acc)
            else pure acc
          go n cs args (out ++ txt.toArray) mem acc (dfr || (deferredWhy? s a.2 bulk).isSome)
            blind
    | n + 1, c :: cs, args, out, mem, acc, dfr, blind => go n cs args (out.push c) mem acc dfr blind

/-- **The conversions of `fmt` the semantics does not run** (`deferredWhy?`), paired with `args`
as `format` pairs them (each conversion but `%%` takes the next argument), in order: each one's
reason, and whether it prints something. `format` renders them as nothing and goes on, so that the
decided UB of the call (their own argument's kind, a later conversion's, the accesses, `%n`) comes
first, and the step raises the first reason after it (`execStdio`). `nAfter` is whether a `%n`
follows one of them: its count is no standard's, and the step refuses after the accesses' checks,
which judge none that depends on it (`execStdio`; `format` read nothing after it). `bulk` is
`format`'s cap. -/
def deferredConv (fmt : List Char) (args : List Arg) (bulk : Option Nat := none) :
    List (String × Bool) × Bool :=
  go (fmt.length + 1) fmt args [] false
where
  go : Nat → List Char → List Arg → List (String × Bool) → Bool → List (String × Bool) × Bool
    | 0, _, _, acc, nAfter | _ + 1, [], _, acc, nAfter => (acc.reverse, nAfter)
    | n + 1, '%' :: '%' :: cs, args, acc, nAfter => go n cs args acc nAfter
    | n + 1, '%' :: cs, args, acc, nAfter =>
      match parseSpec cs, args with
      | .ok (s, cs), (_, v) :: args =>
        let why := deferredWhy? s v bulk
        let nAfter := nAfter || (s.conv == 'n' && !acc.isEmpty)
        go n cs args (match why with | some w => w :: acc | none => acc) nAfter
      | _, _ => (acc.reverse, nAfter)
    | n + 1, _ :: cs, args, acc, nAfter => go n cs args acc nAfter

/-- The first conversion of `fmt` the semantics does not run (`deferredConv`): its reason. -/
def deferredReason (fmt : List Char) (args : List Arg) (bulk : Option Nat := none) :
    Option String :=
  (deferredConv fmt args bulk).1.head?.map (·.1)

/-- Whether a conversion of `fmt` the semantics does not run prints something (`deferredConv`). -/
def deferredPrints (fmt : List Char) (args : List Arg) (bulk : Option Nat := none) : Bool :=
  (deferredConv fmt args bulk).1.any (·.2)

/-- Whether `fmt` has a `%n` conversion (parsed, not the letter). -/
def hasConvN (fmt : List Char) : Bool :=
  go (fmt.length + 1) fmt
where
  go : Nat → List Char → Bool
    | 0, _ | _ + 1, [] => false
    | n + 1, '%' :: '%' :: cs => go n cs
    | n + 1, '%' :: cs =>
      match parseSpec cs with
      | .ok (s, cs) => s.conv == 'n' || go n cs
      | .error _ => false
    | n + 1, _ :: cs => go n cs

/-- `puts(s)`: the string and a newline. -/
def putsOut (mem : Mem) (s : Val) : Except Outcome (Array Char) := do
  let bs ← mem.readCStr (← ptrVal s)
  return (bs.map byteChar).toArray.push '\n'

end Libc

end LLVM2Lean.IR
