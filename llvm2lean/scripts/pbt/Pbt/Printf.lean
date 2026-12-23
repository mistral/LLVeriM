import Plausible.Shrinkable
import Plausible.Arbitrary
import LLVM2Lean.IR.Sem.Libc
import Pbt.Util
import Pbt.Model

/-!
# `printf` integer conversions against C17 7.21.6.1

`Libc.format` (the built-in `printf`'s formatter, `IR/Sem/Libc.lean`) on format strings of
integer conversions (`d i u o x X`), `%c` and `%%`, with flags in any order and repeated, field
widths, precisions (also written with leading zeros, or as a bare `.`), and length modifiers,
against a model written from the standard's text:

* flags (p6): `-` left-justifies; `+` signs every *signed* conversion; space prefixes a space to a
  signed conversion without sign, and is ignored with `+`; `#` forces a leading zero for `o`
  ("if the value and precision are both 0, a single 0 is printed") and prefixes `0x`/`0X` to a
  nonzero `x`/`X`, and is UB for `d i u c`; `0` pads with zeros after the sign and prefix, is
  ignored with `-` or with a precision for `d i o u x X`, and is UB for `c`;
* precision (p4, p8): minimum digits, `1` by default, "the result of converting a zero value
  with a precision of zero is no characters"; a precision on `c` is UB;
* length (p7): `hh`/`h` convert to `char`/`short` before printing; `l ll j z t` take a 64-bit
  argument on x86-64 Linux; `L` on an integer conversion is UB, and so is any length modifier but
  `l` on `c` (`%lc` is `unsupported`);
* every argument is an integer, so a conversion that takes a pointer or a floating-point value
  (`s`, `ls`, `f e g a` with or without `L`, `n`, `p`) is UB (p9);
* `%%` only as the complete specification; anything else after `%` that is no conversion is UB.

A conversion the semantics does not run (`%lc`, `Libc.deferredConv`) makes the call `unsupported`
once the whole format is judged: the UB a later specification decides comes first, as in the
built-in `printf`'s step.

The implementation's interpreter-only bulk cap (`SemCfg.bulkLimit`) is tested at the same time: a
field width or precision above the cap makes the conversion one the semantics does not run, so the
call is `unsupported` once its own UB and a later specification's are ruled out.
-/

namespace Pbt.Printf

open LLVM2Lean FVM LLVM2Lean.IR Plausible

/-- One conversion specification as written, with its argument's bits. -/
structure Spec where
  /-- The flag characters, in the order written (repetitions allowed). -/
  flags : List Char
  width : Option Nat
  /-- The precision's digits as written (`""` is a bare `.`). -/
  prec : Option String
  len : String
  conv : Char
  arg : Nat
  deriving Repr, BEq, Inhabited

structure Case where
  /-- Literal text before each specification, and after the last. -/
  texts : List String
  specs : List Spec
  bulk : Option Nat
  deriving Repr, BEq, Inhabited

def lenArgWidth (len : String) : Nat :=
  if ["l", "ll", "j", "z", "t"].contains len then 64 else 32

def genSpec : Gen Spec := do
  let conv ← weighted (pure 'd') [(12, pick 'd' ['i', 'u', 'o', 'x', 'X']), (2, pure 'c'),
    (1, pure '%'), (1, pick 'q' ['a', 'n', 'p', 's', 'f', 'e', 'g'])]
  let nflags ← weighted (pure 0) [(3, pure 0), (3, pure 1), (2, pure 2), (1, natIn 3 6)]
  let flags ← (List.range nflags).mapM fun _ => pick '-' ['+', ' ', '#', '0']
  let width ← weighted (pure none) [(3, pure none), (3, some <$> natIn 1 12),
    (1, some <$> pick 1 [20, 64, 100, 300])]  -- never `0`: a leading `0` is the flag
  let prec ← weighted (pure none) [(4, pure none), (3, (some ∘ toString) <$> natIn 0 12),
    (1, pure (some "")), (1, (some ∘ ("0" ++ ·) ∘ toString) <$> natIn 0 9),
    (1, (some ∘ toString) <$> pick 0 [20, 100, 300])]
  let len ← weighted (pure "") [(6, pure ""), (4, pick "hh" ["h", "l", "ll", "j", "z", "t"]),
    (1, pure "L")]
  -- 85% of specifications are made valid: no `#` on `d i u c`, no `0`, precision or length on
  -- `c`, no `L` on integers, an integer conversion instead of a non-integer one.
  let valid ← chance 85
  let conv := if valid && !"diuoxXc%".toList.contains conv then 'd' else conv
  let flags := if valid && "diuc".toList.contains conv then flags.filter (· != '#') else flags
  let flags := if valid && conv == 'c' then flags.filter (· != '0') else flags
  let prec := if valid && conv == 'c' then none else prec
  let len := if valid && (conv == 'c' || len == "L") then "" else len
  let w := lenArgWidth len
  let arg ← weighted (pure 0) [(6, bitsNat w), (2, natIn 0 255), (1, bitsNat 8), (1, bitsNat 16)]
  return { flags, width, prec, len, conv, arg := arg % 2 ^ w }

instance : Arbitrary Case where
  arbitrary := do
    let n ← natIn 1 4
    let specs ← (List.range n).mapM fun _ => genSpec
    let texts ← (List.range (n + 1)).mapM fun _ =>
      weighted (pure "") [(4, pure ""), (2, pick "a" ["xy", " ", "%%", "\n", "é"])]
    let bulk ← weighted (pure none) [(3, pure none), (1, some <$> pick 0 [1, 8, 12, 64, 100])]
    return { texts, specs, bulk }

instance : Shrinkable Case where
  shrink c :=
    (if c.specs.length ≤ 1 then [] else
      (List.range c.specs.length).map fun i =>
        { c with specs := c.specs.eraseIdx i, texts := c.texts.eraseIdx i }) ++
    (if c.bulk.isNone then [] else [{ c with bulk := none }]) ++
    (if c.texts.all (· == "") then [] else [{ c with texts := c.texts.map fun _ => "" }])

/-- The specification as written. The `%%` specification is written bare (anything between the
two `%` would make it UB, which the generator covers with conversion characters instead). -/
def Spec.text (s : Spec) : String :=
  if s.conv == '%' then "%%" else
  "%" ++ String.ofList s.flags ++ (s.width.map toString).getD "" ++
    ((s.prec.map ("." ++ ·)).getD "") ++ s.len ++ String.singleton s.conv

def Case.format (c : Case) : String :=
  String.join ((c.texts.zip (c.specs.map (·.text) ++ [""])).map fun (t, s) => t ++ s)

/-- A string's UTF-8 bytes as Latin-1 characters: what the built-in reads from memory and writes
(`Libc.byteChar`). -/
def latin1 (s : String) : List Char := s.toUTF8.toList.map fun b => Char.ofNat b.toNat

/-- The arguments: one per specification but `%%`, an `int` or a 64-bit integer as its length
modifier asks. -/
def Case.args (c : Case) : List Libc.Arg :=
  c.specs.filter (·.conv != '%') |>.map fun s =>
    let w := lenArgWidth s.len
    (.int w, .int w (.val (BitVec.ofNat w s.arg)))

/-! ## The model -/

inductive Res where
  | out (s : String)
  | ub
  | unsupported
  deriving Repr, BEq, Inhabited

/-- `|v|` in `base`, upper-case hexadecimal for `X`. -/
def digitsOf (base v : Nat) (upper : Bool) : String :=
  let ds := Nat.toDigits base v
  String.ofList (if upper then ds.map Char.toUpper else ds)

/-- One specification, per C17 7.21.6.1. -/
def model (s : Spec) : Res :=
  let has (f : Char) := s.flags.contains f
  let prec : Option Nat := s.prec.map fun p => p.toNat?.getD 0
  let width := s.width.getD 0
  -- Pad to the field width with spaces, on the left unless `-`.
  let spaces (body : String) : String :=
    if body.length ≥ width then body
    else if has '-' then body ++ String.ofList (List.replicate (width - body.length) ' ')
    else String.ofList (List.replicate (width - body.length) ' ') ++ body
  match s.conv with
  | 'd' | 'i' | 'u' | 'o' | 'x' | 'X' =>
    if s.len == "L" then .ub
    else if has '#' && ['d', 'i', 'u'].contains s.conv then .ub
    else
    let cw := match s.len with | "hh" => 8 | "h" => 16 | "" => 32 | _ => 64
    let n := s.arg % 2 ^ cw
    let signed := ['d', 'i'].contains s.conv
    let v : Int := if signed then Model.sgn cw n else n
    let base := match s.conv with | 'o' => 8 | 'x' | 'X' => 16 | _ => 10
    let mag := v.natAbs
    let ds := if prec == some 0 && mag == 0 then "" else digitsOf base mag (s.conv == 'X')
    let ds := String.ofList (List.replicate (prec.getD 1 - ds.length) '0') ++ ds
    -- `#` with `o`: increase the precision just enough for a leading zero.
    let ds := if has '#' && s.conv == 'o' && !ds.startsWith "0" then "0" ++ ds else ds
    let sign := if !signed then "" else if v < 0 then "-" else if has '+' then "+"
      else if has ' ' then " " else ""
    let pre := sign ++ (if has '#' && mag != 0 && s.conv == 'x' then "0x"
      else if has '#' && mag != 0 && s.conv == 'X' then "0X" else "")
    let body := pre ++ ds
    if has '0' && !has '-' && prec.isNone && body.length < width then
      .out (pre ++ String.ofList (List.replicate (width - body.length) '0') ++ ds)
    else .out (spaces body)
  | 'c' =>
    if has '#' || has '0' || prec.isSome then .ub
    else if s.len == "l" then .unsupported
    else if s.len != "" then .ub
    else .out (spaces (String.singleton (Char.ofNat (s.arg % 256))))
  | '%' => .out "%"
  -- The remaining conversions get an integer argument, which is UB (p9: "If any argument is not
  -- the correct type for the corresponding conversion specification, the behavior is
  -- undefined"): `%s` and `%ls` take a pointer, `f e g a` a `double` or, with `L`, a
  -- `long double`, `%n` and `%p` a pointer.
  | _ => .ub

/-- The whole format: literal text, then each specification in turn, its own UB first. The text
written before an abort is not output. A specification the semantics does not run (`unsupported`,
or one over the bulk cap) is passed over, and makes the result `unsupported` once no later
specification is UB. -/
def modelAll (c : Case) : Res := Id.run do
  let mut out := ""
  let mut deferred := false
  for (t, s) in c.texts.zip (c.specs.map some ++ [none]) do
    -- `%%` in literal text is one `%`.
    out := out ++ String.ofList (latin1 (t.replace "%%" "%"))
    match s with
    | none => pure ()
    | some s =>
      let p := (s.prec.map fun p => p.toNat?.getD 0).getD 0
      let over := s.conv != '%' && c.bulk.any (fun b => b < s.width.getD 0 || b < p)
      match model s with
      | .out o => if over then deferred := true else out := out ++ o
      | .unsupported => deferred := true
      | .ub => return .ub
  return if deferred then .unsupported else .out out

def law (c : Case) : Option String × String :=
  -- The built-in's step: `format`'s UB first, then the conversions it does not run.
  let got : Res := match Libc.format Mem.empty (latin1 c.format) c.args c.bulk with
    | .ok (cs, _, _) =>
      if (Libc.deferredReason (latin1 c.format) c.args c.bulk).isSome then .unsupported
      else .out (String.ofList cs.toList)
    | .error (.ub _) => .ub
    | .error (.unsupported _) => .unsupported
    | .error e => .out s!"<unexpected outcome {repr e}>"
  let want := modelAll c
  let lbl := match want with
    | .out _ => "printed"
    | .ub => "UB"
    | .unsupported => "unsupported"
  if got == want then (none, lbl)
  else (some s!"printf \"{c.format}\": semantics {repr got}, C17 model {repr want}", lbl)

/-! ## Cross-check of the model against a native C library (`pbt --dump-printf`) -/

/-- A C string literal with every byte escaped in octal. -/
def cLit (s : String) : String :=
  "\"" ++ String.join (s.toUTF8.toList.map fun b =>
    let n := b.toNat
    "\\" ++ toString (n / 64) ++ toString (n / 8 % 8) ++ toString (n % 8)) ++ "\""

/-- A C statement printing the case, and the text the semantics prints for it (`none` unless it
prints). -/
def Case.cCall (c : Case) : Option (String × String) :=
  match Libc.format Mem.empty (latin1 c.format) c.args none with
  | .ok (cs, _, _) =>
    let args := (c.specs.filter (·.conv != '%')).map fun s =>
      if lenArgWidth s.len == 64 then s!"(long long){s.arg}ULL" else s!"(int){s.arg}U"
    some (s!"  printf({", ".intercalate (cLit c.format :: args)}); fputs(\"\\n@@\\n\", stdout); fflush(stdout);",
      String.ofList cs.toList)
  | .error _ => none

end Pbt.Printf
