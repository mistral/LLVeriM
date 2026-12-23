import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# Floating-point instructions, end to end (docs: floating point, "Floating-point instructions")

Short `.ll` functions parsed, elaborated, checked and run (`Sem/Float.lean`): the bits of each
result, NaN results at the zero oracle and at an oracle answering 1 everywhere, the value flags,
`nofpclass` and the value an environment hands over under it (`noFPClassAllowed`),
`llvm.fma`/`llvm.fmuladd`, the contractions `contract` allows, and the two settings of `FpCfg` with the oracle reads of each step. The
expected bits are IEEE 754's (round to nearest, ties to even), as the host's `double`/`float`
arithmetic computes them; NaN candidates follow LangRef (`LangRef c46feed:4373-4388`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Float

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The oracle that answers 1 to every internal choice: candidate 1 of a NaN result, the fused
`fmuladd`, the flipped `nsz` operand. -/
def orc1 : Orc := { Orc.zero with int := fun _ => 1 }

/-- Parse, elaborate, check and run `@f` with no arguments; the final state too. -/
def runF (src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) :
    Except String (Except Outcome Ret × St) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "f") | throw "no function f"
  match runAt cfg m f [] o with
  | .ret _ r => return r
  | .div _ => throw "diverges"

/-- The result of `@f`: its bits as a number, `poison`, `ub`, or how the run ended. -/
def res (src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) : String :=
  match runF src cfg o with
  | .ok (.ok (.ret (.int _ (.val x))), _) => toString x.toNat
  | .ok (.ok (.ret (.int _ .poison)), _) => "poison"
  | .ok (.ok _, _) => "other value"
  | .ok (.error (.ub _), _) => "ub"
  | .ok (.error e, _) => s!"outcome {repr e}"
  | .error e => s!"error: {e}"

/-- The internal oracle reads of a run of `@f`; `none` unless it returns, so that a run that fails
never counts as one without choices. -/
def reads (src : String) (cfg : SemCfg := {}) : Option Nat :=
  match runF src cfg with
  | .ok (.ok _, s) => some s.ticks.int
  | _ => none

/-- How many more internal oracle positions a run of `a` reads than a run of `b`; `none` unless
both return. -/
def extraReads (a b : String) (cfgA cfgB : SemCfg := {}) : Option Int := do
  return ((← reads a cfgA : Nat) : Int) - (← reads b cfgB : Nat)

/-- `@f` returning `t`, with the body `body` whose last value is `%r`. -/
def fn (t body : String) (pre : String := "") : String :=
  pre ++ "\ndefine " ++ t ++ " @f() {\n" ++ body ++ "\n  ret " ++ t ++ " %r\n}\n"

/-! ## Arithmetic -/

-- 0.1 + 0.2 = 0x3FD3333333333334 (not 0.3 = 0x3FD3333333333333).
#guard res (fn "double" "  %r = fadd double 1.000000e-01, 2.000000e-01") ==
  toString 0x3FD3333333333334
#guard res (fn "double" "  %r = fsub double 1.000000e+00, 2.500000e-01") ==
  toString 0x3FE8000000000000
#guard res (fn "double" "  %r = fmul double 3.000000e+00, 5.000000e-01") ==
  toString 0x3FF8000000000000
-- 1/3 in single precision: 0x3EAAAAAB (rounded up).
#guard res (fn "float" "  %r = fdiv float 1.000000e+00, 3.000000e+00") == toString 0x3EAAAAAB
-- frem is fmod: the sign of the dividend, 5.5 rem 2 = 1.5, -5.5 rem 2 = -1.5.
#guard res (fn "double" "  %r = frem double 5.500000e+00, 2.000000e+00") ==
  toString 0x3FF8000000000000
#guard res (fn "double" "  %r = frem double -5.500000e+00, 2.000000e+00") ==
  toString 0xBFF8000000000000
-- half: 1 + 1 = 2 (0x4000); bfloat: 1 + 1 = 2 (0x4000); fp128: 1 + 1 = 2.
#guard res (fn "half" "  %r = fadd half 1.000000e+00, 1.000000e+00") == toString 0x4000
#guard res (fn "bfloat" "  %r = fadd bfloat 1.000000e+00, 1.000000e+00") == toString 0x4000
#guard res (fn "fp128" "  %r = fadd fp128 0xL00000000000000003FFF000000000000, \
  0xL00000000000000003FFF000000000000") == toString (0x4000 * 2 ^ 112)
-- Overflow to +∞.
#guard res (fn "float" "  %r = fmul float 0x47EFFFFFE0000000, 2.000000e+00") ==
  toString 0x7F800000
-- A poison operand gives poison.
#guard res (fn "double" "  %r = fadd double poison, 1.000000e+00") == "poison"

/-! ## `fneg`: the sign bit, on every format -/

#guard res (fn "double" "  %r = fneg double 1.000000e+00") == toString 0xBFF0000000000000
#guard res (fn "double" "  %r = fneg double 0x7FF8000000000001") == toString 0xFFF8000000000001
#guard res (fn "x86_fp80" "  %r = fneg x86_fp80 0xK3FFF8000000000000000") ==
  toString 0xBFFF8000000000000000

/-! ## NaN results: an internal choice among LangRef's candidates -/

-- ∞ − ∞: the positive preferred NaN at index 0, the negative one next.
#guard res (fn "double" "  %r = fsub double 0x7FF0000000000000, 0x7FF0000000000000") ==
  toString 0x7FF8000000000000
#guard res (fn "double" "  %r = fsub double 0x7FF0000000000000, 0x7FF0000000000000") (o := orc1) ==
  toString 0xFFF8000000000000
-- A NaN operand with a payload: `preferred` (the default) gives the preferred NaN, `propagate`
-- the operand's payload, as APFloat.
#guard res (fn "double" "  %r = fadd double 0x7FF8000000000001, 1.000000e+00") ==
  toString 0x7FF8000000000000
#guard res (fn "double" "  %r = fadd double 0x7FF8000000000001, 1.000000e+00")
  { fp := { nan := .propagate } } == toString 0x7FF8000000000001

/-! ## Oracle reads (`FpCfg.reads`) -/

def fadd12 : String := fn "double" "  %r = fadd double 1.000000e+00, 2.000000e+00"

-- No NaN: `several` reads nothing beyond `@f`'s placement, `always` one more.
#guard (reads fadd12).isSome
#guard extraReads fadd12 fadd12 { fp := { reads := .always } } == some 1
-- A NaN result reads one under both.
#guard extraReads (fn "double" "  %r = fsub double 0x7FF0000000000000, 0x7FF0000000000000")
  fadd12 == some 1
-- A run that fails (here at elaboration: `%x` is undefined) has no read count.
#guard reads (fn "double" "  %r = fadd double %x, 1.000000e+00") == none
#guard extraReads fadd12 (fn "double" "  %r = fadd double %x, 1.000000e+00") == none
-- Under `always`, `fneg` reads too, and `sitofp` with `nsz` (`FpReads.always`); `sitofp` without
-- `nsz`, `fcmp` and `fptosi` never.
#guard extraReads (fn "double" "  %r = fneg double 1.000000e+00")
  (fn "double" "  %r = fneg double 1.000000e+00") { fp := { reads := .always } } == some 1
#guard extraReads (fn "float" "  %r = sitofp nsz i32 3 to float")
  (fn "float" "  %r = sitofp nsz i32 3 to float") { fp := { reads := .always } } == some 1
#guard extraReads (fn "float" "  %r = sitofp i32 3 to float")
  (fn "float" "  %r = sitofp i32 3 to float") { fp := { reads := .always } } == some 0
#guard extraReads (fn "i1" "  %r = fcmp olt double 1.000000e+00, 2.000000e+00")
  (fn "i1" "  %r = fcmp olt double 1.000000e+00, 2.000000e+00") { fp := { reads := .always } }
  == some 0
#guard extraReads (fn "i32" "  %r = fptosi double 1.000000e+00 to i32")
  (fn "i32" "  %r = fptosi double 1.000000e+00 to i32") { fp := { reads := .always } } == some 0

/-! ## Value flags -/

#guard res (fn "double" "  %r = fadd nnan double 0x7FF8000000000000, 1.000000e+00") == "poison"
#guard res (fn "double" "  %r = fsub nnan double 0x7FF0000000000000, 0x7FF0000000000000") ==
  "poison"
#guard res (fn "double" "  %r = fadd nnan double 1.000000e+00, 1.000000e+00") ==
  toString 0x4000000000000000
#guard res (fn "double" "  %r = fdiv ninf double 1.000000e+00, 0.000000e+00") == "poison"
#guard res (fn "double" "  %r = fadd ninf double 0x7FF0000000000000, 1.000000e+00") == "poison"
-- `nsz` flips a zero operand's sign: 1 / -0 is -∞ unflipped, +∞ flipped.
#guard res (fn "double" "  %r = fdiv nsz double 1.000000e+00, -0.000000e+00") ==
  toString 0xFFF0000000000000
#guard res (fn "double" "  %r = fdiv nsz double 1.000000e+00, -0.000000e+00") (o := orc1) ==
  toString 0x7FF0000000000000
-- -0 + -0 = -0; under `nsz` either zero.
#guard res (fn "double" "  %r = fadd nsz double -0.000000e+00, -0.000000e+00") (o := orc1) ==
  "0"
-- `nsz` on a nonzero operand changes nothing and reads nothing.
#guard extraReads (fn "double" "  %r = fadd nsz double 1.000000e+00, 2.000000e+00") fadd12 ==
  some 0

/-! ## `fcmp` -/

def cmp (pred : String) (a b : String) : String :=
  fn "i1" s!"  %r = fcmp {pred} double {a}, {b}"

#guard res (cmp "olt" "1.000000e+00" "2.000000e+00") == "1"
#guard res (cmp "ogt" "1.000000e+00" "2.000000e+00") == "0"
#guard res (cmp "oeq" "0.000000e+00" "-0.000000e+00") == "1"
#guard res (cmp "oeq" "0x7FF8000000000000" "0x7FF8000000000000") == "0"
#guard res (cmp "une" "0x7FF8000000000000" "0x7FF8000000000000") == "1"
#guard res (cmp "uno" "0x7FF8000000000000" "1.000000e+00") == "1"
#guard res (cmp "ord" "0x7FF8000000000000" "1.000000e+00") == "0"
#guard res (cmp "true" "0x7FF8000000000000" "1.000000e+00") == "1"
#guard res (cmp "false" "1.000000e+00" "1.000000e+00") == "0"
#guard res (cmp "nnan olt" "0x7FF8000000000000" "1.000000e+00") == "poison"
#guard res (cmp "ninf olt" "0x7FF0000000000000" "1.000000e+00") == "poison"
-- Flags without effect on `fcmp` are accepted (`LangRef c46feed:13971-13974`).
#guard res (cmp "nsz contract arcp afn olt" "1.000000e+00" "2.000000e+00") == "1"

/-! ## Conversions -/

#guard res (fn "i32" "  %r = fptosi double -5.500000e+00 to i32") == toString (2 ^ 32 - 5)
#guard res (fn "i8" "  %r = fptoui double 2.560000e+02 to i8") == "poison"
#guard res (fn "i8" "  %r = fptoui double 2.550000e+02 to i8") == "255"
#guard res (fn "i8" "  %r = fptoui double -5.000000e-01 to i8") == "0"
#guard res (fn "i32" "  %r = fptosi double 0x7FF8000000000000 to i32") == "poison"
#guard res (fn "double" "  %r = sitofp i32 -3 to double") == toString 0xC008000000000000
#guard res (fn "half" "  %r = uitofp i32 70000 to half") == toString 0x7C00
#guard res (fn "half" "  %r = uitofp ninf i32 70000 to half") == "poison"
#guard res (fn "float" "  %r = uitofp nneg i32 -1 to float") == "poison"
#guard res (fn "float" "  %r = uitofp i32 -1 to float") == toString 0x4F800000
#guard res (fn "float" "  %r = fptrunc double 1.000000e-01 to float") == toString 0x3DCCCCCD
#guard res (fn "double" "  %r = fpext float 1.500000e+00 to double") ==
  toString 0x3FF8000000000000
#guard res (fn "float" "  %r = fptrunc nnan double 0x7FF8000000000000 to float") == "poison"
-- `nsz` on `uitofp`/`sitofp` of `0`: the sign of the result is non-deterministic
-- (`LangRef c46feed:13432-13433`, `:13476-13477`), `+0` at index 0; one read under `several`.
#guard res (fn "float" "  %r = uitofp nsz i32 0 to float") == "0"
#guard res (fn "float" "  %r = uitofp nsz i32 0 to float") (o := orc1) == toString 0x80000000
#guard res (fn "double" "  %r = sitofp nsz i32 0 to double") (o := orc1) ==
  toString 0x8000000000000000
#guard res (fn "float" "  %r = uitofp i32 0 to float") (o := orc1) == "0"
#guard extraReads (fn "float" "  %r = uitofp nsz i32 0 to float")
  (fn "float" "  %r = uitofp i32 0 to float") == some 1
#guard extraReads (fn "double" "  %r = sitofp nsz i32 0 to double")
  (fn "double" "  %r = sitofp i32 0 to double") == some 1
-- A nonzero input has one result: no read, nothing flipped.
#guard res (fn "double" "  %r = sitofp nsz i32 -3 to double") (o := orc1) ==
  toString 0xC008000000000000
#guard extraReads (fn "double" "  %r = sitofp nsz i32 -3 to double")
  (fn "double" "  %r = sitofp i32 -3 to double") == some 0
-- The other flags still act under `nsz`.
#guard res (fn "float" "  %r = uitofp nsz nneg i32 -1 to float") == "poison"
#guard res (fn "half" "  %r = uitofp ninf nsz i32 70000 to half") == "poison"
-- `nsz` on `fpext`/`fptrunc` flips a zero operand.
#guard res (fn "double" "  %r = fpext nsz float -0.000000e+00 to double") (o := orc1) == "0"
#guard res (fn "float" "  %r = fptrunc nsz double 0.000000e+00 to float") (o := orc1) ==
  toString 0x80000000

/-! ## `llvm.fma` and `llvm.fmuladd` -/

def mulAdd (name : String) : String :=
  fn "double" s!"  %r = call double @llvm.{name}.f64(double 1.000000e-01, double 1.000000e+01, \
    double -1.000000e+00)" s!"declare double @llvm.{name}.f64(double, double, double)"

-- fma(0.1, 10, -1) = 2^-54 (0x3C90000000000000): 0.1 is above 1/10; unfused, 0.1 * 10 rounds to 1.
#guard res (mulAdd "fma") == toString 0x3C90000000000000
#guard res (mulAdd "fmuladd") == "0"
#guard res (mulAdd "fmuladd") (o := orc1) == toString 0x3C90000000000000
def mulAdd123 (name : String) : String :=
  fn "double" s!"  %r = call double @llvm.{name}.f64(double 1.000000e+00, double 2.000000e+00, \
    double 3.000000e+00)" s!"declare double @llvm.{name}.f64(double, double, double)"

-- Fused and unfused agree on 1 * 2 + 3 = 5: no read under `several`, as for `fma`.
#guard res (mulAdd123 "fmuladd") == toString 0x4014000000000000
#guard extraReads (mulAdd123 "fmuladd") (mulAdd123 "fma") == some 0
#guard extraReads (mulAdd "fmuladd") (mulAdd "fma") == some 1

/-! ## Contractions (`contract`) -/

/-- The oracle that answers `l[i]` at the `i`-th internal position a step of `@f` reads, 0 past
its end: positions before those of the steps (the run's own, `reads fadd12`) answer 0. -/
def orcAt (l : List Nat) : Orc :=
  let base := (reads fadd12).getD 0
  { Orc.zero with int := fun i => if i < base then 0 else l.getD (i - base) 0 }

/-- `fmul contract` then `op contract` of the product and `c` (or `c` and the product when
`swap`). -/
def contr (op a b c : String) (swap : Bool := false) (t : String := "double") (fl : String := "") :
    String :=
  fn t s!"  %m = fmul contract {fl} {t} {a}, {b}
  %r = {op} contract {t} {if swap then c else "%m"}, {if swap then "%m" else c}"

-- `0.1 * 10 - 1`: the instruction's own result `0` at index 0, the fused `2^-54` at index 1.
#guard res (contr "fadd" "1.000000e-01" "1.000000e+01" "-1.000000e+00") == "0"
#guard res (contr "fadd" "1.000000e-01" "1.000000e+01" "-1.000000e+00") (o := orc1) ==
  toString 0x3C90000000000000
#guard res (contr "fadd" "1.000000e-01" "1.000000e+01" "-1.000000e+00" (swap := true))
  (o := orc1) == toString 0x3C90000000000000
-- `fsub`: `fma(a, b, -c)`, and `fma(-a, b, c)` when the product is subtracted.
#guard res (contr "fsub" "1.000000e-01" "1.000000e+01" "1.000000e+00") (o := orc1) ==
  toString 0x3C90000000000000
#guard res (contr "fsub" "1.000000e-01" "1.000000e+01" "1.000000e+00" (swap := true))
  (o := orc1) == toString 0xBC90000000000000
-- Without `contract` on both, the result is the separately rounded one.
#guard res (fn "double" "  %m = fmul double 1.000000e-01, 1.000000e+01
  %r = fadd contract double %m, -1.000000e+00") (o := orc1) == "0"
-- The choice reads one position when the results differ, none when they agree (`1 * 2 + 3`),
-- under `several`; under `always`, the `either` and the two `pick`s.
def plain (a b c : String) : String :=
  fn "double" s!"  %m = fmul double {a}, {b}\n  %r = fadd double %m, {c}"
#guard extraReads (contr "fadd" "1.000000e-01" "1.000000e+01" "-1.000000e+00")
  (plain "1.000000e-01" "1.000000e+01" "-1.000000e+00") == some 1
#guard extraReads (contr "fadd" "1.000000e+00" "2.000000e+00" "3.000000e+00")
  (plain "1.000000e+00" "2.000000e+00" "3.000000e+00") == some 0
#guard extraReads (contr "fadd" "1.000000e+00" "2.000000e+00" "3.000000e+00")
  (plain "1.000000e+00" "2.000000e+00" "3.000000e+00") { fp := { reads := .always } }
  { fp := { reads := .always } } == some 1
-- The pattern's flags apply to the fused result: `nnan` on the product makes it poison on a NaN.
#guard res (contr "fadd" "0x7FF8000000000000" "1.000000e+00" "1.000000e+00" (fl := "nnan"))
  (o := orc1) == "poison"
-- Through `fpext`: `0.1f * 10f` is `1 + 2^-26` exactly, `1` rounded to `float`; minus 1 in
-- `double`: `0` unfused, `2^-26` fused.
def extC : String := fn "double" "  %m = fmul contract float 1.000000e-01, 1.000000e+01
  %e = fpext contract float %m to double
  %r = fadd contract double %e, -1.000000e+00"
#guard res extC == "0"
#guard res extC (o := orc1) == toString 0x3E50000000000000
-- Through a `select`: the arm the condition takes; the other arm's contraction gives the
-- instruction's own result, and a poison condition poison.
def selC (cond : String) : String := fn "double" s!"  %m = fmul contract double 1.000000e-01, 1.000000e+01
  %n = fmul contract double 1.000000e+00, 1.000000e+00
  %s = select contract i1 {cond}, double %m, double %n
  %r = fadd contract double %s, -1.000000e+00"
-- Positions: 0 the `either` (1: a contraction), 1 the contraction (0: the `true` arm's).
#guard res (selC "true") (o := orcAt [1, 0]) == toString 0x3C90000000000000
#guard res (selC "true") (o := orcAt [1, 1]) == "0"
#guard res (selC "false") (o := orcAt [1, 0]) == "0"
#guard res (selC "poison") (o := orcAt [1, 0]) == "poison"
-- A contraction LangRef's letter excludes and LLVM may form (a negation without `contract`): the
-- module runs; the step is `unsupported` where the contraction would apply, at every oracle.
def negNoFlag : String := fn "double" "  %m = fmul contract double 1.000000e-01, 1.000000e+01
  %n = fneg double %m
  %r = fsub contract double %n, 1.000000e+00"
#guard (res negNoFlag).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard (res negNoFlag (o := orc1)).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
-- On a `select` arm without `contract`: only where the condition takes the product's arm.
def selNoFlag (cond : String) : String := fn "double" s!"  %m = fmul contract double 1.000000e-01, 1.000000e+01
  %s = select i1 {cond}, double %m, double 1.000000e+00
  %r = fadd contract double %s, -1.000000e+00"
#guard (res (selNoFlag "true")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard res (selNoFlag "false") (o := orc1) == "0"
-- Through a `phi` with `contract`: the fused result on the edge from the product's predecessor,
-- the instruction's own on the other edge.
def phiC (fl cond : String) : String := s!"define double @f() \{
entry:
  %m = fmul contract double 1.000000e-01, 1.000000e+01
  br i1 {cond}, label %t, label %e
t:
  br label %j
e:
  br label %j
j:
  %p = phi {fl} double [ %m, %t ], [ 1.000000e+00, %e ]
  %r = fadd contract double %p, -1.000000e+00
  ret double %r
}"
#guard res (phiC "contract" "true") == "0"
#guard res (phiC "contract" "true") (o := orc1) == toString 0x3C90000000000000
#guard res (phiC "contract" "false") (o := orc1) == "0"
-- Without `contract` on the phi: `unsupported` on the product's edge only.
#guard (res (phiC "" "true")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard res (phiC "" "false") (o := orc1) == "0"
-- The distributive form `(x + 1) * y = fma(x, y, y)`, `fadd ninf contract`: `x = 2^-53`, `y = 1.5`;
-- `x + 1` rounds to `1` (a tie, to even), so `1.5` unfused; `1.5 + 0.75 ulp` rounds up fused.
def distC : String := fn "double" "  %s = fadd ninf contract double 0x3CA0000000000000, 1.000000e+00
  %r = fmul contract double %s, 1.500000e+00"
#guard res distC == toString 0x3FF8000000000000
#guard res distC (o := orc1) == toString 0x3FF8000000000001
-- The candidate set itself: `nsz` lets a zero operand take either sign; `decAlt` is cyclic.
#guard contrCands .preferred { nsz := true } .double [0] [0x3FF0000000000000] [0] ==
  [0, 0x8000000000000000]
#guard contrCands .preferred {} .double [0] [0x3FF0000000000000] [0] == [0]
#guard decAlt [[1#8], [2#8]] 3 == [2#8]
#guard decAlt ([] : List (List (BitVec 8))) 0 == []

/-! ## `nofpclass` -/

-- On the return value: a NaN returned through `nofpclass(nan)` is poison.
#guard res "define nofpclass(nan) double @f() {
  %r = fsub double 0x7FF0000000000000, 0x7FF0000000000000
  ret double %r
}" == "poison"
#guard res "define nofpclass(nan) double @f() {
  ret double 1.000000e+00
}" == toString 0x3FF0000000000000
-- `noundef` after `nofpclass`: UB.
#guard res "define noundef nofpclass(inf) double @f() {
  ret double 0x7FF0000000000000
}" == "ub"
-- On a parameter of a callee.
#guard res "define double @g(double nofpclass(zero) %x) {
  ret double %x
}
define double @f() {
  %r = call double @g(double -0.000000e+00)
  ret double %r
}" == "poison"
-- `!nofpclass` on a load (mask 3: NaNs).
#guard res "define double @f() {
  %p = alloca double
  store double 0x7FF8000000000000, ptr %p
  %r = load double, ptr %p, !nofpclass !0
  ret double %r
}
!0 = !{i32 3}" == "poison"
#guard res "define double @f() {
  %p = alloca double
  store double 2.000000e+00, ptr %p
  %r = load double, ptr %p, !nofpclass !0
  ret double %r
}
!0 = !{i32 3}" == toString 0x4000000000000000

/-! ### The allowed value an environment hands over (`noFPClassAllowed`) -/

-- `fpClassRep f i` is in class `i`, on every format with arithmetic.
#guard [FTy.half, .bfloat, .float, .double, .fp128].all fun f =>
  (List.finRange 10).all fun i => FP.classIdx f (fpClassRep f i) == i
-- `+0` when allowed, else the next class up: `nofpclass(zero)` gives the smallest subnormal,
-- `nofpclass(zero sub)` the smallest normal; `nofpclass(all)` allows nothing.
#guard noFPClassAllowed .double 3 == some 0
#guard noFPClassAllowed .double 96 == some 1
#guard noFPClassAllowed .double (96 ||| 144) == some 0x0010000000000000
#guard noFPClassAllowed .double 1023 == none
-- Every other mask allows a value, outside the mask.
#guard (List.range 1023).all fun m =>
  match noFPClassAllowed .float (BitVec.ofNat 10 m) with
  | some x => !FP.isClass (BitVec.ofNat 10 m) .float x
  | none => false

end LLVM2Lean.Tests.IR.Sem.Float
