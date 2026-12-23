import LLVM2Lean.Tests.Frontend.Elab.Basic

/-!
# Elaboration of `contract` (docs: floating point, "Contractions")

The front end accepts `contract` and records on `fadd`, `fsub` and `fmul` the contractions LLVM may
form there (`Frontend/Elab/Func.lean`, "Contraction"; `IR.Contraction`): one per product an operand
is (an `fmul contract`, or an `fdiv contract x, C` whose `1/C` is exact and normal), through
`fneg` (and `fsub ±0.0`, `fmul -1.0`), `fpext` and the arms of a `select`, and the `fmul` of
`fadd x, ±1.0` or `fsub` with `±1.0`. Every instruction of a pattern must carry
`contract`, as LangRef's letter asks (`LangRef c46feed:4498-4500`); a pattern LLVM's DAGCombiner
forms through a negation, a `select` arm or a distributive `fadd`/`fsub` without it is recorded
refused (`IR.Contraction.refused`: the step is `unsupported` where its guard holds; the module
elaborates), and an `fpext` without it ends the pattern (the backend does not fold through it on
the supported targets). Through a `phi`, the contraction is guarded by a new `i1` parameter of the
phi's block (true on the edge from the product's predecessor): offered when the phi carries
`contract` and the product's operands are defined outside the phi's block, refused otherwise. A
product that would need two guards (a second `phi` or `select` arm) is refused under the outer one.
The search reads any number of exact steps. Where a product of the module crosses memory or a call,
each operand read from memory, a call or a parameter is a refused product.
`contract` alone is accepted on `phi`, `select` and calls; `fptrunc contract` is rejected. The modules below check under `Func.wf`, which checks the contractions' operands
(`Inst.opdTys`).
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Contract

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab

/-- `@f(double %a, double %b, double %c, float %p, float %q, i1 %k)` (levels 0 … 5) running
`body`, then returning `%d`. -/
def wrapC (body : String) (trailer : String := "") : String :=
  "define double @f(double %a, double %b, double %c, float %p, float %q, i1 %k) {\n" ++ body ++
    "\n  ret double %c\n}\n" ++ trailer

/-- Instruction `i` of block `b` of `@f`. -/
def instAt (s : String) (b i : Nat) : Option Inst :=
  ((elab! s).funcs[0]?.bind (·.blocks[b]?)).bind (·.insts[i]?)

/-- A contraction operand as (level, widened from, negated); `none` for a constant. -/
def opdShape (o : FmaOpd) : Option Nat × Option FTy × Bool :=
  (match o.o with | .loc l => some l | .const _ => none, o.src, o.neg)

/-- The contractions of the `fbin` at instruction `i` of block `b`: their operands' shapes, flags
and guards (level and value). -/
def contrs (s : String) (b i : Nat) :
    Option (List ((Option Nat × Option FTy × Bool) × (Option Nat × Option FTy × Bool) ×
      (Option Nat × Option FTy × Bool) × FFlags × Option (Option Nat × Bool))) :=
  match instAt s b i with
  | some (.fbin _ _ _ _ _ cs) => some (cs.map fun c =>
      (opdShape c.a, opdShape c.b, opdShape c.c, c.fl,
        c.guard.map fun (g, v) => (match g with | .loc l => some l | .const _ => none, v)))
  | _ => none

/-- Which contractions of the `fbin` at instruction `i` of block `b` are refused. -/
def refusals (s : String) (b i : Nat) : Option (List Bool) :=
  match instAt s b i with
  | some (.fbin _ _ _ _ _ cs) => some (cs.map (·.refused))
  | _ => none

/-- The operand shape of a local at level `l`, read at the instruction's format, not negated. -/
abbrev L (l : Nat) : Option Nat × Option FTy × Bool := (some l, none, false)
/-- Negated. -/
abbrev N (l : Nat) : Option Nat × Option FTy × Bool := (some l, none, true)

/-! ## The patterns -/

-- `fadd contract` of an `fmul contract`, either order: `fma(a, b, c)`.
def mulAdd : String := wrapC "  %m = fmul contract double %a, %b
  %r = fadd contract double %m, %c"
#guard wfOk mulAdd
#guard contrs mulAdd 0 1 == some [(L 0, L 1, L 2, {}, none)]
#guard contrs mulAdd 0 0 == some []
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %r = fadd contract double %c, %m") 0 1 == some [(L 0, L 1, L 2, {}, none)]
-- Both operands products: one contraction for each (`a*b + c*a`).
def twoProducts : String := wrapC "  %m = fmul contract double %a, %b
  %n = fmul contract double %c, %a
  %r = fadd contract nsz double %m, %n"
#guard wfOk twoProducts
#guard contrs twoProducts 0 2 ==
  some [(L 0, L 1, L 7, { nsz := true }, none), (L 2, L 0, L 6, { nsz := true }, none)]
-- Every instruction must carry `contract`.
#guard contrs (wrapC "  %m = fmul double %a, %b
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %r = fadd double %m, %c") 0 1 == some []
-- The pattern's value flags are joined.
#guard contrs (wrapC "  %m = fmul contract nnan double %a, %b
  %r = fadd contract ninf double %m, %c") 0 1 ==
  some [(L 0, L 1, L 2, { nnan := true, ninf := true }, none)]
-- `fsub contract`: `fma(a, b, -c)` and `fma(-a, b, c)`.
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %r = fsub contract double %m, %c") 0 1 == some [(L 0, L 1, N 2, {}, none)]
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %r = fsub contract double %c, %m") 0 1 == some [(N 0, L 1, L 2, {}, none)]
-- Through a negation with `contract`: `fneg`, `fsub -0.0, m`, `fmul m, -1.0`.
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %n = fneg contract double %m
  %r = fsub contract double %n, %c") 0 2 == some [(N 0, L 1, N 2, {}, none)]
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %n = fsub contract double -0.000000e+00, %m
  %r = fadd contract double %n, %c") 0 2 == some [(N 0, L 1, L 2, {}, none)]
#guard (contrs (wrapC "  %m = fmul contract double %a, %b
  %n = fmul contract double %m, -1.000000e+00
  %r = fadd contract double %c, %n") 0 2 |>.map (·.contains (N 0, L 1, L 2, {}, none))) ==
  some true
-- Without it, LLVM's DAGCombiner still fuses; LangRef's letter does not: refused, the module
-- elaborates and checks.
def fnegNoFlag : String := wrapC "  %m = fmul contract double %a, %b
  %n = fneg double %m
  %r = fsub contract double %n, %c"
#guard wfOk fnegNoFlag
#guard refusals fnegNoFlag 0 2 == some [true]
#guard refusals (wrapC "  %m = fmul contract double %a, %b
  %n = fmul double %m, -1.000000e+00
  %r = fadd contract double %c, %n") 0 2 == some [true]
#guard refusals (wrapC "  %m = fmul contract double %a, %b
  %n = fsub double -0.000000e+00, %m
  %r = fadd contract double %n, %c") 0 2 == some [true]
#guard refusals mulAdd 0 1 == some [false]
-- Through `fpext`: the product read at `float`, widened.
def extAdd : String := wrapC "  %m = fmul contract float %p, %q
  %e = fpext contract float %m to double
  %r = fadd contract double %e, %c"
#guard wfOk extAdd
#guard contrs extAdd 0 2 ==
  some [((some 3, some .float, false), (some 4, some .float, false), L 2, {}, none)]
-- Without `contract` the widening ends the pattern (DAGCombiner does not fold through it on the
-- supported targets): no contraction, and no refusal.
#guard contrs (extAdd.replace "fpext contract float" "fpext float") 0 2 == some []
-- Through a `select`, guarded by its condition; an arm that is no product gives none.
def selAdd : String := wrapC "  %m = fmul contract double %a, %b
  %n = fmul contract double %a, %c
  %s = select contract i1 %k, double %m, double %n
  %r = fadd contract double %s, %c"
#guard wfOk selAdd
#guard contrs selAdd 0 3 ==
  some [(L 0, L 1, L 2, {}, some (some 5, true)), (L 0, L 2, L 2, {}, some (some 5, false))]
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %s = select contract i1 %k, double -0.000000e+00, double %m
  %r = fadd contract double %c, %s") 0 2 == some [(L 0, L 1, L 2, {}, some (some 5, false))]
-- A `select` without `contract`: refused, on its arm.
#guard (contrs (wrapC "  %m = fmul contract double %a, %b
  %s = select i1 %k, double -0.000000e+00, double %m
  %r = fadd contract double %c, %s") 0 2).map (·.map (·.2.2.2.2)) == some [some (some 5, false)]
#guard refusals (wrapC "  %m = fmul contract double %a, %b
  %s = select i1 %k, double -0.000000e+00, double %m
  %r = fadd contract double %c, %s") 0 2 == some [true]
-- Across blocks: the product's operands are read where the sum is.
def crossBlock : String := "define double @f(double %a, double %b, double %c, i1 %k) {
entry:
  %m = fmul contract double %a, %b
  br i1 %k, label %t, label %e
t:
  %r = fadd contract double %m, %c
  ret double %r
e:
  ret double %c
}"
#guard wfOk crossBlock
-- Blocks in reverse post-order: `entry`, `e`, `t`.
#guard contrs crossBlock 2 0 == some [(L 0, L 1, L 2, {}, none)]
-- The distributive forms on `fmul contract` with `contract` on the `fadd`/`fsub`:
-- `(x + 1) * y = fma(x, y, y)`, `(1 - x) * y = fma(-x, y, y)`, `(x - 1) * y = fma(x, y, -y)`.
#guard contrs (wrapC "  %s = fadd ninf contract double %a, 1.000000e+00
  %r = fmul contract double %s, %b") 0 1 == some [(L 0, L 1, L 1, { ninf := true }, none)]
#guard contrs (wrapC "  %s = fadd contract double %a, 1.000000e+00
  %r = fmul contract double %s, %b") 0 1 == some [(L 0, L 1, L 1, {}, none)]
#guard contrs (wrapC "  %s = fadd double %a, 1.000000e+00
  %r = fmul double %s, %b") 0 1 == some []
#guard contrs (wrapC "  %s = fadd ninf contract double %a, -1.000000e+00
  %r = fmul contract double %b, %s") 0 1 == some [(L 0, L 1, N 1, { ninf := true }, none)]
#guard contrs (wrapC "  %s = fsub contract double 1.000000e+00, %a
  %r = fmul contract double %s, %b") 0 1 == some [(N 0, L 1, L 1, {}, none)]
#guard contrs (wrapC "  %s = fsub contract double %a, 1.000000e+00
  %r = fmul contract double %s, %b") 0 1 == some [(L 0, L 1, N 1, {}, none)]
-- Without `contract` on the `fadd` (LLVM's DAGCombiner does not read it): refused.
#guard refusals (wrapC "  %s = fadd double %a, 1.000000e+00
  %r = fmul contract double %s, %b") 0 1 == some [true]
-- `fdiv`, `frem`, `fneg` with `contract`: accepted, no contraction of their own.
#guard contrs (wrapC "  %m = fmul contract double %a, %b
  %r = fdiv contract double %m, %c") 0 1 == some []
#guard wfOk (wrapC "  %r = fneg contract double %a")
#guard wfOk (wrapC "  %r = fpext contract float %p to double")
#guard wfOk (wrapC "  %r = sitofp contract i1 %k to double")

/-! ## `fdiv contract x, C` as a product

InstCombine turns `fdiv x, C` into `fmul x, 1/C` with the `fdiv`'s flags when `1/C` is exact and
normal (`foldFDivConstantDivisor`, `InstCombineMulDivRem.cpp:1995-2011` at `llvmorg-23.1.6`), so
`fdiv contract x, C` is a product the backend may fuse into a following `fadd`/`fsub contract`. The
front end reads it as the product `(x, 1/C)`. -/

/-- The second multiplicand of the first contraction of the `fbin` at instruction `i` of block `b`,
as printed: a constant's value is compared through its printed form. -/
def multiplier (s : String) (b i : Nat) : Option String :=
  match instAt s b i with
  | some (.fbin _ _ _ _ _ (c :: _)) => some (reprStr c.b.o)
  | _ => none

-- `fadd contract` of `fdiv contract x, 2.0`: `fma(x, 0.5, z)`, the multiplier the constant `0.5`.
def divAdd : String := wrapC "  %m = fdiv contract double %a, 2.000000e+00
  %r = fadd contract double %m, %c"
#guard wfOk divAdd
#guard contrs divAdd 0 1 == some [(L 0, (none, none, false), L 2, {}, none)]
def mulHalf : String := wrapC "  %m = fmul contract double %a, 5.000000e-01
  %r = fadd contract double %m, %c"
#guard (multiplier divAdd 0 1).isSome && multiplier divAdd 0 1 == multiplier mulHalf 0 1
-- Either operand order, `fsub`, a negative power of two (`1/-4.0 = -0.25`), another format.
#guard contrs (wrapC "  %m = fdiv contract double %a, 2.000000e+00
  %r = fadd contract double %c, %m") 0 1 == some [(L 0, (none, none, false), L 2, {}, none)]
#guard contrs (wrapC "  %m = fdiv contract double %a, 2.000000e+00
  %r = fsub contract double %m, %c") 0 1 == some [(L 0, (none, none, false), N 2, {}, none)]
#guard contrs (wrapC "  %m = fdiv contract double %a, 2.000000e+00
  %r = fsub contract double %c, %m") 0 1 == some [(N 0, (none, none, false), L 2, {}, none)]
#guard (multiplier (wrapC "  %m = fdiv contract double %a, -4.000000e+00
  %r = fadd contract double %m, %c") 0 1).isSome &&
  multiplier (wrapC "  %m = fdiv contract double %a, -4.000000e+00
  %r = fadd contract double %m, %c") 0 1 ==
  multiplier (wrapC "  %m = fmul contract double %a, -2.500000e-01
  %r = fadd contract double %m, %c") 0 1
-- The value flags of the `fdiv` join the contraction's.
#guard contrs (wrapC "  %m = fdiv contract nnan double %a, 2.000000e+00
  %r = fadd contract ninf double %m, %c") 0 1 ==
  some [(L 0, (none, none, false), L 2, { nnan := true, ninf := true }, none)]
-- Through `fpext`, a negation and a `select` arm, as for `fmul contract`.
#guard contrs (wrapC "  %m = fdiv contract float %p, 8.000000e+00
  %e = fpext contract float %m to double
  %r = fadd contract double %e, %c") 0 2 ==
  some [((some 3, some .float, false), (none, some .float, false), L 2, {}, none)]
#guard contrs (wrapC "  %m = fdiv contract double %a, 2.000000e+00
  %n = fneg contract double %m
  %r = fsub contract double %n, %c") 0 2 == some [(N 0, (none, none, false), N 2, {}, none)]
#guard contrs (wrapC "  %m = fdiv contract double %a, 2.000000e+00
  %s = select contract i1 %k, double %m, double %c
  %r = fadd contract double %s, %c") 0 2 ==
  some [(L 0, (none, none, false), L 2, {}, some (some 5, true))]
-- Without `contract`, no product. Without an exact normal inverse, none: `3.0`, `0.0`, the
-- smallest denormal, and `2^1023` (whose inverse is a denormal); `2^1022`'s is normal.
#guard contrs (wrapC "  %m = fdiv double %a, 2.000000e+00
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fdiv contract double %a, 3.000000e+00
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fdiv contract double %a, 0.000000e+00
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fdiv contract double %a, 0x0000000000000001
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fdiv contract double %a, 0x7FE0000000000000
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fdiv contract double %a, 0x7FD0000000000000
  %r = fadd contract double %m, %c") 0 1 == some [(L 0, (none, none, false), L 2, {}, none)]
-- A divisor that is no literal, or the dividend a literal: no product.
#guard contrs (wrapC "  %m = fdiv contract double %a, %b
  %r = fadd contract double %m, %c") 0 1 == some []
#guard contrs (wrapC "  %m = fdiv contract double 2.000000e+00, %a
  %r = fadd contract double %m, %c") 0 1 == some []
-- Across a store and a load, the product crosses memory: refused, as an `fmul contract` is.
def divViaMem : String := "define double @f(double %a, double %c, ptr %p) {
  %m = fdiv contract double %a, 2.000000e+00
  store double %m, ptr %p
  %l = load double, ptr %p
  %r = fadd contract double %l, %c
  ret double %r
}"
#guard ((parseModule divViaMem).toOption.map Elab.contractCrosses) == some (true, false)
#guard wfOk divViaMem
#guard refusals divViaMem 0 3 == some [true, true]
-- An `fdiv` that is no product does not make the module cross.
#guard ((parseModule (divViaMem.replace "2.000000e+00" "3.000000e+00")).toOption.map
  Elab.contractCrosses) == some (false, false)
#guard ((parseModule (divViaMem.replace "fdiv contract" "fdiv")).toOption.map
  Elab.contractCrosses) == some (false, false)
-- The reciprocal's bits: `recipBits?` keeps the sign, refuses the inexact and the denormal.
#guard Elab.recipBits? .double 0x4000000000000000 == some 0x3FE0000000000000
#guard Elab.recipBits? .double 0xC010000000000000 == some 0xBFD0000000000000
#guard Elab.recipBits? .float 0x00800000 == some 0x7E800000
#guard Elab.recipBits? .half 0x4000 == some 0x3800
#guard Elab.recipBits? .bfloat 0x3F80 == some 0x3F80
#guard Elab.recipBits? .double 0x7FD0000000000000 == some 0x0010000000000000
#guard (Elab.recipBits? .double 0x7FE0000000000000).isNone
#guard (Elab.recipBits? .double 0x4008000000000000).isNone
#guard (Elab.recipBits? .double 0).isNone && (Elab.recipBits? .double 0x7FF0000000000000).isNone
#guard (Elab.recipBits? .float 0x7F000000).isNone
#guard (Elab.recipBits? .x86_fp80 0x3FFF8000000000000000).isNone
-- The literal keeps its leading zeros: as many digits as the format has bits / 4.
#guard Elab.recipLit? .float (Raw.Value.float "0x47D0000000000000") ==
  some (Raw.Value.float "f0x00800000")
#guard Elab.recipLit? .float (Raw.Value.float "1.0") == some (Raw.Value.float "f0x3f800000")
#guard Elab.recipLit? .double (Raw.Value.float "3.0") == none
#guard Elab.recipLit? .double (Raw.Value.local (.named "x")) == none

/-! ## Through a `phi`

The product reaches the instruction through a `phi`: a new `i1` parameter of the phi's block, after
its phis, guards the contraction (true on the edge from the product's predecessor). -/

/-- `%j`'s phi takes the product `%m` from `%t` and `%c` from `%e`; `fl` the phi's flags. -/
def phiAdd (fl : String) : String := "define double @f(double %a, double %b, double %c, i1 %k) {
entry:
  %m = fmul contract double %a, %b
  br i1 %k, label %t, label %e
t:
  br label %j
e:
  br label %j
j:
  %p = phi " ++ fl ++ " double [ %m, %t ], [ %c, %e ]
  %r = fadd contract double %p, %c
  ret double %r
}"
#guard wfOk (phiAdd "contract")
-- Blocks in reverse post-order: `entry`, `e`, `t`, `j`; `%m` at level 4, `j`'s parameters `%p`
-- (level 5) and the guard (level 6). Offered, guarded by the parameter being true.
#guard contrs (phiAdd "contract") 3 0 == some [(L 0, L 1, L 2, {}, some (some 6, true))]
#guard refusals (phiAdd "contract") 3 0 == some [false]
-- Without `contract` on the phi: LangRef's letter excludes it, LLVM may form it: refused, guarded.
#guard wfOk (phiAdd "")
#guard refusals (phiAdd "") 3 0 == some [true]
-- The product's operands defined in the predecessor, which does not dominate the phi's block:
-- they cannot be read at the sum, refused.
def phiLocal : String := "define double @f(double %a, double %b, double %c, i1 %k) {
entry:
  br i1 %k, label %t, label %e
t:
  %x = fadd double %a, %b
  %m = fmul contract double %x, %b
  br label %j
e:
  br label %j
j:
  %p = phi contract double [ %m, %t ], [ %c, %e ]
  %r = fadd contract double %p, %c
  ret double %r
}"
#guard wfOk phiLocal
#guard refusals phiLocal 3 0 == some [true]
-- No contraction reaches the phi: no guard parameter.
#guard ((elab! (phiAdd "contract" |>.replace "%r = fadd contract double %p, %c"
  "%r = fadd double %p, %c")).funcs[0]?.bind (·.blocks[3]?)).map (·.params.length) == some 1
#guard ((elab! (phiAdd "contract")).funcs[0]?.bind (·.blocks[3]?)).map (·.params.length) == some 2

/-! ### Two guards

A contraction has one guard. A product already guarded (through a `phi` or on a `select` arm)
that passes through a second `phi` or `select` arm would need two: it is refused, guarded by the
outer one. -/

/-- The product `%m` reaches `%p` (block `j`) from `%t`, and `%p` reaches `%q` (block `n`) from
`%j`; `add` is `fadd contract` or `fadd`. -/
def phiPhi (add : String := "fadd contract") : String :=
  "define double @f(double %a, double %b, double %c, i1 %k, i1 %l) {
entry:
  %m = fmul contract double %a, %b
  br i1 %k, label %t, label %e
t:
  br label %j
e:
  br label %j
j:
  %p = phi contract double [ %m, %t ], [ %c, %e ]
  br i1 %l, label %n, label %u
u:
  br label %n
n:
  %q = phi contract double [ %p, %j ], [ %c, %u ]
  %r = " ++ add ++ " double %q, %c
  ret double %r
}"
#guard wfOk (phiPhi)
-- Blocks in reverse post-order: `entry`, `e`, `t`, `j`, `u`, `n`. Refused, guarded by `n`'s
-- parameter for the edge from `j` (level 8, after `%p` 6 and `%q` 7).
#guard refusals (phiPhi) 5 0 == some [true]
#guard (contrs (phiPhi) 5 0).map (·.map (·.2.2.2.2)) == some [some (some 8, true)]
-- The outer phi gets a guard parameter (the entry's 5 are the function's), the inner one none:
-- it is a second guard, only asked whether a product lies behind it. None without a contraction.
#guard ((elab! (phiPhi)).funcs[0]?.map (·.blocks.map (·.params.length))) ==
  some #[5, 0, 0, 1, 0, 2]
#guard ((elab! (phiPhi "fadd")).funcs[0]?.map (·.blocks.map (·.params.length))) ==
  some #[5, 0, 0, 1, 0, 1]
-- A `select` over a guarded `phi`: refused, guarded by the `select`'s condition `%l` (level 4).
def phiSelect : String := "define double @f(double %a, double %b, double %c, i1 %k, i1 %l) {
entry:
  %m = fmul contract double %a, %b
  br i1 %k, label %t, label %e
t:
  br label %j
e:
  br label %j
j:
  %p = phi contract double [ %m, %t ], [ %c, %e ]
  %s = select contract i1 %l, double %p, double %c
  %r = fadd contract double %s, %c
  ret double %r
}"
#guard wfOk phiSelect
#guard refusals phiSelect 3 1 == some [true]
#guard (contrs phiSelect 3 1).map (·.map (·.2.2.2.2)) == some [some (some 4, true)]
-- A `select` over a `select` arm: refused, guarded by the outer condition (its second arm).
def selectSelect : String := wrapC "  %m = fmul contract double %a, %b
  %s = select contract i1 %k, double %m, double %c
  %u = select contract i1 %k, double %b, double %s
  %r = fadd contract double %u, %c"
#guard wfOk selectSelect
#guard refusals selectSelect 0 3 == some [true]
#guard (contrs selectSelect 0 3).map (·.map (·.2.2.2.2)) == some [some (some 5, false)]

/-! ### Any depth

The search reads any number of exact steps. Below a guard, a second `select` or phi is only asked
whether a product lies behind it, each local once, since what lies there is refused. -/

/-- The product `%n0 = a * b` behind `k` negations, added to `%c`. -/
def negs (k : Nat) : String := wrapC <| "  %n0 = fmul contract double %a, %b\n" ++
  String.join ((List.range k).map fun i => s!"  %n{i + 1} = fneg contract double %n{i}\n") ++
  s!"  %r = fadd contract double %n{k}, %c"
-- Offered at every depth, negated when `k` is odd: up to 3 negations as before, and beyond.
#guard [0, 1, 2, 3].all fun k =>
  contrs (negs k) 0 (k + 1) == some [((some 0, none, k % 2 == 1), L 1, L 2, {}, none)]
#guard [4, 5, 12].all fun k =>
  contrs (negs k) 0 (k + 1) == some [((some 0, none, k % 2 == 1), L 1, L 2, {}, none)]
-- Behind a `select` arm, at depth: offered, guarded by the condition `%k` (level 5).
def selectNegs : String := wrapC "  %n0 = fmul contract double %a, %b
  %n1 = fneg contract double %n0
  %n2 = fneg contract double %n1
  %n3 = fneg contract double %n2
  %n4 = fneg contract double %n3
  %s = select contract i1 %k, double %n4, double %c
  %r = fadd contract double %s, %c"
#guard contrs selectNegs 0 6 == some [(L 0, L 1, L 2, {}, some (some 5, true))]
/-- `d` levels of `select`s, each with both arms the level below, over the product `%s0`. -/
def selectTree (d : Nat) : String := wrapC <| "  %s0 = fmul contract double %a, %b\n" ++
  String.join ((List.range d).map fun i =>
    s!"  %s{i + 1} = select contract i1 %k, double %s{i}, double %s{i}\n") ++
  s!"  %r = fadd contract double %s{d}, %c"
-- Refused under the outer condition, once for each arm; below it, each local is read once (the
-- tree has 2^40 paths).
#guard refusals (selectTree 40) 0 41 == some [true, true]
-- A cycle through a phi: `%p` takes the product from `entry` and its own negation from `loop`.
-- Offered on the edge from `entry`; refused on the edge from `loop`, where it is a second guard.
def phiCycle : String := "define double @f(double %a, double %b, double %c, i1 %k) {
entry:
  %m = fmul contract double %a, %b
  br label %loop
loop:
  %p = phi contract double [ %m, %entry ], [ %q, %loop ]
  %q = fneg contract double %p
  %r = fadd contract double %p, %c
  br i1 %k, label %loop, label %exit
exit:
  ret double %r
}"
#guard wfOk phiCycle
#guard refusals phiCycle 1 1 == some [false, true]

/-! ## Through memory or a call

LLVM fuses a product with a `contract` reader once a middle-end pass has moved them together: a
stored value forwarded to its load, a callee inlined into its caller. The search does not follow
a value there, so where a product of the module crosses one (`Elab.contractCrosses`), each operand
read from memory, a call or a parameter is a refused product (`Elab.opaqueLeaf`). -/

/-- Which contractions of the `fbin` at instruction `i` of block `b` of function `k` are refused. -/
def refusalsIn (s : String) (k b i : Nat) : Option (List Bool) :=
  match (((elab! s).funcs[k]?.bind (·.blocks[b]?)).bind (·.insts[i]?)) with
  | some (.fbin _ _ _ _ _ cs) => some (cs.map (·.refused))
  | _ => none

def viaMem : String := "define double @f(double %a, double %b, double %c, ptr %p) {
  %m = fmul contract double %a, %b
  store double %m, ptr %p
  %l = load double, ptr %p
  %r = fadd contract double %l, %c
  ret double %r
}"
#guard ((parseModule viaMem).toOption.map Elab.contractCrosses) == some (true, false)
#guard wfOk viaMem
#guard refusals viaMem 0 3 == some [true, true]
-- Returned by a callee, read by the caller: `@g`'s product, `@f`'s sum.
def viaRet : String := "define double @g(double %a, double %b) {
  %m = fmul contract double %a, %b
  ret double %m
}
define double @f(double %a, double %b) {
  %l = call double @g(double %a, double %b)
  %r = fadd contract double %l, 1.0
  ret double %r
}"
#guard wfOk viaRet
#guard refusalsIn viaRet 1 0 1 == some [true]
-- Passed to a callee, read from its parameter; through a negation too.
def viaArg : String := "define double @g(double %x, double %c) {
  %r = fsub contract double %c, %x
  ret double %r
}
define double @f(double %a, double %b, double %c) {
  %m = fmul contract double %a, %b
  %n = fneg double %m
  %r = call double @g(double %n, double %c)
  ret double %r
}"
#guard ((parseModule viaArg).toOption.map Elab.contractCrosses) == some (true, false)
#guard refusalsIn viaArg 0 0 0 == some [true, true]
-- No product crosses: a product read where it is defined, an intrinsic's operand.
def noCross : String := "define double @f(double %a, double %b, ptr %p) {
  %m = fmul contract double %a, %b
  %l = load double, ptr %p
  %r = fadd contract double %m, %l
  %s = call double @llvm.fabs.f64(double %m)
  ret double %r
}
declare double @llvm.fabs.f64(double)"
#guard ((parseModule noCross).toOption.map Elab.contractCrosses) == some (false, false)
#guard refusals noCross 0 2 == some [false]
-- The distributive form: a sum `x + 1.0` stored, then a factor of an `fmul contract`.
def sumViaMem : String := "define double @f(double %x, double %y, ptr %p) {
  %s = fadd double %x, 1.0
  store double %s, ptr %p
  %l = load double, ptr %p
  %r = fmul contract double %l, %y
  %t = fadd double %r, %r
  ret double %t
}"
#guard ((parseModule sumViaMem).toOption.map Elab.contractCrosses) == some (false, true)
#guard wfOk sumViaMem
#guard refusals sumViaMem 0 3 == some [true, true]

/-! ## `phi`, `select`, calls; `fptrunc` -/

#guard wfOk (wrapC "  %r = select contract i1 %k, double %a, double %b")
#guard wfOk (wrapC "  %r = call contract double @llvm.fabs.f64(double %a)"
  "declare double @llvm.fabs.f64(double)")
#guard wfOk "define double @f(double %a, i1 %k) {
entry:
  br i1 %k, label %t, label %e
t:
  br label %e
e:
  %r = phi contract double [ %a, %entry ], [ 0.0, %t ]
  ret double %r
}"
#guard rejects (wrapC "  %r = select contract nnan i1 %k, double %a, double %b")
  "unsupported fast-math flags on select"
#guard rejects "define double @f(double %a, i1 %k) {
entry:
  br i1 %k, label %t, label %e
t:
  br label %e
e:
  %r = phi nsz contract double [ %a, %entry ], [ 0.0, %t ]
  ret double %r
}" "unsupported fast-math flags on a phi"
#guard rejects (wrapC "  %r = fptrunc contract double %a to float")
  "unsupported fast-math flag contract on fptrunc"
#guard rejects (wrapC "  %r = fadd contract reassoc double %a, %b")
  "unsupported fast-math flag reassoc"

end LLVM2Lean.Tests.Frontend.Elab.Contract
