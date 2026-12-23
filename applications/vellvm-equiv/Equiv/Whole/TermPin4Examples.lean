import Equiv.Whole.TermPin4
import Equiv.Whole.LibOkExactReachExamples

/-!
# Rule 6 for `TermPin4`

On `LibOkExactReachExamples.CallBr`'s module (`@main` calls `@f`, then `br label %done`), at the
reached cursor `fr6` (main's block 0 after its call, `reach6`):

* **instance**: the module is in `InF4aL`, so `termL4_of` gives the `br`'s `termL4`; the cursor
  `CurL … 0 bM fr6.env [] s6` holds, and the terminator's walk run (`termB` at
  `call := Module.call {} cM`) jumps to `done` (block 1), where `curL_jump` pins the cursor at the
  start of the target, as `pinTerm4`'s jump arm uses it;
* **mutation**: at `@f`'s `ret i32 7` the same run returns (`.inr`), not a jump, so `curL_jump`'s
  premise fails there and `pinTerm4`'s `ret` arm needs no cursor (it concludes alternative 1).
-/

namespace Equiv.Whole.TermPin4Examples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactReach
open Equiv.Whole.LibOkExactReachExamples
open Equiv.Whole.LibOkExactReachExamples.CallBr
open Equiv.Whole.LibOkExactF4Stmt (CurL)
open Equiv.Whole.GlueF1 (SegL)

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The module is in F4's body fragment with aggregate-free signatures. -/
theorem inF4aL_cM : Equiv.Corr.InF4aL cM := by decide +kernel

/-- `termL4_of` at main's block 0: the `br` is an F4 terminator. -/
theorem termL4_bM : Equiv.Corr.termL4 bM.term = true :=
  TermPin4.termL4_of inF4aL_cM hfn6 hb6

/-- main's segment at the cursor (its run is irrelevant to `CurL`). -/
def clM : SegL := { f := 1, fn := fnM, run := fun _ => .ret [] (.ok (.inr default), s6), fuel := 0, s0 := s6 }

theorem hfnM : cM.funcs[clM.f]? = some clM.fn := rfl

/-- The pinned cursor at the end of main's block 0 (`reach6`). -/
theorem cur6 : CurL cM 1 (pure []) o0 clM 0 bM fr6.env [] s6 := by
  refine ⟨rfl, fr6, rootStack, fr6_eq.1, fr6_eq.2.1, rfl, ?_, reach6⟩
  rw [fr6_eq.2.2]; rfl

/-- The `br`'s walk run, at `call := Module.call {} cM`. -/
def tb6 := okv ((haveI : Who := Who.main;
  (blockStep (termB {} cM (Module.call {} cM) clM.f clM.fn fr6.env bM.term) : M _)).run o0 s6)
def j6 : Label × Env := match tb6 with | some (_, .inl j, _) => j | _ => (0, #[])
def s6' : St := (tb6.map (·.2.2)).getD St.init
def l6' : List Event := (tb6.map (·.1)).getD []
theorem tb6_eq : tb6 = some (l6', .inl j6, s6') := by decide +kernel
theorem j6_fst : j6.1 = 1 := by decide +kernel

def bD : Block := fnM.blocks[1]!

/-- **Instance**: the jump pins the cursor at the start of `done`. -/
theorem cur_done : CurL cM 1 (pure []) o0 clM 1 bD j6.2 bD.insts s6' := by
  have h := LibOkExactReachCurL.curL_jump (lb' := j6.1) (b' := bD) hfnM cur6 termL4_bM
    (eq_of_okv tb6_eq) (by rw [j6_fst]; rfl)
  rw [j6_fst] at h; exact h

/-! ## Mutation -/

def fnF : Func := cM.funcs[0]!
def bF : Block := fnF.blocks[0]!

/-- **Mutation**: at `@f`'s `ret i32 7` the walk run returns, it does not jump: no `curL_jump`. -/
theorem ret_no_jump :
    (match okv ((haveI : Who := Who.main;
      (blockStep (termB {} cM (Module.call {} cM) 0 fnF #[] bF.term) : M _)).run o0 s6) with
      | some (_, .inr _, _) => true | _ => false) = true := by
  decide +kernel

end Equiv.Whole.TermPin4Examples
