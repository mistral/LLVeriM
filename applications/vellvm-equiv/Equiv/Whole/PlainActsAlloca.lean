import Equiv.Whole.PlainActsOpd
import Equiv.Whole.ArgvStrAccessFreeAlloca

/-!
# `PlainActs`: the `alloca` arm and the generic arm's tail

The `KeepsPF` twins of `ArgvStrAccessFreeAlloca`:

* the generic arm's tail: `keepsPF_checkCasWrite` (reads the state, and on the fast path, which
  `PF` gives, does nothing), `keepsPF_poisonInits` and `keepsPF_nosyncLate` (`Fixes afProj`);
* `keepsPF_allocaStep`: the count is a plain operand (`keepsPF_opdEval`), the rest writes only the
  heap and the counters (`Fixes afProj`, `KeepsPF.of_afProj`);
* `keepsPF_fnStep_alloca`: at an `alloca` of an F6 module in `CorrP`, `fnStep` keeps `PF`
  (`fnStep_alloca_free`, `allocaPlainM_of_corrP`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops (KeepsPF PF afProj accessFree_of_PF)
open Equiv.Whole.ArgvStrEq

/-! ## The generic arm's tail -/

section Tail
variable [Who]

/-- **`checkCasWrite` keeps `PF`**: off a `cmpxchg` it is `pure ()`, and a `cmpxchg`'s write check
is skipped on the fast path. -/
theorem keepsPF_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    KeepsPF (checkCasWrite ρ i v : M Unit) := by
  cases i <;> try exact FixesFrom.of_fixes (Fixes.pure' _)
  rename_i t p _ _ al _ vol _ _ _ _
  simp only [checkCasWrite]
  split
  · refine FixesFrom.get_bind fun s hs => ?_
    simp only [accessFree_of_PF hs, ↓reduceIte]
    exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

omit [Who] in
theorem keepsPF_poisonInits (z : Option InitPz) : KeepsPF (poisonInits z : M Unit) := by
  unfold poisonInits
  refine Equiv.Ops.KeepsPF.of_afProj ?_
  af_fixes

omit [Who] in
theorem keepsPF_nosyncLate (m : Module) (i : Inst) : KeepsPF (nosyncLate m i : M Unit) := by
  unfold nosyncLate
  refine Equiv.Ops.KeepsPF.of_afProj ?_
  af_fixes

end Tail

/-! ## The `alloca` arm -/

/-- **`allocaStep` keeps `PF`** at a plain count. -/
theorem keepsPF_allocaStep [Who] (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat) {count : Opd}
    (hcount : OpdPlain count) (al : Nat) :
    KeepsPF (IR.allocaStep {} ρ static sd t cw count al : M Val) := by
  unfold IR.allocaStep
  refine FixesFrom.bind (keepsPF_opdEval ρ hcount) fun _ => Equiv.Ops.KeepsPF.of_afProj ?_
  af_fixes
  all_goals unfold PVal.getDefined
  all_goals af_fixes

/-- **The `alloca` arm of `PFArms.fnStep`**: at an `alloca` of a module in `CorrP`, `fnStep`
keeps `PF`. -/
theorem keepsPF_fnStep_alloca {p : Equiv.Fragment.Prog} {m : Module}
    (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    {t : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    (hi : b.insts[fr.pc]? = some (.alloca t cw count al sd)) :
    (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  have hP : OpdPlain count :=
    allocaPlainM_of_corrP hc fr.fn fn fr.blk b fr.pc t cw count al sd hfn hb hi
  rw [fnStep_alloca_free hfn hb hi]
  exact FixesFrom.bind (keepsPF_allocaStep _ _ _ _ _ hP _) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

end Equiv.Whole.PlainActs
