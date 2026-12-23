import Equiv.Whole.PlainActsAlloca
import Equiv.Whole.ArgvStrAccessFreeInst

/-!
# `PlainActs`: the generic instruction arm

The `KeepsPF` twin of `ArgvStrAccessFreeInst.freeFnStep_inst`: at an instruction of an F6 module
in `CorrP` that is neither a `call` nor an `alloca`, `fnStep` runs `checkInstEffect` (reads the
state; on the fast path, which `PF` gives, nothing more), `Inst.exec` (`Fixes afProj`,
`fixes_exec_of_instRel`, reused), and the tail of `PlainActsAlloca`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops (KeepsPF PF afProj accessFree_of_PF)
open Equiv.Whole.ArgvStrEq

theorem keepsPF_checkInstEffect [Who] (ρ : Env) (i : Inst) :
    KeepsPF (checkInstEffect ρ i : M (List Nat × Option InitPz)) := by
  unfold checkInstEffect
  split <;> (try simp only [syncCheck, pure_bind]) <;> first
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | (refine FixesFrom.get_bind fun s hs => ?_
       simp only [accessFree_of_PF hs, ↓reduceIte]
       exact FixesFrom.of_fixes (Fixes.pure' _))

/-- **The generic arm of `PFArms.fnStep`**: at an instruction of an F6 module in `CorrP` that is
neither a `call` nor an `alloca`, `fnStep` keeps `PF`. -/
theorem keepsPF_fnStep_inst {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hcall : ∀ c, i ≠ .call c)
    (hal : ∀ t cw count al sd, i ≠ .alloca t cw count al sd) :
    (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  obtain ⟨⟨sc, id, ins, md, hI⟩, hcs⟩ := instRel_of_corrP hp hc hfn hb hi
  rw [fnStep_inst_free hfn hb hi hcall hal]
  refine FixesFrom.bind (keepsPF_checkInstEffect _ _) fun x => ?_
  obtain ⟨ur, pz⟩ := x
  exact FixesFrom.bind
    (Equiv.Ops.KeepsPF.of_afProj (fixes_exec_of_instRel hI hcall hal hcs _ _ _ _ _))
    fun v => FixesFrom.bind (keepsPF_checkCasWrite _ _ _) fun _ =>
      FixesFrom.bind (keepsPF_poisonInits _) fun _ =>
        FixesFrom.bind (keepsPF_nosyncLate _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

end Equiv.Whole.PlainActs
