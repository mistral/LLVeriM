import Equiv.Whole.UBFreeOracleIndepARootOffFnInstSlot
import Equiv.Whole.UBFreeOracleIndepARootOffFnInstSlotRel

/-!
# `InstArm0`

The arm of `UBFreeOracleIndepARootOffFn`'s `FnStepCase0` dispatcher for every instruction that is
neither a call nor an `alloca`. It is the name that the assembly uses
(`UBFreeOracleIndepARootOffFnInst.instArm0`).

**The step.** `fnStep` runs `checkInstEffect`, `Inst.exec`, `checkCasWrite`, `poisonInits` and
`nosyncLate`, then pushes the value onto the frame's environment, at slot `fr.env.size`, in the
same function and block (`frRootOff0_push`). The suspended frames are unchanged.

**The pushed slot.** If that slot names no root, `frRootOff0_push` needs nothing. If it names a
root (`SlotName` at `fr.env.size`, which is the size of the context at `pc`, `PlacedReachStmt`),
then the instruction is a `select` of two levels whose slots name roots (`InstSlotSelectStmt`,
part (a), `instSlot_select` in `UBFreeOracleIndepARootOffFnInstSlotRel`: the CodeRel
slot correspondence, `RootsF4Walk.root_shape` and `select_args_roots`).
`FrRootOff0` gives the two operands `RootVal0`, so the `select` returns a `RootVal0`
(`rets_valSelect0`, part (b) of `UBFreeOracleIndepARootOffFnInstSlot`).
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnInst

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFnStep Equiv.Whole.UBFreeOracleIndepARootOff
open Equiv.Whole.UBFreeOracleIndepARootOffFn

set_option autoImplicit false

/-- **Part (a) of `InstArm0`, the slot correspondence** (`instSlot_select`): a non-call instruction
at `pc` whose slot (level `n`, the size of the context at `pc`) names a root is a `select` of two
levels whose slots name roots. -/
def InstSlotSelectStmt : Prop :=
  ∀ (P : Equiv.Corr.VProg) (m : Module) (ws : List Equiv.Corr.FnWit),
    Equiv.Corr.CorrWith ws P m →
    ∀ (f : FnId) (fn : Func) (l : Nat) (b : Block) (pc : Nat) (i : Inst),
      m.funcs[f]? = some fn → fn.blocks[l]? = some b → b.insts[pc]? = some i →
      (∀ c, i ≠ .call c) → ∀ (d : Equiv.Corr.VDef), P.m_definitions[f]? = some d →
      ∀ (n : Nat), n = (b.ctx (fn.inCtx l) pc).size → ∀ (y : Equiv.Corr.LocalId),
        SlotName ws f l n y → y ∈ Equiv.Corr.mallocRootsD d →
        ∃ ct t c la lb a a', i = .select ct t c (.loc la) (.loc lb) ∧
          SlotName ws f l la a ∧ a ∈ Equiv.Corr.mallocRootsD d ∧
          SlotName ws f l lb a' ∧ a' ∈ Equiv.Corr.mallocRootsD d

/-- **`InstArm0` from the slot correspondence.** -/
theorem instArm0_of_slot (hS : InstSlotSelectStmt) : InstArm0 := by
  intro p ws m f0 args o hC0 fr st s hx hI fn b hfe hb hs l0 y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨i, hc, hnc, hna⟩ := hs
  obtain ⟨file, hset, hst0, hlib, hws⟩ := id hC0
  have hC : InSetting m f0 args o := ⟨p, file, hset, hst0, hlib⟩
  have hfr : FrRootOff0 (Equiv.Corr.lower p) ws fr := hI.1 (.fn fr) (List.mem_cons_self ..)
  obtain ⟨fn', hfe', b', hb', -, hty⟩ := placedReach m f0 args o hC fr st s hx
  rw [hfe] at hfe'; cases hfe'
  rw [hb] at hb'; cases hb'
  have hsz : fr.env.size = (b.ctx (fn.inCtx fr.blk) fr.pc).size := hty.size
  -- What the pushed value must satisfy.
  let Q : Val → Prop := fun v => ∀ d, (Equiv.Corr.lower p).m_definitions[fr.fn]? = some d →
    ∀ z, SlotName ws fr.fn fr.blk fr.env.size z → z ∈ Equiv.Corr.mallocRootsD d → RootVal0 v
  have hX : ∀ ur fp sl tgt, Rets Q (i.exec fr.env ur fp sl tgt : M Val) := by
    intro ur fp sl tgt
    by_cases hR : ∃ d z, (Equiv.Corr.lower p).m_definitions[fr.fn]? = some d ∧
        SlotName ws fr.fn fr.blk fr.env.size z ∧ z ∈ Equiv.Corr.mallocRootsD d
    · obtain ⟨d, z, hd, hz, hzr⟩ := hR
      obtain ⟨ct, t, c, la, lb, a, a', rfl, hsa, hra, hsb, hrb⟩ :=
        hS _ m ws hws fr.fn fn fr.blk b fr.pc i hfe hb hc hnc d hd fr.env.size hsz z hz hzr
      have hv : Rets RootVal0 ((Inst.select ct t c (.loc la) (.loc lb)).exec fr.env ur fp sl tgt :
          M Val) := by
        simp only [Inst.exec]
        refine Rets.bind fun cv => ?_
        refine Rets.bind_of (rets_evalLoc fr.env la) fun va hva => ?_
        refine Rets.bind_of (rets_evalLoc fr.env lb) fun vb hvb => ?_
        exact rets_valSelect0 t cv va vb (hfr d hd la a hsa hra va hva)
          (hfr d hd lb a' hsb hrb vb hvb)
      exact fun o s l v s' h _ _ _ _ _ => hv o s l v s' h
    · exact fun _ _ _ _ _ _ d hd z hz hzr => absurd ⟨d, z, hd, hz, hzr⟩ hR
  unfold fnStep at hrun
  obtain ⟨_, fn', s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe', rfl⟩ := func?_run h1
  rw [hfe] at hfe'; cases hfe'
  obtain ⟨_, b', s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb', rfl⟩ := block?_run h2
  rw [hb] at hb'; cases hb'
  split at hr2
  · rename_i c hc'
    rw [hc] at hc'; cases hc'; exact absurd rfl (hnc c)
  · rename_i t cw count al sd hc'
    rw [hc] at hc'; cases hc'; exact absurd rfl (hna t cw count al sd)
  · rename_i i' _ _ hc'
    rw [hc] at hc'; cases hc'
    have hQ : ∃ v, y = .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) ∧ Q v := by
      refine (show Rets (fun r : StepRes => ∃ v,
          r = .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) ∧ Q v) _ from
        Rets.bind fun r => ?_) _ _ _ _ _ hr2
      obtain ⟨ur, pz⟩ := r
      exact Rets.bind_of (hX ur _ _ _) fun v hv => Rets.bind fun _ => Rets.bind fun _ =>
        Rets.bind fun _ => Rets.pure ⟨v, rfl, hv⟩
    obtain ⟨v, rfl, hv⟩ := hQ
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    refine ⟨?_, trivial, trivial⟩
    intro c hcm
    rcases List.mem_cons.1 hcm with rfl | hcm
    · exact frRootOff0_push hfr rfl rfl rfl hv
    · exact hI.1 c (List.mem_cons_of_mem _ hcm)
  · rename_i hc'
    rw [hc] at hc'; cases hc'

/-- **`InstSlotSelectStmt`**: `instSlot_select`. -/
theorem instSlotSelect : InstSlotSelectStmt :=
  fun _ _ _ hws _ _ _ _ _ _ hfe hb hi hc _ hd _ hn _ hy hr =>
    instSlot_select hws hfe hb hi hc hd hn hy hr

/-- **The arm of the other instructions** (`InstArm0`). -/
theorem instArm0 : InstArm0 := instArm0_of_slot instSlotSelect

end Equiv.Whole.UBFreeOracleIndepARootOffFnInst
