import Equiv.Whole.StartLinkCallInitTail

/-!
# A2 of `stepSim_stmt .call`: the tail of `initFn`, proved

This file proves
`rr_initTail : InitTail_stmt` (StartLinkCallInitTail.lean) by its four steps:

* `pushAct`: `hun` rules out the unsupported branch. The mark is the block count on each side
  (`run_access_actMark`), and `MemRen.next` relates the two. `FnAttrs.act` has no blocks but its
  mark, so `renAct` of the unlinked act is the linked one (`renAct_act`). `hge` gives the new
  act's `mark_ge` (`StRen.pushAct`).
* `bindRoots`: the parameter attributes are default and `argKinds = false`, so no argument needs
  a root. It returns its arguments and keeps the state (`bindRoots_run_default`).
* the frame push: there is no budget (`SemCfg` `{}`), so `MemRen.pushFrame_ren` and
  `MemRen.charge_ren` apply, with the same `Z`.
* the entry environment: `Env.jump #[] 0` of the renamed arguments is the renamed environment.

No new premise; the premises are
`InitTail_stmt`'s own.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkRelCtlArms

namespace Equiv.Whole.StartLinkCallInitTailProof
open Equiv.Whole.StartLinkCallInitTail
set_option autoImplicit false

section
variable [Who]

/-- `pushAct` without an unchecked attribute: it pushes the act at the block count. -/
theorem pushAct_run {a : FnAttrs} (hun : a.unchecked = none) (o : Orc) (s : St) :
    (pushAct a : M Unit).run o s =
      .ret [] (.ok (), s.setActs (a.act s.mem.blocks.size :: s.acts)) := by
  simp only [pushAct, hun]
  rfl

omit [Who] in
/-- No argument needs a root at default parameter attributes when `argKinds = false`. -/
theorem needsRoot_default (cfg : SemCfg) (v : Val) : needsRoot cfg false v {} = false := by
  unfold needsRoot
  split
  · simp [ParamAttrs.rooted]
  · rfl

omit [Who] in
/-- `bindRoots` at default parameter attributes and `argKinds = false` returns its arguments and
keeps the state. -/
theorem bindRoots_run_default {cfg : SemCfg} {eff : MemEffects} (hak : eff.argKinds = false)
    {ps : List ParamAttrs} (hps : ∀ x ∈ ps, x = {}) (args : List Val) (o : Orc) (s : St) :
    (bindRoots cfg eff ps args : M (List Val)).run o s = .ret [] (.ok args, s) := by
  have hany : (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).any
      (fun (v, a) => needsRoot cfg eff.argKinds v a) = false := by
    refine List.any_eq_false.mpr fun x hx => ?_
    have hx2 : x.2 = {} := by
      have hm := List.of_mem_zip hx
      rcases List.mem_append.mp hm.2 with h | h
      · exact hps _ h
      · exact List.eq_of_mem_replicate h
    obtain ⟨v, a⟩ := x
    simp only at hx2
    subst hx2
    show ¬ needsRoot cfg eff.argKinds v {} = true
    rw [hak, needsRoot_default]
    exact Bool.false_ne_true
  unfold bindRoots
  simp only [hany]
  rfl

end

/-- An act of `FnAttrs.act` has no block but its mark. -/
theorem renAct_act (ren : BlockId → BlockId) (a : FnAttrs) (m : Nat) :
    renAct ren (a.act m) = a.act (ren m) := rfl

section
variable {c : Cut} {k : Off} {δ : Nat} {startFn : FnId}

/-- `StRen` after `pushAct` on both sides (the mark is each side's block count). -/
theorem StRen.pushAct {Z : List (BlockId × Nat)} {sU sL : St} (a : FnAttrs)
    (h : StRen c k δ Z startFn sU sL) (hge : c.initU ≤ sU.mem.blocks.size) :
    StRen c k δ Z startFn (sU.setActs (a.act sU.mem.blocks.size :: sU.acts))
      (sL.setActs (a.act sL.mem.blocks.size :: sL.acts)) := by
  obtain ⟨sa, hsa⟩ := h.acts
  refine ⟨h.mem, h.zArgv, h.tickI, h.tickE, h.globals, h.funcs, h.decls, h.blocks, h.named,
    h.named_extra, h.optL, h.errnoU, h.errnoL, h.active, ?_, ?_, h.eh, h.atexit, h.nextAct,
    h.tagged, h.envHeld, h.envKept, h.deferWhy, h.spawned, h.os⟩
  · refine ⟨sa, ?_⟩
    show a.act sL.mem.blocks.size :: sL.acts =
      (a.act sU.mem.blocks.size :: sU.acts).map (renAct c.ren) ++ [sa]
    rw [hsa, List.map_cons, renAct_act, h.mem.next]
    rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hge, fun y hy => by simp [FnAttrs.act] at hy⟩
    · exact h.mark_ge x hx

end

/-- **The tail of `initFn` under the renaming** (`InitTail_stmt`). -/
theorem rr_initTail : InitTail_stmt := by
  intro c k δ startFn oU oL Z tU tL f a ps args hun hak hps hs hge
  letI : Who := Who.main
  unfold initTail
  refine RRAt.bind (Rv := fun (_ _ : Unit) => True) ?_ ?_
  · -- `pushAct`
    refine ⟨fun l r t hr => ?_, fun d hd => ?_⟩
    · rw [pushAct_run hun] at hr; cases hr
      exact ⟨Z, _, _, pushAct_run hun _ _, trivial, StRen.pushAct a hs hge, trivial⟩
    · rw [pushAct_run hun] at hd; cases hd
  intro _ _ Z1 t1 t1' _ hs1 hI1
  refine RRAt.bind (Rv := fun (v v' : List Val) => v' = v.map (renVal c.ren)) ?_ ?_
  · -- `bindRoots`
    exact RRAt.of_run (bindRoots_run_default hak hps _ _ _)
      (bindRoots_run_default hak hps _ _ _) rfl hs1 hI1
  intro v v' Z2 t2 t2' hv hs2 hI2
  refine RRAt.bind (Rv := fun (_ _ : Unit) => True) ?_ ?_
  · -- the frame push
    refine RRAt.memWrite ?_ hs2 hI2
    have hm := MemRen.charge_ren (MemRen.pushFrame_ren hs2.mem) ((({} : SemCfg)).cost.push f)
    show ExRel _ (t2.mem.pushFrame.charge none _) (t2'.mem.pushFrame.charge none _)
    revert hm
    cases t2.mem.pushFrame.charge none (({} : SemCfg).cost.push f) <;>
      cases t2'.mem.pushFrame.charge none (({} : SemCfg).cost.push f) <;>
      simp only [ExRel] <;> intro hm
    · exact hm
    · exact hm.elim
    · exact hm.elim
    · exact ⟨Z2, StRen.setMem hs2 hm (fun _ h => h), trivial⟩
  intro _ _ Z3 t3 t3' _ hs3 hI3
  -- the entry environment
  refine RRAt.pure ?_ hs3 hI3
  subst hv
  simp [Env.jump]

end Equiv.Whole.StartLinkCallInitTailProof
