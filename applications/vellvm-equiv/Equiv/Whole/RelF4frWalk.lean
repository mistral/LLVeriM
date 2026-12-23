import Equiv.Whole.RelF4frReseg
import Equiv.Whole.RelF4Lock
import Equiv.Whole.RelF4frCall

/-!
# F4's walk over `Good` runners (the code prefix of `blockLockF4fr_of_sim`)

`RelF4fr.blockLockF4fr_of_sim` walks a block's code as `RelF4.blockLockF4_of_sim` does, but inside a
block the walk crosses `freeze`s, so its states are `RelF4frLock.MidBlockF4Fr` with `SegAtFr` (Vellvm's
segment reaches the position for `F1fr.Good` runners only).

**Re-segmenting.** At a mid-block position `x`, the segment `reseg cv x` (Vellvm's code from `x` and the
terminator, from `x.st`) is `SegAt` `x` for every runner (`segAt_reseg`), and `MidBlockF4Fr` at `cv`
gives `MidBlockF4` at `reseg cv x` (`midBlock4_reseg`). So F4's code steps (at `fr` general, a non-`freeze`
head) apply at `reseg cv x`, and their results come back to `cv` through `SegAtFr F cv x` (`TauTo.trans`
for `Good` runners: `segAtFr_of_reseg`, `midBlock4Fr_of_reseg`).

**The pieces**: the non-`freeze` step at `f4frD? fr` is `RelF4.walk_step4_gen` (RelF4Lock); the `freeze`
step is `walk_step4_frz` (proved here); the call step is `RelF4frCall.call_step4_fr`; `walk_step4_fr`,
`blk_walk4_fr` and `mid_term4_fr` are proved from them.
-/

namespace Equiv.Whole.RelF4frWalk

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4frD InF4frL)
open Equiv.Ops (MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RunHypF3fr (SegAtFr segAt_fr)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (R_F4 InvF4 MidBlockF4 AtTermF4 isUCall nUCalls maskSc maskSc_append maskSc_maskSc EnvRel.mask)
open Equiv.Whole.RelF4frLock (MidBlockF4Fr AtTermF4Fr)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The pieces -/

/-- `walk_step4_frz` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `walk_step4_frz` is the case `sigL4a?_of_sigL4?`. -/
theorem walk_step4_frz_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (x0 : dtyp × exp dtyp) (md : Equiv.Corr.VMd) (c : code dtyp)
    (hcode : x.top.code = ((id, INSTR_Op (OP_Freeze x0)), md) :: c) :
    ∃ x', GlueF4fr.VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAtFr F cv x' ∧
      MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ (Equiv.Corr.argvOf d) x' cl) (some x') := by
  letI : Who := Who.main
  obtain ⟨dt0, a0⟩ := x0
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hF := Equiv.Whole.WalkSideF4.instrOk_walk4 hD hH hvb hcodeV
  cases id with
  | IVoid n => simp [Equiv.Corr.instrOkD4] at hF
  | IId y0 =>
  have hP := Equiv.Whole.WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV (dt0, a0)
    (by simp [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD])
  have hF2 : Equiv.Corr.tyD2 dt0 = true ∧ Equiv.Corr.atomD2 a0 = true := by
    simp only [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.intAtomD,
      Bool.true_and, Bool.and_eq_true, Bool.or_eq_true] at hF
    rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Equiv.Corr.tyD2_of_intTyD h1, Equiv.Corr.atomD2_of_atomD h2⟩
    · exact ⟨h1, Equiv.Sim.InstrF3.atomD2_of_opd3
        (Equiv.Whole.RelF4.atomD3_of_opd4 h2 hP (RelF3frLock.ptrFree_of_tyD2 _ h1)) hP
        (RelF3frLock.ptrFree_of_tyD2 _ h1)⟩
  obtain ⟨hty, ha2⟩ := hF2
  -- the head mentions no dead local (D-0019)
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d,
      Equiv.Corr.instrMentionsD y (INSTR_Op (OP_Freeze (dt0, a0))) = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) hI
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (IId y0)]).filterMap _root_.id).Nodup :=
    Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf (IId y0)]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hx : y0 ∉ (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap _root_.id := by
    rw [List.filterMap_append] at hN
    exact fun hm => (List.nodup_append.1 hN).2.2 y0 hm y0 (by simp [Equiv.Corr.slotOf]) rfl
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  cases hIm with
  | @op _ e _ _ hER =>
  cases hER with
  | @freeze _ _ ty a' ht ho =>
  obtain ⟨hops, -⟩ := Inst.wf_ok hw
  have hc := hops (a', ty) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨dv, w0, hv, he, hr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE ho ha2 hty ht hc
  obtain ⟨rv, hz, hrel⟩ := Equiv.Sim.FreezeF2.frz_rel hr hty
  obtain ⟨tk0, hrunL0⟩ := Equiv.Sim.FreezeF2.freezeVal_zero w0 s
  have hstepL : ∀ X, (blockStep (instsB {} m X cl.f cl.fn lb b.term ρ (.freeze ty a' :: isr'))).run
      Orc.zero s = (blockStep (instsB {} m X cl.f cl.fn lb b.term
        (ρ.push (w0.freezeWith Equiv.Sim.FreezeF2.zc 0).1) isr')).run Orc.zero (s.setTicks tk0) := by
    intro X
    obtain ⟨sl, hst'⟩ := stepI_op (cfg := {}) (call := X) (f := cl.f) (fn := cl.fn)
      (Equiv.Corr.ExpInstRel.freeze (m := m) ht ho) lb ρ
      (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr')
    have hex : (Inst.exec ρ (.freeze ty a') [] ({} : SemCfg).fp sl m.target : M Val) =
        LLVM2Lean.IR.freezeVal w0 := by
      simp only [LLVM2Lean.IR.Inst.exec, he, pure_bind]
    simp only [instsB, hst', LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
    rw [hex, FVM.SemM.run_bind_ok hrunL0]
    simp
  let i : Equiv.Whole.RunHypF3.VInstrT := ((IId y0, INSTR_Op (OP_Freeze (dt0, a0))), md)
  let st' : FusedS := withLocals st (Maps.add y0 rv (locals st))
  have hrun : Equiv.Whole.RunHypF3fr.RunsToFr F (denote_instr i x.top.va) x.st () st' := by
    intro T O r hr k
    rw [hst]
    exact Equiv.Sim.FreezeF2.VRun_freeze2 r hr.2 y0 dt0 a0 md x.top.va k st hv hz
  have hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log x.log := rfl
  have hNI : GlueF4.NoLibHead q x := by
    intro i' c' h; rw [hcode] at h; cases h
    exact ⟨rfl, rfl⟩
  have hVS : GlueF4fr.VSteps4Fr q F x (Equiv.Whole.RelF3.nextPos x c st' x.log) :=
    GlueF4fr.VSteps4Fr.single ⟨.inl ⟨Equiv.Whole.RunHypF3fr.VStepFr.instr x.top i c x.callers x.st st'
      x.log x.log hcode rfl hrun hlog, hNI⟩, by simp only [Equiv.Whole.RelF3.nextPos, st', hst]; rfl⟩
  have hnp := Equiv.Sim.InstrF3.noPtr_of_valRel (hrel 0) ht
    (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht (RelF3frLock.ptrFree_of_tyD2 _ hty))
  have hLx : x.top.va = cv.va := hS.2.1.symm
  obtain ⟨hpc, -, hpt, -⟩ := hpos x rfl
  have hl : ∀ j v, Maps.lookup j (locals st') = some v →
      (j = y0 ∧ v = rv) ∨ (j ≠ y0 ∧ Maps.lookup j (locals x.st) = some v) := by
    intro j v hv'
    simp only [st', locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hv'
    by_cases hj : y0 = j
    · subst hj; simp at hv'; exact .inl ⟨rfl, hv'.symm⟩
    · simp only [hj, ite_false] at hv'; rw [hst]; exact .inr ⟨Ne.symm hj, hv'⟩
  have hnoA : ∀ aid, aid ∉ Equiv.Whole.RelF3.dvAids rv := fun aid ha' => by
    obtain ⟨a, hpa⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha'
    exact hnp.1 _ hpa
  refine ⟨Equiv.Whole.RelF3.nextPos x c st' x.log, hVS, rfl,
    Equiv.Whole.RunHypF3.LogExt.refl _, rfl, RelF3frLock.segAtFr_next hcode hrun hS, ?_⟩
  refine ⟨lb, b, vb, sc0, pre ++ [i], c, isp ++ [.freeze ty a'], isr', st',
    ρ.push (w0.freezeWith Equiv.Sim.FreezeF2.zc 0).1, s.setTicks tk0, hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, hFL, hMF, hGL, hAd, hPd, ?_, ?_, ?_, ?_,
    ?_, hAc, ?_, hCG⟩
  · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR'
  · have hE' := EnvRel.mask (Equiv.Corr.deadF4 q d) (EnvRel.push hE hx ht (hrel 0))
    rw [maskSc_append, maskSc_maskSc] at hE'
    simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st',
      Equiv.Corr.slotOf, Inst.resultTy] using hE'
  · intro T O r hr k
    have h := (RelF3frLock.segAtFr_next (log' := x.log) hcode hrun hS).2.2 r hr k
    simpa [Equiv.Whole.RelF3.nextPos, hLx, hpt] using h
  · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
    exact ⟨⟨⟨f0, by simpa [st', withLocals] using hf0⟩, by simpa [st', withLocals] using h1⟩,
      by simpa [st', withLocals, globals] using h2, h3⟩
  · obtain ⟨⟨⟨h0, h4, h1, hLM⟩, hSL, hHL, hAO, hPG, hAI⟩, hSK, hFK, hNF, hCK, hBK⟩ := hinv
    refine ⟨⟨⟨fun j v hv' p hp => ?_, fun u hu => ?_, fun j v hv' aid ha' => ?_, hLM⟩,
      hSL, hHL, fun j v hv' hej aid ha' => ?_, hPG, hAI⟩, hSK, hFK, ?_, hCK, hBK⟩
    · rcases hl j v hv' with ⟨-, rfl⟩ | ⟨-, hv''⟩
      · exact (hnp.1 _ (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)).elim
      · exact h0 j v hv'' p hp
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h4 u hu
      · exact hnp.2
    · rcases hl j v hv' with ⟨-, rfl⟩ | ⟨-, hv''⟩
      · exact (hnoA aid ha').elim
      · exact h1 j v hv'' aid ha'
    · rcases hl j v hv' with ⟨-, rfl⟩ | ⟨-, hv''⟩
      · exact (hnoA aid ha').elim
      · exact hAO j v hv'' hej aid ha'
    · have hNF' := hNF
      rw [hst] at hNF'
      have := Equiv.Sim.NoFrag4Code.noFrag4_add_noPtr (x := y0) (v := rv) hNF' hnp.1
      simpa [Equiv.Whole.RelF3.nextPos, st'] using this
  · intro X; rw [hrunL X]; exact hstepL (GlueF4.declFix m X)
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    exact ⟨hpc, rfl, hpt, rfl⟩
  · have hR := Equiv.Whole.RelF4.rootsF4_push_nonptr (slot := some y0) (l' := locals st')
      (v := (w0.freezeWith Equiv.Sim.FreezeF2.zc 0).1) (s' := s.setTicks tk0) hRt ?_ ?_ rfl rfl
    · simpa [Equiv.Corr.codeSlots, i, Equiv.Corr.slotOf, List.append_assoc] using hR
    · intro qq hq
      have h0 := hrel 0
      generalize (w0.freezeWith Equiv.Sim.FreezeF2.zc 0).1 = W at hq h0
      cases h0 with
      | ptr => simp [Equiv.Corr.tyD2] at hty
      | poison dt t _ =>
        cases t <;> simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill] at hq
      | _ => cases hq
    · intro j
      simp only [Equiv.Whole.RelF4.lvF4, st', locals_withLocals, Equiv.Sim.RMLaw.lookup_add,
        Equiv.Corr.slotOf, Option.some.injEq]
      by_cases hj : y0 = j
      · subst hj
        simp only [ite_true]
        split
        · rename_i a ha
          have := Option.some.inj ha; subst this
          exact (hnp.1 a .base).elim
        · rfl
      · simp [hj]
  · intro y hy; cases hy
    refine Equiv.Whole.RelF4.inLogG_of (hLG x rfl) rfl ?_ ?_ ?_
    · simp [Equiv.Whole.RelF3.nextPos, st', withLocals, globals, hst]
    · simp [Equiv.Whole.RelF3.nextPos, st', withLocals, hst]
    · intro j v hv' _
      rcases hl j v (by simpa [Equiv.Whole.RelF3.nextPos] using hv') with ⟨-, rfl⟩ | ⟨-, hv''⟩
      · right
        cases h : Equiv.Whole.RelF3.dvAids v with
        | nil => rfl
        | cons a _ => exact (hnoA a (by rw [h]; simp)).elim
      · exact .inl hv''

/-- **The `freeze` step, F4fr** (`RelF3frLock.walk_step3_fr`'s `freeze` case with F4's clauses):
`InstrF2.opd_sim2` on the masked scope (the head mentions no dead local), `FreezeF2.frz_rel`/
`freezeVal_zero` at `Orc.zero` (only LLVM2Lean's ticks move) and `FreezeF2.VRun_freeze2` (the draw law
of a `Good` runner), so one `VStep4Fr` (`VStepFr.instr`, not a library head) with the log, memory and
globals unchanged. The frozen value is pointer-free (`tyD2`), so `LiveF4`/`ArgvOnly4`/`NoFrag4`
(`noFrag4_add_noPtr`), `RootsF4` (`rootsF4_push_nonptr`) and `LocalsInLogG` (`inLogG_of`) hold. -/
theorem walk_step4_frz (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (x0 : dtyp × exp dtyp) (md : Equiv.Corr.VMd) (c : code dtyp)
    (hcode : x.top.code = ((id, INSTR_Op (OP_Freeze x0)), md) :: c) :
    ∃ x', GlueF4fr.VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAtFr F cv x' ∧
      MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ (Equiv.Corr.argvOf d) x' cl) (some x') :=
  walk_step4_frz_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (μ := μ) (x := x) (w := w) (d := d) (cv := cv)
    (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hM := hM)
    (id := id) (x0 := x0) (md := md) (c := c) (hcode := hcode)


/-! ## The walk -/

/-- UB of a segment for `Good` runners (`StepF3FrG`'s alternative 2). -/
def UbFr4 (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → MemUbLaw r → IntrUbLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))

/-- `walk_step4_fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `walk_step4_fr` is the case `sigL4a?_of_sigL4?`. -/
theorem walk_step4_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4fr.VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAtFr F cv x' ∧
      MidBlockF4Fr q μ' F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr4 F cv cl ∨ GlueF4fr.ExcusedV4Fr q F x cv := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  by_cases hf : ∃ x0, ins = INSTR_Op (OP_Freeze x0)
  · obtain ⟨x0, rfl⟩ := hf
    obtain ⟨x', h1, h2, h3, h4, h5, h6⟩ :=
      walk_step4_frz_a q ws m F genv hC hD hL hH hS hG hGLog hLib hM id x0 md c hcode
    exact .inl ⟨μ, x', Equiv.Bridge.MemMap.Le.refl μ, h1, h2, h3, h4, h5, h6⟩
  · have hnf : ∀ x0, ins ≠ INSTR_Op (OP_Freeze x0) := fun x0 h => hf ⟨x0, h⟩
    rcases Equiv.Whole.RelF4.walk_step4_gen_a q ws m F genv Orc.zero hC hD hL (cv := reseg cv x) hH (segAt_reseg hS)
        hG hGLog hLib (midBlock4_reseg hS hM) ((id, ins), md) c hcode hnc hnf
        (fun n => by simp [Orc.zero]) with
      ⟨μ', x', hμ, hxx, hc, hl, hcode', hS', hM'⟩ | ⟨msg, msg', s', hV, hL'⟩ | ⟨y, hy, hSy, hb⟩
    · exact .inl ⟨μ', x', hμ, GlueF4fr.vsteps4_fr hxx, hc, hl, hcode', segAtFr_of_reseg hS hS',
        midBlock4Fr_of_reseg hS hM'⟩
    · exact .inr (.inl ⟨msg, msg', s', fun r hr hu hi k => (hS.2.2 r hr k).trans (hV r hr.1 hu hi k), hL'⟩)
    · exact .inr (.inr ⟨y, GlueF4fr.vsteps4_fr hy, segAtFr_of_reseg hS hSy, hb⟩)

/-- **One instruction other than a user call, F4fr**: the `freeze` step, or F4's step at
`f4frD? true` through `reseg`. -/
theorem walk_step4_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4fr.VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAtFr F cv x' ∧
      MidBlockF4Fr q μ' F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr4 F cv cl ∨ GlueF4fr.ExcusedV4Fr q F x cv :=
  walk_step4_fr_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (μ := μ) (x := x) (w := w) (d := d) (cv := cv)
    (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hM := hM) (i := i)
    (c := c) (hcode := hcode) (hnc := hnc)

/-- `blk_walk4_fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `blk_walk4_fr` is the case `sigL4a?_of_sigL4?`. -/
theorem blk_walk4_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nUCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4fr.VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAtFr F cv x' ∧
      MidBlockF4Fr q μ' F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr4 F cv cl ∨ GlueF4fr.ExcusedV4Fr q F x cv := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : isUCall i = false := by
      cases h : isUCall i with
      | false => rfl
      | true => simp [nUCalls, h] at hnc
    have hpre : nUCalls pre = 0 := by
      simpa [nUCalls, List.filter_cons, hi] using hnc
    rcases walk_step4_fr_a q ws m F genv hC hD hL hH hS hG hGLog hLib hM i (pre ++ rest)
        (by simpa using hcode) hi with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 (Equiv.Whole.RelF4.globalsInv_mono hμ1 hG) (GlueF4.globalsLogInv_mono hμ1 hGLog) hM1
        hcode1 hpre with
        ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- **(b) A stretch of code without user calls, F4fr** (`RelF4Lock.blk_walk4`), by `walk_step4_fr`. -/
theorem blk_walk4_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nUCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4fr.VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAtFr F cv x' ∧
      MidBlockF4Fr q μ' F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr4 F cv cl ∨ GlueF4fr.ExcusedV4Fr q F x cv :=
  blk_walk4_fr_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (μ := μ) (x := x) (w := w) (d := d) (cv := cv)
    (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hM := hM)
    (pre := pre) (rest := rest) (hcode := hcode) (hnc := hnc)

/-- **The end of a block's code, F4fr** (`RelF4Lock.mid_term4` through `reseg`). -/
theorem mid_term4_fr {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hC : CorrWith ws q m) (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF4Fr q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hx : x.top.code = []) :
    AtTermF4Fr q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl := by
  have hA := Equiv.Whole.RelF4.mid_term4 (cv := reseg cv x) hC hH (segAt_reseg hS) (midBlock4_reseg hS hM) hx
  obtain ⟨lb, b, vb, sc0, st, ρ, s, h1, h2, h3, h4, h5, hV, h6, h7, h8, h9, hg, hp, h10, h11, -, h12⟩ := hA
  exact ⟨lb, b, vb, sc0, st, ρ, s, h1, h2, h3, h4, h5, fun r hr k => (hS.2.2 r hr k).trans (hV r hr.1 k),
    h6, h7, h8, h9, hg, hp, h10, h11, hS, h12⟩

end Equiv.Whole.RelF4frWalk
