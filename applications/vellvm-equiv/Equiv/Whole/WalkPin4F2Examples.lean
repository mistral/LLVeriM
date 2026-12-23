import Equiv.Whole.WalkPin4Alloca
import Equiv.Whole.FnF4PtrLocalSiteExamples
import Equiv.Whole.PrefixLockWalk1Wire

/-!
# F2: a reached `CodeOk4AP` corpus instance of `instr_sim4AP_all`

The pinned conclusion `CodeOk4AP` is exhibited at a cursor that Vellvm's real run reaches, not only at a
hand-built state.

* `lk_codeOk4AP` (generic): at a position `x` locked by `Lk` (zero oracle, so `LUb` is `DoneL`),
  neither `DoneL` nor `Bad4`, whose head is a non-call, non-intrinsic instruction, the lock's
  `MidBlockF4At` cursor `lb b isp (iL :: isr) ρ s` (the `AtBlockF4` case through `atBlock_mid4`) has a
  `CodeOk4AP` for `[head] [iL]`, from `WalkPin4Alloca.instr_sim4AP_all` at `{}`. Its UB alternative is
  refuted by `¬ DoneL`; its excused alternative by `¬ Bad4` (`excusedI4_bad4`).
* `run_single_push`, `not_ok4AP_two` (**mutation**, any cursor): no `CodeOk4AP` of a one-instruction
  stretch ends at an environment with two pushed values (`InstsRunL` pins `ρ'`).
* `ReachedOk4AP F genv x vi`: `HeadF1`, the cursor, a `CodeOk4AP` there and the mutation there.
* **`f2_alloca_store`** (the instance): on `fn_call_ptr_local.ll` at `Orc.zero`, `@main`'s entry `x0`
  (head `%p = alloca i32, align 4`, `instr_sim4AP_all`'s alloca arm) and its `InstrStep` successor
  `x1` (head `store i32 5, ptr %p`, the `instr_sim4AP` arm) are `Reach4`-reached and both satisfy
  `ReachedOk4AP` (lock at `x1` from `PrefixLockInstrLeg.lk_instr`, as in
  `FnF4PtrLocalSiteExamples.ptrCallSite_local_wr9`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.WalkPin4F2Examples

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Whole.RelF4
open Equiv.Whole.WalkPin4 (CodeSim4AP CodeOk4AP InstsRunL)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable Bad4)
open Equiv.Whole.UBFreePrefixLockProofF4 (InvX LUb DoneL R_F4X)
open Equiv.Whole.PrefixLockL4 (Lk)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A locked, non-`DoneL`, non-`Bad4` position at a non-call instruction has a pinned
`CodeOk4AP`** at the lock's own cursor: `MidBlockF4At` at `lb b isp (iL :: isr) ρ s` (the
`AtBlockF4` case through `atBlock_mid4`), Vellvm's state `x.st` and LLVM2Lean's `ρ s` there. -/
theorem lk_codeOk4AP {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab} {genv : rmap dvalue}
    {o : Orc} {f : FnId} {args : M (List Val)} (hC : CorrWith ws q m) (hD : InF4D q) {x : VPos}
    (hz : Lk q ws m F genv o f args x) (hnd : ¬ DoneL m f args o) (hnb : ¬ Bad4 q F x)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : Equiv.Whole.GlueF4.libIntr? i = none) :
    ∃ (μ : MemMap) (cv : SegV) (cl : SegL) (w : FnWit) (d : VDef) (lb : Label) (b : Block)
      (isp isr : List Inst) (iL : Inst) (ρ : Env) (s : St) (sc : Equiv.Corr.Scope)
      (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : Equiv.Bridge.VState) (s' : St),
      HeadF1 q ws m F genv w d cv cl ∧
      LibOkExactF4Stmt.MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvX q genv μ d x cl) (some x) lb b isp (iL :: isr) ρ s ∧
      CodeOk4AP m cl.f cl.fn lb o genv μ sc
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals x.st) ρ x.st.1 s [i] [iL] μ' l' ρ' σ' s' := by
  letI : Who := Who.main
  obtain ⟨μ, cv, cl, evs, K, hRX, hK0, hrun, -⟩ := hz
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hAM⟩ := hRX
  have hM := hAM.elim (fun hA => (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA).toMid)
    Equiv.Whole.RelF4.MidBlockF4Os.toMid
  obtain ⟨lb, b, isp, isr, ρ, s, hMA⟩ :=
    (LibOkExactF4Stmt.midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).1 hM
  have hMA' := hMA
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hMA'
  obtain ⟨hinv, -⟩ := hinvX
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hF := WalkSideF4.instrOk_walk4 (fr := false) hD hH hvb hcodeV
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  have hIm := instRel_mask hnm hcnt hI
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [Equiv.Whole.GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  have hsim := WalkPin4Alloca.instr_sim4AP_all cl.f cl.fn lb o genv hb hE hIm hnc' hF hN hw hL4
    hxa hGL hgo (WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', -, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, -, -, -, hhead, hex⟩
  · refine ⟨μ, cv, cl, w, d, lb, b, isp, isr', iL, ρ, s,
      maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre), μ', l', ρ', σ', s', hH, hMA, ?_⟩
    rw [hst]; exact hok
  · exact absurd (Equiv.Whole.PrefixLockInstrLeg.doneL_of_lub hK0 hrun
      ⟨why, s', fun X => by rw [hrunL X]; exact hLub (Equiv.Whole.GlueF4.declFix m X) b.term isr'⟩) hnd
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, -⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hhead rfl
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact absurd (PrefixLockWalk1.excusedI4_bad4 hcx hF hnc' hMF3 hinv hL4 hxa hGL
      (by rw [hst]; exact hFV.2.1) hGLog (hLG x rfl).1 hCG (globPtr_walk4 hC hGL hF)
      (globalAlign_walk4 (fr := false) hD hinv) hex) hnb

/-- A one-instruction stretch pushes exactly one value (every `InstsRunL` constructor pushes, then
`.nil`). -/
theorem run_single_push {m : Module} {fn : Func} {lb : Label} {o : Orc} {ρ ρ' : Env} {s s' : St}
    {i : Inst} (h : InstsRunL m fn lb o ρ s [i] ρ' s') : ∃ v : Val, ρ' = ρ.push v := by
  cases h with
  | inst _ _ _ hr => cases hr; exact ⟨_, rfl⟩
  | alloca _ hr => cases hr; exact ⟨_, rfl⟩
  | callInline _ hr => cases hr; exact ⟨_, rfl⟩
  | callOut _ _ _ _ _ hr => cases hr; exact ⟨_, rfl⟩

/-- **Mutation, at any cursor**: no `CodeOk4AP` of a one-instruction stretch has a post-environment
with two pushed values. -/
theorem not_ok4AP_two {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {μ : MemMap} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s : St}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {i : Inst} {μ' : MemMap} {l' : local_env}
    {σ' : Equiv.Bridge.VState} {s' : St} (v w : Val) :
    ¬ CodeOk4AP m f fn lb o genv μ sc Γ ex l ρ σ s [vi] [i] μ' l' ((ρ.push v).push w) σ' s' := by
  intro h
  obtain ⟨u, hu⟩ := run_single_push h.2
  have := congrArg Array.size hu
  simp at this

open Equiv.Whole.FnF4PtrLocalExamples
open Equiv.Whole.FnF4PtrLocalSiteExamples
open Equiv.Whole.RunHypF3Reach (i32 al4 pId)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.GlueF4 (Reach4)

/-- The `lk_codeOk4AP` conclusion at a position `x` of `fn_call_ptr_local.ll`'s run, at LLVM2Lean's
zero oracle, for the head `vi`, together with the mutation at the same cursor. -/
def ReachedOk4AP (F : FTab) (genv : rmap dvalue) (x : VPos)
    (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) : Prop :=
  ∃ (μ : MemMap) (cv : SegV) (cl : SegL) (w : FnWit) (d : VDef) (lb : Label) (b : Block)
    (isp isr : List Inst) (iL : Inst) (ρ : Env) (s : St) (sc : Equiv.Corr.Scope),
    HeadF1 localV localW localM F genv w d cv cl ∧
    LibOkExactF4Stmt.MidBlockF4At localV μ F localM Orc.zero genv w d (Equiv.Corr.deadF4 localV d) cv cl
      (InvX localV genv μ d x cl) (some x) lb b isp (iL :: isr) ρ s ∧
    (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : Equiv.Bridge.VState) (s' : St),
      CodeOk4AP localM cl.f cl.fn lb Orc.zero genv μ sc
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals x.st) ρ x.st.1 s [vi] [iL] μ' l' ρ' σ' s') ∧
    ∀ (μ' : MemMap) (l' : local_env) (σ' : Equiv.Bridge.VState) (s' : St) (v w : Val),
      ¬ CodeOk4AP localM cl.f cl.fn lb Orc.zero genv μ sc
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals x.st) ρ x.st.1 s [vi] [iL] μ' l' ((ρ.push v).push w) σ' s'

theorem reachedOk4AP_of {F : FTab} {genv : rmap dvalue} {x : VPos}
    (hz : Lk localV localW localM F genv Orc.zero 2 (pure []) x) (hnb : ¬ Bad4 localV F x)
    (vi : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = vi :: c)
    (hnc : isUCall vi = false) (hli : Equiv.Whole.GlueF4.libIntr? vi = none) :
    ReachedOk4AP F genv x vi := by
  have hd : InF4D localV := lower_local ▸ Equiv.Corr.lower_F4 _ inF4_local
  obtain ⟨μ, cv, cl, w, d, lb, b, isp, isr, iL, ρ, s, sc, μ', l', ρ', σ', s', hH, hM, hok⟩ :=
    lk_codeOk4AP corrWith_local hd hz not_doneL hnb vi c hcode hnc hli
  exact ⟨μ, cv, cl, w, d, lb, b, isp, isr, iL, ρ, s, sc, hH, hM, ⟨μ', l', ρ', σ', s', hok⟩,
    fun _ _ _ _ v w => not_ok4AP_two v w⟩

/-- **F2, the reached corpus instance**: on
`fn_call_ptr_local.ll`, at LLVM2Lean's zero oracle, Vellvm's real run reaches `@main`'s entry `x0`
(head `%p = alloca i32, align 4`) and, one `InstrStep` later, `x1` (head `store i32 5, ptr %p`). At
both, the lock gives a pinned cursor (`MidBlockF4At`) at which `instr_sim4AP_all` gives a
`CodeOk4AP` (its UB alternative is refuted by `not_doneL`, its excused one by `main_steps`' `¬ Bad4`),
and no `CodeOk4AP` of the same stretch at the same cursor ends at two pushed values. -/
theorem f2_alloca_store :
    ∃ (F : FTab) (s0 : FusedS) (σ2 : state) (va : ptr)
      (x1 : VPos) (mdA mdS : Equiv.Corr.VMd),
      Reach4 localP F (mainPos0 mainDef mainB0 s0 σ2 va) ∧ Reach4 localP F x1 ∧
      Equiv.Whole.UBFreePrefixLockProofF4.InstrStep localV F (mainPos0 mainDef mainB0 s0 σ2 va) x1 ∧
      ReachedOk4AP F s0.2.2 (mainPos0 mainDef mainB0 s0 σ2 va) ((IId pId, INSTR_Alloca i32 [al4]), mdA) ∧
      ReachedOk4AP F s0.2.2 x1 ((IVoid 0, st5), mdS) := by
  obtain ⟨F, s0, σ2, va, hR0, hz0, hK⟩ := local_reach4_lk_main0 Orc.zero
  obtain ⟨x1, x2, mdC, rest, hs1, hnb0, hs2, hnb1, hg1, hg2, hc2⟩ := main_steps F s0 σ2 va hK
  obtain ⟨mdA, mdS, mdC', rest', hcode⟩ := main_code
  have hd : InF4D localV := lower_local ▸ Equiv.Corr.lower_F4 _ inF4_local
  have hL : InF4L localM := Equiv.Corr.inF4L_of_corrP (lower_local ▸ hd) inF4_local scalarParams_local corrP_local
  have hAS : Equiv.Whole.UBFreeF4Converse4.AllocSzOk localV :=
    lower_local ▸ Equiv.Whole.UBFreeF4Converse4.allocSzOk_lower inF4_local allocEndVec_local
  have hz1 := (Equiv.Whole.PrefixLockInstrLeg.lk_instr Equiv.Whole.PrefixLockWalk1Wire.walkStep4X1Os_wired
    Equiv.Whole.UBFreeF4Converse4.converse4 _ localW _ F _ Orc.zero 2 _ corrWith_local hd hL hAS hLO0
    hz0 hs1 (fun hb => absurd hb hnb0)).resolve_left not_doneL
  have hR1 : Reach4 localP F x1 :=
    Equiv.Whole.UBFreePrefixLockProofF4.reach4_step hR0 (by rw [lower_local]; exact ⟨.inl ⟨hs1.1, hs1.2.1⟩, hg1⟩)
  have hc0 : (mainPos0 mainDef mainB0 s0 σ2 va).top.code = ((IId pId, INSTR_Alloca i32 [al4]), mdA) ::
      ((IVoid 0, st5), mdS) :: ((IId rId, callW9), mdC') :: rest' := hcode
  obtain ⟨i1, c1, hci1, -, -, -, ht1, -⟩ := Equiv.Whole.PrefixLockInstrF4.InstrStep.inv hs1
  rw [hc0] at hci1; cases hci1
  have hc1 : x1.top.code = ((IVoid 0, st5), mdS) :: ((IId rId, callW9), mdC') :: rest' := by rw [ht1]
  exact ⟨F, s0, σ2, va, x1, mdA, mdS, hR0, hR1, hs1,
    reachedOk4AP_of hz0 hnb0 _ _ hc0 rfl rfl, reachedOk4AP_of hz1 hnb1 _ _ hc1 rfl rfl⟩

end Equiv.Whole.WalkPin4F2Examples
