import Equiv.Whole.PrefixLockWalk1
import Equiv.Whole.UBFreeF4ConverseWalkV
import Equiv.Whole.UBFreeF4VecPadOnlyLower

/-!
# `walkStep4XE`, one step at `InvXE`

`walkStep4XE_ctx` proves `walkStep4XE_ctx_stmt`: the single-step form (`PrefixLockInstrLeg.walkStep4X1_stmt`'s
shape, one `GlueF4.VStep4`) of `UBFreePrefixLockProofF4.walkStep4X_stmt`, at `InvXE`
(with `AllocSzOkE`, `f4?` and `allocEndVecElem`) and two more hypotheses at `x`, `VPOCtx` and `FreshCtx`, from the VecPadOnly leaves
(`UBFreeF4VecPadOnly.Leaves`). It is assembled like `PrefixLockWalk1.walkStep4X1`:

* `InvXE`'s ghost set `V` is opened (`midXE_elim`), giving `InvXV V` and `VecPadOnly V`.
* The instruction arm `walk_instrXV` is `PrefixLockWalk1.walk1_instr` at `InvXV V`, with its ok
  outcome given by `walk_ok4_exactV1`, at `InvXV (stepV V x)`.
* The library arm is `RelF4.walk_step4_lib_exactV1`, at `InvXV V = InvXV (stepV V x)`.
* `VecPadOnly` is carried by `vecPadOnly_step_nuc`: `vecPadOnly_vstep4`'s dispatch at a head that is
  not a user call. The `call` and `ret` cases are impossible there, so it needs neither `CallPin`
  nor `KVPost`.
* `midXE_intro` closes `InvXE` at `stepV V x`.

**The context hypotheses.** `walkStep4X_stmt`'s hypotheses describe the top frame only. `VPOCtx`
(`FramesDef`, `CodeSuffix` and the caller frames) and `FreshCtx` (the aid a step logs is fresh for
every `V` that `x` satisfies `VecPadOnly` at) also speak about the caller frames and the provenance
counter, so they are hypotheses at the position `x`. The lock layer supplies them pointwise at its
`Reach4` positions: `vpoCtx_reach4` and `freshCtx_of_inv` (from the carried `FreshInv`; at the
lock, `PrefixLockTopE.freshCtx_of_mid`). The closed form `walkStep4XE_side_stmt` quantified over every `V`
and position with no `Reach4` or aid bound is false (`V := ⊤` refutes `¬ V aid`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4ConverseWalkXE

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
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.RelF3Excused (StackAt)
open Equiv.Whole.RelF3 (LogMatch)

set_option autoImplicit false

open Equiv.Whole.UBFreeF4Converse4 (IntrUnbound)
open Equiv.Whole.UBFreePrefixLockProofF4 (LUb)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (InvXV)
open Equiv.Whole.UBFreeF4AllocEndVecE (AllocSzOkE InvXE VecPadOnly)
open Equiv.Whole.UBFreeF4VecPadOnly (VPOCtx AidFresh stepV allocaV memInstr stepV_call)
open Orc

/-! ## Opening and closing `InvXE` -/

theorem midXE_elim {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {x : VPos}
    (h : RelF4.MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXE q genv μ d x cl) (some x)) :
    ∃ V, RelF4.MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x) ∧
      VecPadOnly q V x := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := h
  obtain ⟨hinv, ⟨V, hLE, hVP, hCE, hHP⟩, hIU⟩ := hinvX
  exact ⟨V, ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, ⟨hinv, hLE, hCE, hHP, hIU⟩, hrunL, hfuel, hpos, hRt, hAc, hLG,
    hCG⟩, hVP⟩

theorem midXE_intro {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {x : VPos} {V : N → Prop}
    (h : RelF4.MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (hVP : VecPadOnly q V x) :
    RelF4.MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXE q genv μ d x cl) (some x) := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := h
  obtain ⟨hinv, hLE, hCE, hHP, hIU⟩ := hinvX
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, ⟨hinv, ⟨V, hLE, hVP, hCE, hHP⟩, hIU⟩, hrunL, hfuel, hpos, hRt,
    hAc, hLG, hCG⟩

/-- `midXE_elim` at the OS pin: the pinned block state
and its `s.os.started = false` pass through unchanged. -/
theorem midXE_elim_os {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {x : VPos}
    (h : RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXE q genv μ d x cl) (some x)) :
    ∃ V, RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x) ∧
      VecPadOnly q V x := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩, hos⟩ := h
  obtain ⟨hinv, ⟨V, hLE, hVP, hCE, hHP⟩, hIU⟩ := hinvX
  exact ⟨V, ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, ⟨hinv, hLE, hCE, hHP, hIU⟩, hrunL, hfuel, hpos, hRt, hAc, hLG,
    hCG⟩, hos⟩, hVP⟩

/-- `midXE_intro` at the OS pin. -/
theorem midXE_intro_os {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {x : VPos} {V : N → Prop}
    (h : RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (hVP : VecPadOnly q V x) :
    RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXE q genv μ d x cl) (some x) := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩, hos⟩ := h
  obtain ⟨hinv, hLE, hCE, hHP, hIU⟩ := hinvX
  exact ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, ⟨hinv, ⟨V, hLE, hVP, hCE, hHP⟩, hIU⟩, hrunL, hfuel, hpos, hRt,
    hAc, hLG, hCG⟩, hos⟩

/-! ## `VecPadOnly` along one step at a head that is not a user call -/

theorem libIntr_isSome_of_call {i : Equiv.Whole.RunHypF3.VInstrT}
    (hc : Equiv.Whole.RunHypF3.isCall i = true) (hu : isUCall i = false) :
    (GlueF4.libIntr? i).isSome = true := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fv args anns obs =>
    obtain ⟨dt, f⟩ := fv
    simp only [isUCall] at hu
    simp only [GlueF4.libIntr?]
    cases h : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f with
    | none => rw [h] at hu; simp at hu
    | some _ => rfl
  | _ => simp [Equiv.Whole.RunHypF3.isCall] at hc

/-- **One `VStep4` from a head that is not a user call keeps `VecPadOnly`**, the ghost set becoming
`stepV`. `UBFreeF4VecPadOnly.vecPadOnly_vstep4`'s dispatch, where the `call` case is impossible (a
`call` that is not a user call is an intrinsic, excluded by `NoLibHead`) and so are `jump` and
`ret` (the code is not empty). So neither `CallPin` nor `KVPost` is needed. -/
theorem vecPadOnly_step_nuc (L : UBFreeF4VecPadOnly.Leaves) {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {V : N → Prop} {x y : VPos} {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c) (hnc : isUCall i = false)
    (hC : VPOCtx q x) (hLT : GlueF4.LibTable q F x.st.2.2) (hS : GlueF4.VStep4 q F x y)
    (hFresh : ∀ aid, (y.log aid ≠ x.log aid ∨
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) →
      AidFresh V x aid)
    (h : VecPadOnly q V x) : VecPadOnly q (stepV V x) y := by
  obtain ⟨hS | hS, hg⟩ := hS
  · obtain ⟨hS, hNL⟩ := hS
    cases hS with
    | instr fr i' c' cs s s' log log' hc hnc' hR hLa =>
      have hsv : stepV V ⟨fr, cs, s, log⟩ = allocaV V s i' := by
        simp only [stepV, hc]
      rw [hsv]
      cases hm : memInstr i'
      · have hV : allocaV V s i' = V := by
          funext a; unfold allocaV
          apply propext; constructor
          · rintro (ha | ⟨y, t, anns, hi, -, -⟩)
            · exact ha
            · exfalso; rw [memInstr, hi] at hm; cases hm
          · exact Or.inl
        rw [hV]
        exact L.other q F V fr i' c' cs s s' log log' hC hc hm hnc' hR hLa hg h
      · exact L.mem q F V fr i' c' cs s s' log log' hC hc hm hR hLa hg (hFresh _ (Or.inr rfl)) h
    | call fr i' c' cs s s1 log dt cc fv args kV dfg b0 hc hcall _ _ _ _ _ =>
      exfalso
      have he : i' = i := by
        have := hc.symm.trans hcode; exact (List.cons.inj this).1
      subst he
      have h1 := libIntr_isSome_of_call hcall hnc
      have h2 := (hNL i' c' hc).1
      rw [h2] at h1; cases h1
    | jump fr cs s s' s'' log tgt b hc =>
      exfalso; have := hc.symm.trans hcode; cases this
    | ret fr c0 cs s s2 s3 log v fm hc =>
      exfalso; have := hc.symm.trans hcode; cases this
  · obtain ⟨hS, hO⟩ := hS
    have hsv : stepV V x = V := by
      cases hS with
      | intr fr i c cs s s' log log' n hc hn _ _ =>
        refine stepV_call (i := i) (c := c) hc ?_
        unfold Equiv.Whole.GlueF4.libIntr? at hn; unfold Equiv.Whole.RunHypF3.isCall
        split at hn <;> simp_all
      | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hn _ _ =>
        refine stepV_call (i := i) (c := c) hc ?_
        have hio := hO i c hc hn
        unfold Equiv.Whole.GlueF4.libIO? at hio; unfold Equiv.Whole.RunHypF3.isCall
        split at hio <;> simp_all
    rw [hsv]
    exact L.lib q F V x y hC hS hO hLT hg (fun aid hne => hFresh aid (Or.inl hne)) (hFresh _ (Or.inr rfl)) h

/-! ## The instruction arm -/

/-- **The instruction arm at pinned block witnesses**:
the shared proof of `walk_instrXV` and `walk_instrXV_os`. `MidBlockF4At` at `lb b isp isr ρ s` in; on
the ok side, `MidBlockF4At` at the successor's witnesses (by `walk_ok4_exactV1_at`), and an unstarted OS
state stays unstarted across the instruction (`RelF4WalkPin.os_of_instRun`, condition C2). -/
theorem walk_instrXV_at (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : AllocSzOkE q)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x)
      lb b isp isr ρ s)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none) :
    (∃ μ' x' isp' isr' ρ' s', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv (stepV V x) μ' d x' cl)
        (some x') lb b isp' isr' ρ' s' ∧
      (s.os.started = false → s'.os.started = false)) ∨
    LUb cl ∨ GlueF4.Bad4 q F x := by
  letI : Who := Who.main
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨hinv, hLE, hCE, hHP, hIU⟩ := hinvX
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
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
  -- the head instruction mentions no dead local (D-0019), and an `alloca` has no count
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
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  have hsim := instr_sim4A (cfg := {}) cl.f cl.fn lb o genv rfl hE hIm hnc' hF hN hw hL4
    hxa hGL hgo (WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr
  have hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a := by
    intro id' t pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    cases hIm with
    | load ht hann hO hal hmd =>
      obtain ⟨hwo, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) _ (.ptr 0) = .ok () :=
        hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hF'.1.2) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      refine ⟨hmd, a, ?_⟩
      rw [hst, hFV.2.1]; exact hav
  have hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [] := by
    intro n t v pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨⟨hd, hav4⟩, -⟩, hat⟩, -⟩ := hF'
    cases hIm with
    | store ht hann hvo hO hal =>
      rename_i tL vo pL aL
      have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
      have hsh := hwf.2
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
        hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
        hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hav3 := atomD3_of_atomD4_memTy hvo hd hav4
      have hav2 := Equiv.Sim.InstrF3.atomD2_of_opdRel3 hvo hd hav3
      obtain ⟨dv, wL, hdv, -, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2
        (Equiv.Sim.InstrF3.memTyD_tyD2 _ hd) ht hcv
      have hdv3 : Equiv.Sim.InstrF3.atomVal3 (locals st) (some t) v = some dv := by
        cases v with
        | EXP_Null =>
          exfalso; cases hvo with
          | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
        | _ => rw [Equiv.Sim.InstrF3.atomVal3]; exact hdv; intro h; cases h
      have hng : Equiv.Sim.LocalsLive4.isGlobalD v = false := by
        cases v <;> try rfl
        rename_i i; cases i
        · simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at hav3
        · rfl
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hat) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
          exact this.2))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      have hsz : tL.sized = true := hsh.1
      obtain ⟨-, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
      obtain ⟨hla, hbv⟩ := Equiv.Sim.InstrF3.layAgree_ofS ht hd hsz
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr tL hla.1 hla.2 hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t dv none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      refine ⟨dv, a, ?_, ?_, ?_⟩
      · rw [atomVal4_of_not_global hng, hst]; exact hdv3
      · rw [hst, hFV.2.1]; exact hav
      · intro bs hbs
        rw [hdvb] at hbs; cases hbs
        exact mbAids_of_bytesRel hbr
          (Equiv.Sim.InstrF3.encode_bits tL (Equiv.Sim.InstrF3.bitsTy_of_memTyD ht hd) wL)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := Equiv.Whole.UBFreeF4Converse4.walk_ok4_exactV1_at q V ws m
      F genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd
      hinv hrunL hfuel hpos' hRt hAc hcode hnc hli hF (hLG x rfl) hCG hld hsv hok ⟨hLE, hCE, hHP⟩ hIU hAS
    -- the OS state stays unstarted across the instruction (`RelF4WalkPin.os_of_instRun` at the callee
    -- `ub ""`, condition C2)
    exact .inl ⟨μ', x', _, _, ρ', s', h1, h2, h3, h4, h5, h6, h7, fun hos =>
      RelF4WalkPin.os_of_instRun (noOsCalls_of_setting hC hD hL.1) hH.1 hb (by rw [hins]; simp)
        (fun _ => ub "") (fun _ => keepsOs_ub _) (hok.2.2.2.2.2.2.2.2.2.2.1 (fun _ => ub "") .unreachable [])
        hos⟩
  · exact Or.inr (Or.inl ⟨why, s', fun X => by rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'⟩)
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex.1 rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact PrefixLockWalk1.excusedI4_bad4 hcx hF hnc' hMF3 hinv hL4 hxa hGL (by rw [hst]; exact hFV.2.1) hGLog
      (hLG x rfl).1 hCG (globPtr_walk4 hC hGL hF) (globalAlign_walk4 (fr := false) hD hinv) hex.2

/-- **The instruction arm at `InvXV V`** (`libIntr? i = none`): `PrefixLockWalk1.walk1_instr` with
`InvXV V` for `InvX` and `AllocSzOkE` for `AllocSzOk`; its ok outcome by `walk_ok4_exactV1` (b1), at
`InvXV (stepV V x)`. Proved from `walk_instrXV_at` (`midBlockF4_iff`). -/
theorem walk_instrXV (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : AllocSzOkE q)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv (stepV V x) μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 q F x := by
  obtain ⟨lb, b, isp, isr, ρ, s, h⟩ := (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).1 hM
  rcases walk_instrXV_at q V ws m F genv o hC hD hL hH hS hG hGLog hLib hAS h i c hcode hnc hli with
    ⟨μ', x', _, _, _, _, h1, h2, h3, h4, h5, h6, h7, -⟩ | h | h
  · exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6,
      (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨_, _, _, _, _, _, h7⟩⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`walk_instrXV` with the OS pin**: `MidBlockF4Os` in
and on the ok side. Proved from `walk_instrXV_at`, whose ok side carries the pin across the instruction
(`RelF4WalkPin.os_of_instRun`, condition C2). -/
theorem walk_instrXV_os (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : AllocSzOkE q)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv (stepV V x) μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 q F x := by
  obtain ⟨lb, b, isp, isr, ρ, s, h, hos⟩ := hM
  rcases walk_instrXV_at q V ws m F genv o hC hD hL hH hS hG hGLog hLib hAS h i c hcode hnc hli with
    ⟨μ', x', _, _, _, _, h1, h2, h3, h4, h5, h6, h7, hos'⟩ | h | h
  · exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, h7, hos' hos⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The context form, for the lock layer -/

/-- **The freshness context at `x`**: for every ghost set `V` that `x` satisfies `VecPadOnly` at, an
aid that a `VStep4` step from `x` logs anew (or `alloca`'s `next_provenance`) is fresh for `V`. -/
def FreshCtx (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos) : Prop :=
  ∀ V : N → Prop, VecPadOnly q V x → ∀ y, GlueF4.VStep4 q F x y → ∀ aid, (y.log aid ≠ x.log aid ∨
    aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) →
    AidFresh V x aid

/-- **One step at `InvXE`, at a context position** (statement): the single-step form
(`PrefixLockInstrLeg.walkStep4X1_stmt`'s shape, concluding one `GlueF4.VStep4`) of
`UBFreePrefixLockProofF4.walkStep4X_stmt`, with `InvXE` for `InvX` and `AllocSzOkE` for `AllocSzOk`, plus `f4?` and `allocEndVecElem` of the
source program (they keep `VecPadOnly`; `f4?` closes the source types, so `vecPad`/`storeSizeT`
agree with the lowered `vecPadD`/`Store_size`), and `VPOCtx` and `FreshCtx` at
`x` as two more hypotheses. These read the caller frames and the provenance counter, which the lock
layer has at its positions (`Reach4`, `vpoCtx_reach4`), but the top-frame hypotheses do not. -/
def walkStep4XE_ctx_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    VPOCtx (Equiv.Corr.lower p) x → FreshCtx (Equiv.Corr.lower p) F x →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv → AllocSzOkE (Equiv.Corr.lower p) →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXE (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 (Equiv.Corr.lower p) F x

/-- **`walkStep4XE_ctx_stmt`**, from the VecPadOnly leaves only. -/
theorem walkStep4XE_ctx (L : UBFreeF4VecPadOnly.Leaves) : walkStep4XE_ctx_stmt := by
  intro p ws m F genv o hC hD hL hf4 hElem μ x w d cv cl hCtx hFC hH hS hG hGLog hLib hAS hM i c
    hcode hnc hLO
  obtain ⟨V, hMV, hVP⟩ := midXE_elim hM
  have hFr := hFC V hVP
  have hLT : LibTable (Equiv.Corr.lower p) F x.st.2.2 := by
    obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
      hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
    have hgx : x.st.2.2 = genv := by rw [(hpos x rfl).2.2.2]; exact hFV.2.1
    rw [hgx]; exact hLib
  cases hli : GlueF4.libIntr? i with
  | none =>
    rcases walk_instrXV (Equiv.Corr.lower p) V ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hMV i c
        hcode hnc hli with
      ⟨μ', x', hμ, hx, hcl, hlog, hc', hS', hM'⟩ | hub | hb
    · exact .inl ⟨μ', x', hμ, hx, hcl, hlog, hc', hS',
        midXE_intro hM' (vecPadOnly_step_nuc L hcode hnc hCtx hLT hx (hFr x' hx) hVP)⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr hb)
  | some n =>
    rcases RelF4.walk_step4_lib_exactV1 (Equiv.Corr.lower p) V ws m F genv o hC hD hL hH hS hG hGLog
        hLib hMV i c hcode hnc n hli hLO with
      ⟨μ', x', hμ, hx, hcl, hlog, hc', hS', hM'⟩ | ⟨-, msg', s', -, hub⟩ | hb
    · have hsv : stepV V x = V := by
        refine stepV_call hcode ?_
        unfold GlueF4.libIntr? at hli; unfold Equiv.Whole.RunHypF3.isCall
        split at hli <;> simp_all
      have hVP' := vecPadOnly_step_nuc L hcode hnc hCtx hLT hx (hFr x' hx) hVP
      rw [hsv] at hVP'
      exact .inl ⟨μ', x', hμ, hx, hcl, hlog, hc', hS', midXE_intro hM' hVP'⟩
    · exact .inr (.inl ⟨msg', s', hub⟩)
    · exact .inr (.inr hb)

/-- **`walkStep4XE_ctx_stmt` with the OS pin**: the same
statement with `MidBlockF4Os` for `MidBlockF4`, in the premise and on the ok side. -/
def walkStep4XE_ctx_os_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    VPOCtx (Equiv.Corr.lower p) x → FreshCtx (Equiv.Corr.lower p) F x →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv → AllocSzOkE (Equiv.Corr.lower p) →
    MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXE (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 (Equiv.Corr.lower p) F x

/-- **`walkStep4XE_ctx_os_stmt`**, from the VecPadOnly leaves only: `walkStep4XE_ctx`'s proof through
`midXE_elim_os`/`midXE_intro_os`, `walk_instrXV_os` and `walk_step4_lib_exactV1_os`. -/
theorem walkStep4XE_ctx_os (L : UBFreeF4VecPadOnly.Leaves) : walkStep4XE_ctx_os_stmt := by
  intro p ws m F genv o hC hD hL hf4 hElem μ x w d cv cl hCtx hFC hH hS hG hGLog hLib hAS hM i c
    hcode hnc hLO
  obtain ⟨V, hMV, hVP⟩ := midXE_elim_os hM
  have hFr := hFC V hVP
  have hLT : LibTable (Equiv.Corr.lower p) F x.st.2.2 := by
    obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
      hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩, -⟩ := hM
    have hgx : x.st.2.2 = genv := by rw [(hpos x rfl).2.2.2]; exact hFV.2.1
    rw [hgx]; exact hLib
  cases hli : GlueF4.libIntr? i with
  | none =>
    rcases walk_instrXV_os (Equiv.Corr.lower p) V ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hMV i c
        hcode hnc hli with
      ⟨μ', x', hμ, hx, hcl, hlog, hc', hS', hM'⟩ | hub | hb
    · exact .inl ⟨μ', x', hμ, hx, hcl, hlog, hc', hS',
        midXE_intro_os hM' (vecPadOnly_step_nuc L hcode hnc hCtx hLT hx (hFr x' hx) hVP)⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr hb)
  | some n =>
    rcases RelF4.walk_step4_lib_exactV1_os (Equiv.Corr.lower p) V ws m F genv o hC hD hL hH hS hG hGLog
        hLib hMV i c hcode hnc n hli hLO with
      ⟨μ', x', hμ, hx, hcl, hlog, hc', hS', hM'⟩ | ⟨-, msg', s', -, hub⟩ | hb
    · have hsv : stepV V x = V := by
        refine stepV_call hcode ?_
        unfold GlueF4.libIntr? at hli; unfold Equiv.Whole.RunHypF3.isCall
        split at hli <;> simp_all
      have hVP' := vecPadOnly_step_nuc L hcode hnc hCtx hLT hx (hFr x' hx) hVP
      rw [hsv] at hVP'
      exact .inl ⟨μ', x', hμ, hx, hcl, hlog, hc', hS', midXE_intro_os hM' hVP'⟩
    · exact .inr (.inl ⟨msg', s', hub⟩)
    · exact .inr (.inr hb)

/-- The `VSteps4` form at a context position (`VSteps4.single`). -/
theorem walkStep4XE_ctx_steps (L : UBFreeF4VecPadOnly.Leaves) (p : Equiv.Fragment.Prog)
    (ws : List FnWit) (m : Module) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hD : InF4D (Equiv.Corr.lower p)) (hL : InF4L m) (hf4 : Equiv.FragX.f4? p = true)
    (hElem : Equiv.Whole.UBFreeF4.AllocEndVecElem p)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hCtx : VPOCtx (Equiv.Corr.lower p) x) (hFC : FreshCtx (Equiv.Corr.lower p) F x)
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hAS : AllocSzOkE (Equiv.Corr.lower p))
    (hM : MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : Equiv.Whole.RelF4.isUCall i = false) (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXE (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 (Equiv.Corr.lower p) F x := by
  rcases walkStep4XE_ctx L p ws m F genv o hC hD hL hf4 hElem hCtx hFC hH hS hG hGLog hLib hAS hM i c
      hcode hnc hLO with ⟨μ', x', a, hx, b⟩ | h | h
  · exact .inl ⟨μ', x', a, GlueF4.VSteps4.single hx, b⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end Equiv.Whole.UBFreeF4ConverseWalkXE
