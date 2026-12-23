import Equiv.Whole.CallStepF6
import Equiv.Whole.CalleeEntryF6
import Equiv.Whole.TermStepF6
import Equiv.Whole.CallDefF5Aux
import Equiv.Whole.CallDefF6Ret

/-!
# The call of a definition, F6 (`CallStepF6.CallDef6`, part (d))

`callDef6` proves `CallStepF6.CallDef6`, the call of a definition of `lower p` at a `CallStep6`
position. It is `WalkCallF5.call_step5_def_gen` at F6: `StepF6G`'s fourth alternative at
`MemF6`/`VStep6`/`CalleeKeep6`/`RetK6`/`R_F6R`. It is assembled from its three parts:

* **(a), `.entry`**: `CalleeEntryF6.CalleeEntry6`, proved by `calleeEntry6`.
  The callee's entry is related at `μ` from `ArgsLiveF6`.
* **(b), `.args`**: `Equiv.Sim.CallF6.call_sim6`, which is `call_sim5` with
  `NoNoprov ρ` and `BlocksMapped μ s.mem` in place of `LocalsLive4`, and
  `CallArgsF6.argsLive6_of_call`. Both are used directly.
* **(c), `.ret`**: the resume after the callee's `ret`, with a pointer result
  allowed. It is the named `Prop` `CallDefF6Ret.CallDef6Resume`, a premise `hRes` of `callDef6`.
  `callDef6` supplies its premises from `MidBlockF6` and `StepF6G`'s alternative 4 (`RetK6`'s
  `RetLive6`, `wOk`'s `RetValOk6`); the malloc-root premise is `RootsF4Walk.root_shape` with the
  callee not an intrinsic. Its `StackVisKept6` premise is `CalleeKeep6`'s third conjunct
  (`hKp.2.2`).

The fragment facts are `FactsF6`'s and `CallStepF6`'s (`callOkD5_of_inF6`, `argvUnusedD_of_inF6`,
`ptrConstOkD_of_inF6`, `noDead_of_inF6`, `hA_of_inF6`), in place of `InF5Facts`' `f5frD?` lemmas.

**Status:** proved from (a) and (c) and their fragment facts. `callDef6` follows
`call_step5_def_gen` through the call step, the call pin, `VStep6`, the oracle hand-off, the
callee's entry (part (a)) and the resume (part (c), `VStep.ret`, `MidBlockF6` after the call).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 StepF6Lib R_F6R)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallDefF6

section Facts

/-- The definitions and the declarations of an `InF6` program have distinct names (`fxfr?`'s
`names.Nodup`; `F6Oracle.nodup_of_inF6` reads its definitions' part). -/
theorem def_not_decl6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {f : function_id}
    (hf : f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p))
    (hl : f ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p)) : False := by
  have h := hp
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := (List.nodup_append.1 h.1.1.1.2).1
  rw [Equiv.Corr.Lower.defNamesD_lower] at hf
  rw [Equiv.Corr.LowerF4.declNamesD_lower] at hl
  exact (List.nodup_append.1 h1).2.2 f hf f hl rfl

/-- **No library call at a call of a defined function, F6** (`WalkCallF5.noLibHead_call_def5` from
`InF6`): the callee is not an intrinsic and, being a definition, is not declared
(`def_not_decl6`). -/
theorem noLibHead_call_def6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {x : VPos}
    {id : instr_id} {dt : dtyp}
    {f : function_id} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p)) :
    GlueF4.NoLibHead (Equiv.Corr.lower p) x := by
  intro i c hc
  rw [hcode] at hc; cases hc
  refine ⟨by simpa [GlueF4.libIntr?] using hni, ?_⟩
  cases f with
  | Name n =>
    have hany : (Equiv.Corr.lower p).m_declarations.any (fun d => decide (dc_name d = Name n)) =
        false := by
      rw [List.any_eq_false]
      intro d hd h
      exact def_not_decl6 hp hf (List.mem_map.2 ⟨d, hd, by simpa using h⟩)
    simp only [GlueF4.libIO?, hany, Bool.and_false]
  | Anon _ => rfl
  | Raw _ => rfl

/-- **The shape of an argument, F6** (`RelF3.agg_shape` and `WalkCallF5.scalar_shape5` at `tyD5`):
an argument of an F5 register type is an integer (also a `float`/`double` or its poison), a
pointer into a block with metadata, a poison pointer, or a value with no pointer at its top level
(an aggregate, or an integer vector). This is `RelF3.argsOKrP_aggP`'s premise. -/
theorem argShape6 {ι : Equiv.Bridge.PtrMap} {s : St} {dt : dtyp} {dv : dvalue} {w : Val}
    (hd : Equiv.Corr.tyD5 dt = true) (hV : Equiv.Bridge.ValRel ι dt dv w)
    (hP : Equiv.Sim.CallF3.PtrShape s dt w) :
    (((∃ n x, w = .int n x) ∨ ∃ q, w = .ptr (.val q) ∧ (s.mem.meta? q.blk).isSome = true) ∨
      w = .ptr .poison) ∨ Equiv.Sim.L.Val.ptrFreeTop w = true := by
  cases hV with
  | int => exact .inl (.inl (.inl ⟨_, _, rfl⟩))
  | float => exact .inl (.inl (.inl ⟨_, _, rfl⟩))
  | double => exact .inl (.inl (.inl ⟨_, _, rfl⟩))
  | ptr q w hq =>
    rcases hP rfl with h | ⟨q', k, h, hk⟩
    · exact .inl (.inr h)
    · exact .inl (.inl (.inr ⟨q', h, by simp [hk]⟩))
  | none => exact .inr rfl
  | struct => exact .inr rfl
  | arr => exact .inr rfl
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD5]
      rename_i b; cases b <;> simp <;> rfl
    refine .inr ?_
    simp only [Equiv.Sim.L.Val.ptrFreeTop, List.all_eq_true]
    intro l hl
    obtain ⟨n, q, rfl⟩ := Equiv.Whole.RelF3.eltsInt_agg he l hl
    rfl
  | poison _ t ht =>
    match dt, hd, ht with
    | .DTYPE_Base (.DTYPE_I _), _, ht =>
      simp [Equiv.Bridge.toTy?] at ht; subst ht; exact .inl (.inl (.inl ⟨_, _, rfl⟩))
    | .DTYPE_Base .DTYPE_Pointer, _, ht =>
      simp [Equiv.Bridge.toTy?] at ht; subst ht; exact .inl (.inr rfl)
    | .DTYPE_Base (.DTYPE_FP .FP_float), _, ht =>
      simp [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?] at ht; subst ht
      exact .inl (.inl (.inl ⟨_, _, rfl⟩))
    | .DTYPE_Base (.DTYPE_FP .FP_double), _, ht =>
      simp [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?] at ht; subst ht
      exact .inl (.inl (.inl ⟨_, _, rfl⟩))
    | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _, ht =>
      simp [Equiv.Bridge.toTy?] at ht; subst ht
      exact .inr (by simp [Val.poisonOf, Val.fill, Equiv.Sim.L.Val.ptrFreeTop])
    | .DTYPE_Array false _ _, _, ht =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨_, -, rfl⟩ := ht
      exact .inr (by simp [Val.poisonOf, Val.fill, Equiv.Sim.L.Val.ptrFreeTop])
    | .DTYPE_Struct false _, _, ht =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨_, -, rfl⟩ := ht
      exact .inr (by simp [Val.poisonOf, Val.fill, Equiv.Sim.L.Val.ptrFreeTop])

end Facts

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The call of a definition, F6** (`CallStepF6.CallDef6`; `WalkCallF5.call_step5_def_gen` at
F6). It is proved from `CorrWith`, `InF6`, part (a) (`CalleeEntry6`) and part (c)
(`CallDef6Resume`). Part (b) is proved and used directly. -/
theorem callDef6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hEnt : CalleeEntryF6.CalleeEntry6) (hRes : CallDefF6Ret.CallDef6Resume) :
    CallStepF6.CallDef6 p ws m F genv o := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM id dt f args anns obs md rest' hcode hni hf
  open Equiv.Whole.RelF4 Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1 in
  open Equiv.Bridge (TyRel) in
  open Equiv.Whole.GlueF3 (PadG) in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hRf, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG, hUO, hTr⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_inF6`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m
      (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
  have hxa : ∀ pa ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) pa.1.2 := by
    intro pa hpa y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv
      (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 pa hpa)
  have hpo : ∀ pa ∈ args, Equiv.Corr.opdPtrOkD pa.1 = true := by
    intro pa hpa
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pa, hpa, rfl⟩
  -- the arguments are F5's typed atoms (`callOkD5`)
  have hatom : ∀ pa ∈ args, Equiv.Corr.tyD5 pa.1.1 = true ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) pa.1.2 = true := by
    intro pa hpa
    have h := List.all_eq_true.1 (Equiv.Whole.InF5Facts.callOkD5_parts hcall).argsOk pa hpa
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
    exact h.1
  have hgo : ∀ pa ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m pa.1.2 := by
    intro pa hpa
    have h := (hatom pa hpa).2
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    cases e0
    case EXP_Ident i =>
      cases i
      case ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h)
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  -- no parameter or return attributes on LLVM2Lean's side (`hA_of_inF6` through `FuncRel`)
  have hMa : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
    intro g fn hg
    obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
    obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d' (List.mem_of_getElem? hd')
    refine ⟨?_, hR'.retAttrs_empty hpa0⟩
    have h := hR'.paramAttrs_empty hpa1
    rw [List.all_eq_true] at h ⊢
    intro a ha
    simpa using h a ha
  have hIA := Equiv.Whole.EntryF1.attrs_inert hC (Equiv.Whole.RelF6EntryProof.lower_attrs_inert_F6 p hp)
  have hnd : ∀ (d0 : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d0]? = some dc →
      (.EXP_Ident (.ID_Global f) : exp dtyp) ≠
        .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))) := by
    intro d0 dc hd0 heq
    obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hd0
    have hfe : f = vd.dc_name := by
      rw [hrel.1]; injection heq with h; injection h
    have hvm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
    exact def_not_decl6 hp hf (by rw [hfe]; exact List.mem_map.2 ⟨vd, hvm, rfl⟩)
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt, hpost⟩ :=
    Equiv.Sim.CallF6.call_sim6 (o := o) hE hInv.1.1.2.1
      (Equiv.Sim.CallF6.BlocksMapped.of_memRel hMF.inv.rel) hGL hMF.inv.wf.nonnull hIm hcall hpo hgo
      hwc hMa hnd hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  have hinert : Equiv.Corr.inertAttrsL fng.attrs = true := hIA fng (Array.mem_of_getElem? hg)
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD5`'s `ANN_tail`)
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hRf
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := by
    have h0 := (hMa _ cl.fn hfn).1
    rw [List.all_eq_true] at h0 ⊢
    intro a ha
    have := h0 a ha
    simp only [beq_iff_eq] at this
    subst this; rfl
  -- LLVM2Lean: the call step, `tail` or not, under the oracle `declFix m X`
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) hcb
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine Equiv.Whole.RunHypF3.VStep.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hgst hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the call pin: `call_sim6`'s `hdvs`, `hnm`/`hnmg`, `hpst` and `hpost`
  have hpin : Equiv.Whole.RunHypF3.CallPin (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    intro i' c' hc' _
    rw [hcode] at hc'; cases hc'
    refine ⟨id, dt, args, anns, [], md, dvs, dfg, b0, ?_, hdgm, hb0', ?_, ?_⟩
    · rw [hnmg, hnm]
    · rw [hpst]; exact Equiv.Whole.WalkCallF5.forall2_evalTo_args5 (by rw [hgst]; exact hdvs)
    · rw [hpst, hpost]
  have hS6 : VStep6 (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ :=
    ⟨.inl ⟨hstep, noLibHead_call_def6 hp hcode hni hf, hpin⟩, by rw [hpst]; rfl⟩
  -- the call step reads no answer: its head is not `malloc` (`hni`)
  have hRq : Rq6 x = [] := by
    have hm : Equiv.Whole.GlueF4.headMalloc x = none := by
      unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]
      split
      · rename_i heq
        simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
        obtain ⟨⟨⟨-, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := heq
        simp [Equiv.Whole.GlueF4.isMallocExp, hni]
      · rfl
    unfold Rq6; rw [hcode]; simp [hm]
  refine .inl (.inr (.inr (.inr (.inl ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc (Equiv.Whole.GlueF4.declFix m X)), ?_, hlk, hchk, ?_, hpa1, hpa2,
    hfa, ?_, hb0', hg, ?_, ?_, ?_, ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, VSteps6.step hS6 (.refl _),
    by simp, Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩))))
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hgst hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable hinert
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL hinert (hMa g fng hg).1
  · -- `argsOKr`: every argument is an integer, a pointer, a poison pointer or pointer-free at its top
    refine Equiv.Whole.RelF3.argsOKrP_aggP (hMa g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨-, hV', -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    exact argShape6 (hatom _ (List.getElem_mem hja)).1 hV' hP
  · refine NorecOK.of_module ?_ hFL.2.2.2.2.1
    rw [List.all_eq_true]
    intro fn hfn
    simp [Equiv.Corr.inertAttrsL.norecurse (hIA fn (by simpa using hfn))]
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (Equiv.Whole.GlueF4.declFix m X))).1
  · -- the callee's entry: part (a), `CalleeEntry6`, at `μ`; the arguments' liveness from their
    -- sources (`CallArgsF6.argsLive6_of_call`) and the caller's `LiveF6`
    have hAL := Equiv.Whole.CallArgsF6.argsLive6_of_call hInv.1 (by rw [hpst]) hdl (by rw [hwl])
      hcl_len hxa (fun j pa a dv w h1 h2 h3 h4 => (hpw j pa a dv w h1 h2 h3 h4).2.2.2.2.2.2)
    have hArgs : Equiv.Whole.RelEntry.ArgsRel μ.ι (Equiv.Sim.Call.callArgs args dvs) fng.ty.params vsL := by
      refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨pa, hpa, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j pa a' a.2 v hpa ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    have hLGq : GlueF4.logG (Equiv.Corr.lower p) ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG (Equiv.Corr.lower p) x := by
      funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
    obtain ⟨hLG0, hMLG0⟩ := hLGx x rfl
    have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG (Equiv.Corr.lower p) x aid).isSome = true)
      hdl (by rw [hwl]) hcl_len (fun j pa a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j pa a dv w h1 h2 h3 h4
        have hpm := List.mem_of_getElem? h1
        refine Equiv.Whole.WalkCallF5.argLogG5_of_src (ex := Equiv.Corr.argvOf d) (genv := genv)
          (mem := s.mem) (ρ := ρ) hLG0 (by rw [hpst]; exact hgst) (fun g' hg' => ?_) (fun y hy => ?_)
          (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
        · have ht := (hatom pa hpm).2
          rw [hg'] at ht
          have hgm : g' ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p) := by
            simpa [Equiv.Corr.atomD5] using ht
          obtain ⟨pv, hlk', -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
          exact ⟨hgm, pv, hlk'⟩
        · have h0 := Equiv.Corr.instr_not_mentions_argv
            (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
          simpa using h0.2 pa hpm)
    have hO : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ (FVM.HasTicks.tick s .int) := by
      have h := Equiv.Whole.F6.oracleFrom6_step hTr hS6
      rwa [hRq, List.length_nil, Nat.add_zero] at h
    -- `ArgvOnly4` at the callee's entry: its locals are the arguments
    have hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ s.mem := by
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      exact (hAL.2.2 a ha aid hai).1 hgc
    -- `LocalsInLogG` at the callee's entry: its locals are the arguments (`argLogG5_of_src`)
    have hLG1 : LocalsInLogG (Equiv.Corr.lower p)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ (Equiv.Corr.argvOf dfg) := by
      intro i v hv _ aid hai
      rw [hLGq]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨pa, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map and the log
    have hMLG1 : GlueF4.MemInLogG (Equiv.Corr.lower p)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
      intro a mb aid0 hr h0 aid ha
      rw [hLGq] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    obtain ⟨n, hn⟩ := hEnt (Equiv.Corr.lower p) ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL
      hArgs st hgst s hFL.2.2.2.2.1 hMF hinert hFL.2.2.2.2.2.1 (globalsInv_of_globalsLive4 hC hGL)
      (globalsLogInv_of_fixedKept hInv.2.2.1 hGLog) hLib
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 hAL hInv.1.2.1 hInv.1.2.2.1 hAO hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2.1 hGL hPd
      hLG1 hMLG1 hCG (by have h := hUO x rfl; rw [hpst] at h; exact h) hAc0 hInv.2.2.2.2
      (Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6.congr (x := x) (by rw [hpst]; rfl) rfl hInv.1.2.2.2.2.2.2) hO hos
    exact ⟨n, hn, Equiv.Whole.F6Mutations.Reach6.steps hR (VSteps6.step hS6 (.refl _))⟩
  · -- part (c), the resume after the callee's `ret` (`CallDefF6Ret.CallDef6Resume`):
    -- `call_step5_def_gen`'s resume at F6, with `InvF6`, `RootsF4`, `LocalsInLogG` and the result's
    -- `PlainVS` from (c)
    intro μ' v wr st2 fm s2 y hle hv hwk hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKp hlx hLM2 hSL2 hAI2 hKV2
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F
        ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine Equiv.Whole.RunHypF3.VStep.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 hterm hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    have hgy : yst.2.2 = st.2.2 := GlueF4.VSteps4.genv_eq hSy.vsteps4
    have hS6' : VStep6 (Equiv.Corr.lower p) F
        ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine ⟨.inl ⟨hret, fun i c hc => ?_, fun i c hc _ => ?_⟩, by cases id <;> exact hgl.trans hgy.symm⟩
      · simp only at hc; rw [hcy0] at hc; cases hc
      · simp only at hc; rw [hcy0] at hc; cases hc
    -- (c)'s premises: the malloc-root one from `root_shape` (a defined callee is no `malloc`)
    have hmr : ∀ x', id = .IId x' → x' ∉ Equiv.Corr.mallocRootsD d := by
      intro x' hid hx'
      subst hid
      rcases Equiv.Whole.RootsF4Walk.root_shape hRf hmem hci hx' with
        ⟨dt0, f0, args0, anns0, obs0, heq, hf0⟩ | ⟨fm0, c0, t1, a1, t2, b2, heq⟩
      · injection heq with h1 h2; injection h1 with h1 h3; injection h3 with h3; injection h3 with h3
        rw [h3, hf0] at hni
        exact absurd hni (by decide +kernel)
      · cases heq
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      have := hE.1; simpa using this
    have hRes' := hRes (Equiv.Corr.lower p) F o μ μ' d x
      ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩
      cl ρ s s2 sc0 pre rest' id dt v wr st2 fm hInv hFL.1 (by rw [hpst]; exact hRt0) hlen hmr
      (hLGx x rfl).1 hMF.inv.wf.nonnull hle hv hterm (by rw [hpst]; exact hgl) hfb hSK hFK hKp hlx
      hLM2 hSL2 hAI2 hKV2.1 hMF2.padG hKV2.2.2.1 hwk
      hKp.1.2.2 hKV2.2.2.2.2 (by rw [hpst])
    obtain ⟨hInv2, hRt2, hLG2, hpl⟩ := hRes'
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hRf hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨_, hS6', rfl, Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel',
      ⟨⟨?_, d, w, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib, Or.inr ?_⟩,
        Equiv.Whole.F6Mutations.Reach6.steps hR
          (Equiv.Whole.F6Mutations.vsteps6_trans (VSteps6.step hS6 hSy) (VSteps6.step hS6' (.refl _)))⟩⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    refine ⟨lb, isp ++ [.call c], ρ.push wr, s2, ⟨b, vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hKp.1.2.1 hKp.1.1, hKp.1.1.trans hAd, hle.pad.trans hPd, hInv2,
      fun X => ?_, Nat.le_refl _, ?_, ?_, Equiv.Whole.RelF6.ActsF6.resume hAc0 hfb.2.1 hFK, ?_, ?_, ?_⟩,
      hKp.2 hos⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · have hE' := Equiv.Whole.RelF3.envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
          (EnvRel.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact hRt2
    · -- `LocalsInLogG` from (c); `MemInLogG` after the resume as at F5 (`HeapRetLog4`'s `RetMemInLogG`)
      intro x2 hx2; cases hx2
      refine ⟨hLG2, ?_⟩
      have hKV := hKV2.1.2.1 v st2 hterm
      have hgl2 : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals st2 := by
        cases id <;> rfl
      intro a mb aid0 hr h0 aid ha
      have hr' : read_byte_raw_mem st2.1.state_memory_stack.Memory_stack_memory a =
          some (mb, some aid0) := by
        have hm2 : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).1 = (retSt st st2 fm).1 := by
          cases id <;> rfl
        rw [hm2] at hr
        simp only [retSt] at hr
        rw [Equiv.Bridge.read_free_frame_memory] at hr
        split at hr
        · cases hr
        · exact hr
      simp only [GlueF4.logG, GlueF4.globalLogE, hgl2] at h0 ⊢
      exact hKV a mb aid0 hr' h0 aid ha
    · -- `ConstGlobals` after the resume: `HeapRetLog4`'s `RetConstGlobals`
      have hCG2 := hKV2.1.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2
    · -- the oracle after the resume: `RetK6`'s `OracleFrom6` at `y`, whose `ret` reads nothing
      have hRqy : Rq6 ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ = [] := by
        have hm : Equiv.Whole.GlueF4.headMalloc
            ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ = none := by
          unfold Equiv.Whole.GlueF4.headMalloc; simp only; rw [hcy0]
        unfold Rq6; simp only; rw [hcy0]; simp [hm]
      refine ⟨?_, ?_⟩
      · -- `UnnamedOk6` after the resume: `RetK6`'s `RetUnnamed6` at `y`'s `ret`
        rintro _ ⟨⟩
        refine RelF6Unnamed.UnnamedOk6.of_genv (hKV2.2.2.2.1 v st2 hterm) ?_
        cases id <;> rfl
      · have h := Equiv.Whole.F6.oracleFrom6_step hKV2.2.1 hS6'
        rwa [hRqy, List.length_nil, Nat.add_zero] at h

end Steps

end Equiv.Whole.CallDefF6
