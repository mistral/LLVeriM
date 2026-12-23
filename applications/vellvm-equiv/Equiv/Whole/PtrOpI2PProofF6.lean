import Equiv.Whole.PtrOpI2PF6
import Equiv.Whole.PtrOpPtrToIntW6

import Equiv.Whole.LogClosedAt
/-!
# `PtrOpSimNIW6` (G6) proved

`PtrOpI2PF6.PtrOpSimNIW6` is the address operations other than `inttoptr` at `wild := true`. It
splits on the head:

| name | kind | content |
|------|------|---------|
| `icmpSimW6` | theorem | `CodeStep6 … true` at `cls6 = ptrOp ∧ isI2P = false ∧ isPtrToInt = false`: the `icmp ptr` arm (the other conversions are refuted by the predicate or by `convTr`) |
| `ptrOpSimNIW6` | theorem | `PtrOpSimNIW6`, from `icmpSimW6` and `PtrOpPtrToIntW6.ptrtointSimW6`, split on `isPtrToInt` |

`icmpSimW6` is `PtrOpStepF6.ptrOpSimNI6`'s `icmp` arm with the `PtrOpWildF6` helpers:
`localsLive6_of_liveF6W` for `GepFactsF6.localsLive6_of_liveF6`, `icmpPtr_step6W` (no `NoNoprov ρ`
premise: `icmpPtr_exec` already relates a `noprov` operand through `PtrRel.noprovNil`/`noprovWild`)
for `icmpPtr_step6`, and `intRes_sim6W` for `intRes_sim6`. Both arms take `ptrOpSimNI6`'s premises.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith CorrP FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt EvalTo)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 RunHypF6 UnnamedAid)
open Equiv.Whole.WalkStepF6 (PtrOpStep6 cls6)
open Equiv.Whole.PtrOpStepF6
open Equiv.Whole.GlueF6Step (UnnamedOk6)
open Equiv.Whole.PtrOpPtrToIntW6 (isPtrToInt ptrtointSimW6 ptrtointSimW6_rq ptrtointSimW6_hd)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PtrOpI2PProofF6

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The `icmp ptr` arm of `PtrOpSimNIW6`** (`wild := true`): `ptrOpSimNI6`'s `icmp` arm with the
`PtrOpWildF6` helpers. A pointer operand may be a `noprov` value (an earlier `inttoptr` result).
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface). `icmp e, e` needs no `NotExemptVal`
(`PtrOpWildF6.icmpPtr_step6W_hd`). -/
theorem icmpSimW6_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false ∧ isPtrToInt i.1.2 = false) true Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hPI
  obtain ⟨hP, hnI, hnP⟩ := hPI
  cases hI with
  | op hX =>
    rename_i x0 e0
    cases hX with
    | icmp hty hO₁ hO₂ =>
      rename_i ss cmp dt e₁ e₂ t a b'
      have hdt : dt = DTYPE_Base DTYPE_Pointer := by
        cases dt <;> simp [cls6] at hP
        rename_i bt; cases bt <;> simp [cls6] at hP; rfl
      subst hdt
      cases hty
      obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
      have hRq : Equiv.Whole.F6.Rq6 x = [] := by
        simp [Equiv.Whole.F6.Rq6, Equiv.Whole.F6.opReqs, hcode]
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
      have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
          Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_ICmp ss cmp (DTYPE_Base DTYPE_Pointer) e₁ e₂)) = false := by
        intro y hy
        have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
        simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
        have := h0.1.2 _ him
        simpa using this
      have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
        (Equiv.Corr.InstRel.op (x := x0) (md := md) (Equiv.Corr.ExpInstRel.icmp (ss := ss) (cmp := cmp) .ptr hO₁ hO₂))
      cases hIm with
      | op hX' =>
      cases hX' with
      | icmp _ hO₁' hO₂' =>
      subst hst
      letI : Who := Who.main
      have hX' := Equiv.Corr.ExpInstRel.icmp (ss := ss) (cmp := cmp) Equiv.Bridge.TyRel.ptr hO₁' hO₂'
      -- premises (module docstring's table): `MemF6.glue` for `GlueInvF6`,
      -- `CodeStep6`'s `hUO` for `hun`; `NotArgvVal` from the premise `hAS`
      have hgl : Equiv.Whole.GlueF6NullBlk.GlueInvF6 μ s.mem := hMF.glue
      have hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x :=
        Equiv.Whole.AALogClosed.logClosedAt_of hcode
          (fun y hy => Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him)
          hLG hMIL
      have hna : e₁ ≠ e₂ → ∀ e v, Equiv.Sim.OpdF5.atomVal5 (locals x.st) genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
          e ∈ [e₁, e₂] → Equiv.Sim.InstrF6Ptr.NotExemptVal E v := fun hab e v hv he =>
        Equiv.Whole.AARelocSink.exemptHeadOpd_icmp hAS hR hLC hcode hab e v (by rw [hFV.2.1]; exact hv) he
      have hun : UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem := hUO
      have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
      have hNd : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
          [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
        refine hN0.sublist ?_
        rw [List.filterMap_append, List.filterMap_append]
        exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
      have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
        rw [List.filterMap_append] at hNd
        intro hm
        exact (List.nodup_append.1 hNd).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
      have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
      have hfr : s.mem.frames ≠ [] := by
        obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
      have hL := Equiv.Whole.PtrOpWildF6.localsLive6_of_liveF6W hinv.1
      obtain ⟨ha₁, ha₂⟩ := (ptrOp_facts6 hp hdm hbm him).2 ss cmp e₁ e₂ rfl
      have hgo : ∀ e, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true →
          Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
        intro e he
        cases e
        case EXP_Ident i =>
          cases i
          case ID_Global g =>
            exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using he)
          all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      obtain ⟨sl, hstI⟩ := Equiv.Sim.CodeCall.stepI_op' hX' {} cl.f cl.fn lb ρ
      have hgv : Equiv.Sim.VInstr.globals x.st = genv := hFV.2.1
      obtain ⟨v₁, v₂, vres, hv₁, hv₂, hcv, hres⟩ := Equiv.Whole.PtrOpWildF6.icmpPtr_step6W_hd
        o cmp ss ({} : SemCfg).fp sl hE.toEnvRel hO₁' hO₂'
        hw hGL (hgo _ ha₁) (hgo _ ha₂) hMF hgl.1 hna hgl.2
      rcases hres with ⟨wv, hrun, hok⟩ | hU
      · refine Equiv.Whole.PtrOpWildF6.intRes_sim6W {} cl.f cl.fn lb o genv hE hx (sz := 1) (Equiv.Bridge.TyRel.int 1) hok hL hfr
          (fun _ _ h => by cases h) (.inl rfl) hMF ?_ ?_ ?_
        · intro T O r va kv st h1 h2 h3
          rw [denote_code_cons, bind_bind]
          simp only [denote_code_nil, bind_ret_l]
          have := Equiv.Sim.InstrF6Ptr.VRun_instr_icmp6 r x0 ss cmp _ e₁ e₂ md va (fun _ => kv ()) st v₁ v₂ vres
            (by rw [h2, h3]; exact hv₁) (by rw [h2, h3]; exact hv₂) hcv
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append, LLVM2Lean.IR.instsB, hstI, LLVM2Lean.IR.execK,
            FVM.blockStep_lift_bind]
          exact LLVM2Lean.IR.run_bind_ret hrun
        · exact stepSide6_intRes hC hH hb hvb hsc hcodeV hE.toEnvRel hRt hok (.inl rfl)
      · exact absurd (badUnnamed_icmp (F := F) hcode hun
          (by rw [hgv]; exact hv₁) (by rw [hgv]; exact hv₂) hU) (hrun.noUnnamed F x hR)
    | cast hconv hts htd hO =>
      rename_i conv dt dt' e0' cop fl src dst a
      cases conv with
      | CONV_Pure c => simp [cls6] at hP
      | CONV_Bitcast => simp [Equiv.Corr.convTr] at hconv
      | CONV_Impure c =>
      cases c with
      | Inttoptr => simp [isI2P] at hnI
      | Ptrtoint => simp [isPtrToInt] at hnP
      | Ptrtoaddr => simp [Equiv.Corr.convTr] at hconv
      | Addrspacecast => simp [Equiv.Corr.convTr] at hconv
    | _ => simp_all [cls6]
  | call _ => simp [cls6] at hP
  | alloca => simp [cls6] at hP
  | load => simp [cls6] at hP
  | store => simp [cls6] at hP

/-- **The `icmp ptr` arm of `PtrOpSimNIW6`** (`wild := true`): `ptrOpSimNI6`'s `icmp` arm with the
`PtrOpWildF6` helpers. A pointer operand may be a `noprov` value (an earlier `inttoptr` result).
The `_hd` arm at `ExemptSealedOpd` (`PtrOpStepF6.exemptHeadOpd_of_exemptSealed`). -/
theorem icmpSimW6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : ExemptSealedOpd E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false ∧ isPtrToInt i.1.2 = false) true Rq Ad Bx :=
  icmpSimW6_hd p ws m F genv o hC hc hp hrun hr hRqN (Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed hAS)

/-- **`icmpSimW6` at `Rq6`** (`icmpSimW6_rq` at `F6.rqStd_rq6`). -/
theorem icmpSimW6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false ∧ isPtrToInt i.1.2 = false) true :=
  icmpSimW6_rq p ws m F genv o hC hc hp hrun hr Equiv.Whole.F6.rqStd_rq6 hAS

/-- **G6: `PtrOpSimNIW6` proved** (the address operations other than `inttoptr` at `wild := true`),
by cases on `isPtrToInt`: `ptrtointSimW6` and `icmpSimW6`.
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface). -/
theorem ptrOpSimNIW6_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false) true Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hPI
  cases hq : isPtrToInt ins with
  | true =>
    exact ptrtointSimW6_hd p ws m F genv o hC hc hp hrun hr hRqN hAS hH hS hG hGLog hLib hR hB hb hvb hsc
      hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli
      ⟨hPI.1, hq⟩
  | false =>
    exact icmpSimW6_hd p ws m F genv o hC hc hp hrun hr hRqN hAS hH hS hG hGLog hLib hR hB hb hvb hsc
      hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli
      ⟨hPI.1, hPI.2, hq⟩

/-- **G6: `PtrOpSimNIW6` proved** (the address operations other than `inttoptr` at `wild := true`),
by cases on `isPtrToInt`: `ptrtointSimW6` and `icmpSimW6`.
The `_hd` arm at `ExemptSealedOpd` (`PtrOpStepF6.exemptHeadOpd_of_exemptSealed`). -/
theorem ptrOpSimNIW6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : ExemptSealedOpd E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false) true Rq Ad Bx :=
  ptrOpSimNIW6_hd p ws m F genv o hC hc hp hrun hr hRqN (Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed hAS)

/-- **`ptrOpSimNIW6` at `Rq6`** (`ptrOpSimNIW6_rq` at `F6.rqStd_rq6`). -/
theorem ptrOpSimNIW6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    Equiv.Whole.PtrOpI2PF6.PtrOpSimNIW6 p ws m F genv o :=
  ptrOpSimNIW6_rq p ws m F genv o hC hc hp hrun hr Equiv.Whole.F6.rqStd_rq6 hAS

end

end Equiv.Whole.PtrOpI2PProofF6
