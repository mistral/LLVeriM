import Equiv.Whole.PtrOpWildF6

import Equiv.Whole.LogClosedAt
/-!
# The `ptrtoint` arm of `PtrOpSimNIW6` at `wild := true`

G6 (`PtrOpI2PF6.PtrOpSimNIW6`) splits by head: this file proves the
`ptrtoint` arm; the `icmp ptr` arm and the assembly case-split on `isPtrToInt`.

| name | kind | content |
|------|------|---------|
| `isPtrToInt` | `def` | the head is `INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) _ _ _)` (shape of `PtrOpStepF6.isI2P`) |
| `ptrtointSimW6` | theorem | `CodeStep6 … true` at `cls6 = ptrOp ∧ isPtrToInt = true`, under `ptrOpSimNI6`'s premises |

The proof is `PtrOpStepF6.ptrOpSimNI6`'s `Ptrtoint` arm with the three `wild := true` helpers of
`PtrOpWildF6`: `localsLive6_of_liveF6W` for `GepFactsF6.localsLive6_of_liveF6`, `ptrtoint_step6W`
(no `NoNoprov ρ` operand premise) for `ptrtoint_step6`, and `intRes_sim6W` for `intRes_sim6`.
A `noprov` operand (wildcard pointer, reachable at `true` after an `inttoptr`) needs nothing new:
`ptrtoint_exec`/`PtrIntAgree.ptrtoint_agree` already cover `PtrRel.noprovNil`/`noprovWild`. The
other heads (`icmp`, the other conversions, `call`/`alloca`/`load`/`store`) are refuted by the
predicate.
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
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PtrOpPtrToIntW6

/-- **A `ptrtoint` head** (G6's `ptrtoint` arm; `PtrOpI2PF6.PtrOpSimNIW6`'s assembly splits on it). -/
def isPtrToInt : instr dtyp → Bool
  | INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) _ _ _) => true
  | _ => false

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The per-instruction simulation of a `ptrtoint` on full F6** (`wild := true`): `ptrOpSimNI6`'s
`Ptrtoint` arm with the `PtrOpWildF6` helpers.
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface). -/
theorem ptrtointSimW6_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isPtrToInt i.1.2 = true) true Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hPI
  obtain ⟨hP, hnI⟩ := hPI
  cases hI with
  | op hX =>
    rename_i x0 e0
    cases hX with
    | icmp hty hO₁ hO₂ => simp [isPtrToInt] at hnI
    | cast hconv hts htd hO =>
      rename_i conv dt dt' e0' cop fl src dst a
      obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
      cases conv with
      | CONV_Pure c => simp [cls6] at hP
      | CONV_Bitcast => simp [Equiv.Corr.convTr] at hconv
      | CONV_Impure c =>
      cases c with
      | Inttoptr => simp [isPtrToInt] at hnI
      | Ptrtoaddr => simp [Equiv.Corr.convTr] at hconv
      | Addrspacecast => simp [Equiv.Corr.convTr] at hconv
      | Ptrtoint =>
      simp only [Equiv.Corr.convTr, Option.some.injEq, Prod.mk.injEq] at hconv
      obtain ⟨rfl, rfl⟩ := hconv
      obtain ⟨rfl, ⟨sz, rfl⟩, ha⟩ := (ptrOp_facts6 hp hdm hbm him).1 _ _ _ rfl
      cases hts; cases htd
      have hRq : Equiv.Whole.F6.Rq6 x = [] := by
        simp [Equiv.Whole.F6.Rq6, Equiv.Whole.F6.opReqs, hcode]
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
      have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
          Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_Conversion (.CONV_Impure .Ptrtoint)
            (DTYPE_Base DTYPE_Pointer) e0' (DTYPE_Base (DTYPE_I sz)))) = false := by
        intro y hy
        have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
        simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
        have := h0.1.2 _ him
        simpa using this
      have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
        (Equiv.Corr.InstRel.op (x := x0) (md := md)
          (Equiv.Corr.ExpInstRel.cast (conv := .CONV_Impure .Ptrtoint) (fl := {}) rfl
            Equiv.Bridge.TyRel.ptr (Equiv.Bridge.TyRel.int sz) hO))
      cases hIm with
      | op hX' =>
      cases hX' with
      | cast _ _ _ hO' =>
      subst hst
      letI : Who := Who.main
      have hX' := Equiv.Corr.ExpInstRel.cast (conv := .CONV_Impure .Ptrtoint) (fl := {}) rfl
        Equiv.Bridge.TyRel.ptr (Equiv.Bridge.TyRel.int sz) hO'
      -- premises (module docstring's table): `MemF6.glue` for `GlueInvF6`,
      -- `CodeStep6`'s `hUO` for `hun`; `NotArgvVal` from the premise `hAS`
      have hgl : Equiv.Whole.GlueF6NullBlk.GlueInvF6 μ s.mem := hMF.glue
      have hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x :=
        Equiv.Whole.AALogClosed.logClosedAt_of hcode
          (fun y hy => Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him)
          hLG hMIL
      have hna : ∀ v, Equiv.Sim.OpdF5.atomVal5 (locals x.st) genv (some (DTYPE_Base DTYPE_Pointer)) e0' = some v →
          Equiv.Sim.InstrF6Ptr.NotExemptVal E v := fun v hv =>
        Equiv.Whole.AARelocSink.exemptHeadOpd_ptrtoint hAS hR hLC hcode v (by rw [hFV.2.1]; exact hv)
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
      have hr' : ∀ v, Equiv.Sim.OpdF5.atomVal5 (locals x.st) genv (some (DTYPE_Base DTYPE_Pointer)) e0' = some v →
          sz.toNat ≤ 64 ∨ ∀ pp, v = DVALUE_Base (DVALUE_Pointer pp) → Equiv.Bridge.InRange64 pp :=
        fun v hv => hr F x hR _ _ _ _ _ _ v hcode (evalTo_atom5' (by rw [hgv]; exact hv))
      obtain ⟨v, vres, hv, hcv, hres⟩ := Equiv.Whole.PtrOpWildF6.ptrtoint_step6W
        o sz {} ({} : SemCfg).fp sl hE.toEnvRel hO' hw hGL (hgo _ ha) hMF hgl.1 hgl.2 hna hr'
      rcases hres with ⟨w', s', hrun, hok, hs2, hM', hG'⟩ | hU
      · refine Equiv.Whole.PtrOpWildF6.intRes_sim6W {} cl.f cl.fn lb o genv hE hx (sz := sz) (Equiv.Bridge.TyRel.int sz) hok hL hfr
          (fun _ _ h => by cases h) hs2 hM' ?_ ?_ ?_
        · intro T O r va kv st h1 h2 h3
          rw [denote_code_cons, bind_bind]
          simp only [denote_code_nil, bind_ret_l]
          have := Equiv.Sim.InstrF6Ptr.VRun_instr_ptrtoint r x0 _ _ e0' md va (fun _ => kv ()) st v vres
            (by rw [h2, h3]; exact hv) hcv
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append, LLVM2Lean.IR.instsB, hstI, LLVM2Lean.IR.execK,
            FVM.blockStep_lift_bind]
          exact LLVM2Lean.IR.run_bind_ret hrun
        · exact stepSide6_intRes hC hH hb hvb hsc hcodeV hE.toEnvRel hRt hok hs2
      · exact absurd (badUnnamed_ptrtoint (F := F) hcode hun
          (by rw [hgv]; exact hv) hU) (hrun.noUnnamed F x hR)
    | _ => simp_all [cls6]
  | call _ => simp [cls6] at hP
  | alloca => simp [cls6] at hP
  | load => simp [cls6] at hP
  | store => simp [cls6] at hP

/-- **The per-instruction simulation of a `ptrtoint` on full F6** (`wild := true`): `ptrOpSimNI6`'s
`Ptrtoint` arm with the `PtrOpWildF6` helpers.
The `_hd` arm at `ExemptSealedOpd` (`PtrOpStepF6.exemptHeadOpd_of_exemptSealed`). -/
theorem ptrtointSimW6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : ExemptSealedOpd E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isPtrToInt i.1.2 = true) true Rq Ad Bx :=
  ptrtointSimW6_hd p ws m F genv o hC hc hp hrun hr hRqN (Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed hAS)

/-- **`ptrtointSimW6` at `Rq6`** (`ptrtointSimW6_rq` at `F6.rqStd_rq6`). -/
theorem ptrtointSimW6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isPtrToInt i.1.2 = true) true :=
  ptrtointSimW6_rq p ws m F genv o hC hc hp hrun hr Equiv.Whole.F6.rqStd_rq6 hAS

end

/-! ## Rule 6: the head predicate -/

section Rule6

/-- A `ptrtoint` head satisfies `isPtrToInt`. -/
example (t t' : dtyp) (e : exp dtyp) :
    isPtrToInt (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e t')) = true := rfl

/-- An `inttoptr` head (G1's arm) does not. -/
example (t t' : dtyp) (e : exp dtyp) :
    isPtrToInt (INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) t e t')) = false := rfl

/-- A pointer `icmp` head (the other `PtrOpSimNIW6` arm) does not. -/
example (ss : Bool) (c : icmp) (e₁ e₂ : exp dtyp) :
    isPtrToInt (INSTR_Op (OP_ICmp ss c (DTYPE_Base DTYPE_Pointer) e₁ e₂)) = false := rfl

end Rule6

end Equiv.Whole.PtrOpPtrToIntW6
