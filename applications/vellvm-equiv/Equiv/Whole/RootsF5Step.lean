import Equiv.Whole.RelF4Walk
import Equiv.Whole.InF5Facts

/-!
# `RootsF4` across a non-call F5 step

`RelF4Walk.rootsF4_step4` and its `select` case `rootsF4_select4` at `f5frD?`, for
`WalkInstrF5.walk_step5_instr_gen`'s ok case. F4's proofs read `f4frD?` only through
`noDead_of_f4frD` (D-0019: no block mentions a dead local), here `InF5Facts.noDead_of_f5frD`. The
step's `CodeOk4A` premise is unchanged: `InstrF5.CodeSim5A`'s ok alternative is `CodeOk4A` plus the
counter equation.

Rule 6 is in section `Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Equiv.Whole.RelF4 Equiv.Whole.GlueF1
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

set_option autoImplicit false

namespace Equiv.Whole.RootsF5Step

/-- `InstrF2.eqb_one'` (private there): Vellvm's `i1` test is LLVM2Lean's. -/
private theorem eqb_one5 (c : Vellvm.Numeric.Integers.bit_int 1) :
    Z.eqb (Vellvm.Numeric.Integers.unsigned 1 c) 1 = decide (Equiv.Bridge.Int.toBV 1 c = 1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega


/-- **`RelF4.rootsF4_select4` at F5** (`hD : f5frD?`; otherwise F4's statement word for word).
F4's docstring: **A `select` of two roots binds a root value**: the `select` case of
`rootsF4_step4`. A `select` whose arms are two root locals
`a`, `b0` binds its result to a root value. The condition is related at `i1` (`ValRel`): an integer
picks the same arm on both sides (`eqb_one5`), so LLVM2Lean's new slot is that arm's slot value
(`env_read_of_instsB_nil`), Vellvm's new local is that arm's local (the step's run is deterministic,
`MemInvInitF4.TauTo_ret_det`), and `RootsF4`'s values of `a`/`b0` (`hRt`) transfer; a poison
condition gives LLVM2Lean poison, no pointer with provenance. -/
theorem rootsF5_select5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    {μ : MemMap} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    {x a b0 : local_id} {fm : List fast_math} {cnd : dtyp × exp dtyp} {t1 t2 : dtyp}
    (hid : id = IId x)
    (hsel : ins = INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b0))))
    (ha : a ∈ Equiv.Corr.mallocRootsD d) (hb0 : b0 ∈ Equiv.Corr.mallocRootsD d) :
    ∀ v q, lvF4 l' x = some v → ρ'[(sc0 ++ Equiv.Corr.codeSlots pre).length]? = some (.ptr (.val q)) →
      Equiv.Ops.HeapSite.RootVal μ' s' v q := by
  letI : Who := Who.main
  subst hid hsel
  intro v pq hv hq
  have hH0 := hH
  obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH0
  obtain ⟨d', w', hd', hw', hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
  rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
  have hok0 := hok
  obtain ⟨hle, hE', -, -, -, -, hK, -, hLF, hrunV, hrunL', -⟩ := hok0
  have hNd := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hNd' : (((sc0 ++ codeSlots pre) ++ [some x]).filterMap _root_.id).Nodup := by
    rw [hcodeV] at hNd
    have e : sc0 ++ codeSlots (pre ++ ((IId x, INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
        (t2, EXP_Ident (ID_Local b0)))), md) :: c) =
        ((sc0 ++ codeSlots pre) ++ [some x]) ++ codeSlots c := by simp [codeSlots, slotOf]
    rw [e, List.filterMap_append] at hNd
    exact (List.nodup_append.1 hNd).1
  have hNd0 : ((sc0 ++ codeSlots pre).filterMap _root_.id).Nodup := by
    rw [List.filterMap_append] at hNd'; exact (List.nodup_append.1 hNd').1
  have hxn : ∀ (y : local_id) (lvl : Nat), (sc0 ++ codeSlots pre)[lvl]? = some (some y) → y ≠ x := by
    intro y lvl h hyx; subst hyx
    rw [List.filterMap_append] at hNd'
    exact (List.nodup_append.1 hNd').2.2 y
      (List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h, rfl⟩) y (by simp) rfl
  have hkeep : ∀ (y : local_id) (lvl : Nat), (sc0 ++ codeSlots pre)[lvl]? = some (some y) →
      Maps.lookup y l' = Maps.lookup y (locals st) := by
    intro y lvl h
    refine hK.1 y ?_
    simp only [codeSlots, slotOf, List.map_cons, List.map_nil, List.mem_singleton, Option.some.injEq]
    exact hxn y lvl h
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | op hx => cases hx
  have hprobe : ∀ k w0, ρ'[k]? = some w0 → ∃ v0, (ρ.push v0)[k]? = some w0 :=
    fun k w0 hk => env_old_of_instsB_eq hcI hb hrunL' hk
  have hsz : ρ'.size = (sc0 ++ codeSlots pre).length + 1 := by
    rw [← hE'.1]; simp [codeSlots, maskSc]; omega
  have hle_sz : (sc0 ++ codeSlots pre).length ≤ ρ.size := by
    obtain ⟨v0, hv0⟩ := hprobe _ _ (Array.getElem?_eq_getElem (xs := ρ')
      (i := (sc0 ++ codeSlots pre).length) (by omega))
    rw [Array.getElem?_push] at hv0
    split at hv0
    · omega
    · refine Classical.byContradiction fun hc => ?_
      rw [Array.getElem?_eq_none (by omega)] at hv0; cases hv0
  have hold : ∀ (k : Nat) (w0 : Val), k < (sc0 ++ codeSlots pre).length → ρ'[k]? = some w0 → ρ[k]? = some w0 := by
    intro k w0 hk h
    obtain ⟨v0, hv0⟩ := hprobe _ _ h
    rw [Array.getElem?_push] at hv0
    split at hv0
    · omega
    · exact hv0
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y
      (INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b0)))) = false := by
    intro y hy
    have h0 := Equiv.Whole.InF5Facts.noDead_of_f5frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hE := hE'.2.2
  cases hI with
  | op hx =>
    have hx0 := hx
    cases hx with
    | @select dc dt cx e1 e2 ct t c' a' b' htc ht hc h1 h2 =>
      cases h1 with
      | const hca => cases hca
      | @loc _ la hsa =>
      cases h2 with
      | const hcb => cases hcb
      | @loc _ lb' hsb =>
      have hw := WalkSideF3.wf_walk3 hC hH.1 hb hins
      obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
      -- the result is a pointer: `t = ptr 0`, so the condition is `i1`
      have hslot : (maskSc (Corr.deadF4 q d) (sc0 ++ codeSlots pre) ++
          codeSlots [((IId x, INSTR_Op (OP_Select [] (dc, cx) (t1, EXP_Ident (ID_Local a))
            (t1, EXP_Ident (ID_Local b0)))), md)])[(sc0 ++ codeSlots pre).length]? = some (some x) := by
        rw [List.getElem?_append_right (by simp)]; simp [codeSlots, slotOf]
      obtain ⟨dvx, wx, tx, hlx, hρx, hΓx, dtx, htx, hvx⟩ := hE _ _ hslot
      rw [hq] at hρx; cases hρx
      obtain rfl := valRel_ptr_val_ty hvx
      have hΓsz : (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray).size =
          (sc0 ++ codeSlots pre).length := by
        have h1 := hE'.2.1; have h2 := hE'.1
        simp [codeSlots, maskSc] at h1 h2 ⊢; omega
      rw [Array.getElem?_append_right (by omega), hΓsz, Nat.sub_self] at hΓx
      simp [Inst.resultTy] at hΓx
      subst hΓx
      cases htx
      have hct : ct = .int 1 := by
        simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq, LLVM2Lean.IR.Ty.boolLike] at hshape
        split at hshape
        · rename_i h; exact h.2.elim id id
        · cases hshape
      subst hct
      obtain rfl : dc = .DTYPE_Base (.DTYPE_I 1) := TyRel.inj htc (TyRel.int 1)
      have hnd : ∀ y, Equiv.Corr.mentionsD y (OP_Select [] (DTYPE_Base (DTYPE_I 1), cx)
          (t1, EXP_Ident (ID_Local a)) (t1, EXP_Ident (ID_Local b0))) = true →
          y ∉ Equiv.Corr.deadF4 q d := by
        intro y hm hy
        have := hnm y hy
        simp only [Equiv.Corr.instrMentionsD] at this
        rw [this] at hm; cases hm
      -- an old slot of a live local: its values on both sides before the step
      have hEo : ∀ (lvl : Nat) (y : local_id), (sc0 ++ codeSlots pre)[lvl]? = some (some y) →
          y ∉ Equiv.Corr.deadF4 q d → ∃ (dv : dvalue) (w0 : Val) (t0 : Ty),
            Maps.lookup y (locals st) = some dv ∧ ρ[lvl]? = some w0 ∧
            (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)[lvl]? = some t0 ∧
            ∃ dt0, TyRel dt0 t0 ∧ ValRel μ'.ι dt0 dv w0 := by
        intro lvl y hy hnd'
        have hlt : lvl < (sc0 ++ codeSlots pre).length := by
          rcases Nat.lt_or_ge lvl (sc0 ++ codeSlots pre).length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hy; cases hy
        have hm : (maskSc (Corr.deadF4 q d) (sc0 ++ codeSlots pre) ++
            codeSlots [((IId x, INSTR_Op (OP_Select [] (DTYPE_Base (DTYPE_I 1), cx)
              (t1, EXP_Ident (ID_Local a)) (t1, EXP_Ident (ID_Local b0)))), md)])[lvl]? = some (some y) := by
          rw [List.getElem?_append_left (by simpa using hlt)]
          exact maskSc_getElem?_of_not_mem hy hnd'
        obtain ⟨dv, w0, t0, hl0, hρ0, hΓ0, dt0, ht0, hv0⟩ := hE _ _ hm
        rw [Array.getElem?_append_left (by omega)] at hΓ0
        exact ⟨dv, w0, t0, by rw [← hkeep y lvl hy]; exact hl0, hold _ _ hlt hρ0, hΓ0, dt0, ht0, hv0⟩
      -- the condition
      have hcond : ∃ (vc : dvalue) (xc : Val),
          Equiv.Sim.LocalsLive4.atomVal4 (locals st) genv (some (DTYPE_Base (DTYPE_I 1))) cx = some vc ∧
          (Opd.eval ρ c' : M Val) = pure xc ∧ ValRel μ'.ι (DTYPE_Base (DTYPE_I 1)) vc xc := by
        cases hc with
        | @loc y lc hyc =>
          obtain ⟨dv, w0, t0, hl0, hρ0, hΓ0, dt0, ht0, hv0⟩ :=
            hEo lc y hyc (hnd y (by simp [Equiv.Corr.mentionsD]))
          have hcc := hops (Opd.loc lc, .int 1) (by simp [LLVM2Lean.IR.Inst.opdTys])
          simp only [LLVM2Lean.IR.Opd.check, hΓ0] at hcc
          have htt : t0 = .int 1 := by
            have hc' : t0 = .int 1 ∧ (Ty.int 1).sized = true := by simpa [LLVM2Lean.IR.req] using hcc
            exact hc'.1
          subst htt
          obtain rfl := TyRel.inj ht0 (TyRel.int 1)
          exact ⟨dv, w0, by simp [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
            Equiv.Sim.InstrF2.atomVal2, atomVal, hl0], Opd.eval_loc hρ0, hv0⟩
        | const hK0 =>
          have ha2 : Equiv.Corr.atomD2 cx = true := by cases hK0 <;> rfl
          obtain ⟨dv, w0, h1, h2, h3⟩ :=
            Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem) (ι := μ'.ι) (l := locals st) hK0 ha2 rfl
          refine ⟨dv, w0, ?_, by simpa [LLVM2Lean.IR.Opd.eval] using h2, h3⟩
          cases hK0 <;> exact h1
      obtain ⟨vc, xc, hvc, hec, hrc⟩ := hcond
      -- the arms
      obtain ⟨va, xa, ta, hla, hρa, -, -⟩ := hEo la a hsa (hnd a (by simp [Equiv.Corr.mentionsD]))
      obtain ⟨vb, xb, tb, hlb, hρb, -, -⟩ := hEo lb' b0 hsb (hnd b0 (by simp [Equiv.Corr.mentionsD]))
      -- LLVM2Lean: the step pushes the select's value
      have hL : ∀ w0 : Val, Val.select (m := Except Outcome) .ptr xc xa xb = .ok w0 →
          w0 = .ptr (.val pq) := by
        intro w0 hsel
        obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hx0 {} cl.f cl.fn lb ρ
        have hstep : ∀ (call : CallTarget → M LLVM2Lean.IR.Ret) (t : Term),
            (blockStep (instsB {} m call cl.f cl.fn lb t (ρ.push w0) [])).run o s =
              (blockStep (instsB {} m call cl.f cl.fn lb t ρ' [])).run o s' := by
          intro call t
          rw [← hrunL' call t []]
          simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
          simp only [LLVM2Lean.IR.Inst.exec, hec, Opd.eval_loc hρa, Opd.eval_loc hρb, pure_bind]
          rw [Equiv.Ops.select_MG_all, hsel]; simp
        have h1 : ∀ {k : Nat} {w : Val}, ρ'[k]? = some w → (ρ.push w0)[k]? = some w :=
          fun hk => env_read_of_instsB_nil (fun _ => ub "") hb (fun t => (hstep _ t)) hk
        have hρsz : ρ.size = (sc0 ++ codeSlots pre).length := by
          have h2 := env_read_of_instsB_nil (fun _ => ub "") hb (fun t => (hstep _ t).symm)
            (k := ρ.size) (w := w0) (by simp)
          have : ρ.size < ρ'.size := by
            rcases Nat.lt_or_ge ρ.size ρ'.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at h2; cases h2
          omega
        have := h1 hq
        rw [Array.getElem?_push] at this; simp only [hρsz, ↓reduceIte] at this
        exact (Option.some.inj this)
      -- Vellvm: the step writes the select's value
      have hV : ∀ vr, Vellvm.Semantics.Operations.Select.eval_select vc t1 va vb = .raise_ret vr →
          Map.lookup x l' = some vr := by
        intro vr hvr
        let st1 : FusedS := (st.1, (st.2.1, genv))
        have h1 := hrunV (VRunner (mcfg_ctx F) Unit) none Ret st1 rfl rfl rfl
        have h2 : TauTo ((VRunner (mcfg_ctx F) Unit).run
            (ITree.bind (denote_code [((IId x, INSTR_Op (OP_Select [] (DTYPE_Base (DTYPE_I 1), cx)
              (t1, EXP_Ident (ID_Local a)) (t1, EXP_Ident (ID_Local b0)))), md)] none) Ret) st1)
            ((VRunner (mcfg_ctx F) Unit).run (Ret ()) (withLocals st1 (Maps.add x vr (locals st1)))) := by
          rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind, Equiv.Sim.VInstr.denote_exp'_select, bind_bind]
          refine (Equiv.Sim.InstrF4Mem.VRun_atom4 _ _ cx _ st1 vc hvc).trans ?_
          rw [bind_bind]
          refine (Equiv.Sim.InstrF4Mem.VRun_atom4 _ _ _ _ st1 va (by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, Sim.InstrF3.atomVal3, Sim.InstrF2.atomVal2, Sim.VInstr.atomVal, st1]; exact hla)).trans ?_
          rw [bind_bind]
          refine (Equiv.Sim.InstrF4Mem.VRun_atom4 _ _ _ _ st1 vb (by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, Sim.InstrF3.atomVal3, Sim.InstrF2.atomVal2, Sim.VInstr.atomVal, st1]; exact hlb)).trans ?_
          rw [hvr, VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
          refine ((VRunner (mcfg_ctx F) Unit).write _ _ _ st1).trans (.of_eq ?_)
          simp only [bind_ret_l, denote_code_nil]
        simp only [VRunner, VRun_ret] at h1 h2
        have e := Equiv.Ops.MemInvInitF4.TauTo_ret_det h1 h2
        have e2 := congrArg (fun p => locals p.1) e
        simp only [locals_withLocals] at e2
        rw [e2]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
      -- the chosen arm is a root, with the same values on both sides
      have hroot : ∀ (y : local_id) (ly : Nat), y ∈ Equiv.Corr.mallocRootsD d →
          (sc0 ++ codeSlots pre)[ly]? = some (some y) → ∀ vy xy,
          Map.lookup y (locals st) = some vy → ρ[ly]? = some xy →
          Map.lookup x l' = some vy → xy = .ptr (.val pq) → Equiv.Ops.HeapSite.RootVal μ' s' v pq := by
        intro y ly hy hsy vy xy hly hρy hlx' hxy
        have hv0 : lvF4 (locals st) y = some v := by
          have : lvF4 l' x = lvF4 (locals st) y := by simp only [lvF4, hlx', hly]
          rw [← this]; exact hv
        have hq0 : llF4 (sc0 ++ codeSlots pre) ρ y = some pq := by
          simp only [llF4, idxOf?_of_slot hNd0 hsy, hρy, hxy]
        obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk, hkind⟩, hy'⟩⟩ := hRt y hy v pq hv0 hq0
        exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k, hK.2.1 _ _ hk, hkind⟩, by rw [hLF.2.2.1]; exact hy'⟩⟩
      cases hrc with
      | int _ bc =>
        have hsV : Vellvm.Semantics.Operations.Select.eval_select (.DVALUE_Base (.DVALUE_I 1 bc)) t1 va vb =
            (if Z.eqb (Vellvm.Numeric.Integers.unsigned 1 bc) 1 = true then pure va else pure vb :
              Vellvm.Semantics.EOU.EOU dvalue) := rfl
        have hsL : Val.select (m := Except Outcome) .ptr (.int 1 (.val (Equiv.Bridge.Int.toBV 1 bc))) xa xb =
            pure (if Equiv.Bridge.Int.toBV 1 bc = 1 then xa else xb) := rfl
        rw [eqb_one5] at hsV
        by_cases hc1 : Equiv.Bridge.Int.toBV 1 bc = 1
        · simp only [hc1, decide_true, ite_true] at hsV
          rw [show (if Equiv.Bridge.Int.toBV 1 bc = 1 then xa else xb) = xa by simp [hc1]] at hsL
          exact hroot a la ha hsa va xa hla hρa (hV va hsV) (hL xa hsL)
        · simp only [hc1, decide_false, ite_false, Bool.false_eq_true] at hsV
          rw [show (if Equiv.Bridge.Int.toBV 1 bc = 1 then xa else xb) = xb by rw [ite_eq_right_iff]; intro h; exact absurd h hc1] at hsL
          exact hroot b0 lb' hb0 hsb vb xb hlb hρb (hV vb hsV) (hL xb hsL)
      | poison _ t' htp =>
        simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htp; subst htp
        have := hL (Val.poisonOf .ptr) rfl
        simp [Val.poisonOf, Val.fill] at this

/-- **`RelF4.rootsF4_step4` at F5** (`hD : f5frD?`; otherwise F4's statement word for word).
F4's docstring: **`RootsF4` across a non-call step** (its `select` case is
`rootsF4_select4`): a non-call F4 step keeps
`RootsF4` at the unmasked scope extended by the step's slot (the
per-instruction preservation belongs to the walk). A `malloc` root's new slot binds by
`HeapRoots.rootsInv_bind_root`, a copy of a root by `rootsInv_copy`, any other result by
`rootsInv_bind_other`/`rootsInv_bind_none`, and the step's memory change by `RootsInv.mono`.
`hC`/`hD`/`hH`/`hb`/`hvb`/`hsc`/`hcodeV`/`hins`/`hI`/`hnc` tie
the instruction and the scope to `d`, so an arbitrary instruction cannot overwrite a root local; it is
local to `walk_ok4`. -/
theorem rootsF5_step5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    {μ : MemMap} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    RootsF4 μ' d (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) l' ρ' s' := by
  letI : Who := Who.main
  have hH0 := hH
  obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH0
  obtain ⟨d', w', hd', hw', hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
  rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
  have hok0 := hok
  obtain ⟨hle, hE', -, -, -, -, hK, -, hLF, -, hrunL', -⟩ := hok0
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | call => exact absurd rfl (hnc _ _ _ _ _)
    | op hx => cases hx
  have hNd := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hsc' : sc0 ++ codeSlots (pre ++ [((id, ins), md)]) =
      (sc0 ++ codeSlots pre) ++ [slotOf id] := by
    simp [codeSlots]
  have hNd' : (((sc0 ++ codeSlots pre) ++ [slotOf id]).filterMap _root_.id).Nodup := by
    rw [hcodeV] at hNd
    have e : sc0 ++ codeSlots (pre ++ ((id, ins), md) :: c) =
        ((sc0 ++ codeSlots pre) ++ [slotOf id]) ++ codeSlots c := by simp [codeSlots]
    rw [e, List.filterMap_append] at hNd
    exact (List.nodup_append.1 hNd).1
  have hNd0 : ((sc0 ++ codeSlots pre).filterMap _root_.id).Nodup := by
    rw [List.filterMap_append] at hNd'; exact (List.nodup_append.1 hNd').1
  have hsz : ρ'.size = (sc0 ++ codeSlots pre).length + 1 := by
    rw [← hE'.1]; simp [codeSlots]; omega
  have hprobe : ∀ k w0, ρ'[k]? = some w0 → ∃ v0, (ρ.push v0)[k]? = some w0 :=
    fun k w0 hk => env_old_of_instsB_eq hcI hb hrunL' hk
  have hle_sz : (sc0 ++ codeSlots pre).length ≤ ρ.size := by
    obtain ⟨v0, hv0⟩ := hprobe _ _ (Array.getElem?_eq_getElem (xs := ρ')
      (i := (sc0 ++ codeSlots pre).length) (by omega))
    rw [Array.getElem?_push] at hv0
    split at hv0
    · omega
    · refine Classical.byContradiction fun hc => ?_
      rw [Array.getElem?_eq_none (by omega)] at hv0; cases hv0
  rw [hsc']
  intro x hx v pq hv hq
  simp only [llF4] at hq
  cases hi : ((sc0 ++ codeSlots pre) ++ [slotOf id]).idxOf? (some x) with
  | none => rw [hi] at hq; cases hq
  | some n =>
    rw [hi] at hq
    have hsl := slot_of_idxOf? hi
    dsimp only at hq
    cases hρn : ρ'[n]? with
    | none => rw [hρn] at hq; cases hq
    | some wv =>
      rw [hρn] at hq
      by_cases hlt : n < (sc0 ++ codeSlots pre).length
      · rw [List.getElem?_append_left hlt] at hsl
        have hold : ρ[n]? = some wv := by
          obtain ⟨v0, hv0⟩ := hprobe _ _ hρn
          rwa [Array.getElem?_push, if_neg (by omega)] at hv0
        have hxs : some x ∉ codeSlots [((id, ins), md)] := by
          intro hm
          simp only [codeSlots, List.map_cons, List.map_nil, List.mem_singleton] at hm
          rw [List.filterMap_append] at hNd'
          exact (List.nodup_append.1 hNd').2.2 x
            (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hsl, rfl⟩) x
            (List.mem_filterMap.2 ⟨some x, by simp [hm], rfl⟩) rfl
        have hlk := hK.1 x hxs
        have hv0 : lvF4 (locals st) x = some v := by simpa only [lvF4, hlk] using hv
        have hq0 : llF4 (sc0 ++ codeSlots pre) ρ x = some pq := by
          simp only [llF4, idxOf?_of_slot hNd0 hsl, hold]; exact hq
        obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk, hkind⟩, hy⟩⟩ := hRt x hx v pq hv0 hq0
        exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k, hK.2.1 _ _ hk, hkind⟩, by rw [hLF.2.2.1]; exact hy⟩⟩
      · have hn : n = (sc0 ++ codeSlots pre).length := by
          rcases Nat.lt_or_ge n ((sc0 ++ codeSlots pre).length + 1) with h | h
          · omega
          · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton] at h ⊢; omega)] at hsl; cases hsl
        subst hn
        rw [List.getElem?_append_right (Nat.le_refl _)] at hsl
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hsl
        have hid : id = IId x := by
          cases id with
          | IId y => simp only [slotOf, Option.some.injEq] at hsl; rw [hsl]
          | IVoid _ => simp [slotOf] at hsl
        have hvbm := (Equiv.Whole.Scope.vblockOf_mem hvb).1
        have hem : ((id, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
        have hwv : wv = .ptr (.val pq) := by
          split at hq
          · rename_i q' heq
            cases hq; cases heq; rfl
          · cases hq
        rcases rootCode_cases hR hvbm hem hsl hx with ⟨dt, fv, args, anns, obs, he⟩ |
          ⟨fm, cnd, t1, a, t2, b0, he, ha, hb0⟩
        · exact absurd he (hnc dt fv args anns obs)
        · exact rootsF5_select5 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI hnc hRt hok
            hid he ha hb0 v _ hv (hwv ▸ hρn)

namespace Examples

/-! Rule 6. The only premise that differs from F4's is `hD`. It holds on a corpus program that F4
rejects, so the twins are not F4's lemmas restated. The other premises are F4's, whose instances are
`RelF4Walk`'s. -/

/-- **Instance (`hD`)**: `fadd_double.ll` is in F5 at `fr := false` (`InF5D = f5frD? false`). -/
example : Equiv.Corr.f5frD? false Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleV = true :=
  Equiv.Corr.FragmentF5Examples.inF5D_fadd_double

/-- **Mutation (F4)**: the same program is outside `InF4D`, so `rootsF4_step4`'s `hD` fails on it. -/
example : ¬ Equiv.Corr.InF4D Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleV :=
  Equiv.Corr.FragmentF5Examples.not_inF4D_fadd_double

end Examples

end Equiv.Whole.RootsF5Step
