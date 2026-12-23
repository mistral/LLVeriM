import Equiv.Whole.PrefixLockRetSpec
import Equiv.Whole.PrefixLockDefBmap
import Equiv.Whole.UBFreePrefixLockCallRet
import Equiv.Whole.RelInit
import Equiv.Whole.RelF4
import Equiv.Whole.RunHypF3NoMem

/-!
# The callee side conditions at a `Reach4` call head

`callSide_reach4_of` proves
`PrefixLockRetSpec.CallSide` at every `Reach4` position of a program in the setting, from three
named per-position facts, each taken as a premise:

* `S1At` (`s1 = x.st`): `CallPremState.callPrem_state`.
* `ArityAt` (`(df_args dfg).length = args.length`): `callArity_reach4`.
* `KVAt` (the kV locals-tail conjunct): `PrefixLockCallSideKV.callSide_kV_locals`.

Proved here:

* `check_callee`: `FunTable`'s null entry (`CallGlue.check_callee_of_lookup`).
* the callee's attributes: `RelF4.inF4D_hA`.
* the calling convention: the call head is F4 code (`callOkD4`, via `Reach4.head_in_def`), so its
  annotations are only `tail`/`notail` and the call site's convention is `CC_Ccc`. Every call node
  on the walk of the head carries the site's convention (`CallCC`, a tree predicate closed under
  the walk's subtree steps), and the ghost's call node is on the walk (`ghost_on_walk_of_prem`), so
  the `CallPrem`'s `cc` is `CC_Ccc`. The callee's is `CC_Ccc` by `FuncRel.cconv`.
* the entry block has no φ: `RelInit.entry_block` at the callee's index under `CorrWith`.
-/

namespace Equiv.Whole.PrefixLockCallSide

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos RunsTo VInstrT isCall)
open Equiv.Whole.VNormRunner (CallPrem callDataE callData nx Reach)
open Equiv.Whole.NWalkCall (NFin)
open Equiv.Whole.PrefixLockRetSpec (CallSide CallSpecOut)

set_option autoImplicit false

/-! ## Every call node of a tree carries one calling convention -/

/-- Every path of `t` is finite and every call node on it has calling convention `cc`. -/
inductive CallCC {X : Type} (cc : cconv) : CFGtop X → Prop where
  | ret (r : X) : CallCC cc (Ret r)
  | tau {t : CFGtop X} : CallCC cc t → CallCC cc (Tau t)
  | vis {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) :
      callDataE e = none → (∀ y, CallCC cc (k y)) → CallCC cc (Vis e k)
  | call (dt : dtyp) (fv : dvalue) (args : List (dtyp × dvalue)) (k : exc ⊕ dvalue → CFGtop X) :
      (∀ y, CallCC cc (k y)) → CallCC cc (Vis (.inl1 (Call dt cc fv args)) k)

theorem callDataE_none {Y : Type} (e : CFGEtop Y) (he : ∀ c : CallE Y, e ≠ .inl1 c) :
    callDataE e = none := by
  cases e with
  | inl1 c => exact absurd rfl (he c)
  | inr1 e => rfl

/-- A tree without call nodes has every call node at any convention. -/
theorem CallCC.of_nfin0 {X : Type} {cc : cconv} {t : CFGtop X} (h : NFin 0 t) : CallCC cc t := by
  generalize hn : 0 = n at h
  induction h with
  | ret n r => exact .ret r
  | tau _ ih => exact .tau (ih hn)
  | vis e k he _ ih => exact .vis e k (callDataE_none e he) fun y => ih y hn
  | call c k _ _ => omega

theorem CallCC.bind {X Y : Type} {cc : cconv} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : CallCC cc t) (hk : ∀ x, CallCC cc (k x)) : CallCC cc (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih
  | call dt fv args k' _ ih => rw [bind_vis]; exact .call dt fv args _ ih

/-- `CallCC` passes to the subtrees a `Tau` or an event node steps to. -/
theorem CallCC.sub {X : Type} {cc : cconv} {t : CFGtop X} (h : CallCC cc t) :
    (∀ t', t = Tau t' → CallCC cc t') ∧
    (∀ (Y : Type) (e : CFGEtop Y) (k : Y → CFGtop X) (y : Y), t = Vis e k → CallCC cc (k y)) := by
  cases h with
  | ret r =>
    exact ⟨fun _ h => absurd h NWalkCall.ret_ne_tau, fun _ _ _ _ h => absurd h NWalkCall.ret_ne_vis⟩
  | tau h =>
    refine ⟨fun _ e => NWalkCall.tau_inj e ▸ h, fun _ _ _ _ e => absurd e NWalkCall.tau_ne_vis⟩
  | vis e k _ hk =>
    refine ⟨fun _ e => absurd e.symm NWalkCall.tau_ne_vis, fun Y' e' k' y h => ?_⟩
    obtain ⟨rfl, -, hk'⟩ := NWalkCall.vis_inj h
    cases hk'; exact hk y
  | call dt fv args k hk =>
    refine ⟨fun _ e => absurd e.symm NWalkCall.tau_ne_vis, fun Y' e' k' y h => ?_⟩
    obtain ⟨rfl, -, hk'⟩ := NWalkCall.vis_inj h
    cases hk'; exact hk y

/-- `CallCC` holds along the walk. -/
theorem CallCC.reach {cc : cconv} {F : FTab} {t : CFGtop Unit} {s : FusedS}
    {q : CFGtop Unit × FusedS} (h : CallCC cc t) (hr : Reach (nx (mcfg_ctx F)) (t, s) q) :
    CallCC cc q.1 := by
  generalize hp : (t, s) = p at hr
  induction hr generalizing t s with
  | refl p => subst hp; exact h
  | @step p p' q hs _ ih =>
    subst hp
    obtain ⟨n, hn⟩ := VNormRunner.nx_some (mcfg_ctx F) hs
    rcases VNormRunner.subtreeStep_NStep (mcfg_ctx F) _ n p' hn with e | ⟨Y, e, k, y, he, hq⟩
    · exact ih (h.sub.1 _ e) rfl
    · exact ih (hq ▸ h.sub.2 Y e k y he) rfl

/-- A call node of a `CallCC cc` tree has convention `cc`. -/
theorem CallCC.callData {X : Type} {cc cc' : cconv} {t : CFGtop X} {dt : dtyp} {fv : dvalue}
    {args : List (dtyp × dvalue)} (h : CallCC cc t) (hd : callData t = some (dt, cc', fv, args)) :
    cc' = cc := by
  cases h with
  | ret r => rw [VNormRunner.callData_ret] at hd; cases hd
  | tau _ => rw [VNormRunner.callData_tau] at hd; cases hd
  | vis e k he _ => rw [VNormRunner.callData_vis, he] at hd; cases hd
  | call dt fv args k _ =>
    rw [VNormRunner.callData_vis] at hd
    simp only [callDataE, Option.some.injEq, Prod.mk.injEq] at hd
    exact hd.2.1.symm

/-! ## The call instruction of F4 calls at its site's convention -/

/-- **The call instruction's call nodes carry `anns_cconv anns`** (for a callee `@f` and F4 atom
arguments, `NWalkCall.nfin_call_instr_of`'s shape). -/
theorem callCC_call_instr (gl : List global_id) (id : instr_id) (dt : dtyp) (f : global_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hargs : ∀ a ∈ args, Equiv.Corr.tatomD4 gl a.1 = true) :
    CallCC (anns_cconv anns)
      (denote_instr ((id, INSTR_Call (dt, EXP_Ident (ID_Global f)) args anns []), md) va) := by
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, ITree.bind_eq, bind_ret_l]
  refine CallCC.bind (.of_nfin0 (NWalkCall.nfin_call_args gl args hargs _)) fun vs => ?_
  split
  · simp only [Vellvm.Semantics.LLVMEvents.intrinsic, ITree.trigger, bind_vis, bind_ret_l]
    refine .vis _ _ rfl fun r => ?_
    refine .of_nfin0 (.bind0 (NWalkCall.nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_))
    rcases res' with e | d
    · refine .bind0 (.raiseLLVM _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _
    · refine .bind0 (.ret 0 _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _
  · rw [Equiv.Sim.Call.denote_exp'_global, bind_vis]
    refine .vis _ _ rfl fun fv => ?_
    rw [bind_ret_l]
    show CallCC _ (ITree.bind (Vis _ Ret) _)
    rw [bind_vis]
    refine .call _ _ _ _ fun r => ?_
    rw [bind_ret_l]
    refine .of_nfin0 (.bind0 (NWalkCall.nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_))
    rcases res' with e | d
    · refine .bind0 (.raiseLLVM _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _
    · refine .bind0 (.ret 0 _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _

/-- Annotations that are only `tail`/`notail` give the C convention. -/
theorem anns_cconv_tail (anns : List (annotation dtyp))
    (h : ∀ a ∈ anns, ann_cconv a = none) : anns_cconv anns = CC_Ccc := by
  suffices Vellvm.Utils.ListUtil.find_option ann_cconv anns = none by
    simp [anns_cconv, this]
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [Vellvm.Utils.ListUtil.find_option, h a (List.mem_cons_self ..)]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- **The `CallPrem` convention at a `Reach4` call head is `CC_Ccc`.** -/
theorem cc_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {x : VPos}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) {i : VInstrT} {c : code dtyp} {s1 : FusedS} {dt : dtyp}
    {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
    (hc : x.top.code = i :: c) (hi : isCall i = true)
    (hP : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1) : cc = CC_Ccc := by
  obtain ⟨d, hd, b, pre, hb, hbc⟩ := PrefixLockDefBmap.Reach4.head_in_def hx hc
  have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call d' args' anns obs =>
    obtain ⟨dt', fe⟩ := d'
    have hmem : ((id, INSTR_Call (dt', fe) args' anns obs), md) ∈ b.blk_code := by
      rw [hbc]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hok := Equiv.Corr.callOkD4_of_f4frD (Equiv.Corr.lower_F4 p hs.1) hd hbd hmem
      ⟨_, _, _, _, rfl⟩
    have hnw := Equiv.Whole.VNormRunner.nwalkOneCall_call_instr F (fr := false)
      (hok := by simp only [Equiv.Corr.instrOkD4]; exact hok) md x.top.va x.st
    have hw := VNormRunner.wfin_of_walkLe (mcfg_ctx F) hnw
    obtain ⟨q, hq, hdq, -⟩ := VNormRunner.ghost_on_walk_of_prem hw hP
    unfold Equiv.Corr.callOkD4 at hok
    split at hok
    · rename_i t f a an heq
      cases heq
      simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hobs⟩, hargs⟩, hanns⟩, -⟩, -⟩, -⟩, -⟩ := hok
      cases hobs
      have hcc := ((callCC_call_instr _ id dt' t args' anns md x.top.va
        fun a ha => (hargs a ha).1).reach
        hq).callData hdq
      rw [hcc]
      refine anns_cconv_tail anns fun a' ha => ?_
      have := hanns a' ha
      split at this <;> simp_all [ann_cconv]
    · simp at hok
  | _ => simp [isCall] at hi

/-! ## The callee definition's own side conditions -/

/-- **A definition of an F4 program in correspondence calls at `CC_Ccc` and its entry block has
no φ** (`FuncRel.cconv`, `RelInit.entry_block` at the definition's index). -/
theorem callee_cc_entry {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : Equiv.Corr.CorrWith ws q m) {dfg : definition dtyp (cfg dtyp)} (hdm : dfg ∈ q.m_definitions) :
    anns_cconv (dc_annotations (df_prototype dfg)) = CC_Ccc ∧
    (∀ b0 : block dtyp, RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      b0.blk_phis = []) := by
  obtain ⟨g, hg, hgd⟩ := List.getElem_of_mem hdm
  have hlen := Equiv.Whole.EntryF1.forall3_len hC.funcs
  have hgm : g < m.funcs.toList.length := hlen ▸ hg
  have hfn : m.funcs[g]? = some m.funcs.toList[g] := by
    simp only [Array.getElem?_toList.symm, List.getElem?_eq_getElem hgm]
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
  rw [List.getElem?_eq_getElem hg, hgd, Option.some.injEq] at hd
  subst hd
  refine ⟨hR.cconv, fun b0 hb0 => ?_⟩
  obtain ⟨-, vb, -, hvb, -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
  have hfind : Equiv.Corr.findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have := Equiv.Whole.Rel.find_ocfg_map hfind
  rw [hb0] at this; cases this; exact hp

/-! ## `CallSide` at a `Reach4` position -/

/-- `CallPremState.callPrem_state`, as a premise. -/
def S1At (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  Equiv.Whole.UBFreeF4.Setting p m file → ∀ {F : FTab} {x : VPos} {i : VInstrT} {c : code dtyp}
    {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS},
    Equiv.Whole.GlueF4.Reach4 p F x → x.top.code = i :: c → isCall i = true →
    CallPrem F (denote_instr i x.top.va) x.st dt cc fv args K s1 → s1 = x.st

/-- `callArity_reach4`, as a premise. -/
def ArityAt (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (ws : List Equiv.Corr.FnWit) : Prop :=
  Equiv.Whole.UBFreeF4.Setting p m file → Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
    ∀ {F : FTab} {x : VPos}, Equiv.Whole.GlueF4.Reach4 p F x →
    ∀ {i : VInstrT} {c : code dtyp} {s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue}
      {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
      {dfg : definition dtyp (cfg dtyp)},
    x.top.code = i :: c → isCall i = true →
    CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1 →
    lookup_defn fv F = some (denote_function dfg) → dfg ∈ (Equiv.Corr.lower p).m_definitions →
    Maps.lookup (dc_name (df_prototype dfg)) x.st.2.2 = some fv →
    (df_args dfg).length = args.length

/-- `PrefixLockCallSideKV.callSide_kV_locals`, as a premise. -/
def KVAt (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  Equiv.Whole.UBFreeF4.Setting p m file → ∀ {F : FTab} {x : VPos} {i : VInstrT} {c : code dtyp} {s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit},
    Equiv.Whole.GlueF4.Reach4 p F x → x.top.code = i :: c → isCall i = true →
    CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1 →
    ∀ (y : exc ⊕ dvalue) (s' s'' : FusedS), CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s' →
      RunsTo F (kV y) s' () s'' → s''.2.1.2 = s'.2.1.2

/-- **`CallSide` at every `Reach4` position**, from the three per-position facts
(`S1At`, `ArityAt`, `KVAt`). -/
theorem callSide_reach4_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    {ws : List Equiv.Corr.FnWit} (hS1 : S1At p m file) (hAr : ArityAt p m file ws) (hKV : KVAt p m file)
    (hs : Equiv.Whole.UBFreeF4.Setting p m file)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) {F : FTab} {x : VPos}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) : CallSide (Equiv.Corr.lower p) F x := by
  intro i c s1 dt cc fv args kV dfg hc hi hP hfv hdm hl
  have hnull : Vellvm.Utils.IntMaps.lookup
      (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F =
      none := by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, hPin⟩ := hx
    exact hPin.2.1.1
  obtain ⟨hcc, hphi⟩ := callee_cc_entry hC hdm
  obtain ⟨hpa1, hpa2, hat⟩ := Equiv.Whole.RelF4.inF4D_hA (Equiv.Corr.lower_F4 p hs.1) dfg hdm
  refine ⟨CallGlue.check_callee_of_lookup hfv hnull, ?_, hpa1, hpa2, hat,
    hAr hs hC hx hc hi hP hfv hdm hl, hphi, hS1 hs hx hc hi hP, hKV hs hx hc hi hP⟩
  rw [cc_reach4 hs hx hc hi hP, hcc]; rfl

end Equiv.Whole.PrefixLockCallSide
