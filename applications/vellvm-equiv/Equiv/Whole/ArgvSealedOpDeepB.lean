import Equiv.Whole.ArgvSealedOpDeep
import Equiv.Whole.WalkLeafF5
import Equiv.Whole.PrefixLockDefBmap

/-!
# `OpDeepAids` arms for conversions and `getelementptr`

Per-head arms of `OpDeepAids` (`ArgvSealedOpDeep`), each with the uniform signature
`(hp : InF6 p) (hx : Reach6 p F x) (hc : x.top.code = (IId id, INSTR_Op op, md) :: c)
(hr : RunsTo F (denote_exp' none op) x.st v s')`, concluding that every deep allocation id of the
result `v` is a deep id of one of the operation's evaluated operands (`opOpdsD`):

- `opDeep_convPure`: pure conversions (`trunc`/`zext`/`sext`/fp conversions) give a value with
  no deep id (`convert_pure_deep`).
- `opDeep_bitcast`: under `InF6`, `bitcast` is the scalar `fpBitcast` (`bitcast_of_instrX`), so
  the result is deserialised at a scalar type and has no deep id (`bitcastV_deep`).
- `opDeep_convImpure`: `inttoptr`/`ptrtoint` give an integer, a wildcard-provenance pointer or
  poison (`convert_impure_deep`).
- `opDeep_gep`: a deep id of the result is the base pointer's (`gep_deep`, `opDeep_of_opd`).
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo RunsTo)
open Vellvm.Semantics.EOU
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Equiv.Whole.RelF4
open Equiv.Sim.VInstr Equiv.Whole.AidsDeep

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

private local instance whoMain : LLVM2Lean.IR.Who := .main

theorem convert_pure_base_deep (c : pure_conversion) (t1 : dtyp_base) (x : dvalue_base) (t2 : dtyp_base)
    (r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure_base c t1 x t2 = raise_ret r) :
    dvAidsDeep (DVALUE_Base r) = [] := by
  cases c <;> simp only [Vellvm.Semantics.Operations.Conversion.convert_pure_base] at h <;>
    eou_peel <;> subst h <;> rfl

theorem convert_pure_deep (c : pure_conversion) (dt dt' : dtyp) (v r : dvalue)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt' = raise_ret r) :
    dvAidsDeep r = [] := by
  unfold Vellvm.Semantics.Operations.Conversion.convert_pure at h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := eou_bind_ret h
      obtain ⟨vals, hl, h⟩ := eou_bind_ret h
      cases h
      rcases hr : dvAidsDeep (canonicalize_agg _ (vals.map DVALUE_Base)) with _ | ⟨k, _⟩
      · rfl
      · obtain ⟨w, hw, hk⟩ := deep_canon (k := k) (by rw [hr]; exact List.mem_cons_self ..)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
        rw [convert_pure_base_deep c _ _ _ b he] at hk; cases hk
    all_goals cases h
  · split at h
    · split at h
      · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
        exact convert_pure_base_deep c _ _ _ b hb
      · cases h
    · cases h

theorem gep_deep {fl : gep_flags} {dt : dtyp} {vp r : dvalue} {vs : List dvalue}
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt vp vs = raise_ret r) :
    ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep vp := by
  intro k hk
  cases vp with
  | DVALUE_Base b =>
    cases b with
    | DVALUE_Pointer a =>
      obtain ⟨a1, a2⟩ := a
      rcases Equiv.Sim.InstrF3.eval_gep_prov (a := (a1, a2)) h with rfl | ⟨a', rfl⟩
      · cases hk
      · simp only [dvAidsDeep, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?] at hk ⊢
        revert hk; rcases a2 with _ | _ | ⟨_, _ | _⟩ <;> simp
    | DVALUE_Poison =>
      simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at h; cases h; cases hk
    | _ => simp [Vellvm.Semantics.Operations.Gep.eval_gep] at h <;> cases h
  | _ => simp [Vellvm.Semantics.Operations.Gep.eval_gep] at h <;> cases h

section Head
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Equiv.FragX

theorem bitcast_of_instrX {fr : Bool} {env : Env} {ha : Bool} {id0 : instr_id} {e0 : exp typ}
    {tenv : List (ident × typ)} {t t' : dtyp} {a : exp dtyp}
    (hx : instrX 6 fr env ha (id0, INSTR_Op e0) = true)
    (he : ft_exp (typ_to_dtyp tenv) e0 = OP_Conversion CONV_Bitcast t a t') :
    Equiv.Corr.opOkD5 false env.gl (OP_Conversion CONV_Bitcast t a t') = true := by
  rw [← he]
  apply Equiv.Corr.LowerF5.opF5_5_ft
  cases e0 <;> simp [ft_exp, ft_exp.ftexp] at he
  rename_i conv t0 a0 t0'
  cases conv <;> simp at he
  unfold instrX at hx
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
  have h5 : opF5 6 env.gl (OP_Conversion CONV_Bitcast t0 a0 t0') = true := by
    rcases hx with (hx | hx) | ⟨-, hx⟩
    · cases id0 <;> simp [Equiv.Fragment.instrOk, Equiv.Fragment.opOk] at hx
    · cases id0 <;> simp only [opX, Bool.or_eq_true, Bool.and_eq_true] at hx
      · rcases hx with (((hx | ⟨-, hx⟩) | ⟨-, hx⟩) | ⟨-, hx⟩) | ⟨-, hx⟩
        · simp [Equiv.Fragment.opOk] at hx
        · simp [opF2] at hx
        · simp [opF3] at hx
        · exact hx
        · simp [opF6] at hx
      · simp at hx
    · cases id0 <;> simp [instrF3] at hx
  simp only [opF5, Bool.and_eq_true] at h5 ⊢
  exact ⟨Equiv.Corr.FactsF6.atomX_six _ _ h5.1, h5.2⟩

open Equiv.Fragment in
theorem head_instrX {p : Prog} (hp : InF6 p) {F : FTab} {x : VPos} {id : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c) :
    ∃ fr ha id0 e0, instrX 6 fr (Equiv.Corr.FactsF6.envOf p) ha (id0, INSTR_Op e0) = true ∧
      ft_exp (typ_to_dtyp (List.flatMap type_defs_of (Vellvm.Syntax.ModuleRefs.resolve_module_refs p))) e0 = op := by
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    Equiv.Whole.PrefixLockDefBmap.Reach4.head_in_def (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  have hi : ((IId id, INSTR_Op op), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  have hvb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0
  obtain ⟨d1, hd1, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd0
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd1)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨-, hi0⟩, -⟩ := he
  have hbx := hbs b hb
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  have hx := (hbx.1.2 _ hm).1
  cases i0 with
  | INSTR_Op e =>
    simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, tfmap] at hi0
    exact ⟨_, _, _, e, hx, by simpa using hi0⟩
  | _ => simp [Vellvm.Syntax.ModuleRefs.resolve_instr, tfmap] at hi0

end Head

theorem bitcastV_deep {gl : List global_id} {t t' : dtyp} {a : exp dtyp} {a1 r : dvalue}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Conversion CONV_Bitcast t a t') = true)
    (hr : Equiv.Sim.VInstrFloat.bitcastV t a1 t' = raise_ret r) : dvAidsDeep r = [] := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  have hm : (t' = DTYPE_Base (DTYPE_I 32) ∨ t' = DTYPE_Base (DTYPE_I 64) ∨
      t' = DTYPE_Base (DTYPE_FP FP_float) ∨ t' = DTYPE_Base (DTYPE_FP FP_double)) ∧
      dtyp_eqb t t' = false := by
    revert hF; unfold Equiv.Corr.fpBitcast
    split <;> (intro h; first | exact ⟨.inl rfl, by decide⟩ | exact ⟨.inr (.inl rfl), by decide⟩ |
      exact ⟨.inr (.inr (.inl rfl)), by decide⟩ | exact ⟨.inr (.inr (.inr rfl)), by decide⟩ | simp at h)
  unfold Equiv.Sim.VInstrFloat.bitcastV at hr
  rw [hm.2] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · obtain ⟨bs, -, hr⟩ := eou_bind_ret hr
    rcases hm.1 with rfl | rfl | rfl | rfl <;>
      simp only [Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
        Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base] at hr <;>
      obtain ⟨b, hb, rfl⟩ := eou_map_ret hr <;>
      simp only [Vellvm.Semantics.MemoryBytes.absorb_pois, catch_pois] at hb <;>
      obtain ⟨y, -, hy⟩ := eou_bind_ret hb <;>
      cases y <;> cases hy <;> rfl
  · cases hr

section Impure
open Vellvm.Semantics.Handlers.Memory

theorem runMemE_map_monad_mem {A B : Type} (f : A → memM B) :
    ∀ (l : List A) (s s' : Equiv.Bridge.VState) (vs : List B),
      Equiv.Ops.runMemE (Vellvm.Utils.ListUtil.map_monad f l) s = raise_ret (s', vs) →
      ∀ v ∈ vs, ∃ a ∈ l, ∃ s0 s1, Equiv.Ops.runMemE (f a) s0 = raise_ret (s1, v)
  | [], s, s', vs, h, v, hv => by
    simp only [Vellvm.Utils.ListUtil.map_monad, Equiv.Ops.AllocaAux.runMemE_pure] at h; cases h; cases hv
  | a :: l, s, s', vs, h, v, hv => by
    simp only [Vellvm.Utils.ListUtil.map_monad, Equiv.Ops.AllocaAux.runMemE_bind'] at h
    obtain ⟨⟨s1, b⟩, h1, h⟩ := eou_bind_ret h
    obtain ⟨⟨s2, bs⟩, h2, h⟩ := eou_bind_ret h
    rw [Equiv.Ops.AllocaAux.runMemE_pure] at h; cases h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨a, List.mem_cons_self .., s, s1, h1⟩
    · obtain ⟨a', ha', s0, s3, h3⟩ := runMemE_map_monad_mem f l s1 s2 bs h2 v hv
      exact ⟨a', List.mem_cons_of_mem _ ha', s0, s3, h3⟩

theorem convert_impure_base_deep (c : impure_conversion) (t1 : dtyp_base) (x : dvalue_base)
    (t2 : dtyp_base) (s s' : Equiv.Bridge.VState) (r : dvalue_base)
    (h : Equiv.Ops.runMemE (convert_impure_base c t1 x t2) s = raise_ret (s', r)) :
    dvAidsDeep (DVALUE_Base r) = [] := by
  cases c with
  | Inttoptr =>
    simp only [convert_impure_base, Equiv.Ops.AllocaAux.runMemE_bind'] at h
    obtain ⟨⟨s1, u⟩, -, h⟩ := eou_bind_ret h
    split at h
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h
      obtain ⟨q, hq, rfl⟩ := eou_map_ret hq
      rw [Equiv.Ops.AllocaAux.int_to_ptr_eq] at hq; cases hq; rfl
  | Ptrtoint | Ptrtoaddr =>
    simp only [convert_impure_base] at h
    split at h
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h
      simp only [coerce_integer_to_int] at hq
      obtain ⟨_, -, hq⟩ := eou_bind_ret hq; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · cases h
  | Addrspacecast => cases h

theorem runMemE_map {X Y : Type} (f : X → Y) (c : memM X) (s : Equiv.Bridge.VState) :
    Equiv.Ops.runMemE (f <$> c) s = (fun (q : Equiv.Bridge.VState × X) => (q.1, f q.2)) <$> Equiv.Ops.runMemE c s := by
  show Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind c (fun x => pure (f x))) s = _
  rw [Equiv.Ops.runMemE_bind]
  cases Equiv.Ops.runMemE c s <;> rfl

theorem convert_impure_deep (c : impure_conversion) (t t' : dtyp) (v : dvalue)
    (s s' : Equiv.Bridge.VState) (r : dvalue)
    (h : Equiv.Ops.runMemE (convert_impure c t v t') s = raise_ret (s', r)) :
    dvAidsDeep r = [] := by
  unfold convert_impure at h
  split at h
  · split at h
    · rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
      obtain ⟨⟨s1, _⟩, -, h⟩ := eou_bind_ret h
      dsimp only at h
      rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
      obtain ⟨⟨s2, vals⟩, hl, h⟩ := eou_bind_ret h
      dsimp only at h
      rw [Equiv.Ops.AllocaAux.runMemE_pure] at h; cases h
      rcases hr : dvAidsDeep (canonicalize_agg t' (vals.map DVALUE_Base)) with _ | ⟨k, _⟩
      · rfl
      · obtain ⟨w, hw, hk⟩ := deep_canon (k := k) (by rw [hr]; exact List.mem_cons_self ..)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        obtain ⟨e, -, s0, s3, he⟩ := runMemE_map_monad_mem _ _ _ _ _ hl b hb
        rw [convert_impure_base_deep c _ _ _ _ _ b he] at hk; cases hk
    all_goals cases h
  · split at h
    · split at h
      · rw [runMemE_map] at h
        obtain ⟨⟨s1, b⟩, hb, h⟩ := eou_map_ret h; cases h
        exact convert_impure_base_deep c _ _ _ _ _ b hb
      · cases h
    · cases h
end Impure

section Arms

variable {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id} {md : List (metadata dtyp)}
  {c : code dtyp} {s' : FusedS} {v : dvalue}

/-- **`OpDeepAids`' pure-conversion arm**: the result has no deep id. -/
theorem opDeep_convPure {cv : pure_conversion} {t t' : dtyp} {a : exp dtyp}
    (_hp : Equiv.Fragment.InF6 p) (_hx : Equiv.Whole.F6.Reach6 p F x)
    (_hc : x.top.code = ((IId id, INSTR_Op (OP_Conversion (CONV_Pure cv) t a t')), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_Conversion (CONV_Pure cv) t a t')) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_Conversion (CONV_Pure cv) t a t'), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_conv] at hev
  obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨he, -⟩ := vrun_eou_ret h2
  rw [convert_pure_deep _ _ _ _ _ he] at hk; cases hk

/-- **`OpDeepAids`' `getelementptr` arm**: a deep id of the result is the base pointer's. -/
theorem opDeep_gep {fl : gep_flags} {dt dt2 : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl dt (dt2, e) idxs)), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_GetElementPtr fl dt (dt2, e) idxs)) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_GetElementPtr fl dt (dt2, e) idxs), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.InstrF3.denote_exp'_gep] at hev
  obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨s3, vs, -, h4⟩ := vrun_bind_ret h2
  obtain ⟨he, -⟩ := vrun_eou_ret h4
  exact opDeep_of_opd hp hx hc (o := (dt2, e)) (by simp [Equiv.Corr.opOpdsD]) h1
    (gep_deep he k hk)

/-- **`OpDeepAids`' `bitcast` arm**: F6's `bitcast` is F5's scalar `fpBitcast`, so the result is
deserialised at `i32`/`i64`/`float`/`double` and has no deep id. -/
theorem opDeep_bitcast {t t' : dtyp} {a : exp dtyp}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_Conversion CONV_Bitcast t a t')), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_Conversion CONV_Bitcast t a t')) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_Conversion CONV_Bitcast t a t'), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  obtain ⟨_, _, _, _, hX, he⟩ := head_instrX hp hx hc
  have hF := bitcast_of_instrX hX he
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_bitcast] at hev
  obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨hb, -⟩ := vrun_eou_ret h2
  rw [bitcastV_deep hF hb] at hk; cases hk

/-- **`OpDeepAids`' impure-conversion arm** (`inttoptr`/`ptrtoint`): the result is an integer, a
wildcard-provenance pointer (no allocation id) or poison, so it has no deep id. -/
theorem opDeep_convImpure {ct : impure_conversion} {t t' : dtyp} {a : exp dtyp}
    (_hp : Equiv.Fragment.InF6 p) (_hx : Equiv.Whole.F6.Reach6 p F x)
    (_hc : x.top.code = ((IId id, INSTR_Op (OP_Conversion (CONV_Impure ct) t a t')), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_Conversion (CONV_Impure ct) t a t')) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_Conversion (CONV_Impure ct) t a t'), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.InstrF6Ptr.denote_exp'_convImpure] at hev
  obtain ⟨s2, a1, -, h2⟩ := vrun_bind_ret hev
  rw [Equiv.Whole.RunHypF3.VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
  generalize hR : Equiv.Ops.runMemE (handle_memoryM (Conv ct t a1 t')) s2.1 = R at h2
  cases R with
  | raise_ret q =>
    obtain ⟨σ', w⟩ := q
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, Equiv.Sim.VInstr.VRun_ret] at h2
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h2)))
    rw [convert_impure_deep ct t t' a1 _ _ _ hR] at hk; cases hk
  | _ =>
    simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, bind_vis, bind_bind] at h2
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h2).elim

end Arms

end Equiv.Whole.ArgvSealedF6
