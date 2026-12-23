import Equiv.Whole.ArgvSealedOpDeep

/-!
# `OpDeepAids`' aggregate arms

The `extractvalue`, `insertvalue`, `extractelement` and `insertelement` arms of
`ArgvSealedPremsF6.OpDeepAids`: at a reached head `%id = op` of an F6 program, every deep allocation
id (`AidsDeep.dvAidsDeep`) of `op`'s result is a deep id of an operand's value, and the operand
evaluates (`EvalTo`) to that value in the head's state.

* the value lemmas: `RelF4Walk`'s `extractvalue_aids`/`insertvalue_aids`/`extractelement_aids`/
  `insertelement_aids` at `dvAidsDeep`. The operations only move whole sub-values (a `DVALUE_B` leaf
  is moved with its payload), and the poison fillers carry no id (`AidsDeep.deep_poison`).
* the arms: `opDeep_extractvalue`/`opDeep_insertvalue`/`opDeep_extractelement`/
  `opDeep_insertelement`, each from the denotation's operand sub-runs and the shared base
  (`ArgvSealedOpDeep.opDeep_of_opd`, `opd_atomD5`, `keepS_atom5`).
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

/-- `InstrF3`'s list lemmas carry an unused `Who` section instance; any value serves. -/
private local instance whoMain : LLVM2Lean.IR.Who := .main

/-! ## 1. The aggregate operations at deep ids -/

theorem deep_struct {pk : Bool} {fs : List dvalue} {w : dvalue} (hw : w ∈ fs) {k : N}
    (hk : k ∈ dvAidsDeep w) : k ∈ dvAidsDeep (DVALUE_Struct pk fs) := by
  simp only [dvAidsDeep]; exact mem_dvAidsDeepL_iff.2 ⟨w, hw, hk⟩

theorem deep_arr {b : Bool} {es : List dvalue} {w : dvalue} (hw : w ∈ es) {k : N}
    (hk : k ∈ dvAidsDeep w) : k ∈ dvAidsDeep (DVALUE_Array b es) := by
  simp only [dvAidsDeep]; exact mem_dvAidsDeepL_iff.2 ⟨w, hw, hk⟩

theorem not_deep_poison {dt : dtyp} {k : N} : k ∉ dvAidsDeep (poison_of_dtyp dt) := by
  rw [deep_poison]; simp

theorem not_deep_Poison {k : N} : k ∉ dvAidsDeep (DVALUE_Base DVALUE_Poison) := by
  simp [dvAidsDeep]

theorem not_deep_map_poison {ts : List dtyp} {w : dvalue} (hw : w ∈ ts.map poison_of_dtyp) {k : N} :
    k ∉ dvAidsDeep w := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact not_deep_poison

theorem not_deep_repeatN {n : N} {dt : dtyp} {w : dvalue}
    (hw : w ∈ Vellvm.Utils.ListUtil.repeatN n (poison_of_dtyp dt)) {k : N} : k ∉ dvAidsDeep w := by
  rw [Equiv.Ops.repeatN_eq] at hw
  rw [List.eq_of_mem_replicate hw]; exact not_deep_poison

theorem not_deep_replicate_Poison {n : Nat} {w : dvalue}
    (hw : w ∈ List.replicate n (DVALUE_Base DVALUE_Poison)) {k : N} : k ∉ dvAidsDeep w := by
  rw [List.eq_of_mem_replicate hw]; exact not_deep_Poison

theorem mem_append3 {a c : List dvalue} {b w : dvalue} (hw : w ∈ a ++ ([b] ++ c)) :
    w ∈ a ∨ w = b ∨ w ∈ c := by
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | hw | hw
  · exact .inl hw
  · exact .inr (.inl hw)
  · exact .inr (.inr hw)

/-- **`extractvalue` at deep ids** (`RelF4.extractvalue_aids` at `dvAidsDeep`). -/
theorem extractvalue_deep : ∀ (zs : List Z) (dt : dtyp) (v r : dvalue),
    extract_value dt v zs = .raise_ret r → ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep v
  | [], dt, v, r, h, k, hk => by simp only [extract_value] at h; cases h; exact hk
  | z :: zs, dt, v, r, h, k, hk => by
    rcases dt with b | ⟨pk, ts⟩ | ⟨_ | _, sz, t⟩
    · simp [extract_value] at h
    · simp only [extract_value] at h
      cases hs : split [] z ts with
      | none => simp [hs, option_ub, Bind.bind] at h
      | some x =>
        obtain ⟨⟨pre_t, sub_t⟩, post_t⟩ := x
        simp only [hs, option_ub, Bind.bind, Pure.pure] at h
        split at h
        · rename_i q elts
          cases he : split [] z elts with
          | none => simp [he] at h
          | some y =>
            obtain ⟨⟨pre, sub⟩, post⟩ := y
            simp only [he] at h
            exact deep_struct (Equiv.Sim.InstrF3.split_mem he).1 (extractvalue_deep zs _ _ _ h k hk)
        · exact absurd (extractvalue_deep zs _ _ _ h k hk) not_deep_poison
        · cases h
    · simp only [extract_value, option_ub, Bind.bind, Pure.pure] at h
      split at h
      · rename_i elts
        cases he : split [] z elts with
        | none => simp [he] at h
        | some y =>
          obtain ⟨⟨pre, sub⟩, post⟩ := y
          simp only [he] at h
          exact deep_arr (Equiv.Sim.InstrF3.split_mem he).1 (extractvalue_deep zs _ _ _ h k hk)
      · exact absurd (extractvalue_deep zs _ _ _ h k hk) not_deep_poison
      · cases h
    · simp [extract_value] at h

/-- **`insertvalue` at deep ids** (`RelF4.insertvalue_aids` at `dvAidsDeep`). -/
theorem insertvalue_deep : ∀ (zs : List Z) (dt : dtyp) (v e r : dvalue),
    insert_value dt v e zs = .raise_ret r → ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep v ∨ k ∈ dvAidsDeep e
  | [], dt, v, e, r, h, k, hk => by simp only [insert_value] at h; cases h; exact .inr hk
  | z :: zs, dt, v, e, r, h, k, hk => by
    rcases dt with b | ⟨pk, ts⟩ | ⟨_ | _, sz, t⟩
    · simp [insert_value] at h
    · simp only [insert_value] at h
      obtain ⟨⟨⟨pre_t, sub_t⟩, post_t⟩, hs, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
      have hs := Equiv.Sim.InstrF3.option_ub_inv hs
      dsimp only at h
      split at h
      · rename_i q elts
        obtain ⟨⟨⟨pre, sub⟩, post⟩, he, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        have he := Equiv.Sim.InstrF3.split_mem (Equiv.Sim.InstrF3.option_ub_inv he)
        obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := deep_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact .inl (deep_struct (he.2.1 _ hw) hkw)
        · rcases insertvalue_deep zs _ _ _ _ hm k hkw with h' | h'
          · exact .inl (deep_struct he.1 h')
          · exact .inr h'
        · exact .inl (deep_struct (he.2.2 _ hw) hkw)
      · obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := deep_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact absurd hkw (not_deep_map_poison hw)
        · rcases insertvalue_deep zs _ _ _ _ hm k hkw with h' | h'
          · exact absurd h' not_deep_poison
          · exact .inr h'
        · exact absurd hkw (not_deep_map_poison hw)
      · cases h
    · simp only [insert_value] at h
      split at h
      · rename_i elts
        obtain ⟨⟨⟨pre, sub⟩, post⟩, he, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        have he := Equiv.Sim.InstrF3.split_mem (Equiv.Sim.InstrF3.option_ub_inv he)
        obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := deep_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact .inl (deep_arr (he.2.1 _ hw) hkw)
        · rcases insertvalue_deep zs _ _ _ _ hm k hkw with h' | h'
          · exact .inl (deep_arr he.1 h')
          · exact .inr h'
        · exact .inl (deep_arr (he.2.2 _ hw) hkw)
      · obtain ⟨⟨pre, post⟩, _, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := deep_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact absurd hkw (not_deep_repeatN hw)
        · rcases insertvalue_deep zs _ _ _ _ hm k hkw with h' | h'
          · exact absurd h' not_deep_poison
          · exact .inr h'
        · exact absurd hkw (not_deep_repeatN hw)
      · cases h
    · simp [insert_value] at h

/-- **`extractelement` at deep ids** (`RelF4.extractelement_aids` at `dvAidsDeep`). -/
theorem extractelement_deep {v i r : dvalue} (h : extract_element v i = .raise_ret r) :
    ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep v := by
  intro k hk
  unfold extract_element at h
  split at h
  · cases h; exact absurd hk not_deep_Poison
  · split at h
    · split at h
      · cases h; exact absurd hk not_deep_Poison
      · cases h; exact deep_arr (split_acc_mem (by assumption)).1 hk
    · split at h
      · cases h; exact absurd hk not_deep_Poison
      · cases h
  · cases h; exact absurd hk not_deep_Poison
  · cases h

theorem ins_list_deep {l pre post : List dvalue} {z : Z} {d e w : dvalue} {k : N}
    (hs : split_acc z l = some ((pre, d), post)) (hw : w ∈ pre ++ ([e] ++ post))
    (hk : k ∈ dvAidsDeep w) : (∃ x ∈ l, k ∈ dvAidsDeep x) ∨ k ∈ dvAidsDeep e := by
  obtain ⟨-, h2, h3⟩ := split_acc_mem hs
  rcases mem_append3 hw with hw | rfl | hw
  · exact .inl ⟨w, h2 w hw, hk⟩
  · exact .inr hk
  · exact .inl ⟨w, h3 w hw, hk⟩

/-- **`insertelement` at deep ids** (`RelF4.insertelement_aids` at `dvAidsDeep`). -/
theorem insertelement_deep {dt : dtyp} {v e i r : dvalue} (h : insert_element dt v e i = .raise_ret r) :
    ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep v ∨ k ∈ dvAidsDeep e := by
  intro k hk
  unfold insert_element at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact absurd hk not_deep_Poison
        · cases h
          obtain ⟨w, hw, hk⟩ := deep_canon hk
          rcases ins_list_deep (by assumption) hw hk with ⟨x, hx, hxk⟩ | h
          · exact .inl (deep_arr hx hxk)
          · exact .inr h
      · split at h
        · cases h; exact absurd hk not_deep_Poison
        · cases h
    · split at h
      · dsimp only at h
        split at h
        · cases h; exact absurd hk not_deep_Poison
        · cases h
          obtain ⟨w, hw, hk⟩ := deep_canon hk
          rcases ins_list_deep (by assumption) hw hk with ⟨x, hx, hxk⟩ | h
          · exact absurd hxk (not_deep_replicate_Poison hx)
          · exact .inr h
      · split at h
        · cases h; exact absurd hk not_deep_Poison
        · cases h
    · cases h
  · cases h

/-! ## 2. The arms -/

section Arms

variable {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id} {md : List (metadata dtyp)}
  {c : code dtyp} {s' : FusedS} {v : dvalue}

/-- **`OpDeepAids`' `extractvalue` arm.** -/
theorem opDeep_extractvalue {ty : dtyp} {y : exp dtyp} {idxs : List int_syntax}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_ExtractValue (ty, y) idxs)), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_ExtractValue (ty, y) idxs)) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_ExtractValue (ty, y) idxs), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_extractvalue] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨he, -⟩ := vrun_eou_ret h2
  exact opDeep_of_opd hp hx hc (o := (ty, y)) (by simp [Equiv.Corr.opOpdsD]) h1
    (extractvalue_deep _ _ _ _ he k hk)

/-- **`OpDeepAids`' `insertvalue` arm.** -/
theorem opDeep_insertvalue {ty te : dtyp} {y e : exp dtyp} {idxs : List int_syntax}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_InsertValue (ty, y) (te, e) idxs)), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_InsertValue (ty, y) (te, e) idxs)) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_InsertValue (ty, y) (te, e) idxs), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hoy : (ty, y) ∈ Equiv.Corr.opOpdsD (OP_InsertValue (ty, y) (te, e) idxs) := by
    simp [Equiv.Corr.opOpdsD]
  have hoe : (te, e) ∈ Equiv.Corr.opOpdsD (OP_InsertValue (ty, y) (te, e) idxs) := by
    simp [Equiv.Corr.opOpdsD]
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_insertvalue] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  have e1 := keepS_atom5 _ _ _ _ (opd_atomD5 hp hx hc hoy) _ _ _ h1; subst e1
  obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨he, -⟩ := vrun_eou_ret h4
  rcases insertvalue_deep _ _ _ _ _ he k hk with h | h
  · exact opDeep_of_opd hp hx hc hoy h1 h
  · exact opDeep_of_opd hp hx hc hoe h3 h

/-- **`OpDeepAids`' `extractelement` arm.** -/
theorem opDeep_extractelement {ty ti : dtyp} {y i : exp dtyp}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_ExtractElement (ty, y) (ti, i))), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_ExtractElement (ty, y) (ti, i))) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_ExtractElement (ty, y) (ti, i)), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hoy : (ty, y) ∈ Equiv.Corr.opOpdsD (OP_ExtractElement (ty, y) (ti, i)) := by
    simp [Equiv.Corr.opOpdsD]
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_extractelement] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨s3, i1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨he, -⟩ := vrun_eou_ret h4
  exact opDeep_of_opd hp hx hc hoy h1 (extractelement_deep he k hk)

/-- **`OpDeepAids`' `insertelement` arm.** -/
theorem opDeep_insertelement {ty te ti : dtyp} {y e i : exp dtyp}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_InsertElement (ty, y) (te, e) (ti, i))), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_InsertElement (ty, y) (te, e) (ti, i))) x.st v s') :
    ∀ k ∈ dvAidsDeep v, ∃ o ∈ Equiv.Corr.opOpdsD (OP_InsertElement (ty, y) (te, e) (ti, i)), ∃ w,
      EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w := by
  intro k hk
  have hoy : (ty, y) ∈ Equiv.Corr.opOpdsD (OP_InsertElement (ty, y) (te, e) (ti, i)) := by
    simp [Equiv.Corr.opOpdsD]
  have hoe : (te, e) ∈ Equiv.Corr.opOpdsD (OP_InsertElement (ty, y) (te, e) (ti, i)) := by
    simp [Equiv.Corr.opOpdsD]
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_insertelement] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  have e1 := keepS_atom5 _ _ _ _ (opd_atomD5 hp hx hc hoy) _ _ _ h1; subst e1
  obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨s4, eb, h5, h6⟩ := vrun_bind_ret h4
  obtain ⟨hb, -⟩ := vrun_eou_ret h5
  obtain ⟨s5, i1, h7, h8⟩ := vrun_bind_ret h6
  obtain ⟨he, -⟩ := vrun_eou_ret h8
  have hbe : DVALUE_Base eb = e1 := by
    unfold dvalue_to_dvalue_base at hb; split at hb <;> cases hb; rfl
  rcases insertelement_deep he k hk with h | h
  · exact opDeep_of_opd hp hx hc hoy h1 h
  · rw [hbe] at h
    exact opDeep_of_opd hp hx hc hoe h3 h

end Arms

end Equiv.Whole.ArgvSealedF6
