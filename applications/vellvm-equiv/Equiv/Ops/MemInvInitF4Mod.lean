import Equiv.Ops.MemInvInitF4Defs
import Equiv.Whole.BaFX
import Equiv.Corr.FragmentF2

/-!
# `ModF4` from the fragment and the correspondence

`memInv_init_F4_main0`/`memInv_init_F4_argc` (`MemInvInitF4`) take `ModF4 q m` as a premise.
`modF4_of_inF4` derives it for `q = lower p` from the two facts the F4 glue has about the source
program `p`: `InF4 p` (`f4? p = true`) and `CorrP p m` (`Corr (lower p) m ∧ ProtoRel p m`). No
extra premise is needed.

* `globals`, `noKernel`: `Corr`'s (`CorrWith.globals`, `CorrWith.kernels`).
* `nodup`: `fxfr?`'s `names.Nodup`, on `defNames p ++ decls ++ globals`; `lower` keeps the names
  (`defNamesD_lower`, `lower_declNames`, `lower_globalNames`) and `ModF4` lists the same names in
  another order (`List.Perm.nodup_iff`).
* `ok`, the type: `globalOk 4` gives `memTyOk 4` and `padFree` of the source type; `byteTy_ft`
  makes them `byteTy` of the lowered type (`memTyOk 4` has no `ptr` and no floating-point type,
  `padFree`'s `layoutPF` no empty vector, which `byteTy` excludes).
* `ok`, the initialiser: `globalOk 4` only gives `atomX 4`, which also
  admits `null` and a global's address `@x`; these are not `atomD2`. They are excluded by typing,
  not syntax: `GlobalRel`'s `ConstRel` relates `null` and `@x` (`null`, `global`, `func`, `decl`)
  only at `ptr`, which is not `byteTy`, and aggregates pass `byteTy` down to their elements through
  `ConstRel`'s type ties (`atomD2_of_constRel`). `splat` is `ConstRel`-related at a `byteTy` vector
  but not `atomX 4` (no `EXP_Splat` clause), so both facts are used.

The instances are in `MemInvInitF4ModExamples`.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Corr (atomD2 atomD2L tyD2 ConstRel ConstsRel lower)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false

namespace ModF4Of

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Ops.LayoutMemTy (byteTy byteTyL)

theorem byteTyL_iff : ∀ ts : List dtyp, byteTyL ts = true ↔ ∀ t ∈ ts, byteTy t = true
  | [] => by simp [byteTyL]
  | t :: ts => by simp [byteTyL, byteTyL_iff ts]

theorem memTyOk4_cases {t : typ} (h : memTyOk 4 t = true) :
    (∃ sz, t = TYPE_I sz ∧ byteWidth sz = true) ∨
    (∃ n sz, t = TYPE_Vector n (TYPE_I sz) ∧ byteWidth sz = true) ∨
    (∃ n u, t = TYPE_Array n u ∧ memTyOk 4 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ memTyOkL 4 ts = true) := by
  unfold memTyOk at h
  split at h <;> simp_all <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, h⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, h.2⟩

theorem layoutFields_isSome : ∀ (ts : List typ) (o mx : Nat) (r : Nat × Nat),
    layoutFields ts o mx = some r → ∀ t ∈ ts, (layoutPF t).isSome = true
  | [], _, _, _, _ => by simp
  | t :: ts, o, mx, r, h => by
    intro u hu
    rw [layoutFields] at h
    split at h
    · rename_i sz al hl
      split at h
      · cases h
      · rcases List.mem_cons.1 hu with rfl | hu
        · rw [hl]; rfl
        · exact layoutFields_isSome ts _ _ r h u hu
    · cases h

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- `memTyOk 4` and `padFree` give `byteTy` after `typ_to_dtyp`: `memTyOk 4` has no `ptr` and no
floating-point type, `padFree` (`layoutPF`'s `b > 0`) no empty vector. -/
theorem byteTy_ft : (t : typ) → memTyOk 4 t = true → (layoutPF t).isSome = true →
    byteTy (τ t) = true
  | t, h, hp => by
    rcases memTyOk4_cases h with ⟨sz, rfl, hw⟩ | ⟨n, sz, rfl, hw⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_I]; simpa [byteTy] using hw
    · rw [Equiv.Corr.typ_to_dtyp_VecI]
      simp only [layoutPF, hw, Bool.true_and] at hp
      simp only [byteTy, hw, Bool.and_true, decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
      · simp [h0] at hp
      · exact h0
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]; simp only [byteTy]
      simp only [layoutPF, Option.isSome_map] at hp
      exact byteTy_ft u hu hp
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]; simp only [byteTy]
      simp only [layoutPF] at hp
      split at hp
      · rename_i r hr
        exact byteTyL_ft ts hts (layoutFields_isSome ts 0 1 _ hr)
      · cases hp
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem byteTyL_ft : (ts : List typ) → memTyOkL 4 ts = true →
    (∀ t ∈ ts, (layoutPF t).isSome = true) → byteTyL (ts.map τ) = true
  | [], _, _ => rfl
  | t :: ts, h, hp => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, byteTyL, Bool.and_eq_true]
    exact ⟨byteTy_ft t h.1 (hp t List.mem_cons_self),
      byteTyL_ft ts h.2 (fun u hu => hp u (List.mem_cons_of_mem _ hu))⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end


theorem byteTy_vec {b : Bool} {n : N} {de : dtyp} (h : byteTy (.DTYPE_Array b n de) = true) :
    byteTy de = true := by
  cases b
  · simpa [byteTy] using h
  · revert h; unfold byteTy; split <;> simp_all [byteTy]

theorem byteTy_ptr : byteTy (.DTYPE_Base .DTYPE_Pointer) = false := rfl

mutual
/-- **The initialiser is an F2 atom**: an `atomX 4`
expression, lowered, related by `ConstRel` at a `byteTy` type, is `atomD2`. `atomX 4` alone also
admits `null` and the address of a global (`EXP_Ident (ID_Global _)`), which are not `atomD2`;
they are excluded by typing: `ConstRel` relates them only at `ptr` (`null`, `global`, `func`,
`decl`), and `byteTy ptr = false`. Aggregates recurse, their element types being `byteTy` by
`ConstRel`'s ties (`struct`: the field types; `array`/`cstring`/`vector`: the element type). -/
theorem atomD2_of_constRel {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    (e : exp typ) → atomX 4 gl e = true → ∀ {dt c}, ConstRel m dt (ft_exp (τ) e) c →
    byteTy dt = true → atomD2 (ft_exp (τ) e) = true
  | e, h, _, _, hc, hb => by
    cases e <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl) | skip
    all_goals first
      | (rename_i id; cases id <;> first | (rw [ft_exp]; rfl) | skip
         all_goals (rw [ft_exp] at hc; cases hc <;> simp [byteTy] at hb; done))
      | (rename_i f; rcases f with _ | ⟨t, _⟩ <;> try cases t
         all_goals (simp [atomX, atom] at h; done))
      | (rw [ft_exp] at hc; cases hc <;> simp [byteTy] at hb; done)
      | (rename_i fs
         simp only [atomX, Bool.and_eq_true] at h
         rw [ft_exp] at hc ⊢; simp only [atomD2, tfmap_TFunctor_list] at hc ⊢
         cases hc
         all_goals first
           | (rename_i hd hcs; subst hd; simp only [byteTy] at hb
              exact atomD2L_of_constsRel fs h.2 hcs
                (fun x hx => (byteTyL_iff _).1 hb x.1 (List.mem_map_of_mem hx)))
           | (rename_i hall _ _ hcs; simp only [byteTy] at hb
              exact atomD2L_of_constsRel fs h.2 hcs (fun x hx => (hall x hx) ▸ hb))
           | (rename_i hall _ hcs
              exact atomD2L_of_constsRel fs h.2 hcs (fun x hx => (hall x hx) ▸ byteTy_vec hb))
           | (rename_i hall _ hcs; simp only [byteTy] at hb
              exact atomD2L_of_constsRel fs h.2 hcs (fun x hx => (hall x hx) ▸ hb)))
termination_by e => sizeOf e
theorem atomD2L_of_constsRel {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    (fs : List (typ × exp typ)) → atomXL 4 gl fs = true → ∀ {cs},
    ConstsRel m (fs.map (ft_exp.ftexp (τ))) cs →
    (∀ x ∈ fs.map (ft_exp.ftexp (τ)), byteTy x.1 = true) →
    atomD2L (fs.map (ft_exp.ftexp (τ))) = true
  | [], _, _, _, _ => rfl
  | (t, e) :: r, h, cs, hcs, hb => by
    simp only [atomXL, Bool.and_eq_true] at h
    simp only [List.map_cons, ft_exp.ftexp] at hcs hb ⊢
    simp only [atomD2L, Bool.and_eq_true]
    cases hcs with
    | cons hc hcs' =>
      have hb0 := hb _ List.mem_cons_self
      exact ⟨⟨Equiv.Ops.GInitF4.tyD2_of_byteTy _ hb0, atomD2_of_constRel e h.1.2 hc hb0⟩,
        atomD2L_of_constsRel r h.2 hcs' (fun x hx => hb x (List.mem_cons_of_mem _ hx))⟩
termination_by fs => sizeOf fs
end

end Env


theorem forall2_mem_left {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem decls_resolve (p : Prog) :
    ((resolve_module_refs p).flatMap declarations_of).map (·.dc_name) = (decls p).map (·.dc_name) := by
  unfold resolve_module_refs
  generalize metadata_defs p = D; generalize attribute_groups p = G; generalize callee_attrs p = C
  induction p with
  | nil => rfl
  | cons t q ih => cases t <;> simp_all [declarations_of, decls, expand_declaration]

theorem lower_declNames (p : Prog) :
    (lower p).m_declarations.map (·.dc_name) = (decls p).map (·.dc_name) := by
  rw [Equiv.Corr.Lower.lower_eq, ← decls_resolve]
  simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities, List.map_map]
  rfl

theorem lower_globalNames (p : Prog) :
    (lower p).m_globals.map (·.g_ident) = (globals p).map (·.g_ident) := by
  rw [Whole.BaFX.lower_globals', List.map_map]; rfl

end ModF4Of

open ModF4Of Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs in
/-- **`ModF4` from the fragment and the correspondence**: for
a program `p` of F4 whose lowering `Corr`-relates to `m` (`CorrP p m`), `ModF4 (lower p) m`.
`globals`, `noKernel`: `Corr`'s. `nodup`: `fxfr?`'s `names.Nodup` (same names, other order, kept
by `lower`). `ok`: `globalOk 4` gives `memTyOk 4`, `padFree` and an `atomX 4` initialiser;
`byteTy_ft` turns the first two into `byteTy` of the lowered type, and `atomD2_of_constRel` the
third into `atomD2`, with `GlobalRel`'s `ConstRel` excluding `null` and global addresses (typing:
they are related only at `ptr`, not a `byteTy`). -/
theorem modF4_of_inF4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) : ModF4 (lower p) m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hp' := hp
  unfold Equiv.Fragment.InF4 Equiv.FragX.f4? Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, hnd⟩, -⟩, -⟩, -⟩ := hp'
  refine ⟨hw.globals, ?_, ?_, hw.kernels⟩
  · intro g hg
    obtain ⟨gl, -, hrel⟩ := forall2_mem_left hw.globals hg
    obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hcr⟩, -⟩ := hrel
    have hg' := hg
    rw [Whole.BaFX.lower_globals'] at hg'
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
    have hok := htle _ (Whole.BaFX.mem_globals hg0)
    simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, Nat.le_refl, true_and] at hok
    simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, hx⟩, -⟩ := hok
    have hbt := byteTy_ft ((resolve_module_refs p).flatMap type_defs_of) g0.g_typ hmt hpf
    refine .inl ⟨?_, hbt⟩
    intro e' he'
    rw [he] at he'; cases he'
    revert he hcr hx
    rcases g0 with ⟨_, _, _, ge, _, _, _⟩
    cases ge with
    | none => intro he; cases he
    | some e0 =>
      intro he hcr hx
      simp only [tfmap, Option.some.injEq] at he hcr ⊢
      subst he
      exact atomD2_of_constRel _ e0 hx hcr hbt
  · have h1 : (lower p).m_declarations.map dc_name = (Equiv.FragX.decls p).map (·.dc_name) :=
      lower_declNames p
    have h2 : ((lower p).m_definitions.map df_prototype).map dc_name = Equiv.Fragment.defNames p := by
      rw [List.map_map]; exact Equiv.Corr.Lower.defNamesD_lower p
    rw [List.map_append, h1, h2, lower_globalNames]
    simp only [decide_eq_true_eq] at hnd
    refine (List.Perm.nodup_iff ?_).1 hnd
    exact List.Perm.append_right _ (List.perm_append_comm)
end Equiv.Ops.MemInvInitF4
