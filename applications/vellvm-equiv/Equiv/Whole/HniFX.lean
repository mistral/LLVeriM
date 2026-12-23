import Equiv.FragmentXMono
import Equiv.Corr.Lower

/-!
# `hni` for F2 … F6 (D-0046)

`GlueF1`'s `hni` (no lowered definition is named as a Vellvm intrinsic: `malloc`, `free`, `llvm.*`)
from `fxfr?`'s last clause, D-0046's, for every `k` and `fr`: `hni_of_fxfr`, and `hni_of_FX` for the
`Prop` fragments `InF2` … `InF6fr`. These are the counterparts of `Whole.F0`'s `hni_of_F1` (and
`hni_of_f1frD`) for a later `equiv_F2`+; no `fxfrD?` exists yet, so they go through `lower`'s names
(`defNamesD_lower`) instead of a D-side checker.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

namespace Equiv.Whole.HniFX

open Equiv.Fragment Equiv.FragX
open Vellvm.Syntax.LLVMAst

/-- `fxfr?`'s D-0046 clause on the program's names. -/
theorem names_of_fxfr {k : Nat} {fr : Bool} {p : Prog} (h : fxfr? k fr p = true) :
    (defNames p).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- **No definition of an F`k` program has a Vellvm intrinsic name**, after lowering (D-0046). -/
theorem hni_of_fxfr {k : Nat} {fr : Bool} {p : Prog} (h : fxfr? k fr p = true) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  have hn := names_of_fxfr h
  rw [← Equiv.Corr.Lower.defNamesD_lower] at hn
  simp only [List.all_eq_true, Bool.not_eq_true'] at hn
  intro d hd
  exact hn _ (List.mem_map_of_mem (f := fun d => d.df_prototype.dc_name) hd)

/-- **`hni` for the fragments F2 … F6** (with or without `freeze`): the statement of `GlueF1`'s
`hni`, for a later `equiv_F2`+. `InF`k`fr p` is `fxfr? k true p = true`, `InF`k` p` is
`fxfr? k false p = true`. -/
theorem hni_of_FX {k : Nat} {fr : Bool} (p : Prog) (hp : fxfr? k fr p = true) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_fxfr hp


theorem hni_of_F2 (p : Prog) (hp : InF2 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F3 (p : Prog) (hp : InF3 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F4 (p : Prog) (hp : InF4 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F5 (p : Prog) (hp : InF5 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F6 (p : Prog) (hp : InF6 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F2fr (p : Prog) (hp : InF2fr p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F3fr (p : Prog) (hp : InF3fr p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F4fr (p : Prog) (hp : InF4fr p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F5fr (p : Prog) (hp : InF5fr p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

theorem hni_of_F6fr (p : Prog) (hp : InF6fr p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_FX p hp

end Equiv.Whole.HniFX
