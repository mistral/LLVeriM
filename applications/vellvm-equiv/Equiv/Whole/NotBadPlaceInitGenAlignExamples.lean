import Equiv.Whole.NotBadPlaceInitGenAlign
import Equiv.Ops.MemInvInitF4LogExamples
import Equiv.Whole.GlobalAlignF4
import Equiv.Whole.GlueF6FullExamples

/-!
# Rule 6 for `globalsSized_of_modF4'`

* **Instance.** `entry_f4.ll` (`qP`, one global `@g = global i32 7`): `GlobalsAlignTy qP` by the
  kernel, and `globalsSized_of_modF4' modF4_P hnt_P hna_P` gives `GlobalsSized qP`
  (`globalsSized_P'`), with no evaluation of `globalAlignL` or `declAlign`.
* **Mutation (D-0053).** `D-0053.ll` (`@a = global i8 1`, `@g = global {i8} { i8 5 }`) satisfies
  every other premise: `ModF4` (`GlobalAlignF4.modF4_d53`), `GlobalsNoTail`, and no `align`
  (`hnt_d53`, `hna_d53`). It is in F4 (`GlobalAlignF4.inF4_d53`) and in F6
  (`GlueF6FullExamples.inF6_d53`). `GlobalsAlignTy` fails at `@g` (`Ty.globalAlign` of `{i8}` is
  8, its ABI alignment 1), and so does `GlobalsSized` (`not_globalsSized_d53`): LLVM2Lean places
  `@g` 8-aligned and Vellvm 1-aligned. So `GlobalsAlignTy` cannot be dropped, and the alignment
  half of `GlobalsSized` is not derivable from the fragment.

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.NotBadPlaceInitGenAlignExamples
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.NotBadPlaceInitGen
set_option autoImplicit false

open Equiv.Ops.MemInvInitF4Examples (qP modF4_P qP_globals) in
/-- `entry_f4.ll`'s `i32` global: `Ty.globalAlign` 4 divides the ABI alignment 4. -/
theorem globalsAlignTy_P : GlobalsAlignTy qP := by
  rw [GlobalsAlignTy, qP_globals]; intro g hg tl ht
  simp only [List.mem_singleton] at hg; subst hg
  have h : Equiv.Bridge.toTy? Equiv.Ops.MainEntryF4Examples.gG.g_typ = some (.int 32) := by
    decide +kernel
  rw [h, Option.some.injEq] at ht; subst ht
  decide +kernel

open Equiv.Ops.MemInvInitF4Examples (qP modF4_P) in
open Equiv.Ops.MemInvInitF4LogExamples (hnt_P hna_P) in
/-- Instance: `GlobalsSized` on `entry_f4.ll` from `globalsSized_of_modF4'`. -/
theorem globalsSized_P' : GlobalsSized qP :=
  globalsSized_of_modF4' modF4_P hnt_P hna_P globalsAlignTy_P

section d53
open Equiv.Corr (lower)
open Equiv.Whole.GlobalAlignF4

set_option maxRecDepth 100000 in
/-- `D-0053.ll`'s globals have no `align`. -/
theorem hna_d53 : ∀ g ∈ (lower d53P).m_globals,
    Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none := by
  rw [lower_d53]; decide +kernel

set_option maxRecDepth 100000 in
/-- `D-0053.ll`'s globals (`i8`, `{i8}`) have no tail padding on Vellvm's side. -/
theorem hnt_d53 : Equiv.Ops.MemInvInitF4.GlobalsNoTail (lower d53P) := by
  rw [Equiv.Ops.MemInvInitF4.GlobalsNoTail, lower_d53, d53V_globals]; intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide +kernel

/-- **Mutation**: `GlobalsAlignTy` fails on `D-0053.ll` (`{i8}`: `Ty.globalAlign` 8, ABI 1). -/
theorem not_globalsAlignTy_d53 : ¬ GlobalsAlignTy (lower d53P) := by
  intro h
  have hg : d53G ∈ (lower d53P).m_globals := by rw [lower_d53]; exact d53G_mem
  have ht : Equiv.Bridge.toTy? d53G.g_typ = some (.struct false [.int 8]) := by
    rw [d53_typs.2]; rfl
  have := h d53G hg _ ht
  revert this; decide +kernel

/-- … and so does `GlobalsSized`, although `ModF4`, `GlobalsNoTail` and no `align` hold: the
`GlobalsAlignTy` premise of `globalsSized_of_modF4'` cannot be dropped. -/
theorem not_globalsSized_d53 : ¬ GlobalsSized (lower d53P) := by
  intro h
  have hgood : ∀ g ∈ (lower d53P).m_globals, ∃ t, Equiv.Ops.LayoutMemTy.Good g.g_typ t :=
    fun g hg => good_of_tyOk (tyOk_of_modF4 modF4_d53 g hg)
  exact not_globalsAlignTy_d53
    ((globalsAlignOk_iff_good hgood hna_d53).1 (globalsSized_iff.1 h).2)

/-- The mutation's other premises, together. -/
theorem d53_premises : Equiv.Ops.MemInvInitF4.ModF4 (lower d53P) d53M ∧
    Equiv.Ops.MemInvInitF4.GlobalsNoTail (lower d53P) ∧
    (∀ g ∈ (lower d53P).m_globals,
      Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none) ∧
    Equiv.Fragment.InF4 d53P ∧ Equiv.Fragment.InF6 d53P :=
  ⟨modF4_d53, hnt_d53, hna_d53, inF4_d53, Equiv.Whole.GlueF6FullExamples.inF6_d53⟩

end d53

end Equiv.Whole.NotBadPlaceInitGenAlignExamples
