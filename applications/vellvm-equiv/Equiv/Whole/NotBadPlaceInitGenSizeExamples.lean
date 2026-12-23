import Equiv.Whole.NotBadPlaceInitGenSize
import Equiv.Ops.MemInvInitF4LogExamples

/-!
# rule 6 for `globalsSizeOk_of_modF4`

* **Instance.** `entry_f4.ll` (`qP`/`mP`, one global `@g = global i32 7`):
  `globalsSizeOk_of_modF4 modF4_P hnt_P`, so `GlobalsSizeOk qP`; with `hna_P` (no `align`) the
  alignment half also holds there, giving `GlobalsSized qP` (`globalsSized_P`).
* **Mutation.** `qV3`, one global `@v = global <3 x i8> zeroinitializer`. Its type passes
  `ModF4.ok`'s type clause (`byteTy`), so `globalsSizeOk_of_tyOk`'s first premise holds
  (`tyOk_qV3`), but `GlobalsNoTail` fails (Vellvm's alloc size 4, store size 3) and so does the
  conclusion: LLVM2Lean's alloc size is 4 (`not_globalsSizeOk_qV3`). So `GlobalsNoTail` cannot be
  dropped: `ModF4` alone does not give the size half.

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.NotBadPlaceInitGenSizeExamples
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.NotBadPlaceInitGen
set_option autoImplicit false

open Equiv.Ops.MemInvInitF4Examples (qP mP modF4_P qP_globals) in
open Equiv.Ops.MemInvInitF4LogExamples (hnt_P) in
/-- Instance: the size half on `entry_f4.ll`. -/
theorem globalsSizeOk_P : GlobalsSizeOk Equiv.Ops.MemInvInitF4Examples.qP :=
  globalsSizeOk_of_modF4 modF4_P hnt_P

open Equiv.Ops.MemInvInitF4Examples (qP_globals) in
/-- … and `GlobalsSized` there, the alignment half by evaluation (`i32`, no `align`: 4 ∣ 4). -/
theorem globalsSized_P : GlobalsSized Equiv.Ops.MemInvInitF4Examples.qP := by
  refine globalsSized_iff.2 ⟨globalsSizeOk_P, ?_⟩
  rw [qP_globals]; intro g hg tl ht
  simp only [List.mem_singleton] at hg; subst hg
  have h : Equiv.Bridge.toTy? Equiv.Ops.MainEntryF4Examples.gG.g_typ = some (.int 32) := by
    decide +kernel
  rw [h, Option.some.injEq] at ht; subst ht
  decide +kernel

/-- The mutation's type: `<3 x i8>`. -/
def v3 : dtyp := .DTYPE_Array true 3 (.DTYPE_Base (.DTYPE_I 8))

/-- The mutation's global: `@v = global <3 x i8> zeroinitializer`. -/
def gV3 : global dtyp :=
  { g_ident := Name (string.ofString "v"), g_typ := v3, g_constant := false,
    g_exp := some EXP_Zero_initializer,
    g_externally_initialized := false, g_alias := false, g_annotations := [] }

/-- A module whose only global is `gV3`. -/
def qV3 : mcfg dtyp :=
  { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
    m_globals := [gV3], m_declarations := [], m_definitions := [] }

/-- `ModF4.ok`'s type clause holds at the mutation (`<3 x i8>` is a byte type) … -/
theorem tyOk_qV3 : ∀ g ∈ qV3.m_globals,
    Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true ∨ Equiv.Corr.memTyD5 g.g_typ = true := by
  intro g hg; simp only [qV3, List.mem_singleton] at hg; subst hg
  exact Or.inl (by decide +kernel)

/-- … `GlobalsNoTail` does not (Vellvm: alloc size 4, store size 3) … -/
theorem not_globalsNoTail_qV3 : ¬ Equiv.Ops.MemInvInitF4.GlobalsNoTail qV3 := by
  intro h
  have := h gV3 (by simp [qV3])
  revert this; decide +kernel

/-- … and neither does the conclusion: LLVM2Lean's alloc size of `<3 x i8>` is 4, Vellvm's store
size 3. So `globalsSizeOk_of_tyOk`'s `GlobalsNoTail` premise cannot be dropped. -/
theorem not_globalsSizeOk_qV3 : ¬ GlobalsSizeOk qV3 := by
  intro h
  have ht : Equiv.Bridge.toTy? gV3.g_typ = some (.vec 3 (.int 8)) := by decide +kernel
  have := h gV3 (by simp [qV3]) _ ht
  revert this; decide +kernel

end Equiv.Whole.NotBadPlaceInitGenSizeExamples
