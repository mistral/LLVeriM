import Equiv.Ops.MemInvInitF4Align
import Equiv.Ops.MemInvInitF4LogExamples

/-!
# Vellvm's globals are `declAlign`-aligned on a program (rule-6 instance of `MemInvInitF4Align`)

On `entry_f4.ll` (`qP`/`mP` of `MemInvInitF4Examples`; one global `@g = global i32 7`):
`globalsAligned_P` is `globalsAligned_of_vpre` at Vellvm's actual entry state `s0`, and
`globalsAligned_P_bound` shows it is not vacuous there: `@g` is bound to a pointer, at an address
that is a multiple of 4 (`declAlign i32 [] = 4`). The lemma has no premise beyond `vpre_split`'s, so
there is no premise to mutate.

`#print axioms globalsAligned_P_bound`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MemInvInitF4AlignExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `GlobalsAligned` at `entry_f4.ll`'s entry. -/
theorem globalsAligned_P : ∃ s0, VPre qP s0 ∧ GlobalsAligned qP s0.2.2 := by
  obtain ⟨s0, hV, -⟩ := vpre_P
  exact ⟨s0, hV, globalsAligned_of_vpre modF4_P hba_P hV⟩

/-- `i32`'s `declAlign` is 4. -/
theorem declAlign_i32 : (Equiv.Whole.RunHypF3.declAlign (.DTYPE_Base (.DTYPE_I 32)) []).toNat = 4 := by
  decide +kernel

/-- Not vacuous: `@g` is bound to a pointer whose address is a positive multiple of 4. -/
theorem globalsAligned_P_bound : ∃ s0 pv, VPre qP s0 ∧
    RM.find gG.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
    (Equiv.Whole.RunHypF3.declAlign gG.g_typ []).toNat = 4 ∧ (4 : Int) ∣ pv.1.toInt := by
  obtain ⟨s0, hV, hA⟩ := globalsAligned_P
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := MemInvInitF4.vpre_split modF4_P hba_P hV
  have h0 : 0 < qP.m_globals.length := by rw [qP_globals]; decide
  obtain ⟨y, -, hl, -, -⟩ := hS.glob 0 h0
  have hg0 : qP.m_globals[0] = gG := by simp [qP_globals]
  rw [hg0] at hl
  have hmem : gG ∈ qP.m_globals := by rw [qP_globals]; simp
  have hd : (Equiv.Whole.RunHypF3.declAlign gG.g_typ []).toNat = 4 := by
    decide +kernel
  obtain ⟨-, hdv⟩ := hA gG hmem _ hl
  rw [hd] at hdv
  exact ⟨s0, _, hV, hl, hd, by exact_mod_cast hdv⟩

end Equiv.Ops.MemInvInitF4AlignExamples
