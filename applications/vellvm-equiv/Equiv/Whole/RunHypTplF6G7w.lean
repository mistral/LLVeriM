import Equiv.Whole.RunHypTplF6
import Equiv.Whole.RunHypF6G7wStatic
import Equiv.FragmentXExamples

/-!
# `g7w_memcpy.ll` through the template's library step

The rule-6 instance of the widened `Layout.nouser` and
the obligation `TplLib` (`RunHypTplF6`), on the probe that needs them, `g7w_memcpy.ll`
(`MemIntrReachedF6.g7wP`): its entry block calls `llvm.memcpy` twice and `malloc` once, then `br`s to
two `ret` blocks.

* `g7wLayout`: `bs = [g7wB0, g7wB1, g7wB2]`; every instruction is a non-call or an intrinsic call
  (`g7w_nouser_b0`, by `decide`).
* `g7wI`: the smallest table, `k ≤ (b.blk_code).length`. It carries no memory fact, so it only
  exercises the reach part; the consumers' tables replace it.
* `reach_g7w_tpl`: every `Reach6` position of `g7w_memcpy.ll` satisfies `TInv g7wLayout g7wI`, by
  `reach6_tpl` with a non-vacuous `TplLib` (`g7w_lib`: the run passes the three calls).
* `g7w_tpl_at_memcpy`: a reached position at the first `llvm.memcpy` (`g7w_memcpy_reached`) satisfies
  the invariant, with an intrinsic head.
* Mutation `g7w_not_callFree`: the old `nocall` layout (no call at all) fails on `g7wB0`, which is
  what the widening is for. `putsCall_not_nouser`: the widened `nouser` still fails on
  `putscall.ll`'s `@puts` call (not an intrinsic).
-/

namespace Equiv.Whole.RunHypTplF6G7w
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.MemIntrReachedF6 (g7wP g7wV g7wDf g7wB0 lower_g7w g7w_facts)
open Equiv.Whole.RunHypF6G7wStatic (g7wB1 g7wB2 g7w_blks)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 10000 in
/-- Every instruction of `g7w_memcpy.ll`'s entry block is a non-call or an intrinsic call. -/
theorem g7w_nouser_b0 : ∀ i ∈ g7wB0.blk_code, isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

/-- **`g7w_memcpy.ll`'s layout**: its three blocks; the entry block's calls are `llvm.memcpy` and
`malloc`. -/
def g7wLayout : Layout g7wP where
  df := g7wDf
  b0 := g7wB0
  bs := [g7wB0, g7wB1, g7wB2]
  defs := by rw [lower_g7w]; exact g7w_facts.1
  find0 := g7w_facts.2.1
  mem0 := List.mem_cons_self
  nouser := fun b hb i hi => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact g7w_nouser_b0 i hi
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [g7w_blks.2.1] at hi; cases hi
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [g7w_blks.2.2] at hi; cases hi
    · cases hb

/-- **The smallest table**: the index is within the block. -/
def g7wI (b : block dtyp) (k : Nat) (_ : VPos) : Prop := k ≤ b.blk_code.length

theorem le_of_drop_cons {b : block dtyp} {k : Nat} {i : VInstrT} {c : code dtyp}
    (hd : b.blk_code.drop k = i :: c) : k + 1 ≤ b.blk_code.length := by
  have : (b.blk_code.drop k).length ≠ 0 := by rw [hd]; simp
  rw [List.length_drop] at this
  omega

theorem g7w_entry : TplEntry g7wLayout g7wI := fun _ _ _ _ _ _ _ _ => Nat.zero_le _

theorem g7w_instr : TplInstr g7wLayout g7wI := fun _ _ _ _ _ _ _ _ _ _ _ hd _ _ _ _ =>
  le_of_drop_cons hd

/-- **The library obligation on `g7w_memcpy.ll`**: met at its three intrinsic calls. -/
theorem g7w_lib : TplLib g7wLayout g7wI := fun _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ _ _ _ =>
  le_of_drop_cons hd

theorem g7w_jump : TplJump g7wLayout g7wI := by
  intro F b k x tgt b' s' s'' _ _ _ _ _ _ _ _ hfind _ _
  refine ⟨?_, Nat.zero_le _⟩
  have hm := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
  show b' ∈ [g7wB0, g7wB1, g7wB2]
  rw [← g7w_blks.1]
  exact hm

/-- **Every reached position of `g7w_memcpy.ll` satisfies the template invariant**, through its
two `llvm.memcpy` calls and its `malloc` (`TplLib`), and its `br` (`TplJump`). -/
theorem reach_g7w_tpl : ∀ F x, Reach6 g7wP F x → TInv g7wLayout g7wI x :=
  reach6_tpl g7wLayout g7wI g7w_entry g7w_instr g7w_lib g7w_jump

set_option maxRecDepth 10000 in
/-- **Mutation**: `g7w_memcpy.ll`'s entry block has a call, so the call-free layout (the template's
`nocall` before this row, and `tplLib_of_callFree`'s premise) does not hold of it. -/
theorem g7w_not_callFree : ¬ ∀ i ∈ g7wB0.blk_code, isCall i = false := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- **Mutation of `nouser`**: `putscall.ll`'s entry block calls `@puts`,
which is not one of Vellvm's intrinsics (`libIntr? = none`), so the widened layout still excludes
it: a library-IO call is not a `TplLib` step. -/
theorem putsCall_not_nouser :
    ¬ ∀ i ∈ ((blks (df_instrs (lower Equiv.FragmentXExamples.putsCallP).m_definitions[0]!))[0]!
        ).blk_code,
      isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

/-- **A reached instance at an intrinsic head**: `MemIntrReachedF6.g7w_memcpy_reached`'s position, at
the first `llvm.memcpy` (the site `cpI`), satisfies the template invariant, and its head is an
intrinsic call, the case `TplLib` covers. So `reach_g7w_tpl` is not vacuous there. -/
theorem g7w_tpl_at_memcpy : ∃ (F : FTab) (x : VPos), Reach6 g7wP F x ∧ TInv g7wLayout g7wI x ∧
    ∃ i c, x.top.code = i :: c ∧ (GlueF4.libIntr? i).isSome = true := by
  obtain ⟨F, x, -, -, -, hR, ⟨md, c, hc⟩, -⟩ := Equiv.Whole.MemIntrReachedF6.g7w_memcpy_reached
  exact ⟨F, x, hR, reach_g7w_tpl F x hR, _, c, hc, rfl⟩

end Equiv.Whole.RunHypTplF6G7w
