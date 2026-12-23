import Equiv.Ops.MemInvInitF4
import Equiv.Ops.MainEntryF4Examples

/-!
# The F4 entry glue on `entry_f4.ll`

The chain from Vellvm's run to `MemInv` after the globals' allocations, on
`entry_f4.ll` (`MainEntryF4Examples.P`):

1. `main_args_a4`: `build_main_args` ends in `MemInvVOnlyExamples.a4`;
2. `build_env_split`: `build_global_environment` is `VAllocs a4 ys sA` (sizes `[8, 8, 4]`:
   `putchar`'s slot, `main`'s slot, `@g`), then the stores;
3. `VAllocs.split` at the number of declaration slots: `ysD` (sizes `[8, 8]`) and `ysG` (`[4]`);
4. `entry_a4` and `slots`: `MemInv` across `ysD`, Vellvm-only, LLVM2Lean's memory unchanged;
5. `memInv_loops`: `ysG` paired with LLVM2Lean's `allocGlobal 4 4` for `@g` (`GAllocs`), in the
   same order (`List.Perm.refl`), as `memInv_core` does.

Mutation (`reordered_not_run`): the list with the globals first and the declarations after
(`ysG ++ ysD`, sizes `[4, 8, 8]`) is not the run's list `ys`, so it is not what
`build_env_split` hands to `VAllocs.split`/`memInv_loops`.
`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.EntryGlueF4Examples

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Utils.IntMaps
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Equiv.Sim
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples
open LLVM2Lean.IR (Mem)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- LLVM2Lean's allocation of `@g` (`i32`: 4 bytes, align 4) in the empty memory. -/
def mG1 : LLVM2Lean.IR.Ptr × Mem := (Mem.empty.allocGlobal 4 4 false 0).toOption.get!

theorem mG1_run : Mem.empty.allocGlobal 4 4 false 0 = .ok mG1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The F4 entry glue on `entry_f4.ll`**: Vellvm's run from the interpreter's initial state
through `build_main_args` and `build_global_environment`, cut by `build_env_split` into
`VAllocs a4 (ysD ++ ysG) sA`; the declaration slots `ysD` (sizes `[8, 8]`) are Vellvm-only
(`slots`), and `@g`'s allocation `ysG` (size `[4]`) is paired by `memInv_loops` with
LLVM2Lean's `allocGlobal 4 4`, giving `MemInv` at `sA` and LLVM2Lean's memory after `@g`. -/
theorem chain_P : ∃ (s1 sA s' : FusedS) (a : _) (sD : VState) (ysD ysG : List AllocE) (μ : MemMap),
    TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
      (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1 a ∧
    s1.1 = MemInvVOnlyExamples.a4 ∧
    TopRet (build_global_environment (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)))) s1 s' () ∧
    VAllocs s1.1 (ysD ++ ysG) sA.1 ∧
    VAllocs s1.1 ysD sD ∧ VAllocs sD ysG sA.1 ∧
    ysD.map (·.2.2) = [8, 8] ∧ ysG.map (·.2.2) = [4] ∧
    GAllocs Mem.empty ysG [mG1.1.blk] mG1.2 ∧
    MemInv μ sA.1 mG1.2 := by
  obtain ⟨s1, a, h1, hA, h4⟩ := main_args_a4
  obtain ⟨sA, ys, ws, s', r, hva, ht, -, -, -, -, -, -⟩ :=
    build_env_split (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)))
      (by rw [conv_P]; simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses, exp_block_addresses, term_block_addresses, texps_block_addresses])
      s1 (by rw [conv_P]; decide +kernel) (by rw [conv_P]; decide) (by rw [conv_P]; decide) (fun _ => (v7, bs7))
      (fun g hg => by rw [conv_P] at hg; exact ginit_g g (List.mem_singleton.1 hg)) hA
  have hsz : ys.map (·.2.2) = [8, 8, 4] := by rw [ht.sizes, conv_P]; decide +kernel
  -- the split at the two declaration slots
  have hsplit : ys = ys.take 2 ++ ys.drop 2 := (List.take_append_drop _ _).symm
  have hszD : (ys.take 2).map (·.2.2) = [8, 8] := by rw [List.map_take, hsz]; rfl
  have hszG : (ys.drop 2).map (·.2.2) = [4] := by rw [List.map_drop, hsz]; rfl
  have hva' : VAllocs s1.1 (ys.take 2 ++ ys.drop 2) sA.1 := hsplit ▸ hva
  obtain ⟨sD, hD, hG⟩ := VAllocs.split _ _ hva'
  -- step 0 and the Vellvm-only declaration slots
  obtain ⟨μ0, h0, -, -, -, -, g0, hg0⟩ := entry_a4 (fun _ _ => false)
  rw [← h4] at h0 hg0
  obtain ⟨μ1, h1', -, -, -, g1, hg1⟩ := slots h0 hg0 hD
  -- LLVM2Lean's `@g`
  obtain ⟨y, hy⟩ : ∃ y, ys.drop 2 = [y] :=
    List.length_eq_one_iff.1 (by simpa using congrArg List.length hszG)
  have hy4 : y.2.2 = 4 := by rw [hy] at hszG; simpa using hszG
  have hGA : GAllocs Mem.empty (ys.drop 2) [mG1.1.blk] mG1.2 := by
    rw [hy]
    have hr := mG1_run
    unfold Mem.allocGlobal at hr
    exact .cons y (size := 4) hr (Or.inl (by decide)) (Or.inl (by omega)) (.nil _)
  obtain ⟨-, h2⟩ := memInv_loops h1' hg1 hG hGA (List.Perm.refl _)
  exact ⟨s1, sA, s', a, sD, ys.take 2, ys.drop 2, _, h1, h4, r, hva', hD, hG, hszD, hszG, hGA, h2⟩

set_option maxRecDepth 100000 in
/-- **Mutation**: the list with the globals' allocation first and the declarations' after is not
the run's list (its sizes are `[4, 8, 8]`, the run's `[8, 8, 4]`): `build_env_split` gives
`memInv_loops` Vellvm's order, declarations first. -/
theorem reordered_not_run : ∃ (s1 sA s' : FusedS) (a : _) (ys : List AllocE),
    TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
      (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1 a ∧
    TopRet (build_global_environment (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)))) s1 s' () ∧
    VAllocs s1.1 ys sA.1 ∧ ys.drop 2 ++ ys.take 2 ≠ ys := by
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨sA, ys, ws, s', r, hva, ht, -, -, -, -, -, -⟩ :=
    build_env_split (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)))
      (by rw [conv_P]; simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses, exp_block_addresses, term_block_addresses, texps_block_addresses])
      s1 (by rw [conv_P]; decide +kernel) (by rw [conv_P]; decide) (by rw [conv_P]; decide) (fun _ => (v7, bs7))
      (fun g hg => by rw [conv_P] at hg; exact ginit_g g (List.mem_singleton.1 hg)) hA
  have hsz : ys.map (·.2.2) = [8, 8, 4] := by rw [ht.sizes, conv_P]; decide +kernel
  refine ⟨s1, sA, s', a, ys, h1, r, hva, fun he => ?_⟩
  have := congrArg (List.map (·.2.2)) he
  rw [List.map_append, List.map_drop, List.map_take, hsz] at this
  exact absurd this (by decide)

end Equiv.Ops.EntryGlueF4Examples
