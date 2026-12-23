import Equiv.Sim.FreeSim4
import Equiv.Ops.HeapRootsExamples

/-!
# `FreeSim4.FreeRoot` on `free(malloc(16))` and on a double free (rule 6)

`FreeRoot μ σ s l x` (`FreeSim4.lean`) is `freeCall_sim4'`'s premise: the freed local `x` holds
Vellvm's `(addr, some [aid])`, `μ` maps `aid` to an alive, `NofreeYoung` heap `malloc` block of
positive size, and every pointer of Vellvm's heap root at `addr` is `aid`'s.

* **Instance** (`freeRoot_inst`): after `%p = malloc(16)` on both sides from the initial states
  (Vellvm's `final malloc16V`, allocation 1 at address 8; LLVM2Lean's `s1`, block 1), with
  `μ = free16μ = {1 ↦ (1, 8)}` and `%p ↦ (8, some [1])`. `freeRoot_inst'` gets the same through
  `FreeRootF4.freeRoot_of_rootVal`'s ingredients (`HeapRootsExamples.rootVal_s1`).
* **Mutation** (`not_freeRoot_twice`): after `free(%p)` on both sides (`final free16V`, and
  LLVM2Lean's `Mem.free` of `q1`, which sets block 1 to `.freed`), the same local, `μ` and pointer
  no longer satisfy `FreeRoot`: block 1 is not alive. So a second `free(%p)` (a double free, UB on
  both sides, `free_twice_fails`) is outside `freeCall_sim4'`'s premise, as intended.
-/

namespace Equiv.Sim.FreeRootExamples
open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Bridge.MemExamples Equiv.Ops
open Equiv.Ops.HeapExamples (malloc16V malloc16L free16V free16μ)
open Equiv.Ops.HeapCallExecExamples (s1 q1)
open Equiv.Ops.HeapCallCloseExamples (young_s1)
open Equiv.Sim.FreeSim4 (FreeRoot)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The freed local `%p`. -/
def xp : raw_id := .Name (string.ofString "p")

/-- Vellvm's locals after `%p = malloc(16)`: `%p ↦ (8, some [1])`. -/
def lp : local_env :=
  Maps.add xp (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) Maps.empty

theorem lp_xp : Maps.lookup xp lp = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) :=
  Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-- The block's record after `malloc(16)`: a 16-byte alive `malloc` block. -/
theorem meta1_s1 : ∃ k, s1.mem.meta? 1 = some k ∧ k.kind = .heap .malloc ∧ k.live = .alive ∧
    0 < k.size := by
  have h : (malloc16L.meta? 1).map (fun k => (k.size, decide (k.kind = .heap .malloc),
      decide (k.live = .alive))) = some (16, true, true) := by decide +kernel
  cases hk : malloc16L.meta? 1 with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
    exact ⟨k, hk, h.2.1, h.2.2, by omega⟩

/-- Vellvm's one heap root at address 8 after `malloc(16)` is allocation 1's. -/
theorem root8_malloc : ∀ ps, Vellvm.Utils.IntMaps.lookup (Z.ofInt 8) (heapV (final malloc16V)) = some ps →
    ∀ p ∈ ps, VPtr.aid? p = some (N.ofNat 1) := by
  have h : (Vellvm.Utils.IntMaps.lookup (Z.ofInt 8) (heapV (final malloc16V))).map
      (·.all (VPtr.aid? · == some (N.ofNat 1))) = some true := by decide +kernel
  intro ps hps p hp
  rw [hps] at h
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, beq_iff_eq] at h
  exact h p hp

/-- **Instance**: `free(%p)` after `%p = malloc(16)` satisfies `FreeRoot`. -/
theorem freeRoot_inst : FreeRoot free16μ (final malloc16V) s1 lp xp := by
  obtain ⟨k, hk, hkind, hlive, hsize⟩ := meta1_s1
  exact ⟨Z.ofInt 8, N.ofNat 1, 1, k, lp_xp, by decide +kernel, by decide +kernel, hk, hkind, hlive,
    hsize, young_s1, root8_malloc⟩

/-- The same instance, through `HeapRoots.RootVal` (`rootVal_s1`, the roots invariant's content). -/
theorem freeRoot_inst' : FreeRoot free16μ (final malloc16V) s1 lp xp := by
  obtain ⟨aid, hv, hι, -, hpos, ⟨k, hk, hkind⟩, hyoung⟩ := Equiv.Ops.HeapRootsExamples.rootVal_s1
  simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true, true_and] at hv
  subst hv
  obtain ⟨k', hk', -, hlive, hsize⟩ := meta1_s1
  rw [hk] at hk'; cases hk'
  exact ⟨_, _, _, k, lp_xp, hι, hpos, hk, hkind, hlive, hsize, hyoung, root8_malloc⟩

/-- LLVM2Lean's state after `free(%p)`: `Mem.free` of block 1 (`setLive 1 .freed`). -/
def s2 : LLVM2Lean.IR.St := { s1 with mem := ok (malloc16L.free .malloc (.val q1)) }

/-- The `free` succeeded on both sides (so `s2` and `final free16V` are the real states). -/
theorem free_ok : (runMem free16V Vellvm.Semantics.Interfaces.Memory.initial_state).isSome = true ∧
    (malloc16L.free .malloc (.val q1)).toOption.isSome = true := by
  decide +kernel

/-- After the `free`, block 1 is no longer alive. -/
theorem meta1_s2 : (s2.mem.meta? 1).map (fun k => decide (k.live = .alive)) = some false := by
  decide +kernel

/-- **Mutation** (double free): after `free(%p)`, a second `free(%p)` fails `FreeRoot`. -/
theorem not_freeRoot_twice : ¬ FreeRoot free16μ (final free16V) s2 lp xp := by
  rintro ⟨addr, aid, b, k, hl, hι, -, hk, -, hlive, -⟩
  have hl' : Maps.lookup xp lp = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := hl
  rw [lp_xp] at hl'
  cases hl'
  have hb : free16μ.ι.blockOf (N.ofNat 1) = some (1, Z.ofInt 8) := by decide +kernel
  rw [hb] at hι
  simp only [Option.some.injEq, Prod.mk.injEq] at hι
  obtain ⟨rfl, -⟩ := hι
  have h := meta1_s2
  rw [hk] at h
  simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at h
  exact h hlive

/-- Vellvm's `free(%p); free(%p)`. -/
def free2V : Vellvm.Semantics.Interfaces.Memory.memM Unit := do
  let p ← malloc16V
  Vellvm.Semantics.Implementations.Memory.handle_free [.DVALUE_Pointer p]
  Vellvm.Semantics.Implementations.Memory.handle_free [.DVALUE_Pointer p]

/-- **The mutation is a real double free**: the second `free` fails on both sides (Vellvm's
`handle_free` has no root at address 8 any more; LLVM2Lean's `Mem.free` of a freed block is an
error), so excluding it from `FreeRoot` loses no agreeing run. -/
theorem free_twice_fails : (runMem free2V Vellvm.Semantics.Interfaces.Memory.initial_state).isSome = false ∧
    ((malloc16L.free .malloc (.val q1)).toOption.bind
      (fun m => (m.free .malloc (.val q1)).toOption)).isSome = false := by
  decide +kernel

end Equiv.Sim.FreeRootExamples
