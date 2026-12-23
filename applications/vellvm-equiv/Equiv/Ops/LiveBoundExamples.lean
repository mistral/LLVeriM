import Equiv.Ops.LiveBound
import Equiv.Bridge.MemExamples

/-!
# Examples for `LiveBound`

`MemPush; alloca T` on Vellvm (`allocV`) against `pushFrame; alloca` on LLVM2Lean (`allocL`), each
run on its real memory model, related by `memRel?` (checked by the kernel, `memRel?_sound`).

* **`alloca i24`** (`rel24`, `sb24`, `nc24`, `allocL_wf`): every hypothesis of `liveBytes_le`
  holds. Vellvm stores 3 bytes, LLVM2Lean reserves `allocSize i24 = 4`.
  - Instance `live24`: `liveBytes ≤ 2 · VLive` applied, `4 ≤ 6`.
  - **Mutation** `factor_one_fails`: `liveBytes = 4 > 3 = VLive`, so the bound with factor 1 (no
    padding allowance) is false on this state; the factor 2 is needed.
* **`alloca {}`** (`rel0`, `sb0`, `nc0`): a zero-size allocation. Both sides have 0 live bytes
  and `SizeBound` still holds (`0 ≤ 2 · 0`); `live0` applies `liveBytes_le`.
-/

namespace Equiv.Ops.LiveBoundExamples

open Equiv.Bridge Equiv.Bridge.MemExamples Equiv.Ops.LiveBound
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Vellvm: `MemPush; alloca dt`. -/
def allocV (dt : Vellvm.Syntax.DynamicTypes.dtyp) : Vellvm.Semantics.Interfaces.Memory.memM Vellvm.Semantics.DynamicValues.dvalue := do
  handle_memoryM MemPush
  handle_memoryM (Alloca dt (N.ofNat 1) none)
/-- LLVM2Lean: `pushFrame; alloca sz al`. -/
def allocL (sz al : Nat) : Mem := ok do return (← Mem.empty.pushFrame.alloca sz al false 0).2
theorem allocL_wf (sz al : Nat) : (allocL sz al).Wf := by
  unfold allocL ok
  split
  · rename_i m h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r ha
      cases h
      exact Mem.Wf.alloca Mem.Wf.empty.pushFrame ha
  · exact Mem.Wf.empty
def μ24 := MemMap.ofList [(N.ofNat 1, 1, Z.ofInt 4)] [(N.ofNat 1, 3)] []
theorem rel24 : MemRel μ24 (final (allocV (.DTYPE_Base (.DTYPE_I 24)))) (allocL 4 4) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1
/-- `NoCopy` from a check over the block table. -/
theorem noCopy_of_all (m : Mem) (h : m.blocks.toList.all (fun k => k.live != .alive || k.copy == false) = true) :
    NoCopy m := by
  intro b k hk hal
  have hm : k ∈ m.blocks.toList := by
    simp only [Mem.meta?] at hk
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk)
  have := List.all_eq_true.mp h k hm
  simp [hal] at this
  exact this
theorem nc24 : NoCopy (allocL 4 4) := noCopy_of_all _ (by decide +kernel)
theorem sb24 : SizeBound μ24 (allocL 4 4) := by
  intro aid b base k hx hk _
  simp [μ24, MemMap.ofList, PtrMap.ofList] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  have h1 : ((allocL 4 4).meta? 1).map (·.size) = some 4 := by decide +kernel
  rw [hk] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [h1]; decide

/-- **Instance**: `liveBytes_le` on the `i24` state. -/
theorem live24 : Equiv.Ops.PlaceOk.liveBytes (allocL 4 4) ≤
    2 * VLive (final (allocV (.DTYPE_Base (.DTYPE_I 24)))) :=
  liveBytes_le μ24 _ _ rel24 (allocL_wf 4 4) sb24 nc24

/-- **Mutation**: on the same related state, LLVM2Lean's live bytes exceed Vellvm's, so the bound
fails with factor 1. -/
theorem factor_one_fails : ¬ Equiv.Ops.PlaceOk.liveBytes (allocL 4 4) ≤
    VLive (final (allocV (.DTYPE_Base (.DTYPE_I 24)))) := by
  have h1 : Equiv.Ops.PlaceOk.liveBytes (allocL 4 4) = 4 := by decide +kernel
  have h2 : VLive (final (allocV (.DTYPE_Base (.DTYPE_I 24)))) = 3 := by decide +kernel
  omega

/-- The `{}` map: allocation 1 at block 1, size 0. -/
def μ0 := MemMap.ofList [(N.ofNat 1, 1, Z.ofInt 1)] [(N.ofNat 1, 0)] []

theorem rel0 : MemRel μ0 (final (allocV (.DTYPE_Struct false []))) (allocL 0 1) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

theorem nc0 : NoCopy (allocL 0 1) := noCopy_of_all _ (by decide +kernel)

theorem sb0 : SizeBound μ0 (allocL 0 1) := by
  intro aid b base k hx hk _
  simp [μ0, MemMap.ofList, PtrMap.ofList] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  have h1 : ((allocL 0 1).meta? 1).map (·.size) = some 0 := by decide +kernel
  rw [hk] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [h1]; exact Nat.zero_le _

/-- **Instance** (`alloca {}`): zero bytes on both sides, and the bound holds. -/
theorem live0 : Equiv.Ops.PlaceOk.liveBytes (allocL 0 1) ≤
    2 * VLive (final (allocV (.DTYPE_Struct false []))) :=
  liveBytes_le μ0 _ _ rel0 (allocL_wf 0 1) sb0 nc0

theorem live0_zero : Equiv.Ops.PlaceOk.liveBytes (allocL 0 1) = 0 ∧
    VLive (final (allocV (.DTYPE_Struct false []))) = 0 := by
  constructor <;> decide +kernel

end Equiv.Ops.LiveBoundExamples
