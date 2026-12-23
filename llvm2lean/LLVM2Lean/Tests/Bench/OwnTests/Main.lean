import LLVM2Lean.Tests.Bench.B2.Main
import LLVM2Lean.IR.Own.Concrete

/-!
# `main`'s native contracts at a concrete state

The caller state `sC`: one read-only global block holding the constant `1, 2, 3, 4`, aligned to 16
(`globalsMem`, kind `const`), the address table holding its start for global `0`, no activation.
`main_call_bytes` applies there (its precondition holds, the bytes `intBytes 32 arr` owned with
their read guards), the entry gives `main`'s block state (`MFrT`, `main_enter`), with which
`mainBlk` applies at the entered state, and `main_spec`'s precondition (the original's, with
`Mem.Wf`) holds at `sC`: none of the contracts is vacuous.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace BenchProofs.OwnTests.Main

open BenchProofs.B2.Main BenchProofs.B2.Sum

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- One read-only global block holding `1, 2, 3, 4`, aligned to 16. -/
def constMem : Mem := globalsMem [.ints 32 arr 16 true]

/-- The caller's state: the block, its start as global `0`'s address, no activation. -/
def sC : St := { mem := constMem, addrs := { globals := #[gptr 0] } }

theorem sC_ids : sC.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

/-- The constant's facts at `sC`, its bytes the data bytes of `1, 2, 3, 4`. -/
theorem sC_globB : GlobB constMem (gptr 0) (intBytes 32 arr) sC :=
  ⟨rfl, rfl, rfl, by decide +kernel, .refl _, by decide +kernel⟩

/-- **`main_call_bytes` applies at `sC`.** -/
theorem main_call_bytes_applies :
    Applies (main_call_bytes (w := Who.main) (gptr 0) Perm.full (intBytes 32 arr) [] constMem sC)
      sC := by
  concrete_applies using GuardsKept.refl constMem, sC_ids, sC_globB

/-- `main`'s block state at the concrete entry. -/
theorem sC_enter :
    MFrT sC constMem (gptr 0) (intBytes 32 arr) (enterR {} 1 mainMod.f1 {} [] sC).2 :=
  main_enter _ _ _ sC sC_ids rfl sC_globB

/-- **`mainBlk` applies at `main`'s concrete entry**: its state from the entry (`main_enter`), the
bytes of `1, 2, 3, 4` owned, by evaluation. -/
theorem mainBlk_applies :
    Applies (mainBlk (w := Who.main) (gptr 0) Perm.full (intBytes 32 arr) sC constMem
      (by decide +kernel) List.not_mem_nil) (enterR {} 1 mainMod.f1 {} [] sC).2 := fun _ _ => by
  show Mem.Wf (enterR {} 1 mainMod.f1 {} [] sC).2.mem ∧ own _
    (enterR {} 1 mainMod.f1 {} [] sC).2.mem
  rw [enterR_mem]
  exact ⟨Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨sC_enter, h⟩) (own_ownArr_of_holds (by decide +kernel))⟩

/-- `main_spec`'s precondition (the original's, with `Mem.Wf`) at `sC`. -/
example : sC.active = [] ∧ sC.acts = [] ∧ 0 < sC.nextAct ∧ GlobArr sC (gptr 0) ∧ sC.mem.Wf :=
  ⟨rfl, rfl, Nat.one_pos, ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    globalsMem_wf _ _⟩

end BenchProofs.OwnTests.Main
