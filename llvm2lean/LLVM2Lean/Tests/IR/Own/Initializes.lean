import LLVM2Lean.Tests.IR.Logic.Nested
import LLVM2Lean.IR.Own.Concrete

/-!
# Concrete-state tests of `mkpt`'s contract over an `initializes` out-parameter

`mkpt`'s call-level native contract (`mk_local`) applies at a concrete state (`Applies`): its
precondition holds there, nothing framed, with an invariant memory; so does its body contract
(`mk_body`) at the concrete entry, its invariant from the entry and its destination owned at the
pointer the body received. The state is one writable
global block of two `int`s, aligned to 4 (`globalsMem`), no activation, so every caller check
passes (`StG.CallerPasses.of_untaggedFree`). The destination is owned whatever it holds, with its
write guards, from the whole-state precondition the originals state (`IntArrU`,
`own_ownOutG_of_intArrU`). The entry gives the body's invariant (`OutInv`) at the concrete call.
`checked_mul`'s tests are in `LLVM2Lean/Tests/CaseStudies/OwnTests/Initializes.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace LLVM2Lean.Tests.IR.Own.Initializes

/-- `LLVM2Lean.Tests.IR.Logic.Nested` runs as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- One writable global block of two `int`s, aligned to 4. -/
def outMem : Mem := globalsMem [.ints 32 [0, 0] 4]

/-- Its start. -/
def d : Ptr := gptr 0

/-- The caller's state: the block, no activation. -/
def s₁ : St := { mem := outMem }

theorem ids : s₁.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

/-- The block is a writable array of two `int`s, whatever it holds (`IntArrU`, the originals'
precondition). -/
theorem outU : IntArrU outMem 32 4 4 d 2 :=
  IntArrU.of_intArrW (xs := [0, 0]) (by decide +kernel)

/-- The destination of two `int`s, owned with their write guards. -/
theorem own_out2 : own (ownOutG outMem 32 d 4 2 fun l => outMem.contents[l]?) outMem :=
  own_ownOutG_of_intArrU outU (by decide)

/-- `mk_local`'s precondition at `s₁`. -/
theorem mk_local_applies :
    Applies (Tests.IR.Logic.Nested.mk_local d 6 7 [] outMem
      (fun l => outMem.contents[l]?) s₁) s₁ :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h =>
    ⟨⟨rfl, List.not_mem_nil, .of_untaggedFree rfl ids rfl true, .refl _⟩, h⟩) own_out2⟩

/-- `mk_rel`'s precondition (the original's, with `Mem.Wf`) at `s₁`. -/
example : s₁ = s₁ ∧ 0 ∉ s₁.active ∧ s₁.CallerPasses d true ∧ IntArrU s₁.mem 32 4 4 d 2 ∧
    s₁.mem.Wf :=
  ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl ids rfl true, outU, globalsMem_wf _ _⟩


/-- The memory at the concrete entry: a frame pushed on `outMem`. -/
abbrev outE : Mem := pushMem {} 0 outMem

/-- **`mk_body`'s precondition at the concrete entry** (`Applies`): its invariant from the entry
(`mk_enter`), the destination at the pointer the body received owned whatever it holds
(`own_ownOutG_of_intArrU` on the entered memory), its write guards read off `outMem`. -/
theorem mk_body_applies :
    Applies (Tests.IR.Logic.Nested.mk_body s₁ outMem (.refl _) (Tests.IR.Logic.Nested.mkArg d s₁)
      (by decide) (by decide) 6 7 fun l => outE.contents[l]?)
      (enterR {} 0 Tests.IR.Logic.Nested.mkMod.f0 {} [.ptr (.val d), .int 32 (.val 6),
        .int 32 (.val 7)] s₁).2 := fun _ _ => by
  show Mem.Wf (enterR {} 0 Tests.IR.Logic.Nested.mkMod.f0 {} [.ptr (.val d), .int 32 (.val 6),
      .int 32 (.val 7)] s₁).2.mem ∧ own _ (enterR {} 0 Tests.IR.Logic.Nested.mkMod.f0 {}
      [.ptr (.val d), .int 32 (.val 6), .int 32 (.val 7)] s₁).2.mem
  rw [enterR_mem]
  have hU : IntArrU outE 32 4 4 (Tests.IR.Logic.Nested.mkArg d s₁) 2 :=
    IntArrU.of_intArrW (xs := [0, 0]) (by decide +kernel)
  exact ⟨Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨Tests.IR.Logic.Nested.mk_enter d 6 7 s₁ (by decide)
      (.of_untaggedFree rfl ids rfl true) (by root_simp [show d.blk ≠ 0 by decide]),
      by decide +kernel, h.2⟩) (own_ownOutG_of_intArrU hU (by decide))⟩

/-- **The body's invariant holds at the concrete entry** (`OutInv`, nothing marked). -/
example : Tests.IR.Logic.Nested.MI s₁ (Tests.IR.Logic.Nested.mkArg d s₁) []
    (enterR {} 0 Tests.IR.Logic.Nested.mkMod.f0 {} [.ptr (.val d), .int 32 (.val 6),
      .int 32 (.val 7)] s₁).2 :=
  Tests.IR.Logic.Nested.mk_enter d 6 7 s₁ (by decide) (.of_untaggedFree rfl ids rfl true)
    (by root_simp [show d.blk ≠ 0 by decide])

end LLVM2Lean.Tests.IR.Own.Initializes
