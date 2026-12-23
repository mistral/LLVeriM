import LLVM2Lean.Tests.CaseStudies.Ported.F3.RingBuffer
import LLVM2Lean.IR.Own.Concrete

/-!
# `ring_buffer`: the contracts apply at concrete states

At a concrete state with a well-formed memory (`Applies`): three global blocks, a ring's struct
(`buf` holding the fragments of a pointer to the second block, `head = 0`, `count = 1`, `cap = 2`,
4 bytes of padding), its buffer of two slots (the first holding 5), and an `int` for `*out`. The
caller has no activation.
- the ring as loads see it holds there (`ringRep`: `Rep` with the queue `[5]`);
- `ring_push_own` applies there, the ring owned with what the memory holds (`own_ring_of_rep`), and
  so does `ring_pop_own`, with `*out` (`own_pop_of_rep`);
- the re-derived `ring_push_spec` and `ring_pop_spec` apply there: their preconditions, as the
  theorems state them, hold (`ring_push_spec_applies`, `ring_pop_spec_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace CaseStudies.OwnTests.RingBuffer

open CaseStudies.F3.RingBuffer CaseStudies.Ported.F3.RingBuffer MProp

/-- The data bytes of an `int`. -/
def i32 (x : Nat) : List Byte := encode (.int 32) (.int 32 (.val (BitVec.ofNat 32 x)))

/-- The struct: `buf` the buffer's pointer, `head = 0`, `count = 1`, `cap = 2`, then padding. -/
def ringBlk : GBlock :=
  { size := 24, align := 8, bytes := encode .ptr (.ptr (.val (gptr 1))) ++ i32 0 ++ i32 1 ++ i32 2 ++
      i32 0 }

/-- The buffer: two slots, the first holding 5. -/
def bufBlk : GBlock := { size := 8, align := 4, bytes := i32 5 ++ i32 0 }

/-- `*out`. -/
def outBlk : GBlock := { size := 4, align := 4, bytes := i32 0 }

/-- The memory of the three blocks. -/
def ringMem : Mem := globalsMem [ringBlk, bufBlk, outBlk]

/-- The state: the memory, nothing active. -/
def s₁ : St := { mem := ringMem }

section
variable {w : Who}

theorem ok_of_isOk {α β : Type} {x : Except α β} (h : x.isOk = true) : ∃ k, x = .ok k := by
  cases x with
  | error e => simp [Except.isOk, Except.toBool] at h
  | ok k => exact ⟨k, rfl⟩

theorem room_of {m : Mem} {p : Ptr} {d n : Nat} (h0 : p.blk ≠ 0)
    (hs : (m.meta? p.blk).map (·.size) = some n) (hd : p.off.toNat + d ≤ n)
    (h63 : p.off.toNat + d < 2 ^ 63) : Room m p d := by
  cases h : m.meta? p.blk with
  | none => rw [h] at hs; cases hs
  | some k => rw [h] at hs; cases hs; exact ⟨h0, k, h, hd, h63⟩

/-- **The ring as loads see it** at `ringMem`, holding the queue `[5]`. -/
theorem ringRep : Rep ringMem (gptr 0) (gptr 1) 0#32 2#32 [5#32] := by
  refine ⟨room_of (n := 24) (by decide) (by decide +kernel) (by decide) (by decide), by decide +kernel,
    ⟨by decide +kernel, ok_of_isOk (by decide +kernel)⟩,
    ⟨by decide +kernel, ok_of_isOk (by decide +kernel)⟩,
    ⟨by decide +kernel, ok_of_isOk (by decide +kernel)⟩,
    ⟨room_of (n := 8) (by decide) (by decide +kernel) (by decide) (by decide), fun i hi => ?_⟩,
    fun i hi => ?_, by decide, by decide, by decide, by decide⟩
  · match i, hi with
    | 0, _ => exact ok_of_isOk (by decide +kernel)
    | 1, _ => exact ok_of_isOk (by decide +kernel)
  · match i, hi with
    | 0, _ => simp only [List.getElem_cons_zero]; decide +kernel

/-- The bytes of `head`, `count`, `cap` and the slots hold no argument-pointer fragment at
`ringMem` (the integer loads ask it). -/
theorem ringNF : NoArgFrag (storedBytes ringMem ((gptr 0).add 8) 12) ∧
    NoArgFrag (storedBytes ringMem (gptr 1) ((2#32 : BitVec 32).toNat * 4)) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- `*out` is a writable `int` at `ringMem`. -/
theorem outW : OutW ringMem (gptr 2) := ok_of_isOk (by decide +kernel)

/-- **`ring_push_own` applies at `s₁`**: the ring owned with what the memory holds. -/
theorem ring_push_own_applies :
    Applies (ring_push_own (w := w) ringMod 1 ringMod.get_f1 (gptr 0) (gptr 1) 0#32 2#32 7#32
      [5#32] (fun l => ringMem.contents[l]?) (fun l => ringMem.contents[l]?) [] s₁) s₁ := by
  intro _ _
  obtain ⟨hG, hO, hown⟩ := own_ring_of_rep ringRep ringNF.1 ringNF.2
  exact ⟨globalsMem_wf _ _, own_pure_and ⟨rfl, List.not_mem_nil,
    ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, rfl, rfl, hG, hO⟩ hown⟩

/-- **`ring_pop_own` applies at `s₁`**: the ring and `*out` owned with what the memory holds. -/
theorem ring_pop_own_applies :
    Applies (ring_pop_own (w := w) ringMod 2 ringMod.get_f2 (gptr 0) (gptr 2) (gptr 1) 0#32 2#32
      [5#32] (fun l => ringMem.contents[l]?) (fun l => ringMem.contents[l]?)
      (fun l => ringMem.contents[l]?) [] s₁) s₁ := by
  intro _ _
  obtain ⟨hG, hO, -⟩ := own_ring_of_rep ringRep ringNF.1 ringNF.2
  obtain ⟨k, hk⟩ := outW
  exact ⟨globalsMem_wf _ _, own_pure_and ⟨rfl, List.not_mem_nil,
    ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, rfl, rfl, rfl, by decide +kernel,
    by decide, hG, hO, AccessOK.of_check_acc hk⟩ (own_pop_of_rep ringRep outW (by decide)
      (by decide))⟩

/-- **`ring_push_spec` applies at `s₁`**: its precondition, as the theorem states it, holds there
(a push of 7 onto the queue `[5]`). -/
theorem ring_push_spec_applies (o : Orc) :
    wp (Module.call {} ringMod ⟨.fn 1, [.ptr (.val (gptr 0)), .int 32 (.val 7#32)], [], {}⟩)
      (PostP s₁ (gptr 0) (gptr 1) 0#32 2#32 7#32 [5#32]) ET o s₁ [] :=
  (ring_push_spec (w := w) ringMod 1 ringMod.get_f1 (gptr 0) (gptr 1) rfl rfl 0#32 2#32 7#32
    [5#32] [] s₁).le_wp o s₁ []
    ⟨rfl, List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, ringRep,
      globalsMem_wf _ _, ringNF⟩

/-- **`ring_pop_spec` applies at `s₁`**: its precondition, as the theorem states it, holds there
(`*out` in the third block). -/
theorem ring_pop_spec_applies (o : Orc) :
    wp (Module.call {} ringMod ⟨.fn 2, [.ptr (.val (gptr 0)), .ptr (.val (gptr 2))], [], {}⟩)
      (PostQ s₁ (gptr 0) (gptr 2) (gptr 1) 0#32 2#32 [5#32]) ET o s₁ [] :=
  (ring_pop_spec (w := w) ringMod 2 ringMod.get_f2 (gptr 0) (gptr 2) (gptr 1) rfl rfl rfl
    (by decide) (by decide) (by decide) 0#32 2#32 [5#32] [] s₁).le_wp o s₁ []
    ⟨rfl, List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, ringRep, outW,
      by decide +kernel, globalsMem_wf _ _, ringNF⟩

end

end CaseStudies.OwnTests.RingBuffer
