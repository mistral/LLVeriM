import Equiv.Whole.UBFreeOracleIndepAMemJ
import Equiv.Whole.UBFreeOracleIndepAPop

/-!
# (c2)'s `MemJ4` across the frame operations

The glue between (c2) and (c4).
(c4)'s `selfR_popFrame` (`UBFreeOracleIndepAPop`) makes the frame pop blind under any memory
invariant `J` the pop keeps (`hJ : ∀ m m1, J m → m.popFrame = .ok m1 → J m1`). (c2)'s invariant is
`MemJ4 A` (`UBFreeOracleIndepAMemJ`): `Placed` and no fragment outside `A`. This file proves that
the pop keeps it (`MemJ4.popFrame`), so `selfR_popFrame` applies at `J := MemJ4 A`
(`selfR_popFrame4`). (B)'s `K.selfR_popFrame` needed `MemJ.noFrame`. Here the popped frame may own
blocks, and the pop kills them (`endAll`).

The pop changes three things. `endAll` sets each of the frame's blocks to `.dead`, and `Placed`
survives that (`Mem.Placed.endAll`, `IR/Memory/Wf.lean:259`: a block that is not alive does not
have to be placed). The frames and the stack counters change, and `MemJ4.stack` covers those. The
contents do not change (`Mem.contents_endAll`, `IR/Memory/Laws.lean:294`), so `noFrag` survives.

The same goes for the other frame operations of a step: `pushFrameB` (call entry: a new empty
frame and the charge), `uncharge`, and `setFrameHidden` (tail call: only the `hidden` bit).
`selfR_pushFrameB4` is (B)'s `selfR_pushFrame` at `MemJ4 A`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAMemJPop

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAPop

set_option autoImplicit false

variable {A : List BlockId}

/-- A change of block records that keeps `Placed` and the contents keeps `MemJ4`. -/
theorem MemJ4.of_placed_contents {m m1 : Mem} (hJ : MemJ4 A m) (hp : m1.Placed)
    (hc : m1.contents = m.contents) : MemJ4 A m1 where
  placed := hp
  noFrag b hb o := by simpa [Mem.byteAt, hc] using hJ.noFrag b hb o

theorem MemJ4.endAll {m : Mem} (hJ : MemJ4 A m) (bs : List BlockId) : MemJ4 A (m.endAll bs) :=
  MemJ4.of_placed_contents hJ (hJ.placed.endAll bs) (Mem.contents_endAll m bs)

/-- **The pop keeps `MemJ4`**, whatever blocks the popped frame owns. -/
theorem MemJ4.popFrame {m m1 : Mem} (hJ : MemJ4 A m) (h : m.popFrame = .ok m1) : MemJ4 A m1 := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · rename_i fr frs _
    cases h
    exact (MemJ4.endAll hJ fr.blks).stack frs fr.usedAt (m.endAll fr.blks).peak

section
variable [Who]

/-- **(c2) × (c4)**: the frame pop over the whole state is blind under `MemJ4 A`. -/
theorem selfR_popFrame4 : SelfR (MemJ4 A) (popFrame : M Unit) :=
  selfR_popFrame fun _ _ hJ h => MemJ4.popFrame hJ h

end

theorem MemJ4.pushFrame {m : Mem} (hJ : MemJ4 A m) : MemJ4 A m.pushFrame :=
  hJ.stack _ _ _

theorem MemJ4.charge {m m1 : Mem} (hJ : MemJ4 A m) {B : Option Nat} {n : Nat}
    (h : m.charge B n = .ok m1) : MemJ4 A m1 := by
  unfold Mem.charge at h
  split at h
  · cases h; exact hJ.stack _ _ _
  · cases h

theorem MemJ4.pushFrameB {m m1 : Mem} (hJ : MemJ4 A m) {cfg : SemCfg} {f : Nat}
    (h : m.pushFrameB cfg f = .ok m1) : MemJ4 A m1 :=
  MemJ4.charge (MemJ4.pushFrame hJ) h

theorem MemJ4.uncharge {m m1 : Mem} (hJ : MemJ4 A m) {n : Nat} (h : m.uncharge n = .ok m1) :
    MemJ4 A m1 := by
  cases h; exact hJ.stack _ _ _

/-- A record update that keeps the size, the address and the alignment, and makes no block
alive, keeps `MemJ4`. -/
theorem MemJ4.modifyMeta {m : Mem} (hJ : MemJ4 A m) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).size = k.size ∧ (f k).addr = k.addr ∧ (f k).align = k.align)
    (hrev : ∀ k, m.meta? b = some k → (f k).live = .alive → k.live = .alive ∨ m.Vacant k) :
    MemJ4 A (m.modifyMeta b f) :=
  MemJ4.of_placed_contents hJ (hJ.placed.modifyMeta b hf hrev) (Mem.contents_modifyMeta m b f)

/-- Hiding or revealing the top frame's blocks (a `tail` call) keeps `MemJ4`. -/
theorem MemJ4.setFrameHidden {m : Mem} (hJ : MemJ4 A m) (hd : Bool) :
    MemJ4 A (m.setFrameHidden hd) := by
  unfold Mem.setFrameHidden
  split
  · exact hJ
  · rename_i fr _ hf
    clear hf
    generalize fr.blks = bs
    induction bs generalizing m with
    | nil => exact hJ
    | cons b bs ih =>
      exact ih (MemJ4.modifyMeta hJ b (f := fun k => { k with hidden := hd })
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ h => .inl h))

section
variable [Who]

/-- Call entry over the whole state is blind under `MemJ4 A`: (B)'s `selfR_pushFrame`
(`UBFreeOracleIndepBInit.lean:145`) without `MemJ`. -/
theorem selfR_pushFrameB4 (cfg : SemCfg) (f : Nat) :
    SelfR (MemJ4 A) (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) := by
  have e : (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) = memWrite (·.pushFrameB cfg f) := rfl
  rw [e]
  refine SelfR.memWrite' fun m m' hr hI hI' => ?_
  rcases AddrRen.pushFrameB hr cfg f with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, h3⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp only [h1]; rfl, by simp only [h2]; rfl, OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp only [h1]; rfl, by simp only [h2]; rfl, h3,
      MemJ4.pushFrameB hI h1, MemJ4.pushFrameB hI' h2⟩))

end

/-! ## Rule 6 (proved): a pop that kills a block keeps `MemJ4` and breaks `MemJ` -/

/-- One alive stack block (block 1) owned by the top frame, placed at 16. -/
def exM : Mem :=
  { blocks := #[BlockMeta.null,
      { size := 8, align := 1, addr := 16, kind := .stack, live := .alive }],
    contents := ∅, frames := [{ blks := [1], usedAt := 0 }], mark := 0 }

/-- `exM` fails `MemJ` (its frame owns a block), so (B)'s `frameLeaf` does not apply to its pop. -/
theorem not_memJ_exM (A : List BlockId) : ¬ MemJ A exM := fun h => by
  have := h.noFrame _ List.mem_cons_self
  simp at this

/-- After the pop, block 1 is dead: `AllAlive` fails, so the popped memory is not `MemJ` either,
while `MemJ4.popFrame` keeps `MemJ4`. -/
theorem exM_pop :
    ∃ m1, exM.popFrame = .ok m1 ∧ m1.meta? 1 = some
      { size := 8, align := 1, addr := 16, kind := .stack, live := .dead } ∧ ¬ AllAlive m1 := by
  refine ⟨{ exM.endAll [1] with frames := [], used := 0 }, rfl, by decide, fun h => ?_⟩
  have := h 1 { size := 8, align := 1, addr := 16, kind := .stack, live := .dead } (by decide) (by decide)
  simp at this

theorem exM_meta (b : BlockId) (k : BlockMeta) (h : exM.meta? b = some k) :
    (b = 0 ∧ k = BlockMeta.null) ∨
      (b = 1 ∧ k = { size := 8, align := 1, addr := 16, kind := .stack, live := .alive }) := by
  simp only [exM, Mem.meta?] at h
  match b, h with
  | 0, h => cases h; simp
  | 1, h => cases h; simp
  | n+2, h => simp at h

/-- **Instance**: `exM` is `MemJ4`, ... -/
theorem memJ4_exM (A : List BlockId) : MemJ4 A exM where
  placed :=
    { null := fun k h => by simp [exM, Mem.meta?] at h; subst h; exact ⟨rfl, rfl⟩
      base := fun b k h hb => by
        rcases exM_meta b k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hb
        · decide
      disjoint := fun b b' k k' hne h h' _ _ => by
        rcases exM_meta b k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases exM_meta b' k' h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact absurd rfl hne | decide
      marked := fun b k h hb => by
        rcases exM_meta b k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · simp [exM] at hb }
  noFrag _ _ _ := by simp [Mem.byteAt, exM, NotFrag, Byte.poison]

/-- ... and `MemJ4.popFrame` applies at its pop: the popped memory, whose block 1 is dead, is
`MemJ4` (a positive instance of the hook `selfR_popFrame` needs, where `MemJ` fails before and
after). -/
theorem memJ4_exM_pop (A : List BlockId) :
    ∃ m1, exM.popFrame = .ok m1 ∧ MemJ4 A m1 ∧ ¬ MemJ A exM ∧ ¬ AllAlive m1 := by
  obtain ⟨m1, h1, -, hna⟩ := exM_pop
  exact ⟨m1, h1, MemJ4.popFrame (memJ4_exM A) h1, not_memJ_exM A, hna⟩

end Equiv.Whole.UBFreeOracleIndepAMemJPop
