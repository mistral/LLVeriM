import LLVM2Lean.IR.Memory.Room

/-!
# Tests for `IR/Memory/Room.lean`

The pigeonhole on concrete ranges, `AliveWithin` along a sequence of allocations and a frame pop,
and the room lemma at an `alloca` whose rivals were placed by an adversarial oracle.
-/

namespace LLVM2Lean.Tests.IR.Memory.Room
open FVM
open LLVM2Lean.IR

/-- A small layout, so that the arithmetic side condition is tight. -/
def L : Layout.Cfg := { top := 100, maxAlign := 1 }

/-- Two blocks of `4` bytes, placed to hurt; a block of `4` bytes still fits:
`1 * (4 + 4 + 1) * (2 + 1) + 4 = 31 < 100`. -/
example : ∃ x, Layout.Admissible L [⟨9, 4⟩, ⟨18, 4⟩] 4 1 x :=
  Layout.exists_admissible (n := 2) (S := 4) (by decide) (by decide) (by decide) (by decide)

-- The witness the proof's candidates give: `9`, `18` are taken, `27` is free.
#guard decide (Layout.Admissible L [⟨9, 4⟩, ⟨18, 4⟩] 4 1 27)
#guard !decide (Layout.Admissible L [⟨9, 4⟩, ⟨18, 4⟩] 4 1 9)

-- Zero-size ranges do not count: three of them and two real ones still leave room.
example : ∃ x, Layout.Admissible L [⟨9, 0⟩, ⟨9, 4⟩, ⟨18, 0⟩, ⟨18, 4⟩, ⟨27, 0⟩] 4 1 x :=
  Layout.exists_admissible (n := 2) (S := 4) (by decide) (by decide) (by decide) (by decide)

/-- The side condition is needed: the two ranges fill the whole layout. -/
example : ¬ ∃ x, Layout.Admissible { top := 10, maxAlign := 1 } [⟨1, 4⟩, ⟨5, 4⟩] 1 1 x := by
  rintro ⟨x, ⟨hn, -, hf⟩, hd⟩
  have h1 := hd ⟨1, 4⟩ (by simp)
  have h2 := hd ⟨5, 4⟩ (by simp)
  simp only [Layout.Disjoint, Layout.Range.stop] at h1 h2 hf
  omega

/-! ## `AliveWithin` along a run -/

/-- A frame with two allocas at addresses an adversarial oracle picked. -/
def twoBlocks : Except Outcome Mem := do
  let (_, m) ← Mem.empty.pushFrame.alloca 4 4 false (2 ^ 46)
  let (_, m) ← m.alloca 8 8 false (2 ^ 45)
  pure m

theorem twoBlocks_ok : ∃ m, twoBlocks = .ok m := ⟨_, rfl⟩

/-- Two allocas of at most `8` bytes from the empty memory: `AliveWithin 2 8`. -/
theorem twoBlocks_within {m : Mem} (h : twoBlocks = .ok m) : m.AliveWithin 2 8 := by
  simp only [twoBlocks, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r h1
    split at h
    · cases h
    · rename_i r' h2
      cases h
      have h0 : Mem.empty.pushFrame.AliveWithin 0 8 :=
        (Mem.aliveWithin_empty.mono (Nat.le_refl _) (by decide)).of_blocks rfl
      exact (h0.alloca (by decide) h1).alloca (by decide) h2

/-- **A third alloca succeeds at every answer**, wherever the oracle put the first two: a frame
exists, and `16 * (16 + 8 + 1) * 3 + 16 < 2 ^ 47`. -/
example {m : Mem} (h : twoBlocks = .ok m) (c : Nat) : ∃ p m', m.alloca 16 16 false c = .ok (p, m') := by
  have hfr : m.frames ≠ [] := by
    simp only [twoBlocks, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i r' h2; cases h; exact Logic_frames_ne h2
  exact Mem.alloca_ok_of_aliveWithin hfr (by decide) (twoBlocks_within h) (by decide)
where
  Logic_frames_ne {m m' : Mem} {size al c : Nat} {sd : Bool} {p : Ptr}
      (h : m.alloca size al sd c = .ok (p, m')) : m'.frames ≠ [] := by
    obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
    simp

/-- A frame pop gives the blocks back: `AliveWithin` is kept, so the next activation's allocas
count from the same bound. -/
example {m m' : Mem} (h : m.AliveWithin 2 8) (hp : m.popFrame = .ok m') : m'.AliveWithin 2 8 :=
  h.popFrame hp

end LLVM2Lean.Tests.IR.Memory.Room
