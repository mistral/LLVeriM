import FVM.Core.Memory.LoopInv
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoadCheck
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# Loop invariants of array readers

The instance half of `FVM/Core/Memory/LoopInv.lean` for a function that reads an array through its
first argument, as LLVM's `-O1` gives it (`memory(argmem: read)`, the argument rooted on entry):
the facts every block keeps (`ArrReadInv`), so that a reader's cut map is `cutOf F (ArrReadInv …)
(ownInts …)` with only the functional part `F` written per label.

- **`ArrReadInv g s₀ p L sz`**: inside the call of `g` from `s₀`, the state unchanged
  (`InCallKept`), for a non-empty array the reads through `p` passing the activations
  (`ArgPassR`), the range of `L` elements of `sz` bytes readable and aligned to `sz`
  (`RangeOK`, `AlignOK`), room for every prefix of it.
- **What the walk asks of it** (its `using` and `specs` lemmas): the range and alignment for an
  owned load (`ArrReadInv.arr`, the guard of `ltripleL_loadInt32_ownInts`), the innermost frame
  empty (`ArrReadInv.top`), room up to an element (`ArrReadInv.room'`), a read through `p` passing
  the policy (`ArrReadInv.reads`), the frame pop at the `ret` (`ArrReadInv.inK`).
- **Entering** (`ArrReadInv.of_caller`): from the call's entry state and the caller's guards.
-/

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

namespace LLVM2Lean.IR.Own

section
variable [Who]

/-- The block of `q` and its offset aligned to `a` bytes. -/
def AlignOK (g : Glob) (q : Ptr) (a : Nat) : Prop :=
  (∀ k, g.blocks[q.blk]? = some k → k.align % a = 0) ∧ q.off.toNat % a = 0

/-- `AlignOK` decided by the block's record, for a concrete memory's test. -/
instance (g : Glob) (q : Ptr) (a : Nat) : Decidable (AlignOK g q a) :=
  decidable_of_iff ((g.blocks[q.blk]?).all (·.align % a == 0) = true ∧ q.off.toNat % a = 0) (by
    unfold AlignOK
    cases g.blocks[q.blk]? <;> simp)

/-- **What every block of an array reader keeps** inside the call of `g` from `s₀`: the state
inside the call, unchanged (`InCallKept`); for a non-empty array the reads through `p` passing
the activations (`ArgPassR`); the range of the `L` elements of `sz` bytes at `p` readable and
aligned, room for every prefix of it. -/
structure ArrReadInv (g : FnId) (s₀ : St) (p : Ptr) (L sz : Nat) (s : St) : Prop where
  inK : InCallKept g s₀ s
  pass : 0 < L → ArgPassR 0 false p s
  range : RangeOK (globOf s.mem) p (L * sz)
  align : AlignOK (globOf s.mem) p sz
  room : ∀ k ≤ L * sz, Room s.mem p k

end

section
variable {w : Who}

theorem AlignOK.congr {m m' : Mem} {q : Ptr} {a : Nat} (h : AlignOK (globOf m) q a)
    (hb : m'.blocks = m.blocks) : AlignOK (globOf m') q a := by
  unfold AlignOK globOf at *; rw [hb]; exact h

/-- **The load of element `i` of an owned, readable and aligned `i32` array**
(`ltripleL_loadInt_ownInts` at `i32`, its guard from the range). -/
theorem ltripleL_loadInt32_ownInts {q : Ptr} {π : Perm} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → RangeOK (globOf s.mem) q (xs.length * 4) ∧ AlignOK (globOf s.mem) q 4)
    (i : Nat) (F : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) :
    LTriple stL (loadInt 32 (.val (q.add (i * 4))) 4)
      (fun _ s _ r => Φ s ∧ (ownInts 32 q π xs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD i 0)) ∧ Φ s ∧ (ownInts 32 q π xs ∗ F) r)
      QE D := by
  by_cases hnw : q.off.toNat + xs.length * 4 < 2 ^ 64
  · have h := ltripleL_loadInt_ownInts (w := 32) (π := π) (a := 4) (by decide) hi
      (by simpa using hnw) Φ (fun s hs => by
        obtain ⟨hr, hal, hoff⟩ := hΦ s hs
        simpa using hr.accessOK (d := i * 4) (sz := 4) (by omega) hal (by omega)) F QE D
    simp only [show (Ty.int 32).storeSize = 4 from rfl] at h
    refine h.post fun v _ _ _ _ ⟨hv, hr⟩ => ⟨?_, hr⟩
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · exact LTriple.of_false fun _ s _ _ h => hnw (hΦ s h.1).1.2

variable {g : FnId} {s₀ : St} {p : Ptr} {L sz : Nat} {s : St}

theorem ArrReadInv.arr (h : ArrReadInv g s₀ p L sz s) :
    RangeOK (globOf s.mem) p (L * sz) ∧ AlignOK (globOf s.mem) p sz :=
  ⟨h.range, h.align⟩

theorem ArrReadInv.top (h : ArrReadInv g s₀ p L sz s) : TopFrameEmpty s.mem := h.inK.frame

theorem ArrReadInv.room' {i : BitVec 64} (h : ArrReadInv g s₀ p L sz s) (hi : i.toNat < L) :
    Room s.mem p (i.toNat * sz) :=
  h.room _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hi))

theorem ArrReadInv.reads {i : BitVec 64} (h : ArrReadInv g s₀ p L sz s) (hi : i.toNat < L)
    (k n : Nat) : PolRead s (p.add k) n :=
  polRead_of_passesPtr _ ((h.pass (by omega)).passesPtr rfl rfl)

/-- **Entering**: inside the call from `s₀` with the state unchanged, the reads through `p`
passing, and the caller's guards of the range, the invariant holds. -/
theorem ArrReadInv.of_caller (hk : InCallKept g s₀ s) (hpass : 0 < L → ArgPassR 0 false p s)
    (hr : RangeOK (globOf s₀.mem) p (L * sz)) (ha : AlignOK (globOf s₀.mem) p sz)
    (hroom : Room s₀.mem p (L * sz)) : ArrReadInv g s₀ p L sz s :=
  ⟨hk, hpass, hr.congr hk.blocks, ha.congr hk.blocks, fun _ hk' => (hroom.mono hk').congr hk.blocks⟩

end

end LLVM2Lean.IR.Own
