import FVM.Core.Memory.Concrete
import LLVM2Lean.IR.Own.Arr32
import LLVM2Lean.IR.Own.StoredBytes
import LLVM2Lean.IR.Own.Force
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# Concrete states for LLVM's local triples

The instance half of `FVM/Core/Memory/Concrete.lean`: a test of an owned contract (`Applies`) names
a concrete state and `concrete_applies` proves the precondition there.

- **A memory of global blocks** (`globalsMem`): a list of block descriptions (`GBlock`: size,
  alignment, writability, initial bytes), allocated in turn from the empty memory, block `i + 1`
  for the `i`-th (`gptr i` points to its start), each written with its bytes, then `frames` empty
  frames pushed. It is well-formed by construction (`globalsMem_wf`). `GBlock.ints w xs` is a
  block holding the `iw` array `xs`.
- **Guards and arrays by evaluation**: `Room`, `AccessOK`, `RangeOK`, `ArrW`, and the
  whole-state arrays `IntArr` and `IntArrW` are decidable, so on a concrete memory
  `decide +kernel` proves them.
- **Owned bytes by evaluation**: the cells of a live block holding `bs` (`holdsBytes`, a check
  the kernel evaluates) are owned (`own_ownArr_of_holds`).
- **Closers** for `concrete_leaf`: the invariant of `globalsMem`, owned bytes by `holdsBytes`,
  owning nothing, a state with no activation (fresh ids, `StG.CallerPasses.of_untaggedFree`), and
  the states of a call test: the empty memory's invariant, and the one of a frame pushed on it;
  the state entering a call (`enterSt`) inside the call from the caller's state (`InCall.enter`),
  its innermost frame owning no block (`enterSt_topFrameEmpty`).
-/

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

namespace LLVM2Lean.IR.Own

/-! ## A memory of global blocks -/

/-- **A global block of a concrete memory**: its size, alignment, writability (`readOnly`: a
constant) and the bytes it holds from offset 0. -/
structure GBlock where
  size : Nat
  align : Nat := 1
  readOnly : Bool := false
  bytes : List Byte := []

/-- A block holding the `iw` array `xs`, aligned to `align`. -/
def GBlock.ints (w : Nat) (xs : List (BitVec w)) (align : Nat := 1) (readOnly : Bool := false) :
    GBlock :=
  { size := (intBytes w xs).length, align, readOnly, bytes := intBytes w xs }

/-- The step that allocates the block `b` (at the oracle's answer `0`) and writes its bytes from
offset 0, when they fit. -/
def GBlock.step (b : GBlock) (m : Mem) : Option Mem :=
  match m.allocGlobal b.size b.align b.readOnly 0 with
  | .ok (p, m') =>
    match m'.meta? p.blk with
    | some k => if b.bytes.length ≤ k.size then some (m'.writeBytes p.blk 0 b.bytes) else none
    | none => none
  | .error _ => none

section
variable {w : Who}

theorem GBlock.step_wf {b : GBlock} {m m' : Mem} (hw : m.Wf) (h : b.step m = some m') : m'.Wf := by
  unfold GBlock.step at h
  split at h
  · rename_i p m₁ ha
    split at h
    · rename_i k hk
      split at h
      · cases h; exact (Mem.Wf.allocGlobal hw ha).writeBytes hk (by omega)
      · cases h
    · cases h
  · cases h

end

/-- **The memory of the global blocks `bs`**, then `frames` empty frames: each block allocated in
turn from the empty memory and written with its bytes (`GBlock.step`); the empty memory, with its
frames, if a step fails. -/
def globalsMem (bs : List GBlock) (frames : Nat := 0) : Mem :=
  (fun m => Nat.repeat Mem.pushFrame frames m)
    ((buildFrom Mem.empty (bs.map GBlock.step)).getD Mem.empty)

/-- The start of the `i`-th global block of `globalsMem`. -/
def gptr (i : Nat) : Ptr := ⟨i + 1, 0, []⟩

section
variable {w : Who}

/-- **A memory of global blocks is well-formed.** -/
theorem globalsMem_wf (bs : List GBlock) (frames : Nat := 0) : (globalsMem bs frames).Wf := by
  have h0 : ((buildFrom Mem.empty (bs.map GBlock.step)).getD Mem.empty).Wf := by
    cases h : buildFrom Mem.empty (bs.map GBlock.step) with
    | none => exact Mem.Wf.empty
    | some m =>
      exact buildFrom_keep (I := Mem.Wf) (fun f hf _ _ hm hfm => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hf; exact GBlock.step_wf hm hfm) Mem.Wf.empty h
  unfold globalsMem
  induction frames with
  | zero => exact h0
  | succ n ih => exact ih.pushFrame

end

/-! ## Guards by evaluation -/

instance (m : Mem) (p : Ptr) (d : Nat) : Decidable (Room m p d) :=
  inferInstanceAs (Decidable (p.blk ≠ 0 ∧ ∃ k, m.meta? p.blk = some k ∧
    (p.off.toNat + d ≤ k.size ∧ p.off.toNat + d < 2 ^ 63)))

instance (g : Glob) (q : Ptr) (n a : Nat) (acc : Mem.Access) : Decidable (AccessOK g q n a acc) :=
  inferInstanceAs (Decidable (q.blk ≠ 0 ∧ ∃ k, g.blocks[q.blk]? = some k ∧ (k.hidden = false ∧
    (acc = .write → k.readOnly = false) ∧ q.off.toNat + n ≤ k.size ∧
    (0 < k.align ∧ (k.align % a = 0 ∨ q.maskAligns a = true)) ∧
    (q.off.toNat % a = 0 ∨ q.maskAligns a = true))))

instance (g : Glob) (q : Ptr) (n : Nat) : Decidable (RangeOK g q n) :=
  inferInstanceAs (Decidable (AccessOK g q n 1 .read ∧ q.off.toNat + n < 2 ^ 64))

instance (m : Mem) (a : Ptr) (L : Nat) : Decidable (ArrW m a L) :=
  inferInstanceAs (Decidable (Room m a (L * 4) ∧
    ∀ i < L, AccessOK (globOf m) (a.add (i * 4)) 4 4 .write))

instance (m : Mem) (w sz al : Nat) (p : Ptr) (xs : List (BitVec w)) :
    Decidable (IntArr m w sz al p xs) :=
  inferInstanceAs (Decidable (Room m p (xs.length * sz) ∧ ∀ i (h : i < xs.length),
    m.load (.int w) (.val (p.add (i * sz))) al = .ok (.int w (.val xs[i]))))

instance (m : Mem) (w sz al : Nat) (p : Ptr) (xs : List (BitVec w)) :
    Decidable (IntArrW m w sz al p xs) :=
  inferInstanceAs (Decidable (IntArr m w sz al p xs ∧
    ∀ i < xs.length, ∃ k, m.check (p.add (i * sz)) (Ty.int w).storeSize al .write = .ok k))

/-! ## Owned bytes by evaluation -/

/-- **`q`'s block is alive and holds `bs` from `q`**, inside its size: a check by evaluation. -/
def holdsBytes (m : Mem) (q : Ptr) (bs : List Byte) : Bool :=
  match m.meta? q.blk with
  | some k => decide (k.live = .alive) && decide (q.off.toNat + bs.length ≤ k.size) &&
      (List.range bs.length).all fun i => decide (m.contents[(q.blk, q.off.toNat + i)]? = bs[i]?)
  | none => false

section
variable {w : Who}

/-- **Bytes a block holds are owned in full** (`own_ownArr`, its premises by evaluation). -/
theorem own_ownArr_of_holds {m : Mem} {q : Ptr} {bs : List Byte} (h : holdsBytes m q bs = true) :
    own (ownArr q Perm.full bs) m := by
  unfold holdsBytes at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hl, hs⟩, hc⟩ := h
    exact own_ownArr hk hl hs fun i hi => by rw [hc i hi, List.getElem?_eq_getElem hi]
  · cases h

end

/-! ## Closers for `concrete_leaf` -/

-- the invariant of a memory of global blocks
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact globalsMem_wf _ _)
-- owned bytes a block holds; owning nothing
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first | exact own_ownArr_of_holds (by decide +kernel) | exact own_emp _)
-- a state with no activation: fresh ids, and every access of a caller passes
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first
  | exact StG.IdsBelow.of_acts_nil rfl Nat.one_pos
  | exact StG.CallerPasses.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl _)
-- the empty memory and a frame pushed on it; the state entering a call, inside the call from the
-- caller's state, its innermost frame owning no block
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first
  | exact Mem.Wf.empty
  | exact Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial)
  | exact InCall.enter ..
  | exact enterSt_topFrameEmpty ..)

end LLVM2Lean.IR.Own
