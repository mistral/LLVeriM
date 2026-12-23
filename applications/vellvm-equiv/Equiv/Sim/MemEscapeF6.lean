import Equiv.Ops.MemF3
import Equiv.Sim.LocalsLive4
import Equiv.Whole.RelF6Defs
import Equiv.Whole.RelF6
import Equiv.Whole.RelF6AdCarry

/-!
# `Mem.escape` keeps the memory invariants

LLVM2Lean's `ptrtoint` may expose the operand's block (`StG.expose q`: `Mem.escape q.blk` on the
view and a `noteHeld` of the heap records). `escape` sets only the block record's `escaped` flag,
which no invariant of the bridge reads. This file proves that for every invariant that the
`ptrtoint` step must keep:

* `EscEq`, `escape_back`/`escape_fwd`: a record of `m.escape b'` is a record of `m` up to
  `escaped`, and conversely; bytes and frames are unchanged (`byteAt_escape`, `frames_escape`).
* `MemRel.escape`, `MemInv.escape`, `MemF3.escape` (each field), `FragAt.of_escape`.
* F6's invariants: `AddrAgree.escape`, `LiveAgree.escape`; `NullBlk.escape`; the whole memory
  invariant `MemF6.escape` (`RelF6.MemF6`).
* The value invariants: `LivePtr4.escape`, `LocalsLive4.escape`, `GlobalsLive4.expose`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Sim.MemEscapeF6
open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open LLVM2Lean.IR (Mem BlockMeta BlockId)

/-- `k'` is `k`, or `k` with its `escaped` flag set: what `Mem.escape` does to a record. -/
def EscEq (k k' : BlockMeta) : Prop := k' = k ∨ k' = { k with escaped := true }

theorem EscEq.map {β : Type} {k k' : BlockMeta} (h : EscEq k k') (f : BlockMeta → β)
    (hf : ∀ k : BlockMeta, f { k with escaped := true } = f k) : f k' = f k := by
  rcases h with rfl | rfl
  · rfl
  · exact hf k

theorem meta?_escape (m : Mem) (b b' : BlockId) :
    (m.escape b').meta? b = (m.meta? b).map (fun k => if b' = b then { k with escaped := true } else k) := by
  simp only [Mem.escape, Mem.meta?_modifyMeta]
  by_cases h : b' = b <;> simp [h]

/-- Backward: a record of `m.escape b'` comes from a record of `m`. -/
theorem escape_back {m : Mem} {b b' : BlockId} {k' : BlockMeta} (h : (m.escape b').meta? b = some k') :
    ∃ k, m.meta? b = some k ∧ EscEq k k' := by
  rw [meta?_escape] at h
  cases hk : m.meta? b with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h; cases h
    refine ⟨k, rfl, ?_⟩
    split
    · exact .inr rfl
    · exact .inl rfl

/-- Forward: a record of `m` stays, up to `escaped`, in `m.escape b'`. -/
theorem escape_fwd {m : Mem} {b b' : BlockId} {k : BlockMeta} (h : m.meta? b = some k) :
    ∃ k', (m.escape b').meta? b = some k' ∧ EscEq k k' := by
  rw [meta?_escape, h]
  refine ⟨_, rfl, ?_⟩
  split
  · exact .inr rfl
  · exact .inl rfl

@[simp] theorem byteAt_escape (m : Mem) (b' b : BlockId) (o : Nat) :
    (m.escape b').byteAt b o = m.byteAt b o := rfl

@[simp] theorem frames_escape (m : Mem) (b' : BlockId) : (m.escape b').frames = m.frames := rfl

theorem sized_escape {m : Mem} {b' b : BlockId} (h : Equiv.Bridge.memSized (m.escape b') b) :
    Equiv.Bridge.memSized m b := by
  obtain ⟨k', hk', hs⟩ := h
  obtain ⟨k, hk, he⟩ := escape_back hk'
  exact ⟨k, hk, (he.map (·.size) fun _ => rfl) ▸ hs⟩

/-- **`MemRel` is kept by `Mem.escape`** (LLVM2Lean's `ptrtoint`, `StG.expose`): the escape flag is
read by no field of `MemRel`. -/
theorem MemRel.escape {μ : MemMap} {s : VState} {m : Mem} (h : MemRel μ s m) (b' : BlockId) :
    MemRel μ s (m.escape b') := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, ⟨h7a, h7b⟩⟩ := h
  refine ⟨h1, fun aid b base hb => ?_, fun a mb aid' ha => ?_, fun aid b base k' o hb hk' hl ho => ?_,
    fun b k' hb0 hk' hl hs hc => ?_, ⟨fs, g, h6a, ListRel_frames_congr2 (fun _ => sized_escape) h6b rfl, h6c⟩,
    ⟨fun r ps hr p hp => ?_, fun b k' fam hk' hkd hl hs => ?_⟩⟩
  · obtain ⟨k, hk⟩ := h2 aid b base hb
    obtain ⟨k', hk', -⟩ := escape_fwd (b' := b') hk
    exact ⟨k', hk'⟩
  · rcases h3 a mb aid' ha with hvo | ⟨aid, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
    · exact .inl hvo
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') e3
    rcases he with rfl | rfl
    · exact .inr ⟨aid, b, base, k', e1, e2, hk', e4, e5, e6, e7, e8⟩
    · exact .inr ⟨aid, b, base, _, e1, e2, hk', e4, e5, e6, e7, e8⟩
  · obtain ⟨k, hk, he⟩ := escape_back hk'
    exact h4 aid b base k o hb hk ((he.map (·.live) fun _ => rfl) ▸ hl) ho
  · obtain ⟨k, hk, he⟩ := escape_back hk'
    exact h5 b k hb0 hk ((he.map (·.live) fun _ => rfl) ▸ hl) ((he.map (·.size) fun _ => rfl) ▸ hs)
      ((he.map (·.copy) fun _ => rfl) ▸ hc)
  · obtain ⟨aid, b, k, fam, e1, e2, e3, e4, e5⟩ := h7a r ps hr p hp
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') e3
    exact ⟨aid, b, k', fam, e1, e2, hk', (he.map (·.kind) fun _ => rfl).trans e4,
      (he.map (·.live) fun _ => rfl).trans e5⟩
  · obtain ⟨k, hk, he⟩ := escape_back hk'
    exact h7b b k fam hk ((he.map (·.kind) fun _ => rfl) ▸ hkd) ((he.map (·.live) fun _ => rfl) ▸ hl)
      ((he.map (·.size) fun _ => rfl) ▸ hs)

theorem MemInv.escape {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m) (b' : BlockId) :
    MemInv μ s (m.escape b') :=
  ⟨MemRel.escape h.rel b', h.prov, h.vframes, h.vheap, h.wf.escape b', h.heapNotDead.escape b', h.globs,
    h.copyStack.escape b'⟩

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV in
theorem FragAt.of_escape {μ : MemMap} {s : VState} {m : Mem} {b' : BlockId} {x p q}
    (h : FragAt μ s (m.escape b') x p q) : FragAt μ s m x p q := by
  obtain ⟨i, aid, b, base, k', j, as, e1, e2, e3, e4, e5⟩ := h
  obtain ⟨k, hk, he⟩ := escape_back e3
  exact ⟨i, aid, b, base, k, j, as, e1, e2, hk, (he.map (·.live) fun _ => rfl) ▸ e4, e5⟩

theorem MemF3.escape {μ : MemMap} {σ : VState} {m : Mem} (h : MemF3 μ σ m) (b' : BlockId) :
    MemF3 μ σ (m.escape b') where
  inv := MemInv.escape h.inv b'
  sb := fun aid b base k' hb hk' hl => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    rw [he.map (·.size) fun _ => rfl]
    exact h.sb aid b base k hb hk ((he.map (·.live) fun _ => rfl) ▸ hl)
  nc := fun b k' hk' hl => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    rw [he.map (·.copy) fun _ => rfl]
    exact h.nc b k hk ((he.map (·.live) fun _ => rfl) ▸ hl)
  canon := fun x1 x2 p1 p2 q h1 h2 => h.canon x1 x2 p1 p2 q (FragAt.of_escape h1) (FragAt.of_escape h2)
  vab := ⟨fun aid b base k' hb hk' => by
      obtain ⟨k, hk, he⟩ := escape_back hk'
      rw [he.map (·.size) fun _ => rfl]
      exact h.vab.base aid b base k hb hk, h.vab.zero⟩
  nofrag := fun b k' hk' hs o q j as => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact h.nofrag b k hk ((he.map (·.kind) fun _ => rfl) ▸ hs) o q j as
  padG := fun b o hp => by
    obtain ⟨k, hk, hs⟩ := h.padG b o hp
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact ⟨k', hk', (he.map (·.kind) fun _ => rfl) ▸ hs⟩

/-- **F6's address invariant is kept by `Mem.escape`**: no address changes. -/
theorem AddrAgree.escape {ι : PtrMap} {m : Mem} (h : AddrAgree ι m) (b' : BlockId) :
    AddrAgree ι (m.escape b') := fun aid b base k' hb hk' => by
  obtain ⟨k, hk, he⟩ := escape_back hk'
  rw [he.map (·.addr) fun _ => rfl]
  exact h aid b base k hb hk

/-- **F6's liveness invariant is kept by `Mem.escape`**: no block changes state. -/
theorem LiveAgree.escape {ι : PtrMap} {σ : VState} {m : Mem}
    (h : Equiv.Whole.RelF6.LiveAgree ι σ m) (b' : BlockId) :
    Equiv.Whole.RelF6.LiveAgree ι σ (m.escape b') := fun aid b base hb => by
  rw [h aid b base hb]
  constructor
  · rintro ⟨k, hk, hl⟩
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact ⟨k', hk', (he.map (·.live) fun _ => rfl).trans hl⟩
  · rintro ⟨k', hk', hl⟩
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact ⟨k, hk, (he.map (·.live) fun _ => rfl) ▸ hl⟩

/-- **The null block stays**: its address and flags are not `escaped`. -/
theorem NullBlk.escape [LLVM2Lean.IR.Who] {m : Mem} (h : LLVM2Lean.IR.NullBlk m) (b' : BlockId) :
    LLVM2Lean.IR.NullBlk (m.escape b') := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
  exact ⟨k', hk', (he.map (·.addr) fun _ => rfl).trans h1, (he.map (·.unnamed) fun _ => rfl).trans h2,
    (he.map (·.label) fun _ => rfl).trans h3⟩

open Equiv.Sim.LocalsLive4 in
theorem LivePtr4.escape {μ : MemMap} {m : Mem} {p : VPtr} (h : LivePtr4 μ m p) (b' : BlockId) :
    LivePtr4 μ (m.escape b') p := by
  rcases h with h | h | h | h
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, hfr, hp⟩ := h
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact .inl ⟨addr, aid, b, base, k', rfl, hb, hk', (he.map (·.kind) fun _ => rfl).trans hs,
      (he.map (·.live) fun _ => rfl).trans hl, (he.map (·.hidden) fun _ => rfl).trans hh, hfr, hp⟩
  · obtain ⟨addr, aid, b, base, k, fam, rfl, hb, hk, hs, hp⟩ := h
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact .inr (.inl ⟨addr, aid, b, base, k', fam, rfl, hb, hk', (he.map (·.kind) fun _ => rfl).trans hs, hp⟩)
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, hp⟩ := h
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact .inr (.inr (.inl ⟨addr, aid, b, base, k', rfl, hb, hk', (he.map (·.kind) fun _ => rfl) ▸ hs,
      (he.map (·.live) fun _ => rfl).trans hl, (he.map (·.hidden) fun _ => rfl).trans hh, hp⟩))
  · exact .inr (.inr (.inr h))

open Equiv.Sim.LocalsLive4 in
theorem LocalsLive4.escape {μ : MemMap} {m : Mem} {ex l ρ} (h : LocalsLive4 μ m ex l ρ) (b' : BlockId) :
    LocalsLive4 μ (m.escape b') ex l ρ :=
  ⟨fun x v hx hex p hp => LivePtr4.escape (h.1 x v hx hex p hp) b', h.2⟩

open Equiv.Sim.LocalsLive4 in
/-- **`GlobalsLive4` is kept by `St.expose`** (LLVM2Lean's `ptrtoint`): the address table stays, and
a global block's record changes only in `escaped`. -/
theorem GlobalsLive4.expose {μ : MemMap} {M : LLVM2Lean.IR.Module} {genv} {s : LLVM2Lean.IR.St}
    (h : GlobalsLive4 μ M genv s) (q : LLVM2Lean.IR.Ptr) : GlobalsLive4 μ M genv (s.expose q) := by
  intro g gl hg
  obtain ⟨pv, pl, h1, h2, h3, h4⟩ := h g gl hg
  obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, hp⟩ := h4
  obtain ⟨k', hk', he⟩ := escape_fwd (b' := q.blk) hk
  exact ⟨_, pl, h1, h2, h3, addr, aid, b, base, k', rfl, hb, hk', (he.map (·.kind) fun _ => rfl) ▸ hs,
    (he.map (·.live) fun _ => rfl).trans hl, (he.map (·.hidden) fun _ => rfl).trans hh, hp⟩

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV in
/-- **F6's memory invariant is kept by `Mem.escape`** (each field as in `MemF3.escape`; the lock
`PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag` is per byte: the Vellvm side is unchanged and `escape` changes
no byte, no block size and no liveness), at either `wild` (`LockF6 … wild`). -/
theorem MemF6.escape {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (h : Equiv.Whole.RelF6.MemF6 μ σ m wild Ad) (b' : BlockId) :
    Equiv.Whole.RelF6.MemF6 μ σ (m.escape b') wild Ad where
  inv := MemInv.escape h.inv b'
  sb := fun aid b base k' hb hk' hl => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    rw [he.map (·.size) fun _ => rfl]
    exact h.sb aid b base k hb hk ((he.map (·.live) fun _ => rfl) ▸ hl)
  nc := fun b k' hk' hl => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    rw [he.map (·.copy) fun _ => rfl]
    exact h.nc b k hk ((he.map (·.live) fun _ => rfl) ▸ hl)
  lock := by
    have hF : Equiv.Ops.FragsIn (m.escape b') := fun b k' o q j as hk' hb => by
      obtain ⟨k, hk, he⟩ := escape_back hk'
      rw [he.map (·.size) fun _ => rfl]
      exact h.lock.2.1 b k o q j as hk (by rwa [byteAt_escape] at hb)
    cases wild
    · exact ⟨h.lock.1, hF, fun x p i aid b base k' hr hb hk' hl => by
        obtain ⟨k, hk, he⟩ := escape_back hk'
        rw [byteAt_escape]
        exact h.lock.2.2 x p i aid b base k hr hb hk ((he.map (·.live) fun _ => rfl).symm.trans hl)⟩
    · exact ⟨h.lock.1, hF, fun x p i aid b base k' hr hb hk' hl => by
        obtain ⟨k, hk, he⟩ := escape_back hk'
        rw [byteAt_escape]
        exact h.lock.2.2 x p i aid b base k hr hb hk ((he.map (·.live) fun _ => rfl).symm.trans hl)⟩
  vab := ⟨fun aid b base k' hb hk' => by
      obtain ⟨k, hk, he⟩ := escape_back hk'
      rw [he.map (·.size) fun _ => rfl]
      exact h.vab.base aid b base k hb hk, h.vab.zero⟩
  padG := fun b o hp => by
    obtain ⟨k, hk, hs⟩ := h.padG b o hp
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact ⟨k', hk', (he.map (·.kind) fun _ => rfl) ▸ hs⟩
  addr := Equiv.Whole.RelF6.AdCarry.of_addr h.addr fun b k' hk' => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact ⟨k, hk, (he.map (·.addr) fun _ => rfl).symm, (he.map (·.size) fun _ => rfl).symm⟩
  live := LiveAgree.escape h.live b'
  owned := fun b k' hk' hs hl => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact h.owned b k hk ((he.map (·.kind) fun _ => rfl).symm.trans hs)
      ((he.map (·.live) fun _ => rfl).symm.trans hl)
  vcover := h.vcover
  place := h.place.of_fixed fun b k' hk' => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact ⟨k, hk, (he.map (·.fixed) fun _ => rfl).symm, fun hl => (he.map (·.live) fun _ => rfl) ▸ hl⟩
  glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_escape h.glue.1 b',
    h.glue.2.fixedKept h.inv.rel.mapped (Equiv.Whole.GlueF6NullBlk.fixedKept_escape m b')⟩
  heap := h.heap.of_fixed fun b k' hk' => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact ⟨k, hk, (he.map (·.fixed) fun _ => rfl).symm⟩
  stackSz := h.stackSz.of_fixed fun b k' hk' => by
    obtain ⟨k, hk, he⟩ := escape_back hk'
    exact ⟨k, hk, (he.map (·.fixed) fun _ => rfl).symm⟩

end Equiv.Sim.MemEscapeF6
