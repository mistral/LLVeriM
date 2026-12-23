import Equiv.Whole.RelF6Live

/-!
# (e): `StackOwned` and `AddrAgree` across LLVM2Lean's memory operations

`RelF6Live.StackOwned` (every alive stack block is in a frame) is kept by each memory operation of
F6's code: a function entry (`pushFrame`), an exit (`popFrame`: the popped frame's blocks become
dead), `alloca` (the new block goes into the top frame), `malloc` (a heap block), `free` (a block
becomes `freed`), and any write of bytes (no metadata changes). `StackOwned.of_meta` is the common
step: the frames only grow and no block becomes an alive stack block outside them.

`AddrAgree` follows: every operation that keeps `ι` keeps it, and an allocation
extends it given the placement agreement of the new block. `LiveAgree` (which pairs with Vellvm's
bytes) is the rest of item (e).
-/

namespace Equiv.Whole.RelF6

open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam Frame)

set_option autoImplicit false

/-- **The common step**: `StackOwned` passes to `m'` when every alive stack block of `m'` was an
alive stack block of `m`, and every frame of `m` that owns it is still a frame of `m'`, owning it. -/
theorem StackOwned.of_meta {m m' : Mem} (h : StackOwned m)
    (hk : ∀ b k', m'.meta? b = some k' → k'.kind = .stack → k'.live = .alive →
      ∃ k, m.meta? b = some k ∧ k.kind = .stack ∧ k.live = .alive)
    (hf : ∀ b, (∃ fr ∈ m.frames, b ∈ fr.blks) → ∃ fr ∈ m'.frames, b ∈ fr.blks) :
    StackOwned m' := fun b k' hb hs hl => by
  obtain ⟨k, hk0, hs0, hl0⟩ := hk b k' hb hs hl
  exact hf b (h b k hk0 hs0 hl0)

/-- **Same metadata and frames**: a write of bytes, or any operation that leaves both alone. -/
theorem StackOwned.congr {m m' : Mem} (h : StackOwned m) (hm : ∀ b, m'.meta? b = m.meta? b)
    (hf : m'.frames = m.frames) : StackOwned m' :=
  h.of_meta (fun b k' hb hs hl => ⟨k', (hm b) ▸ hb, hs, hl⟩) (fun _ hb => hf ▸ hb)

/-- **A store** (`writeBytes`). -/
theorem StackOwned.writeBytes {m : Mem} (h : StackOwned m) (b : BlockId) (o : Nat)
    (bs : List LLVM2Lean.IR.Byte) : StackOwned (m.writeBytes b o bs) :=
  h.congr (fun _ => rfl) rfl

/-- **A function entry** (`pushFrame`). -/
theorem StackOwned.pushFrame {m : Mem} (h : StackOwned m) : StackOwned m.pushFrame :=
  h.of_meta (fun b k' hb hs hl => ⟨k', hb, hs, hl⟩)
    (fun _ ⟨fr, hfr, hb⟩ => ⟨fr, by simp [hfr], hb⟩)

/-- **A function exit** (`popFrame`): the popped frame's blocks become dead, the others keep their
frame. -/
theorem StackOwned.popFrame {m m' : Mem} (h : StackOwned m) (hL : m.popFrame = .ok m') :
    StackOwned m' := by
  obtain ⟨fr, frs, hf, hf', -⟩ := Mem.popFrame_eq_ok hL
  intro b k' hb hs hl
  rw [Mem.meta?_popFrame hf hL b] at hb
  cases hk : m.meta? b with
  | none => rw [hk] at hb; cases hb
  | some k =>
    rw [hk] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    by_cases hin : b ∈ fr.blks
    · simp only [hin, ↓reduceIte] at hb; subst hb; cases hl
    · simp only [hin, ↓reduceIte] at hb; subst hb
      obtain ⟨g, hg, hbg⟩ := h b k hk hs hl
      rw [hf] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact absurd hbg hin
      · exact ⟨g, hf' ▸ hg, hbg⟩

/-- **`alloca`**: the new block goes into the top frame; no other block changes. -/
theorem StackOwned.alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : StackOwned m) (hA : m.alloca size align d c = .ok (p, m')) : StackOwned m' := by
  obtain ⟨fr, frs, x, hf, -, -, hp, rfl⟩ := Mem.alloca_eq_ok hA
  intro b k' hb hs hl
  by_cases hbn : b = m.blocks.size
  · subst hbn; exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
  · have hb0 : m.meta? b = some k' := by
      have := Mem.meta?_alloca hA (b := b) (by rw [hp]; exact hbn)
      rw [← this]; exact hb
    obtain ⟨g, hg, hbg⟩ := h b k' hb0 hs hl
    rw [hf] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _ hbg⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, hbg⟩

/-- **`malloc`**: a heap block, or nothing (null). -/
theorem StackOwned.malloc {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : StackOwned m) (hw : 0 < m.blocks.size) (hM : m.malloc fam size align s c = .ok (p, m')) :
    StackOwned m' := by
  by_cases hp : p = Ptr.null
  · subst hp; rw [Mem.malloc_null hM hw]; exact h
  obtain ⟨-, -, ⟨a, ha⟩, hold, hfr, -⟩ := Mem.malloc_fresh hM hp
  refine h.of_meta (fun b k' hb hs hl => ?_) (fun b hb => hfr ▸ hb)
  by_cases hbp : b = p.blk
  · subst hbp; rw [ha] at hb; cases hb; cases hs
  · exact ⟨k', (hold b hbp) ▸ hb, hs, hl⟩

/-- **`setLive` to a non-alive state**: a block that is not alive afterwards. -/
theorem StackOwned.setLive {m : Mem} (h : StackOwned m) (b0 : BlockId) {l : LLVM2Lean.IR.Live}
    (hl0 : l ≠ .alive) : StackOwned (m.setLive b0 l) := by
  refine h.of_meta (fun b k' hb hs hl => ?_) (fun _ hb => by simpa [Mem.setLive] using hb)
  rw [Mem.setLive, Mem.meta?_modifyMeta] at hb
  split at hb
  · cases hk : m.meta? b with
    | none => rw [hk] at hb; cases hb
    | some k => rw [hk] at hb; cases hb; exact absurd hl hl0
  · exact ⟨k', hb, hs, hl⟩

/-- **`free`**: the freed block becomes `freed`. -/
theorem StackOwned.free {m m' : Mem} {fam : Fam} {p : LLVM2Lean.IR.PPtr} (h : StackOwned m)
    (hF : m.free fam p = .ok m') : StackOwned m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ (by decide)


/-! ## `AddrAgree` across LLVM2Lean's operations

A block's address never changes after allocation. So `AddrAgree` passes to `m'` when the same map
`ι` is used and every block of `m'` is a block of `m` at the same address (`AddrAgree.of_addr`):
`pushFrame`, `popFrame`, `free`, `setLive`, `writeBytes`. An allocation extends the map with the
new block (`AddrAgree.extend`); its new entry's address agreement is the placement fact that
the oracle gives (`oracleOf6`'s `.place` answer is Vellvm's address), a premise here. -/

section AddrAgree
open Equiv.Bridge (PtrMap)

/-- **Common step**: each block of `m'` existed in `m` at the same address. -/
theorem AddrAgree.of_addr {ι : PtrMap} {m m' : Mem} (h : AddrAgree ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr) :
    AddrAgree ι m' := fun aid b base k' hb hk' => by
  obtain ⟨k, hk, he⟩ := hm b k' hk'
  rw [he]; exact h aid b base k hb hk

theorem AddrAgree.pushFrame {ι : PtrMap} {m : Mem} (h : AddrAgree ι m) : AddrAgree ι m.pushFrame :=
  h.of_addr fun _ k' hk' => ⟨k', hk', rfl⟩

theorem AddrAgree.writeBytes {ι : PtrMap} {m : Mem} (h : AddrAgree ι m) (b : BlockId) (o : Nat)
    (bs : List LLVM2Lean.IR.Byte) : AddrAgree ι (m.writeBytes b o bs) :=
  h.of_addr fun _ k' hk' => ⟨k', hk', rfl⟩

theorem AddrAgree.setLive {ι : PtrMap} {m : Mem} (h : AddrAgree ι m) (b0 : BlockId)
    (l : LLVM2Lean.IR.Live) : AddrAgree ι (m.setLive b0 l) :=
  h.of_addr fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k => rw [hk] at hk'; cases hk'; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hk', rfl⟩

theorem AddrAgree.popFrame {ι : PtrMap} {m m' : Mem} (h : AddrAgree ι m)
    (hL : m.popFrame = .ok m') : AddrAgree ι m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine h.of_addr fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL b] at hk'
  cases hk : m.meta? b with
  | none => rw [hk] at hk'; cases hk'
  | some k =>
    rw [hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k, rfl, ?_⟩
    subst hk'; split <;> rfl

theorem AddrAgree.free {ι : PtrMap} {m m' : Mem} {fam : Fam} {p : LLVM2Lean.IR.PPtr}
    (h : AddrAgree ι m) (hF : m.free fam p = .ok m') : AddrAgree ι m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-- **An allocation**: `m'` adds block `bn` (fresh in `m`) and keeps every other block's address;
`ι'` extends `ι` and maps only to old blocks or to `bn`, and each of its entries at `bn` has `bn`'s
address as base (the placement agreement). -/
theorem AddrAgree.extend {ι ι' : PtrMap} {m m' : Mem} {bn : BlockId} (h : AddrAgree ι m)
    (hold : ∀ b, b ≠ bn → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr)
    (hι : ∀ aid b base, ι'.blockOf aid = some (b, base) → b ≠ bn → ι.blockOf aid = some (b, base))
    (hnew : ∀ aid base k', ι'.blockOf aid = some (bn, base) → m'.meta? bn = some k' →
      k'.addr = BitVec.ofInt 64 base.toInt) :
    AddrAgree ι' m' := fun aid b base k' hb hk' => by
  by_cases hbn : b = bn
  · subst hbn; exact hnew aid base k' hb hk'
  · obtain ⟨k, hk, he⟩ := hold b hbn k' hk'
    rw [he]; exact h aid b base k (hι aid b base hb hbn) hk

/-- `alloca`'s side of `AddrAgree.extend`'s `hold`. -/
theorem alloca_hold {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (hA : m.alloca size align d c = .ok (p, m')) :
    ∀ b, b ≠ p.blk → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr :=
  fun _ hb k' hk' => ⟨k', (Mem.meta?_alloca hA hb) ▸ hk', rfl⟩

/-- `malloc`'s side of `AddrAgree.extend`'s `hold`. -/
theorem malloc_hold {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (hw : 0 < m.blocks.size) (hM : m.malloc fam size align s c = .ok (p, m')) :
    ∀ b, b ≠ p.blk → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr := by
  intro b hb k' hk'
  by_cases hp : p = Ptr.null
  · subst hp; rw [Mem.malloc_null hM hw] at hk'; exact ⟨k', hk', rfl⟩
  · obtain ⟨-, -, -, hold, -⟩ := Mem.malloc_fresh hM hp
    exact ⟨k', (hold b hb) ▸ hk', rfl⟩

/-! ### The `argv`-free form (`MemF6.addr : AddrAgreeNoArgv`)

`MemF6.addr` is `AddrAgreeNoArgv`: the same agreement, but outside
`argv`'s two allocations. Each lemma above has its twin here; the `argv` premise passes through
unchanged, since none of these operations changes which allocation ids are `argv`'s. -/

theorem AddrAgreeNoArgv.of_addr' {ι : PtrMap} {m m' : Mem} (h : AddrAgreeNoArgv ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr) :
    AddrAgreeNoArgv ι m' :=
  h.of_addr fun b k' hk' => let ⟨k, hk, he⟩ := hm b k' hk'; ⟨k, hk, he.symm⟩

theorem AddrAgreeNoArgv.pushFrame {ι : PtrMap} {m : Mem} (h : AddrAgreeNoArgv ι m) :
    AddrAgreeNoArgv ι m.pushFrame :=
  h.of_addr' fun _ k' hk' => ⟨k', hk', rfl⟩

theorem AddrAgreeNoArgv.writeBytes {ι : PtrMap} {m : Mem} (h : AddrAgreeNoArgv ι m) (b : BlockId)
    (o : Nat) (bs : List LLVM2Lean.IR.Byte) : AddrAgreeNoArgv ι (m.writeBytes b o bs) :=
  h.of_addr' fun _ k' hk' => ⟨k', hk', rfl⟩

theorem AddrAgreeNoArgv.setLive {ι : PtrMap} {m : Mem} (h : AddrAgreeNoArgv ι m) (b0 : BlockId)
    (l : LLVM2Lean.IR.Live) : AddrAgreeNoArgv ι (m.setLive b0 l) :=
  h.of_addr' fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k => rw [hk] at hk'; cases hk'; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hk', rfl⟩

theorem AddrAgreeNoArgv.popFrame {ι : PtrMap} {m m' : Mem} (h : AddrAgreeNoArgv ι m)
    (hL : m.popFrame = .ok m') : AddrAgreeNoArgv ι m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine h.of_addr' fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL b] at hk'
  cases hk : m.meta? b with
  | none => rw [hk] at hk'; cases hk'
  | some k =>
    rw [hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k, rfl, ?_⟩
    subst hk'; split <;> rfl

theorem AddrAgreeNoArgv.free {ι : PtrMap} {m m' : Mem} {fam : Fam} {p : LLVM2Lean.IR.PPtr}
    (h : AddrAgreeNoArgv ι m) (hF : m.free fam p = .ok m') : AddrAgreeNoArgv ι m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-- **An allocation**, `argv`-free form: as `AddrAgree.extend`, with the placement agreement
`hnew` needed only for non-`argv` ids. -/
theorem AddrAgreeNoArgv.extend {ι ι' : PtrMap} {m m' : Mem} {bn : BlockId}
    (h : AddrAgreeNoArgv ι m)
    (hold : ∀ b, b ≠ bn → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr)
    (hι : ∀ aid b base, ι'.blockOf aid = some (b, base) → b ≠ bn → ι.blockOf aid = some (b, base))
    (hnew : ∀ aid base k', ¬ ArgvAid aid → ι'.blockOf aid = some (bn, base) →
      m'.meta? bn = some k' → k'.addr = BitVec.ofInt 64 base.toInt) :
    AddrAgreeNoArgv ι' m' := fun aid b base k' hA hb hk' => by
  by_cases hbn : b = bn
  · subst hbn; exact hnew aid base k' hA hb hk'
  · obtain ⟨k, hk, he⟩ := hold b hbn k' hk'
    rw [he]; exact h aid b base k hA (hι aid b base hb hbn) hk

end AddrAgree

end Equiv.Whole.RelF6
