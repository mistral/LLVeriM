import LLVM2Lean.IR.Memory.Wf

/-!
# Address-observing code: what a proof can use

(docs: pointers, "What a proof can use about addresses")

Every block's base address is an internal choice, drawn when it is allocated (`Mem.alloc`,
`Memory/Layout.lean`), so a property of every run holds for every admissible layout, and a property
of every memory `m` with `m.Wf` (`Mem.Placed`) holds for every such layout. Every step of the
semantics keeps `Wf`, so a whole call does (`Module.call_wf`, `IR/CallKept/WfCall.lean`): a
program proof that uses these lemmas needs `m.Wf` of the initial memory only.
The lemmas:

* `sub_same_block`: a same-block pointer difference is the offset difference, whatever the layout
  (C `p - q`, `std::vector::size()`);
* `lt_same_block`: a same-block address order is the offset order, offsets within the block (its
  one-past pointer included);
* `aligned_addr`: an offset multiple of `n` into a block whose alignment is a multiple of `n` is an
  address multiple of `n`;
* `eq_distinct_alive`: pointers strictly inside two distinct alive blocks have distinct addresses;
* `cmp_both_outcomes`: there is no cross-block order: two oracle answers place the same two blocks
  in opposite orders.

The allocation side (`alloc_admissible`, `alloc_complete`, `alloc_oom`) restates the decoder's
three properties on memories: the new block's address is admissible, every admissible address is
the decoding of some oracle answer (the ∀-form loses no layout), and `oom` means that no address is
admissible.
-/

namespace LLVM2Lean.IR
open FVM
namespace Mem

variable {m : Mem}

theorem addrOf_eq {p : Ptr} {k : BlockMeta} (hk : m.meta? p.blk = some k) :
    m.addrOf p = some (k.addr + p.off) := by
  simp [addrOf, hk]

theorem addrOf_eq_some {p : Ptr} {a : BitVec 64} (h : m.addrOf p = some a) :
    ∃ k, m.meta? p.blk = some k ∧ a = k.addr + p.off := by
  simp only [addrOf, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, rfl⟩

/-! ## Allocation: the decoder's properties on memories -/

/-- The address a new block gets is admissible for it. -/
theorem alloc_admissible {m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (hm : m.Marked)
    (h : m.alloc size align kind live c u l sp r cp = .ok (p, m')) :
    ∃ k, m'.meta? p.blk = some k ∧
      Layout.Admissible layout (m.rivals live) size (max align 1) k.addr.toNat := by
  obtain ⟨x, hx, rfl, rfl⟩ := alloc_eq_ok h
  rw [place_eq_decode hm] at hx
  refine ⟨{ size, align, addr := BitVec.ofNat 64 x, kind, space := sp, region := r, unnamed := u,
             label := l, copy := cp, startsDead := live == .dead, live }, by simp [meta?], ?_⟩
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Layout.decode_lt hx) layout_top_le)]
    using Layout.decode_spec hx

/-- **Every admissible address is reached**: the oracle's answer `x` places the block at `x`. -/
theorem alloc_complete {size align x : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool}
    (hx : Layout.Admissible layout (m.rivals live) size (max align 1) x) :
    m.alloc size align kind live x u l sp r cp = .ok (m.newBlock
      { size, align, addr := BitVec.ofNat 64 x, kind, space := sp, region := r, unnamed := u,
        label := l, copy := cp, startsDead := live == .dead, live }) := by
  have hp : m.place live size (max align 1) x = some x := by
    unfold place
    split
    · split
      · rfl
      · exact Layout.decode_complete hx
    · rename_i hs; exact absurd hx.toStatic hs
  simp [alloc, hp]

/-- `oom` exactly when no address is admissible. -/
theorem alloc_oom {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool} {sp : AddrSpace}
    {r : Region} {cp : Bool} {e : Outcome}
    (h : m.alloc size align kind live c u l sp r cp = .error e) :
    e = .oom ∧ ∀ x, ¬ Layout.Admissible layout (m.rivals live) size (max align 1) x := by
  unfold alloc at h
  split at h
  · cases h
  · rename_i hn; cases h; exact ⟨rfl, Layout.decode_eq_none (decode_eq_none_of_place hn)⟩

/-! ## What a proof can use -/

/-- **A block lies below the layout's `top`**, the target's address bound (`Target.layout`; the null
block included). -/
theorem Wf.lt_top (hw : m.Wf) {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k) :
    k.addr.toNat + k.size < layout.top := by
  by_cases hb : b = 0
  · subst hb; obtain ⟨h1, h2⟩ := hw.placed.null k hk; simp [h1, h2, layout, Target.layout]
  · exact (hw.placed.base b k hk hb).fits

/-- A block does not reach the end of the address space (the null block included). -/
theorem Wf.fits (hw : m.Wf) {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k) :
    k.addr.toNat + k.size < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (hw.lt_top hk) layout_top_le

/-- An address inside a block (one-past included) does not wrap. -/
theorem toNat_addr (hw : m.Wf) {p : Ptr} {k : BlockMeta} (hk : m.meta? p.blk = some k)
    (hp : p.off.toNat ≤ k.size) : (k.addr + p.off).toNat = k.addr.toNat + p.off.toNat :=
  BitVec.toNat_add_of_lt (by have := hw.fits hk; omega)

/-- **An address inside a block has its sign bit clear** (one-past included): the block lies below
the target's address bound, itself at most `2 ^ 63` (`layout_top_le_sign`). So `icmp samesign` of
such an address and a non-negative integer (null, a small constant) is never poison on account of
the address. -/
theorem Wf.msb_addr (hw : m.Wf) {p : Ptr} {k : BlockMeta} (hk : m.meta? p.blk = some k)
    (hp : p.off.toNat ≤ k.size) : (k.addr + p.off).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, toNat_addr hw hk hp]
  have h1 := hw.lt_top hk
  have h2 := layout_top_le_sign
  have h3 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- **Same-block difference**: the difference of two addresses in one block is the difference of
their offsets, in every memory, so under every layout (C `p - q`). -/
theorem sub_same_block {p q : Ptr} {a b : BitVec 64} (hpq : p.blk = q.blk)
    (ha : m.addrOf p = some a) (hb : m.addrOf q = some b) : a - b = p.off - q.off := by
  obtain ⟨k, hk, rfl⟩ := addrOf_eq_some ha
  obtain ⟨k', hk', rfl⟩ := addrOf_eq_some hb
  rw [hpq, hk'] at hk; cases hk
  grind

/-- **Same-block order**: within a block (one-past included), the address order is the offset
order (C `p < q`, `p != end`). -/
theorem lt_same_block (hw : m.Wf) {p q : Ptr} {k : BlockMeta} (hpq : p.blk = q.blk)
    (hk : m.meta? p.blk = some k) (hp : p.off.toNat ≤ k.size) (hq : q.off.toNat ≤ k.size) :
    k.addr + p.off < k.addr + q.off ↔ p.off < q.off := by
  rw [hpq] at hk
  have h₁ := toNat_addr hw (p := p) (by rw [hpq]; exact hk) hp
  have h₂ := toNat_addr hw (p := q) hk hq
  simp only [BitVec.lt_def, h₁, h₂]
  omega

/-- **Alignment**: an offset multiple of `n` into a block aligned to a multiple of `n` is an
address multiple of `n`, under every layout (`ptrtoint p & (n-1)`, `!align n`). -/
theorem aligned_addr (hw : m.Wf) {p : Ptr} {k : BlockMeta} {n : Nat} (hb : p.blk ≠ 0)
    (hk : m.meta? p.blk = some k) (hn : n ∣ k.align) (hal : 0 < k.align) (ho : n ∣ p.off.toNat)
    (hp : p.off.toNat ≤ k.size) : n ∣ (k.addr + p.off).toNat := by
  rw [toNat_addr hw hk hp]
  have hbase := (hw.placed.base _ k hk hb).aligned
  rw [Nat.max_eq_left hal] at hbase
  exact Nat.dvd_add (Nat.dvd_trans hn (Nat.dvd_of_mod_eq_zero hbase)) ho

/-- **Distinct alive blocks have distinct addresses**: two pointers strictly inside two distinct
alive blocks never have equal addresses. -/
theorem eq_distinct_alive (hw : m.Wf) {p q : Ptr} {k k' : BlockMeta} (hne : p.blk ≠ q.blk)
    (hk : m.meta? p.blk = some k) (hk' : m.meta? q.blk = some k') (hl : k.live = .alive)
    (hl' : k'.live = .alive) (hp : p.off.toNat < k.size) (hq : q.off.toNat < k'.size) :
    k.addr + p.off ≠ k'.addr + q.off := by
  intro he
  have h₁ := toNat_addr hw hk (Nat.le_of_lt hp)
  have h₂ := toNat_addr hw hk' (Nat.le_of_lt hq)
  have hd := hw.placed.disjoint _ _ _ _ hne hk hk' hl hl'
  have := congrArg BitVec.toNat he
  simp only [Layout.Disjoint, BlockMeta.range, Layout.Range.stop] at hd
  omega

/-! ## No cross-block order -/

/-- Two heap blocks of 4 bytes, placed by the oracle's answers `c₁` and `c₂`: their addresses. -/
def twoBlocks (c₁ c₂ : Nat) : Option (BitVec 64 × BitVec 64) :=
  match Mem.empty.malloc .malloc 4 4 true c₁ with
  | .ok (p, m) =>
    match m.malloc .malloc 4 4 true c₂ with
    | .ok (q, m) => do return (← m.addrOf p, ← m.addrOf q)
    | .error _ => none
  | .error _ => none

/-- **No cross-block order**: the same two allocations, under two oracle answers, come in opposite
orders, so a theorem that holds for every layout cannot depend on it. -/
theorem cmp_both_outcomes : twoBlocks 16 32 = some (16, 32) ∧ twoBlocks 32 16 = some (32, 16) := by
  decide

end Mem
end LLVM2Lean.IR
