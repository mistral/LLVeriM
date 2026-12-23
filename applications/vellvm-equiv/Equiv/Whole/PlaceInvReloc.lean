import Equiv.Whole.PlaceRelocF6

/-!
# The placement invariant under relocation

This is part (c) of the aa relocation route. F6's `PlaceInv`
(`RelF6Defs`) is `PlaceSize ∧ ArgvHigh`. The placement proofs (`PlaceF6.admissible_of_placeOk`,
`AllocaF6Mem.admissible_alloca`) also read `AddrAgreeNoArgv`: every non-`argv` block sits at
Vellvm's address, so below `argvLow`, where `PlaceOk` puts it.

Under relocation, a relocated block (`R`) sits at its Vellvm base plus `relocK`, at or above
`argvLow + 2^34`. The widened invariant states the three regions:

* `low` (`RelocK.RelocLow`): an alive block that is neither `argv`'s nor relocated ends at or below
  `argvLow`.
* `band` (`RelocK.ArgvLowBand`): an alive `argv` block ends at or below `argvLow + 2^34`.
* `reloc` (`RelocBand`, new): a relocated block, alive or not, starts at or above
  `argvLow + 2^34` and ends at or below `2^47`.

It keeps `PlaceInv`'s two halves, so `PlaceInvR.toPlaceInv` gives F6's form back.
`PlaceInvR.toRelocHyp` gives `PlaceRelocF6.RelocHyp`, the hypothesis of the relocated placement
`malloc_eq_reloc`.

The definitions live here and not in `RelF6Defs`, because `RelocK` imports `RelF6Defs`.

## Preservation

* **Carries:** `of_fixed` covers every step that keeps `μ` and every block's fixed fields and makes
  no block alive. From it: `popFrame`, `pushFrame`, `writeBytes`, `free` and `setLive` at a
  non-alive state.
* **A fresh block** (`extend`), with one premise per region of the new id:
  - `hnew`: unrelocated, the block ends at or below `argvLow` (from `PlaceOk`, by
    `end_le_of_placeOk`);
  - `hnewR`: relocated, the block is in the band (from `RelocOk`, by `band_of_relocOk`).

  `RelocLow.extend` and `ArgvLowBand.extend` are the shapes for the `malloc` arm.
  `alloca` is `extend` with `hnew` (an `alloca` is never relocated).
* `congr`: `R` is a free parameter; two sets that agree on the mapped ids give the same invariant.
* `reloc_disjoint_low_block`: a relocated block is disjoint from every range that ends at or below
  `argvLow + 2^34`. This is the case an unrelocated placement (`alloca`, an unrelocated `malloc`)
  needs for the relocated blocks.

There is no relocated-vs-relocated disjointness here on purpose: two relocated blocks are disjoint
because their Vellvm allocations are, translated by the one offset `relocK` (`RelocAgree R relocK`,
`PlaceRelocF6.reloc_region_ok`), not by a placement region.

Rule 6 is in `PlaceInvRelocExamples`. A reached instance (a `PlaceInvR` at heap_gap.ll's relocated
`malloc`, `heap_gap_reloc_reach`) belongs with the consumer that assembles it.
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (MemMap PtrMap VState)
open LLVM2Lean.IR (Mem BlockMeta BlockId)

set_option autoImplicit false

/-- **The relocated band**: every mapped relocated block, alive or not, starts at or above
`argvLow + 2^34` and ends at or below the layout's top `2^47`. -/
def RelocBand (R : N → Prop) (μ : MemMap) (m : Mem) : Prop :=
  ∀ aid b base k, R aid → μ.ι.blockOf aid = some (b, base) → m.meta? b = some k →
    F6.argvLow + 2 ^ 34 ≤ k.addr.toNat ∧ k.addr.toNat + k.size ≤ 2 ^ 47

/-- **F6's placement invariant under relocation**: `PlaceInv`'s two halves, plus the three
regions `RelocLow`, `ArgvLowBand` and `RelocBand`. -/
structure PlaceInvR (R : N → Prop) (μ : MemMap) (m : Mem) : Prop where
  size : PlaceSize μ m
  argv : ArgvHigh μ.ι m
  low : RelocLow R μ m
  band : ArgvLowBand μ m
  reloc : RelocBand R μ m

/-- **F6's form back**: `PlaceInvR` gives `PlaceInv`. -/
theorem PlaceInvR.toPlaceInv {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m) :
    PlaceInv μ m := ⟨h.size, h.argv⟩

/-- **The relocated placement's hypothesis** (`PlaceRelocF6.RelocHyp`), from `PlaceInvR` and
`MemF6`'s other parts at the route's address agreement. -/
theorem PlaceInvR.toRelocHyp {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem}
    (h : PlaceInvR R μ m) (hinv : Equiv.Ops.MemInv μ σ m) (hnc : Equiv.Ops.LiveBound.NoCopy m)
    (hvab : Equiv.Ops.VAddrBound μ σ m) (ha : AddrAgreeExcept (fun a => ArgvAid a ∨ R a) μ.ι m)
    (hr : RelocAgree R (relocK : Int) μ.ι m) : RelocHyp R μ σ m :=
  ⟨hinv, hnc, hvab, h.size, ha, hr, h.low, h.band⟩

/-! ## Carries -/

/-- `RelocLow` along a step that keeps `μ` and every block's fixed fields and makes no block alive. -/
theorem RelocLow.of_fixed {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : RelocLow R μ m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed ∧
      (k'.live = .alive → k.live = .alive)) : RelocLow R μ m' := by
  intro aid b base k' hA hR hb hk' hl
  obtain ⟨k, hk0, hf, hlv⟩ := hk b k' hk'
  have h1 : k.addr = k'.addr := congrArg LLVM2Lean.IR.Fixed.addr hf
  have h2 : k.size = k'.size := congrArg LLVM2Lean.IR.Fixed.size hf
  rw [← h1, ← h2]; exact h aid b base k hA hR hb hk0 (hlv hl)

/-- `ArgvLowBand` along the same steps. -/
theorem ArgvLowBand.of_fixed {μ : MemMap} {m m' : Mem} (h : ArgvLowBand μ m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed ∧
      (k'.live = .alive → k.live = .alive)) : ArgvLowBand μ m' := by
  intro aid b base k' hA hb hk' hl
  obtain ⟨k, hk0, hf, hlv⟩ := hk b k' hk'
  have h1 : k.addr = k'.addr := congrArg LLVM2Lean.IR.Fixed.addr hf
  have h2 : k.size = k'.size := congrArg LLVM2Lean.IR.Fixed.size hf
  rw [← h1, ← h2]; exact h aid b base k hA hb hk0 (hlv hl)

/-- `RelocBand` along any step that keeps every block's fixed fields (liveness is not read). -/
theorem RelocBand.of_fixed {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : RelocBand R μ m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed) :
    RelocBand R μ m' := by
  intro aid b base k' hR hb hk'
  obtain ⟨k, hk0, hf⟩ := hk b k' hk'
  have h1 : k.addr = k'.addr := congrArg LLVM2Lean.IR.Fixed.addr hf
  have h2 : k.size = k'.size := congrArg LLVM2Lean.IR.Fixed.size hf
  rw [← h1, ← h2]; exact h aid b base k hR hb hk0

/-- **`PlaceInvR` along a step that keeps `μ` and every block's fixed fields, and makes no block
alive** (`PlaceInv.of_fixed`'s premise). -/
theorem PlaceInvR.of_fixed {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : PlaceInvR R μ m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed ∧
      (k'.live = .alive → k.live = .alive)) : PlaceInvR R μ m' :=
  have hp := h.toPlaceInv.of_fixed hk
  ⟨hp.1, hp.2, h.low.of_fixed hk, h.band.of_fixed hk,
    h.reloc.of_fixed fun b k' hk' => let ⟨k, h0, hf, _⟩ := hk b k' hk'; ⟨k, h0, hf⟩⟩

/-- **A frame pop** keeps `PlaceInvR`: it only marks the popped frame's blocks dead. -/
theorem PlaceInvR.popFrame {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : PlaceInvR R μ m)
    (hL : m.popFrame = .ok m') : PlaceInvR R μ m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine h.of_fixed fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL] at hk'
  cases hk0 : m.meta? b with
  | none => rw [hk0] at hk'; cases hk'
  | some k0 =>
    rw [hk0] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k0, rfl, ?_⟩
    split at hk' <;> (subst hk'; exact ⟨rfl, fun hl => by first | cases hl | exact hl⟩)

/-- **A frame push** keeps `PlaceInvR` (no block changes). -/
theorem PlaceInvR.pushFrame {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m) :
    PlaceInvR R μ m.pushFrame :=
  h.of_fixed fun _ k' hk' => ⟨k', hk', rfl, id⟩

/-- **A write** keeps `PlaceInvR` (contents only). -/
theorem PlaceInvR.writeBytes {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    (b : BlockId) (o : Nat) (bs : List LLVM2Lean.IR.Byte) : PlaceInvR R μ (m.writeBytes b o bs) :=
  h.of_fixed fun _ k' hk' => ⟨k', hk', rfl, id⟩

/-- **Setting a block to a non-alive state** (`dead`, `freed`) keeps `PlaceInvR`. -/
theorem PlaceInvR.setLive {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    (b0 : BlockId) {l : LLVM2Lean.IR.Live} (hl : l ≠ .alive) : PlaceInvR R μ (m.setLive b0 l) :=
  h.of_fixed fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k =>
        rw [hk] at hk'; cases hk'
        exact ⟨k, rfl, rfl, fun h' => absurd h' hl⟩
    · exact ⟨k', hk', rfl, id⟩

/-- **`free`** keeps `PlaceInvR`: it is the identity or marks one block `freed`. -/
theorem PlaceInvR.free {R : N → Prop} {μ : MemMap} {m m' : Mem} {fam : LLVM2Lean.IR.Fam}
    {p : LLVM2Lean.IR.PPtr} (h : PlaceInvR R μ m) (hF : m.free fam p = .ok m') :
    PlaceInvR R μ m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ (by decide)

/-! ## A fresh block -/

/-- **`RelocLow` at a fresh block** `bn` mapped to a fresh id `aid`: the other blocks keep their
metadata; the new block ends at or below `argvLow` unless it is relocated (`hnew`). -/
theorem RelocLow.extend {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : RelocLow R μ m) {aid : N}
    {bn : BlockId} {addr : Z} {n : Nat}
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base))
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b)
    (hnew : ¬ R aid → ∀ k, m'.meta? bn = some k → k.addr.toNat + k.size ≤ F6.argvLow) :
    RelocLow R (μ.extend aid bn addr n) m' := by
  intro x b base k hA hR hb hk hl
  simp only [MemMap.extend] at hb
  by_cases hxa : x = aid
  · subst hxa; simp at hb; obtain ⟨rfl, -⟩ := hb; exact hnew hR k hk
  · rw [ite_eq_right hxa] at hb
    have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
    rw [hold b hbb] at hk
    exact h x b base k hA hR hb hk hl

/-- **`ArgvLowBand` at a fresh block** mapped to a fresh id outside `argv`. -/
theorem ArgvLowBand.extend {μ : MemMap} {m m' : Mem} (h : ArgvLowBand μ m) {aid : N}
    {bn : BlockId} {addr : Z} {n : Nat} (hna : ¬ ArgvAid aid)
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base))
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b) :
    ArgvLowBand (μ.extend aid bn addr n) m' := by
  intro x b base k hA hb hk hl
  simp only [MemMap.extend] at hb
  by_cases hxa : x = aid
  · subst hxa; exact absurd hA hna
  · rw [ite_eq_right hxa] at hb
    have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
    rw [hold b hbb] at hk
    exact h x b base k hA hb hk hl

/-- **`RelocBand` at a fresh block**: the new block is in the band if it is relocated (`hnewR`). -/
theorem RelocBand.extend {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : RelocBand R μ m) {aid : N}
    {bn : BlockId} {addr : Z} {n : Nat}
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base))
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b)
    (hnewR : R aid → ∀ k, m'.meta? bn = some k →
      F6.argvLow + 2 ^ 34 ≤ k.addr.toNat ∧ k.addr.toNat + k.size ≤ 2 ^ 47) :
    RelocBand R (μ.extend aid bn addr n) m' := by
  intro x b base k hR hb hk
  simp only [MemMap.extend] at hb
  by_cases hxa : x = aid
  · subst hxa; simp at hb; obtain ⟨rfl, -⟩ := hb; exact hnewR hR k hk
  · rw [ite_eq_right hxa] at hb
    have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
    rw [hold b hbb] at hk
    exact h x b base k hR hb hk

/-- **`PlaceInvR` at a fresh block** `bn` of `n` bytes, mapped to a fresh id `aid` outside `argv`:
`PlaceInv.extend`'s premises, plus where the new block lies, by whether it is relocated. -/
theorem PlaceInvR.extend {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : PlaceInvR R μ m) {aid : N}
    {bn : BlockId} {addr : Z} {n : Nat} (hna : ¬ ArgvAid aid)
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base)) (hk : ∀ k, m'.meta? bn = some k → k.size = n)
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b)
    (hnew : ¬ R aid → ∀ k, m'.meta? bn = some k → k.addr.toNat + k.size ≤ F6.argvLow)
    (hnewR : R aid → ∀ k, m'.meta? bn = some k →
      F6.argvLow + 2 ^ 34 ≤ k.addr.toNat ∧ k.addr.toNat + k.size ≤ 2 ^ 47) :
    PlaceInvR R (μ.extend aid bn addr n) m' :=
  have hp := h.toPlaceInv.extend (addr := addr) hna hbm hk hold
  ⟨hp.1, hp.2, h.low.extend hbm hold hnew, h.band.extend hna hbm hold, h.reloc.extend hbm hold hnewR⟩

/-- **An unrelocated fresh block** (`alloca`, an unrelocated `malloc`): `extend` with
`hnewR` vacuous. -/
theorem PlaceInvR.extend_low {R : N → Prop} {μ : MemMap} {m m' : Mem} (h : PlaceInvR R μ m)
    {aid : N} {bn : BlockId} {addr : Z} {n : Nat} (hna : ¬ ArgvAid aid) (hnR : ¬ R aid)
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base)) (hk : ∀ k, m'.meta? bn = some k → k.size = n)
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b)
    (hnew : ∀ k, m'.meta? bn = some k → k.addr.toNat + k.size ≤ F6.argvLow) :
    PlaceInvR R (μ.extend aid bn addr n) m' :=
  h.extend hna hbm hk hold (fun _ => hnew) (fun hr => absurd hr hnR)

/-- **`hnew` from `PlaceOk`**: a block at Vellvm's address `c` (`k.addr = ofInt c`), of at most
`size` bytes, ends below `argvLow` when `PlaceOk σ size align c` holds. -/
theorem end_le_of_placeOk {σ : VState} {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c)
    {k : BlockMeta} (ha : k.addr = BitVec.ofInt 64 c) (hs : k.size ≤ size) :
    k.addr.toNat + k.size ≤ F6.argvLow := by
  obtain ⟨hc0, -, -, hlow, -⟩ := hok
  have : k.addr.toNat = c.toNat := by
    rw [ha, BitVec.toNat_ofInt]
    simp only [F6.argvLow] at hlow
    rw [Int.emod_eq_of_lt hc0 (by omega)]
  rw [this]; omega

/-- **`hnewR` from `RelocOk`**: a block at `c + relocK` (the relocated answer) of `n` bytes is in the
band when `RelocOk σ n c` holds. -/
theorem band_of_relocOk {σ : VState} {n : Nat} {c : Int} (hok : RelocOk σ n c) {k : BlockMeta}
    (ha : k.addr = BitVec.ofNat 64 (c.toNat + relocK)) (hs : k.size = n) :
    F6.argvLow + 2 ^ 34 ≤ k.addr.toNat ∧ k.addr.toNat + k.size ≤ 2 ^ 47 := by
  have h1 := argv_le_relocK
  have h2 := reloc_fits hok.2.2.2
  have : k.addr.toNat = c.toNat + relocK := by
    rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [this, hs]; omega

/-! ## Changing `R` -/

/-- **`R` up to the mapped ids**: two relocated sets that agree on every mapped allocation give the
same invariant (the intrinsic `RelocSet` is one such `R'`). -/
theorem PlaceInvR.congr {R R' : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    (hR : ∀ aid e, μ.ι.blockOf aid = some e → (R aid ↔ R' aid)) : PlaceInvR R' μ m :=
  ⟨h.size, h.argv,
    fun aid b base k hA hR' hb hk hl =>
      h.low aid b base k hA (fun hr => hR' ((hR aid _ hb).mp hr)) hb hk hl,
    h.band,
    fun aid b base k hr hb hk => h.reloc aid b base k ((hR aid _ hb).mpr hr) hb hk⟩

/-- **No relocated block**: when `R` names no mapped allocation, the band is vacuous. -/
theorem RelocBand.of_none {R : N → Prop} {μ : MemMap} {m : Mem}
    (hR : ∀ aid e, μ.ι.blockOf aid = some e → ¬ R aid) : RelocBand R μ m :=
  fun aid _ _ _ hr hb _ => absurd hr (hR aid _ hb)

/-! ## What an unrelocated placement reads -/

/-- **A relocated block never overlaps a low range**: a mapped relocated block is disjoint from
every range that ends at or below `argvLow + 2^34` (an unrelocated placement under `PlaceOk`, or
`argv`'s band). This is the relocated case of `admissible_of_placeOk`/`admissible_alloca`'s
overlap argument. -/
theorem reloc_disjoint_low_block {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} (hr : R aid)
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) {x s : Nat}
    (hx : x + s ≤ F6.argvLow + 2 ^ 34) :
    LLVM2Lean.IR.Layout.Disjoint x s k.range :=
  .inr (.inr (.inl (Nat.le_trans hx (h.reloc aid b base k hr hb hk).1)))

/-- **An alive unrelocated, non-`argv` block never overlaps the relocated region** (`low`): the
other orientation, for a relocated placement. -/
theorem low_disjoint_block {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} (hA : ¬ ArgvAid aid) (hr : ¬ R aid)
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hl : k.live = .alive)
    {x s : Nat} (hx : F6.argvLow ≤ x) :
    LLVM2Lean.IR.Layout.Disjoint x s k.range :=
  .inr (.inr (.inr (Nat.le_trans (h.low aid b base k hA hr hb hk hl) hx)))

/-- **A relocated block never meets a `PlaceOk` range** (the A5 `Reloc` branch of
`PlaceF6.admissible_of_placeOk` and `AllocaF6Mem`'s placements): the range `[c, c + size)` that
`F6.PlaceOk` admits ends below `argvLow`, and a mapped relocated block starts at or above
`argvLow + 2^34` (`RelocBand`). It is read in `Mem.reused`'s orientation (`Disjoint x s k.range`). -/
theorem reloc_disjoint_placeOk {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} (hr : R aid)
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) {σ : VState}
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    LLVM2Lean.IR.Layout.Disjoint c.toNat size k.range :=
  reloc_disjoint_low_block h hr hb hk (by have := hok.2.2.2.1; omega)

/-- **The numeric form**: the `PlaceOk` range ends at or before a mapped relocated block starts. -/
theorem reloc_range_disjoint_placeOk {R : N → Prop} {μ : MemMap} {m : Mem} (h : PlaceInvR R μ m)
    {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} (hr : R aid)
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) {σ : VState}
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    c.toNat + size ≤ k.addr.toNat := by
  have := hok.2.2.2.1; have := (h.reloc aid b base k hr hb hk).1; omega

end Equiv.Whole.RelF6.Reloc
