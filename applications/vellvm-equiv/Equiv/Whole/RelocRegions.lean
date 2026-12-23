import Equiv.Whole.PlaceInvReloc

/-!
# `PlaceInvR`'s regions over `(ι, m)`, ungated

This file folds the relocation route's placement regions into the AA address agreement `AdAA`
(`RelF6AdCarry`), so that `AdCarry`'s `of_addr`/`extend` obligations carry them.

`PlaceInvR`'s three regions (`RelocLow`, `ArgvLowBand`, `RelocBand`; `PlaceInvReloc`) read only
`μ.ι` and `m.meta?`. Two of them are **gated on liveness** (`k.live = .alive`), and `AdCarry.setLive`
takes any `l`, including `.alive` (a `lifetime.start`, `Mem.lifetimeStart`), so a gated region is not
carried by `of_addr`: a dead block above `argvLow` may become alive again (mutation
`gated_not_carried` below). `RegionsR R ι m` states the three regions **over every mapped block,
alive or not**. As a predicate it is strictly stronger (`regions_fails_dead`), but every mapped
block's address and size are fixed when it is allocated, so the producers' obligations are the same:
`extend`'s `hold`/`hnew` are `PlaceInvR.extend`'s (`extend_map`).

* `RegionsR.of_addrSize`: a step that keeps every block's address and size (the shape of
  `AdCarry.of_addr` plus `size`); `of_fixed`, `pushFrame`, `writeBytes`, `setLive` (**any** `l`),
  `popFrame`, `free` follow.
* `RegionsR.extend`: an allocation, in `AdCarry.extend`'s binders (`hold` with `size`, `hι`, and
  `hnew` giving `NewR R aid k'` for every id mapped to the new block). `NewR` is one placement fact
  per region: an unrelocated non-`argv` block ends at or below `argvLow` (`end_le_of_placeOk`), an
  `argv` block at or below `argvLow + 2^34`, a relocated block lies in the band
  (`band_of_relocOk`). `RegionsR.extend_map` is the same at `MemMap.extend`, in `PlaceInvR.extend`'s
  binders.
* `PlaceInvR.of_regions`: `PlaceInv` (`MemF6.place`) and `RegionsR` give `PlaceInvR`, so the A5
  consumers (`reloc_disjoint_placeOk`, `PlaceInvR.toRelocHyp`) read it unchanged.

Rule 6 is in `RelocRegionsExamples`.
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (MemMap PtrMap)
open LLVM2Lean.IR (Mem BlockMeta BlockId)

set_option autoImplicit false

/-- **The relocation route's placement regions, ungated**: over every mapped block, alive or not,
an unrelocated non-`argv` block ends at or below `argvLow`, an `argv` block ends at or below
`argvLow + 2^34`, and a relocated block lies in `[argvLow + 2^34, 2^47]`. -/
structure RegionsR (R : N → Prop) (ι : PtrMap) (m : Mem) : Prop where
  low : ∀ aid b base k, ¬ ArgvAid aid → ¬ R aid → ι.blockOf aid = some (b, base) →
    m.meta? b = some k → k.addr.toNat + k.size ≤ F6.argvLow
  band : ∀ aid b base k, ArgvAid aid → ι.blockOf aid = some (b, base) →
    m.meta? b = some k → k.addr.toNat + k.size ≤ F6.argvLow + 2 ^ 34
  reloc : ∀ aid b base k, R aid → ι.blockOf aid = some (b, base) → m.meta? b = some k →
    F6.argvLow + 2 ^ 34 ≤ k.addr.toNat ∧ k.addr.toNat + k.size ≤ 2 ^ 47

/-- **The placement fact for a new block** mapped from `aid`, one conjunct per region. -/
def NewR (R : N → Prop) (aid : N) (k' : BlockMeta) : Prop :=
  (¬ ArgvAid aid → ¬ R aid → k'.addr.toNat + k'.size ≤ F6.argvLow) ∧
    (ArgvAid aid → k'.addr.toNat + k'.size ≤ F6.argvLow + 2 ^ 34) ∧
    (R aid → F6.argvLow + 2 ^ 34 ≤ k'.addr.toNat ∧ k'.addr.toNat + k'.size ≤ 2 ^ 47)

namespace RegionsR

variable {R : N → Prop}

/-! ## To the gated forms -/

theorem toRelocLow {μ : MemMap} {m : Mem} (h : RegionsR R μ.ι m) : RelocLow R μ m :=
  fun aid b base k hA hR hb hk _ => h.low aid b base k hA hR hb hk

theorem toArgvLowBand {μ : MemMap} {m : Mem} (h : RegionsR R μ.ι m) : ArgvLowBand μ m :=
  fun aid b base k hA hb hk _ => h.band aid b base k hA hb hk

theorem toRelocBand {μ : MemMap} {m : Mem} (h : RegionsR R μ.ι m) : RelocBand R μ m :=
  h.reloc

/-! ## Carries -/

/-- **A step that keeps every block's address and size** (`AdCarry.of_addr`'s premise, plus
`size`). Liveness is not read. -/
theorem of_addrSize {ι : PtrMap} {m m' : Mem} (h : RegionsR R ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.addr = k'.addr ∧
      k.size = k'.size) : RegionsR R ι m' where
  low aid b base k' hA hR hb hk' := by
    obtain ⟨k, hk, ha, hs⟩ := hm b k' hk'
    rw [← ha, ← hs]; exact h.low aid b base k hA hR hb hk
  band aid b base k' hA hb hk' := by
    obtain ⟨k, hk, ha, hs⟩ := hm b k' hk'
    rw [← ha, ← hs]; exact h.band aid b base k hA hb hk
  reloc aid b base k' hr hb hk' := by
    obtain ⟨k, hk, ha, hs⟩ := hm b k' hk'
    rw [← ha, ← hs]; exact h.reloc aid b base k hr hb hk

/-- **A step that keeps every block's fixed fields** (`PlaceInv.of_fixed`'s premise without the
liveness conjunct). -/
theorem of_fixed {ι : PtrMap} {m m' : Mem} (h : RegionsR R ι m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed) :
    RegionsR R ι m' :=
  h.of_addrSize fun b k' hk' =>
    let ⟨k, h0, hf⟩ := hk b k' hk'
    ⟨k, h0, congrArg LLVM2Lean.IR.Fixed.addr hf, congrArg LLVM2Lean.IR.Fixed.size hf⟩

theorem pushFrame {ι : PtrMap} {m : Mem} (h : RegionsR R ι m) : RegionsR R ι m.pushFrame :=
  h.of_fixed fun _ k' hk' => ⟨k', hk', rfl⟩

theorem writeBytes {ι : PtrMap} {m : Mem} (h : RegionsR R ι m) (b : BlockId) (o : Nat)
    (bs : List LLVM2Lean.IR.Byte) : RegionsR R ι (m.writeBytes b o bs) :=
  h.of_fixed fun _ k' hk' => ⟨k', hk', rfl⟩

/-- **Any liveness change**, `.alive` included (`lifetime.start`): this is what the gated
`PlaceInvR.setLive` cannot do. -/
theorem setLive {ι : PtrMap} {m : Mem} (h : RegionsR R ι m) (b0 : BlockId)
    (l : LLVM2Lean.IR.Live) : RegionsR R ι (m.setLive b0 l) :=
  h.of_fixed fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k => rw [hk] at hk'; cases hk'; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hk', rfl⟩

theorem popFrame {ι : PtrMap} {m m' : Mem} (h : RegionsR R ι m) (hL : m.popFrame = .ok m') :
    RegionsR R ι m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine h.of_fixed fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL b] at hk'
  cases hk : m.meta? b with
  | none => rw [hk] at hk'; cases hk'
  | some k =>
    rw [hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k, rfl, ?_⟩
    subst hk'; split <;> rfl

theorem free {ι : PtrMap} {m m' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (h : RegionsR R ι m) (hF : m.free fam p = .ok m') : RegionsR R ι m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-! ## A fresh block -/

/-- **An allocation of block `bn`**, in `AdCarry.extend`'s binders: the other blocks keep their
address and size (`hold`), the map changes only at `bn` (`hι`), and every id mapped to `bn` gets
its region's placement fact (`hnew`). -/
theorem extend {ι ι' : PtrMap} {m m' : Mem} {bn : BlockId} (h : RegionsR R ι m)
    (hold : ∀ b, b ≠ bn → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧
      k'.addr = k.addr ∧ k'.size = k.size)
    (hι : ∀ aid b base, ι'.blockOf aid = some (b, base) → b ≠ bn → ι.blockOf aid = some (b, base))
    (hnew : ∀ aid base k', ι'.blockOf aid = some (bn, base) → m'.meta? bn = some k' →
      NewR R aid k') :
    RegionsR R ι' m' where
  low aid b base k' hA hR hb hk' := by
    by_cases hbn : b = bn
    · subst hbn; exact (hnew aid base k' hb hk').1 hA hR
    · obtain ⟨k, hk, ha, hs⟩ := hold b hbn k' hk'
      rw [ha, hs]; exact h.low aid b base k hA hR (hι aid b base hb hbn) hk
  band aid b base k' hA hb hk' := by
    by_cases hbn : b = bn
    · subst hbn; exact (hnew aid base k' hb hk').2.1 hA
    · obtain ⟨k, hk, ha, hs⟩ := hold b hbn k' hk'
      rw [ha, hs]; exact h.band aid b base k hA (hι aid b base hb hbn) hk
  reloc aid b base k' hr hb hk' := by
    by_cases hbn : b = bn
    · subst hbn; exact (hnew aid base k' hb hk').2.2 hr
    · obtain ⟨k, hk, ha, hs⟩ := hold b hbn k' hk'
      rw [ha, hs]; exact h.reloc aid b base k hr (hι aid b base hb hbn) hk

/-- **`extend` at `MemMap.extend`**, in `PlaceInvR.extend`'s binders (`hna hbm hold hnew hnewR`):
the two interfaces ask for the same placement facts. -/
theorem extend_map {μ : MemMap} {m m' : Mem} (h : RegionsR R μ.ι m) {aid : N} {bn : BlockId}
    {addr : Z} {n : Nat} (hna : ¬ ArgvAid aid)
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base))
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b)
    (hnew : ¬ R aid → ∀ k, m'.meta? bn = some k → k.addr.toNat + k.size ≤ F6.argvLow)
    (hnewR : R aid → ∀ k, m'.meta? bn = some k →
      F6.argvLow + 2 ^ 34 ≤ k.addr.toNat ∧ k.addr.toNat + k.size ≤ 2 ^ 47) :
    RegionsR R (μ.extend aid bn addr n).ι m' :=
  h.extend (bn := bn)
    (fun b hb k' hk' => ⟨k', by rw [← hold b hb]; exact hk', rfl, rfl⟩)
    (fun x b base hx hb => by
      simp only [MemMap.extend] at hx
      by_cases hxa : x = aid
      · subst hxa; simp at hx; exact absurd hx.1.symm hb
      · rwa [ite_eq_right hxa] at hx)
    (fun x base k' hx hk' => by
      simp only [MemMap.extend] at hx
      by_cases hxa : x = aid
      · subst hxa
        exact ⟨fun _ hR => hnew hR k' hk', fun hA => absurd hA hna, fun hr => hnewR hr k' hk'⟩
      · rw [ite_eq_right hxa] at hx; exact absurd hx (hbm x base))

/-- **No mapped id** (the empty start). -/
theorem of_empty {ι : PtrMap} {m : Mem} (hι : ∀ aid, ι.blockOf aid = none) : RegionsR R ι m where
  low aid _ _ _ _ _ hb _ := by rw [hι aid] at hb; cases hb
  band aid _ _ _ _ hb _ := by rw [hι aid] at hb; cases hb
  reloc aid _ _ _ _ hb _ := by rw [hι aid] at hb; cases hb

/-- `R` up to the mapped ids, as `PlaceInvR.congr`. -/
theorem congr {R' : N → Prop} {ι : PtrMap} {m : Mem} (h : RegionsR R ι m)
    (hR : ∀ aid e, ι.blockOf aid = some e → (R aid ↔ R' aid)) : RegionsR R' ι m where
  low aid b base k hA hR' hb hk :=
    h.low aid b base k hA (fun hr => hR' ((hR aid _ hb).mp hr)) hb hk
  band := h.band
  reloc aid b base k hr hb hk := h.reloc aid b base k ((hR aid _ hb).mpr hr) hb hk

end RegionsR

/-- **`PlaceInvR` from `MemF6.place` and the regions**: the A5 consumers (`reloc_disjoint_placeOk`,
`PlaceInvR.toRelocHyp`) then read it unchanged. -/
theorem PlaceInvR.of_regions {R : N → Prop} {μ : MemMap} {m : Mem} (hp : PlaceInv μ m)
    (h : RegionsR R μ.ι m) : PlaceInvR R μ m :=
  ⟨hp.1, hp.2, h.toRelocLow, h.toArgvLowBand, h.toRelocBand⟩

/-- **`NewR` from `PlaceOk`** for an unrelocated, non-`argv` block at Vellvm's address `c`. -/
theorem newR_of_placeOk {R : N → Prop} {aid : N} (hA : ¬ ArgvAid aid) (hR : ¬ R aid)
    {σ : Equiv.Bridge.VState} {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c)
    {k : BlockMeta} (ha : k.addr = BitVec.ofInt 64 c) (hs : k.size ≤ size) : NewR R aid k :=
  ⟨fun _ _ => end_le_of_placeOk hok ha hs, fun h => absurd h hA, fun h => absurd h hR⟩

/-- **`NewR` from `RelocOk`** for a relocated, non-`argv` block at `c + relocK`. -/
theorem newR_of_relocOk {R : N → Prop} {aid : N} (hA : ¬ ArgvAid aid) (hr : R aid)
    {σ : Equiv.Bridge.VState} {n : Nat} {c : Int} (hok : RelocOk σ n c) {k : BlockMeta}
    (ha : k.addr = BitVec.ofNat 64 (c.toNat + relocK)) (hs : k.size = n) : NewR R aid k :=
  ⟨fun _ h => absurd hr h, fun h => absurd h hA, fun _ => band_of_relocOk hok ha hs⟩

end Equiv.Whole.RelF6.Reloc
