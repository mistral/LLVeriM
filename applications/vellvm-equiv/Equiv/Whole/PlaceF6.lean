import Equiv.Whole.RelF6LivePres

/-!
# LLVM2Lean's placement takes Vellvm's address

At F6's witness oracle, an `alloca` or `malloc` reads Vellvm's next address `c` (`F6.Rq6`'s
`.place` request), and `¬ F6.BadPlace` makes it `F6.PlaceOk`: not null, aligned for LLVM2Lean's
alignment, below `argvLow`, and none of its bytes live in Vellvm. This file shows that
LLVM2Lean's `Mem.place` then keeps `c` (`Layout.decode_complete`, through `Mem.place_eq_decode`).
For that, `[c, c + size)` must be disjoint from every alive LLVM2Lean range (`Layout.Admissible`).
The ranges fall into three groups:

* **Unmapped alive blocks** have size `0`. `MemRel.alive` maps every alive block of positive size
  that is not a `byval` copy (`MemF6.nc`), and the null block is empty (`Mem.Placed.null`).
* **Mapped blocks outside `argv`** sit at Vellvm's base (`MemF6.addr`, with `MemF6.vab` for the
  range). Their first `μ.size aid` bytes are live in Vellvm (`MemRel.bytesL`), which `PlaceOk`'s
  third conjunct excludes. Their LLVM2Lean size must be at most `μ.size aid`, or LLVM2Lean's padding
  past Vellvm's bytes could hold the new block (`pad_gap_eq.ll`). `MemF6.sb`
  bounds it only by `2 · μ.size aid`, so `MemF6.place`'s `PlaceSize` states it. It holds along F6 runs because
  `BadPlaceInit`/`BadPlace` exclude every global and `alloca` whose sizes differ (D-0026), and
  `malloc` asks both sides for the same `n` bytes.
* **`argv`'s blocks** (`ArgvAid`) are where `initAns6` put them, at or above `argvLow`
  (`MemF6.place`'s `ArgvHigh`). `PlaceOk`'s fourth conjunct keeps the new block below them.

`PlaceInv` is the `MemF6` field `place`, with its carry lemmas `PlaceInv.of_fixed`/`PlaceInv.extend` in `RelF6Defs`.

* `place_eq_vellvm`: `m.place .alive size align c.toNat = some c.toNat`.
* `malloc_eq_vellvm`: the `malloc` instance, at LLVM2Lean's `malloc` alignment: the new block is at
  `c`, with `n` bytes, alive, of kind `heap .malloc`.

The shared consumer is the alloca case (`AllocaStep6`) next to the `malloc` case.
-/

namespace Equiv.Whole.RelF6

open Equiv.Bridge (MemMap PtrMap VState)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam)

set_option autoImplicit false

/-- **The new block's range is admissible** against LLVM2Lean's alive ranges. -/
theorem admissible_of_placeOk {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    LLVM2Lean.IR.Layout.Admissible Mem.layout m.occupied size align c.toNat := by
  obtain ⟨hc0, hst, hnl, hlow, -⟩ := hok
  refine ⟨hst, fun r hr => ?_⟩
  simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff,
    decide_eq_true_eq] at hr
  obtain ⟨k, ⟨hkm, hkl⟩, rfl⟩ := hr
  obtain ⟨b, hb, hkb⟩ := Array.mem_iff_getElem.mp hkm
  have hk : m.meta? b = some k := by simp [Mem.meta?, hb, hkb]
  simp only [LLVM2Lean.IR.Layout.Disjoint, BlockMeta.range, LLVM2Lean.IR.Layout.Range.stop]
  by_cases hs0 : k.size = 0
  · exact .inr (.inl hs0)
  by_cases hb0 : b = 0
  · subst hb0; exact .inr (.inl (hM.inv.wf.placed.null k hk).2)
  obtain ⟨aid, base, hab⟩ := hM.inv.rel.alive b k hb0 hk hkl (Nat.pos_of_ne_zero hs0)
    (hM.nc b k hk hkl)
  by_cases hA : ArgvAid aid
  · have := hM.place.2 aid b base k hA hab hk
    exact .inr (.inr (.inl (by omega)))
  have haddr := hM.addr aid b base k hA hab hk
  have hsz := hM.place.1 aid b base k hA hab hk hkl
  obtain ⟨hb1, hb2⟩ := hM.vab.base aid b base k hab hk
  have hkn : k.addr.toNat = base.toInt.toNat := by
    rw [haddr, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hkn]
  -- an overlap puts a Vellvm-live byte of `aid` inside `[c, c + size)`
  refine Classical.byContradiction fun hov => ?_
  simp only [not_or, Nat.not_le] at hov
  obtain ⟨hsz0, -, hlt1, hlt2⟩ := hov
  have hlive : ∀ (o j : Nat), o < k.size → j < size → base.toInt + o = c + j → False := by
    intro o j ho hj he
    obtain ⟨mb, hrd⟩ := hM.inv.rel.bytesL aid b base k o hab hk hkl (by omega)
    apply hnl j hj
    simp only [F6.VLiveAt, F6.vmem]
    rw [← he, hrd]; rfl
  by_cases hcb : base.toInt ≤ c
  · exact hlive (c - base.toInt).toNat 0 (by omega) (by omega) (by omega)
  · exact hlive 0 (base.toInt - c).toNat (by omega) (by omega) (by omega)

/-- **`Mem.place` takes Vellvm's address** (`place_eq_decode`, `decode_complete`). -/
theorem place_eq_vellvm {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    m.place .alive size align c.toNat = some c.toNat := by
  rw [Mem.place_eq_decode hM.inv.wf.placed.marked, Mem.rivals, ite_eq_left rfl]
  exact LLVM2Lean.IR.Layout.decode_complete (admissible_of_placeOk hM hok)

/-- **`malloc` at Vellvm's address**: a successful `malloc` of `n` bytes at LLVM2Lean's alignment
(`F6.mallocAlignL`), answered with Vellvm's address `c` under `PlaceOk`, makes block
`m.blocks.size` at `c`, alive, of `n` bytes and kind `heap .malloc`. -/
theorem malloc_eq_vellvm {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
    {n : Nat} {c : Int} (hok : F6.PlaceOk σ n F6.mallocAlignL c)
    (hmax : n < Mem.maxAlloc) :
    ∃ m' k, m.malloc .malloc n F6.mallocAlignL true c.toNat = .ok (⟨m.blocks.size, 0, []⟩, m') ∧
      m'.meta? m.blocks.size = some k ∧ k.addr = BitVec.ofNat 64 c.toNat ∧ k.size = n ∧
      k.live = .alive ∧ k.kind = .heap .malloc ∧
      (∀ b, b ≠ m.blocks.size → m'.meta? b = m.meta? b) ∧ m'.frames = m.frames ∧
      m'.occupied = m.occupied ++ [⟨c.toNat, n⟩] := by
  have hal : max F6.mallocAlignL 1 = F6.mallocAlignL :=
    Nat.max_eq_left (by simp [F6.mallocAlignL, Mem.layout]; decide)
  have hpl := place_eq_vellvm hM hok
  rw [← hal] at hpl
  let k : BlockMeta :=
    { size := n, align := F6.mallocAlignL, addr := BitVec.ofNat 64 c.toNat
      kind := .heap .malloc, space := 0, region := .all, unnamed := false, label := false
      copy := false, startsDead := false, live := .alive }
  refine ⟨{ m with blocks := m.blocks.push k, mark := m.hwm }, k, ?_, ?_, rfl, rfl, rfl, rfl, ?_,
    rfl, ?_⟩
  · simp only [Mem.malloc, Bool.not_true, Bool.false_or, Mem.alloc, hpl, Mem.newBlock_eq]
    rw [ite_eq_right (by simpa using hmax)]; rfl
  · simp [Mem.meta?_push]
  · intro b hb; simp [Mem.meta?_push, hb]
  · obtain ⟨-, -, -, hlow, -⟩ := hok
    have : c.toNat < 2 ^ 64 := by simp only [F6.argvLow] at hlow; omega
    rw [Sim.L.occupied_push]
    simp [k, BlockMeta.range, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

end Equiv.Whole.RelF6
