import Equiv.Whole.PlaceF6
import Equiv.Whole.RelocK
import Equiv.Whole.RelF6AddrExcept

/-!
# LLVM2Lean's placement takes a relocated address

D-0039 concerns the relocation route (heap alignment 8 vs 16). A
**relocated `malloc`** is a heap allocation whose Vellvm base `c` is `8 mod 16`: LLVM2Lean's
`malloc` aligns to `16` (`F6.mallocAlignL`) and would refuse `c` (`F6.BadPlace`). The relocation
oracle answers `c + relocK` instead, with `relocK ≡ 8 mod 16` placed above `argv`'s reserved region
(`relocK ≥ argvLow + 2^34`); every other answer is Vellvm's address, as in `oracleOf6`.

This file is the placement leaf. The constant `relocK` and the premise `RelocOk` are in the leaf
file `RelocK` (shared with the memory relation):

* `RelocOk`: the Vellvm-side premise for a relocated `malloc` of `n` bytes at `c` (`8 mod 16`, no
  Vellvm-live byte in `[c, c + n)`, and the capacity premise `c + n < 2^47 − relocK`, in place of
  `PlaceOk`'s `< argvLow`).
* `RelocHyp`: the memory relation it needs, as an explicit hypothesis structure. It is `MemF6`'s
  placement part with `AddrAgreeNoArgv` replaced by `AddrAgreeExcept (ArgvAid ∨ R)`
  and `RelocAgree R relocK` (`RelF6AddrExcept`), so that it is a projection of the widened
  `MemF6`; plus two bounds that are open premises of this leaf, `RelocK.RelocLow` (non-`argv`,
  non-relocated alive blocks end at or below `argvLow`) and `RelocK.ArgvLowBand` (`argv`'s at or
  below `argvLow + 2^34`), defined once in `RelocK` for the `MemF6` widening to carry.
* Section `region`: the relocated region `[c + relocK, c + relocK + n)` is
  `16`-aligned, not null, below the layout's top `2^47`, above `argv`'s string and array and above
  every block that ends at or below `argvLow` (stack, globals, non-relocated heap); two relocated
  regions overlap exactly when their Vellvm ranges do (`disjoint_reloc_iff`).
* `admissible_reloc`, `place_eq_reloc`, `malloc_eq_reloc`: the analogues of
  `PlaceF6.admissible_of_placeOk`, `place_eq_vellvm` and `malloc_eq_vellvm`. LLVM2Lean's
  `Mem.malloc` answered `c + relocK` keeps it.
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (MemMap PtrMap VState)
open Equiv.Ops (MemInv VAddrBound)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam)

set_option autoImplicit false

theorem mallocAlignL_eq : F6.mallocAlignL = 16 := rfl
theorem layout_top : Mem.layout.top = 2 ^ 47 := rfl

/-! ## The relocated region (root's condition 2) -/

section region

variable {n : Nat} {c : Int}

/-- The relocated address is `16`-aligned. -/
theorem reloc_aligned (h0 : 0 ≤ c) (h8 : c % 16 = 8) : (c.toNat + relocK) % 16 = 0 := by
  have := relocK_mod; omega

/-- The relocated address is not null. -/
theorem reloc_ne_zero : c.toNat + relocK ≠ 0 := by have := relocK_mod; omega

/-- The relocated block does not overflow the layout (`2^47`, below `2^64`). -/
theorem reloc_fits (hcap : c.toNat + n < 2 ^ 47 - relocK) : c.toNat + relocK + n < 2 ^ 47 := by
  have := relocK_lt; omega

/-- **The relocated region is static** for LLVM2Lean's `malloc` alignment. -/
theorem reloc_static (h0 : 0 ≤ c) (h8 : c % 16 = 8) (hcap : c.toNat + n < 2 ^ 47 - relocK) :
    LLVM2Lean.IR.Layout.Static Mem.layout n F6.mallocAlignL (c.toNat + relocK) :=
  ⟨reloc_ne_zero, by rw [mallocAlignL_eq]; exact reloc_aligned h0 h8,
    by rw [layout_top]; exact reloc_fits hcap⟩

/-- **Above `argv` and every low block**: a range ending at or below `argvLow + 2^34` (`argv`'s
string `[argvLow, argvLow + 2^32]` and array `[argvLow + 2^33, +16)`, and every block that ends at or
below `argvLow`: stack, globals, functions, non-relocated heap) is disjoint from the region. -/
theorem reloc_disjoint_low (r : LLVM2Lean.IR.Layout.Range) (hr : r.stop ≤ F6.argvLow + 2 ^ 34) :
    LLVM2Lean.IR.Layout.Disjoint (c.toNat + relocK) n r :=
  .inr (.inr (.inr (Nat.le_trans hr (Nat.le_trans argv_le_relocK (Nat.le_add_left _ _)))))

/-- **Two relocated regions overlap exactly when their Vellvm ranges do.** -/
theorem disjoint_reloc_iff (a s : Nat) :
    LLVM2Lean.IR.Layout.Disjoint (c.toNat + relocK) n ⟨a + relocK, s⟩ ↔
      LLVM2Lean.IR.Layout.Disjoint c.toNat n ⟨a, s⟩ := by
  simp only [LLVM2Lean.IR.Layout.Disjoint, LLVM2Lean.IR.Layout.Range.stop]; omega

/-- **`argv`'s string** `[argvLow, argvLow + s)`, `s ≤ 2^32` (`FileOk`), is disjoint from the region. -/
theorem reloc_disjoint_argvStr {s : Nat} (hs : s ≤ 2 ^ 32) :
    LLVM2Lean.IR.Layout.Disjoint (c.toNat + relocK) n ⟨F6.argvLow, s⟩ :=
  reloc_disjoint_low _ (by simp only [LLVM2Lean.IR.Layout.Range.stop, F6.argvLow]; omega)

/-- **`argv`'s array** `[argvLow + 2^33, argvLow + 2^33 + 16)` is disjoint from the region. -/
theorem reloc_disjoint_argvArr :
    LLVM2Lean.IR.Layout.Disjoint (c.toNat + relocK) n ⟨F6.argvLow + 2 ^ 33, 16⟩ :=
  reloc_disjoint_low _ (by simp only [LLVM2Lean.IR.Layout.Range.stop, F6.argvLow]; omega)

/-- **A low block never overlaps a relocated range**, in the orientation `Mem.reused` reads
(`Disjoint k.addr.toNat k.size r`): a block `k` ending at or below `argvLow + 2^34` (a dead stack
block, placed under `PlaceOk` below `argvLow` with fixed address and size) is disjoint from every
range `⟨a + relocK, s⟩`. So a relocated block never makes a dead stack block `reused` (`copySrc`'s
reused arm). -/
theorem low_disjoint_reloc (x s' : Nat) (hx : x + s' ≤ F6.argvLow + 2 ^ 34) (a s : Nat) :
    LLVM2Lean.IR.Layout.Disjoint x s' ⟨a + relocK, s⟩ :=
  .inr (.inr (.inl (Nat.le_trans hx (Nat.le_trans argv_le_relocK (Nat.le_add_left _ _)))))

/-- **Validity of the relocated region** (root's condition 2, bundled): under the capacity premise
the region is a legal LLVM2Lean `malloc` placement on its own (`Static`: not null, `16`-aligned, no
overflow past `2^47`), and it is disjoint from every range that ends at or below
`argvLow + 2^34` (`argv`'s string and array, the stack, the globals and every non-relocated block,
which `PlaceOk`/`RelocHyp.low` keep below `argvLow`). -/
theorem reloc_region_ok (h0 : 0 ≤ c) (h8 : c % 16 = 8) (hcap : c.toNat + n < 2 ^ 47 - relocK) :
    LLVM2Lean.IR.Layout.Static Mem.layout n F6.mallocAlignL (c.toNat + relocK) ∧
      ∀ r : LLVM2Lean.IR.Layout.Range, r.stop ≤ F6.argvLow + 2 ^ 34 →
        LLVM2Lean.IR.Layout.Disjoint (c.toNat + relocK) n r :=
  ⟨reloc_static h0 h8 hcap, reloc_disjoint_low⟩

end region

/-! ## The memory relation the placement reads -/

/-- **The placement part of F6's memory relation under relocation** (explicit hypothesis
structure; the `MemF6` widening is a separate leaf). `R` is the set of relocated allocations; `argv`'s
are never in it. -/
structure RelocHyp (R : N → Prop) (μ : MemMap) (σ : VState) (m : Mem) : Prop where
  inv : MemInv μ σ m
  nc : Equiv.Ops.LiveBound.NoCopy m
  vab : VAddrBound μ σ m
  /-- `PlaceSize`: alive mapped blocks outside `argv` are no larger than Vellvm's allocation. -/
  size : PlaceSize μ m
  /-- `AddrAgree` outside `argv` and the relocated set (`RelF6AddrExcept`). -/
  addr : AddrAgreeExcept (fun a => ArgvAid a ∨ R a) μ.ι m
  /-- `RelocAgree`: a relocated block is at Vellvm's base plus `relocK` (`RelF6AddrExcept`). -/
  reloc : RelocAgree R (relocK : Int) μ.ι m
  /-- Every alive non-`argv`, non-relocated block ends at or below `argvLow` (`RelocK.RelocLow`). -/
  low : RelocLow R μ m
  /-- `argv`'s alive blocks end at or below `argvLow + 2^34` (`RelocK.ArgvLowBand`). -/
  argv : ArgvLowBand μ m

/-! ## Placement -/

/-- **The relocated range is admissible** against LLVM2Lean's alive ranges: unmapped blocks are
empty, `argv`'s and the low blocks are below the region (`reloc_disjoint_low`), and an overlap with
a relocated block shifts back by `relocK` to a Vellvm-live byte in `[c, c + n)`
(`PlaceF6.admissible_of_placeOk`'s argument). -/
theorem admissible_reloc {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem}
    (hM : RelocHyp R μ σ m) {n : Nat} {c : Int} (hok : RelocOk σ n c) :
    LLVM2Lean.IR.Layout.Admissible Mem.layout m.occupied n F6.mallocAlignL (c.toNat + relocK) := by
  obtain ⟨hc0, h8, hnl, hcap⟩ := hok
  refine ⟨reloc_static hc0 h8 hcap, fun r hr => ?_⟩
  simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff,
    decide_eq_true_eq] at hr
  obtain ⟨k, ⟨hkm, hkl⟩, rfl⟩ := hr
  obtain ⟨b, hb, hkb⟩ := Array.mem_iff_getElem.mp hkm
  have hk : m.meta? b = some k := by simp [Mem.meta?, hb, hkb]
  by_cases hs0 : k.size = 0
  · exact .inr (.inl hs0)
  by_cases hb0 : b = 0
  · subst hb0; exact .inr (.inl (hM.inv.wf.placed.null k hk).2)
  obtain ⟨aid, base, hab⟩ := hM.inv.rel.alive b k hb0 hk hkl (Nat.pos_of_ne_zero hs0)
    (hM.nc b k hk hkl)
  by_cases hA : ArgvAid aid
  · exact reloc_disjoint_low _ (hM.argv aid b base k hA hab hk hkl)
  by_cases hR : ¬ R aid
  · exact reloc_disjoint_low _ (Nat.le_trans (hM.low aid b base k hA hR hab hk hkl)
      (Nat.le_add_right _ _))
  have hR : R aid := Classical.not_not.mp hR
  have haddr := hM.reloc aid b base k hR hab hk
  have hsz := hM.size aid b base k hA hab hk hkl
  obtain ⟨hb1, hb2⟩ := hM.vab.base aid b base k hab hk
  have hK := relocK_lt
  have hkn : k.addr.toNat = base.toInt.toNat + relocK := by
    rw [haddr, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [LLVM2Lean.IR.Layout.Disjoint, BlockMeta.range, LLVM2Lean.IR.Layout.Range.stop]
  rw [hkn]
  refine Classical.byContradiction fun hov => ?_
  simp only [not_or, Nat.not_le] at hov
  obtain ⟨hsz0, -, hlt1, hlt2⟩ := hov
  have hlive : ∀ (o j : Nat), o < k.size → j < n → base.toInt + o = c + j → False := by
    intro o j ho hj he
    obtain ⟨mb, hrd⟩ := hM.inv.rel.bytesL aid b base k o hab hk hkl (by omega)
    apply hnl j hj
    simp only [F6.VLiveAt, F6.vmem]
    rw [← he, hrd]; rfl
  by_cases hcb : base.toInt ≤ c
  · exact hlive (c - base.toInt).toNat 0 (by omega) (by omega) (by omega)
  · exact hlive 0 (base.toInt - c).toNat (by omega) (by omega) (by omega)

/-- **`Mem.place` keeps the relocated address** (`place_eq_decode`, `decode_complete`). -/
theorem place_eq_reloc {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem}
    (hM : RelocHyp R μ σ m) {n : Nat} {c : Int} (hok : RelocOk σ n c) :
    m.place .alive n F6.mallocAlignL (c.toNat + relocK) = some (c.toNat + relocK) := by
  rw [Mem.place_eq_decode hM.inv.wf.placed.marked, Mem.rivals, ite_eq_left rfl]
  exact LLVM2Lean.IR.Layout.decode_complete (admissible_reloc hM hok)

/-- **`malloc` at an admissible address `x`**: `PlaceF6.malloc_eq_vellvm`'s construction for any
answer `x` that is admissible against the alive ranges (with `place_eq_decode`, `decode_complete`). -/
theorem malloc_eq_of_admissible {m : Mem} (hmk : m.Marked) {n x : Nat}
    (hadm : LLVM2Lean.IR.Layout.Admissible Mem.layout m.occupied n F6.mallocAlignL x)
    (hx : x < 2 ^ 64) (hmax : n < Mem.maxAlloc) :
    ∃ m' k, m.malloc .malloc n F6.mallocAlignL true x = .ok (⟨m.blocks.size, 0, []⟩, m') ∧
      m'.meta? m.blocks.size = some k ∧ k.addr = BitVec.ofNat 64 x ∧ k.size = n ∧
      k.live = .alive ∧ k.kind = .heap .malloc ∧
      (∀ b, b ≠ m.blocks.size → m'.meta? b = m.meta? b) ∧ m'.frames = m.frames ∧
      m'.occupied = m.occupied ++ [⟨x, n⟩] := by
  have hal : max F6.mallocAlignL 1 = F6.mallocAlignL :=
    Nat.max_eq_left (by simp [F6.mallocAlignL, Mem.layout]; decide)
  have hpl : m.place .alive n F6.mallocAlignL x = some x := by
    rw [Mem.place_eq_decode hmk, Mem.rivals, ite_eq_left rfl]
    exact LLVM2Lean.IR.Layout.decode_complete hadm
  rw [← hal] at hpl
  let k : BlockMeta :=
    { size := n, align := F6.mallocAlignL, addr := BitVec.ofNat 64 x
      kind := .heap .malloc, space := 0, region := .all, unnamed := false, label := false
      copy := false, startsDead := false, live := .alive }
  refine ⟨{ m with blocks := m.blocks.push k, mark := m.hwm }, k, ?_, ?_, rfl, rfl, rfl, rfl, ?_,
    rfl, ?_⟩
  · simp only [Mem.malloc, Bool.not_true, Bool.false_or, Mem.alloc, hpl, Mem.newBlock_eq]
    rw [ite_eq_right (by simpa using hmax)]; rfl
  · simp [Mem.meta?_push]
  · intro b hb; simp [Mem.meta?_push, hb]
  · rw [Sim.L.occupied_push]
    simp [k, BlockMeta.range, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-- **`malloc` at the relocated address**: a successful `malloc` of `n` bytes at LLVM2Lean's
alignment, answered `c + relocK` under `RelocOk`, makes block `m.blocks.size` at `c + relocK`,
alive, of `n` bytes and kind `heap .malloc` (`PlaceF6.malloc_eq_vellvm`'s conclusion, shifted). -/
theorem malloc_eq_reloc {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem}
    (hM : RelocHyp R μ σ m) {n : Nat} {c : Int} (hok : RelocOk σ n c)
    (hmax : n < Mem.maxAlloc) :
    ∃ m' k, m.malloc .malloc n F6.mallocAlignL true (c.toNat + relocK) =
        .ok (⟨m.blocks.size, 0, []⟩, m') ∧
      m'.meta? m.blocks.size = some k ∧ k.addr = BitVec.ofNat 64 (c.toNat + relocK) ∧ k.size = n ∧
      k.live = .alive ∧ k.kind = .heap .malloc ∧
      (∀ b, b ≠ m.blocks.size → m'.meta? b = m.meta? b) ∧ m'.frames = m.frames ∧
      m'.occupied = m.occupied ++ [⟨c.toNat + relocK, n⟩] :=
  malloc_eq_of_admissible hM.inv.wf.placed.marked (admissible_reloc hM hok)
    (by have := relocK_lt; have := hok.2.2.2; omega) hmax

end Equiv.Whole.RelF6.Reloc
