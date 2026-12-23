import Equiv.Whole.RelocK
import Equiv.Whole.GlueF3
import Equiv.Whole.PlaceInvRelocExamples

/-!
# The intrinsic relocated set `RelocSet`

The proof side's relocation set: an allocation is
relocated when the memory map sends it to a **heap** block of LLVM2Lean (`.heap .malloc`) and its
**Vellvm** base is `8 mod 16`.

* The test reads Vellvm's base (`blockOf`'s `base`), not LLVM2Lean's address: a relocated block's
  LLVM2Lean address `c + relocK` is `0 mod 16` (`relocK % 16 = 8`). `relocSet_ex` /
  `relocSet_ex_addr16` pin this: the example's relocated block is in `RelocSet`, and its LLVM2Lean
  address is 16-aligned.
* **Kind persistence**: the kind is one of the block's fixed fields, so every operation that keeps
  them (`GlueF3.FixedKept`; `free` by `RelF6Unnamed.fixedKept_free`) keeps `RelocSet`
  (`RelocSet.of_fixedKept`), and a larger map keeps it (`RelocSet.mono`). A freed relocated block
  stays relocated, so a `free` off its base and a dangling read stay classified.
* `RelocSet` is smaller than `F6FullAA.RelocAid`: an `alloca` at a
  Vellvm base `8 mod 16` is a stack block and is not in it (`relocSet_not_stack`), while
  `RelocAid` keeps it (declared alignment `8`). The inclusion `RelocSet ⊆ RelocAid` at reached
  positions needs the log invariant (a mapped heap block's log entry is `⟨base, _, mallocAlign⟩`):
  that is `HeapLogAlign` (`HeapLogAlign.lean`, the AA layer), and the link lemma
  `relocAid_of_relocSet` is in `RelocAidLink.lean`.
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (MemMap PtrMap)
open LLVM2Lean.IR (Mem BlockMeta)
open Equiv.Whole.GlueF3 (FixedKept)

set_option autoImplicit false

/-- **The intrinsic relocated set** (module docstring): `aid` is mapped to a `malloc` heap block of
LLVM2Lean, at a Vellvm base `8 mod 16`. -/
def RelocSet (μ : MemMap) (m : Mem) (aid : N) : Prop :=
  ∃ b base k, μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    k.kind = .heap .malloc ∧ base.toInt % 16 = 8

/-- **Kind persistence**: an operation that keeps every block's fixed fields keeps `RelocSet`
(in particular `free`, `RelF6Unnamed.fixedKept_free`). -/
theorem RelocSet.of_fixedKept {μ : MemMap} {m m' : Mem} {aid : N} (h : RelocSet μ m aid)
    (hF : FixedKept m m') : RelocSet μ m' aid := by
  obtain ⟨b, base, k, hb, hk, hkind, hmod⟩ := h
  obtain ⟨k', hk', hfx⟩ := hF b k hk
  exact ⟨b, base, k', hb, hk', by rw [← hkind]; exact congrArg LLVM2Lean.IR.Fixed.kind hfx, hmod⟩

/-- **A larger map keeps `RelocSet`** (`MemMap.Le` keeps every mapped entry). -/
theorem RelocSet.mono {μ μ' : MemMap} {m : Mem} {aid : N} (h : RelocSet μ m aid) (hle : μ.Le μ') :
    RelocSet μ' m aid := by
  obtain ⟨b, base, k, hb, hk, hkind, hmod⟩ := h
  exact ⟨b, base, k, hle.ι _ _ hb, hk, hkind, hmod⟩

/-- **The new `malloc` block**: after `μ.extend aid b base n`, with `b` a `malloc` heap block,
`aid` is relocated exactly when Vellvm's base is `8 mod 16` (the `hRc` of `memF6_mallocAA`). -/
theorem relocSet_extend_iff {μ : MemMap} {m : Mem} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {n : Nat} {k : BlockMeta} (hk : m.meta? b = some k) (hkind : k.kind = .heap .malloc) :
    RelocSet (μ.extend aid b base n) m aid ↔ base.toInt % 16 = 8 := by
  constructor
  · rintro ⟨b', base', k', hb', -, -, hmod⟩
    simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    exact hmod
  · intro hmod
    exact ⟨b, base, k, by simp [MemMap.extend], hk, hkind, hmod⟩

/-- **Only heap blocks**: an allocation mapped to a stack block is not relocated, whatever its
base (the difference with `F6FullAA.RelocAid`). -/
theorem relocSet_not_stack {μ : MemMap} {m : Mem} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {k : BlockMeta} (hb : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hs : k.kind = .stack) : ¬ RelocSet μ m aid := by
  rintro ⟨b', base', k', hb', hk', hkind, -⟩
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  rw [hk] at hk'; cases hk'
  rw [hs] at hkind; cases hkind

/-! ## Rule 6 (`PlaceInvRelocExamples`' relocated `malloc`: aid `3`, Vellvm base `24`) -/

section examples
open Equiv.Whole.RelF6.PlaceInvRelocExamples

/-- **Instance**: the example's relocated block (Vellvm base `24`, LLVM2Lean address
`24 + relocK`) is in `RelocSet`. -/
theorem relocSet_ex : RelocSet μR (heapAt relocAddr) (N.ofNat 3) :=
  ⟨1, Z.ofInt 24, _, by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl, rfl, rfl, by decide⟩

/-- **The test is on Vellvm's base**: the same block's LLVM2Lean address is
`0 mod 16`, so a test on LLVM2Lean's address would miss it. -/
theorem relocSet_ex_addr16 : (BitVec.ofInt 64 relocAddr).toNat % 16 = 0 := by
  rw [relocAddr_toNat]; have := relocK_mod; omega

/-- **Mutation (base)**: the same block at Vellvm base `32` (`0 mod 16`) is not relocated. -/
theorem relocSet_ex_base32 :
    ¬ RelocSet (MemMap.ofList [(3, 1, Z.ofInt 32)] [(3, 4)] []) (heapAt relocAddr) (N.ofNat 3) := by
  rintro ⟨b, base, k, hb, -, -, hmod⟩
  simp [MemMap.ofList, PtrMap.ofList] at hb
  obtain ⟨-, -, rfl⟩ := hb
  revert hmod; decide

/-- **Mutation (kind)**: a stack block at the relocated base `24` is not relocated
(`relocSet_not_stack`). -/
theorem relocSet_ex_stack :
    ¬ RelocSet μR (Equiv.Ops.MemF3Examples.mem1 (Equiv.Ops.MemF3Examples.blk .stack)) (N.ofNat 3) :=
  relocSet_not_stack (b := 1) (base := Z.ofInt 24) (by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl) rfl rfl

/-- **Persistence over `free`, instance**: the example's block marked freed stays relocated. -/
theorem relocSet_ex_freed :
    RelocSet μR (Equiv.Ops.MemF3Examples.mem1
      { Equiv.Ops.MemF3Examples.blk (.heap .malloc) with
        addr := BitVec.ofInt 64 relocAddr, live := .freed }) (N.ofNat 3) :=
  ⟨1, Z.ofInt 24, _, by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl, rfl, rfl, by decide⟩

end examples

end Equiv.Whole.RelF6.Reloc
