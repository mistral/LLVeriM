import Equiv.Whole.UBFreeOracleIndepBGuard

/-!
# Oracle independence (B): address-reading leaves are blind

`copyOverlapUB`'s test `Mem.addrOverlapF`:
* within one block the base cancels (`addrOverlapF_same`): the test depends on the offsets only;
* across two blocks whose address ranges are disjoint (`Placed.disjoint`), two in-bounds ranges
  never overlap (`addrOverlapF_disjoint`), at every layout.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

/-- One block: the overlap test reads offsets only. -/
theorem addrOverlapF_same (k : Fixed) (d s : Ptr) (len : Nat) :
    Mem.addrOverlapF k k d s len ↔
      (s.off.toNat ≠ d.off.toNat ∧ s.off.toNat < d.off.toNat + len ∧
        d.off.toNat < s.off.toNat + len) := by
  simp only [Mem.addrOverlapF]; omega

/-- The overlap test at two blocks with the same metadata up to their addresses agrees when they
are one block. -/
theorem addrOverlapF_same_iff (k k' : Fixed) (d s d' s' : Ptr) (len : Nat)
    (hd : d.off = d'.off) (hs : s.off = s'.off) :
    Mem.addrOverlapF k k d s len ↔ Mem.addrOverlapF k' k' d' s' len := by
  rw [addrOverlapF_same, addrOverlapF_same, hd, hs]

/-- Two blocks with disjoint address ranges: in-bounds ranges never overlap. -/
theorem addrOverlapF_disjoint (ks kd : Fixed) (d s : Ptr) (len : Nat)
    (hdis : Layout.Disjoint ks.addr.toNat ks.size ⟨kd.addr.toNat, kd.size⟩)
    (hsb : s.off.toNat + len ≤ ks.size) (hdb : d.off.toNat + len ≤ kd.size) :
    ¬ Mem.addrOverlapF ks kd d s len := by
  simp only [Mem.addrOverlapF, Layout.Disjoint, Layout.Range.stop] at *
  omega


/-! ## The memory part of the invariant -/

/-- **Memory invariant of (B)**: the layout invariant (`Mem.Placed`) and no non-null block has
died (no `alloca`, and a `free` of a placed block is UB at `Orc.zero`). -/
structure MemInv (m : Mem) : Prop where
  placed : m.Placed
  alive : ∀ b k, m.meta? b = some k → b ≠ 0 → k.live = .alive

/-- Two distinct non-null blocks of an invariant memory: in-bounds ranges never overlap, at any
layout the invariant allows. -/
theorem MemInv.no_overlap {m : Mem} (hm : MemInv m) {b b' : BlockId} {k k' : BlockMeta}
    (hne : b ≠ b') (hb : b ≠ 0) (hb' : b' ≠ 0) (hk : m.meta? b = some k)
    (hk' : m.meta? b' = some k') (d s : Ptr) (len : Nat)
    (hsb : s.off.toNat + len ≤ k.size) (hdb : d.off.toNat + len ≤ k'.size) :
    ¬ Mem.addrOverlapF k.fixed k'.fixed d s len :=
  addrOverlapF_disjoint k.fixed k'.fixed d s len
    (hm.placed.disjoint b b' k k' hne hk hk' (hm.alive b k hk hb) (hm.alive b' k' hk' hb'))
    hsb hdb

/-- Liveness is address-blind: renamed memories have the same live blocks. -/
theorem MemInv.alive_ren {m m' : Mem} (h : AddrRen m m')
    (ha : ∀ b k, m.meta? b = some k → b ≠ 0 → k.live = .alive) :
    ∀ b k, m'.meta? b = some k → b ≠ 0 → k.live = .alive := by
  intro b k hk hb
  have hs := AddrRen.meta?_blind h b
  rw [hk] at hs
  cases hmb : m.meta? b with
  | none => rw [hmb] at hs; simp at hs
  | some k0 =>
    rw [hmb] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    have := ha b k0 hmb hb
    have hl := congrArg BlockMeta.live hs
    simpa [BlockMeta.blind, this] using hl.symm

end Equiv.Whole.UBFreeOracleIndepB
