import Equiv.Sim.LoadWildPairF6WAgg

/-!
# A load at `MemF6 … true` keeps the pairing clause

`load_wildPairV6W`: when Vellvm's and LLVM2Lean's `load dt` through an allocation's pointer both
return (`hr`, `hLd`), at `PtrBytesFrag … true` and `PtrLeavesOne`, the two values meet
`WildPairsF6.WildPairV`: at each `ptr` leaf Vellvm's pointer has the wildcard provenance exactly when
LLVM2Lean's is `.noprov`. This is the `WildPairs6` half of the loaded local's `EnvRel6 true`
(`LdStW6Load`).

Proof: Vellvm reads the window's bytes `vbs` (`runMemE_read_bytes`, `MemRel.bytesL`),
LLVM2Lean reads `lbs = m.readBytes …`; `InstrF6MemW.ptr_leaf_run6W` gives `LeafRuns vbs lbs` at every
`ptr` leaf, and `LoadWildPairF6WAgg.wildDec6` decodes both sides.
-/

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.EOU
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Bridge Equiv.Ops LLVM2Lean.IR
open Equiv.Sim.InstrF6Mem (memTyD6 PtrLeavesOne)
set_option autoImplicit false

namespace Equiv.Sim.LoadWildPairF6W

/-- A load's bytes are `resolveMask` over `t.intMask` at every type (`loadBytesBy`): the whole list
at an integer or floating-point type (`rm_true`), none of it at a byte type or `void`
(`resolveMask_false`), and by definition at an aggregate. At `ptr` (llvm2lean
`IR/Memory/Mem.lean:1174-1176`) the bytes are kept as
stored only when they are one pointer's fragments in order (`Bytes.ptrInOrder`) or data bytes, which
`r` fixes (`hr`) and which are never `argFrag`: `hptr` asks for one of the two. -/
theorem loadBytesBy_mask (r : Byte → Byte) (hr : ∀ v pm, r (.bits v pm) = .bits v pm) (t : Ty)
    (bs : List Byte) (hl : bs.length = t.storeSize)
    (hptr : ∀ as, t = .ptr as → Bytes.ptrInOrder as bs = true ∨ Bytes.AllBits bs) :
    loadBytesBy r t bs = resolveMask r (Ty.intMask t) bs := by
  cases t with
  | int w => exact (Equiv.Sim.InstrF6LoadAgg.rm_true r _ bs (by omega)).symm
  | fp f => exact (Equiv.Sim.InstrF6LoadAgg.rm_true r _ bs (by omega)).symm
  | ptr as =>
    rw [show resolveMask r (Ty.ptr as).intMask bs = bs from resolveMask_false r _ bs]
    simp only [loadBytesBy]
    split
    · rfl
    · rename_i hio
      rcases hptr as rfl with h | h
      · exact absurd h hio
      · conv => rhs; rw [← List.map_id bs]
        apply List.map_congr_left
        intro b hb
        obtain ⟨v, pm, rfl⟩ := h b hb
        simp [Byte.argFrag, hr]
  | byte w => exact (resolveMask_false r _ bs).symm
  | void => exact (resolveMask_false r _ bs).symm
  | vec n e => rfl
  | arr n e => rfl
  | struct p fs => rfl

/-- **A load at `MemF6 … true` keeps the pairing clause** (`WildPairV` between the two loaded
values). Hypotheses as `InstrF6LoadNoprov.load_valNoprov6`, at `PtrBytesFrag … true`, with Vellvm's
run `hr`. `hval` is part of the signature `LdStW6Load` consumes; the proof does not read it. -/
theorem load_wildPairV6W {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m true) {dt : dtyp} {t : Ty} (ht : TyRel dt t) (hd : memTyD6 dt = true)
    {addr : Z} {aid : N} {b : BlockId} {base : Z} {k : BlockMeta}
    (hone : PtrLeavesOne σ dt addr)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfitV : (blockPtr b addr base).off.toNat + t.storeSize ≤ μ.size aid)
    {a : Nat} {w : Val} (hLd : m.loadU t (.val (blockPtr b addr base)) a = .ok w)
    {v' : dvalue} (hr : runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) σ = .raise_ret (σ, v'))
    (hval : ValRel μ.ι dt v' w) :
    Equiv.Whole.WildPairsF6.WildPairV v' w := by
  obtain ⟨hty, hlay, -, -, hst⟩ := Equiv.Sim.InstrF6Mem.good6_of ht hd
  have e := blockPtr_off_toNat b addr base hoff.1 hoff.2
  rw [loadU_val _ _ _ _ hst] at hLd
  rcases hc : m.check (blockPtr b addr base) t.storeSize a .read with e' | k'
  · rw [hc] at hLd; cases hLd
  rw [hc] at hLd
  have hck := Mem.check_eq_ok_iff.1 hc
  have hk' : m.meta? b = some k' := hck.2.1
  rw [hk] at hk'; cases hk'
  have hfitL : (blockPtr b addr base).off.toNat + t.storeSize ≤ k.size := hck.2.2.2.2.2.1
  have hbo := bytesOf_of_check' hc (fun k'' hk'' => by
    have hbk : (blockPtr b addr base).blk = b := rfl
    rw [hbk, hk] at hk''; cases hk''; rw [hal]; decide)
  dsimp only [Except.bind] at hLd
  rw [hbo] at hLd
  have hbk : (blockPtr b addr base).blk = b := rfl
  rw [hbk, e] at hLd
  rw [e] at hfitL hfitV
  generalize hL : m.readBytes b (addr.toInt - base.toInt).toNat t.storeSize = lbs at hLd
  split at hLd
  · cases hLd
  injection hLd with hw; subst hw
  have hoffi : (((addr.toInt - base.toInt).toNat : Nat) : Int) = addr.toInt - base.toInt :=
    Int.toNat_of_nonneg hoff.1
  -- Vellvm reads the window: every byte is owned by `aid` (`MemRel.bytesL`)
  have hown : ∀ i < (N.ofNat t.storeSize).toNat, ∃ mb,
      read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [Equiv.Bridge.Num.N_toNat_ofNat] at hi
    obtain ⟨mb, h⟩ := hmem.bytesL aid b base k ((addr.toInt - base.toInt).toNat + i) hι hk hal
      (by omega)
    refine ⟨mb, ?_⟩
    rw [show addr.toInt + (i : Int) = base.toInt + (((addr.toInt - base.toInt).toNat + i : Nat) : Int)
      by push_cast; omega]
    exact h
  obtain ⟨vbs, hvl, hvr, hrb⟩ := runMemE_read_bytes σ addr aid (N.ofNat t.storeSize) hown
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt = N.ofNat t.storeSize := by
    rw [← hlay.1, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [load_run, hn, hrb] at hr
  have hdv : memory_bytes_to_dvalue vbs dt = raise_ret v' := by
    change (fun v => (σ, v)) <$> memory_bytes_to_dvalue vbs dt = _ at hr
    obtain ⟨x, hx, hxe⟩ := Equiv.Whole.RelF4.eou_map_ret hr
    cases hxe; exact hx
  rw [Equiv.Bridge.Num.N_toNat_ofNat] at hvl
  have hlbl : lbs.length = t.storeSize := by rw [← hL]; simp
  -- each `ptr` leaf: one pointer's run on Vellvm's side, its fragments or address bytes on LLVM2Lean's
  have hLR : LeafRuns vbs lbs (Ty.leaves t 0) := by
    intro ol hm as has
    obtain ⟨has0, pp, hrun, hw⟩ := Equiv.Sim.InstrF6MemW.ptr_leaf_run6W hmem hPF hty hd hone hι hk hal
      hpad hoffi hfitL hfitV hm has
    refine ⟨has0, pp, fun j hj => ?_, ?_⟩
    · have hb := Equiv.Sim.InstrF6LoadAgg.leaves_bound t ol hm
      rw [has, has0, show (Ty.ptr 0).storeSize = 8 from rfl] at hb
      have hi : ol.1 + j < vbs.length := by omega
      have h1 := hvr (ol.1 + j) (by omega)
      rw [show addr.toInt + ((ol.1 + j : Nat) : Int) =
        base.toInt + (((addr.toInt - base.toInt).toNat + ol.1 + j : Nat) : Int) by push_cast; omega,
        hrun j hj] at h1
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact congrArg some h1.1.symm
    · rw [← hL]
      rcases hw with ⟨hn, q, -, hq⟩ | hw
      · exact .inl ⟨hn, q, hq⟩
      · exact .inr hw
  -- at `ptr`, the one leaf's run is the whole list: fragments in order or address bytes
  have hptr : ∀ as, t = .ptr as → Bytes.ptrInOrder as lbs = true ∨ Bytes.AllBits lbs := by
    intro as hta
    subst hta
    obtain ⟨has0, pp, -, hw⟩ := hLR (0, .ptr as) (by simp [Ty.leaves]) as rfl
    subst has0
    have h8 : lbs.length = 8 := hlbl
    have htk : (lbs.drop 0).take 8 = lbs := by simp [List.take_of_length_le (by omega : lbs.length ≤ 8)]
    rw [htk] at hw
    rcases hw with ⟨-, q, hq⟩ | ⟨-, hq⟩
    · exact .inl (by rw [hq]; exact Bytes.ptrInOrder_frags q 0)
    · exact .inr (by rw [hq]; exact Equiv.Sim.InstrF6MemW.ofRaw_allBits _ _ _)
  rw [Mem.loadBytes, loadBytesBy_mask _ (Mem.resolveByte_bits m) t lbs hlbl hptr]
  exact wildDec6 m.resolveByte dt t hty hd vbs lbs v' hvl hlbl hLR hdv

end Equiv.Sim.LoadWildPairF6W
