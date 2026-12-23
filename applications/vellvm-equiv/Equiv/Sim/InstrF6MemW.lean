import Equiv.Sim.InstrF6Mem

/-!
# `load`'s byte facts at `PtrBytesFrag … true`

The memory input to `CodeStep6` is `MemF6 … wild`. Its lock's third conjunct at
`wild := true` (`Ops.PtrBytesFrag … true`) differs in one case. A Vellvm
pointer byte `BYTE_Pointer p i` whose provenance is the wildcard (`p.2 = none`, an `inttoptr` result
that was stored) faces LLVM2Lean's data byte `.bits (addrByte a i) 0`, not a fragment. These are
the twins of `InstrF6Mem`'s read-side lemmas that `load_sim6A` uses at `false`:

| lemma (`PtrBytesFrag … false`) | here (`PtrBytesFrag … true`) | the `p.2 = none` case |
|---|---|---|
| `ptr_cell_frag` | `ptr_cell_fragW` | the cell is `.bits (addrByte a j) 0` |
| `ptr_leaf_run6` | `ptr_leaf_run6W` | the leaf's eight bytes are `a`'s address bytes |
| `refusal_none_ptr6` | `refusal_none_ptr6W` | data bytes: no `unspec`, nothing hidden (`Fixed.leafHidesAddr_of_allBits`) |

`InstrF6Mem.load_core6` already reads only `MemF6`'s `inv.rel` and `addr`, so it is stated at any
`wild` in place. `ptr_leaf_run6W` also returns the Vellvm run (`BYTE_Pointer pp j` at each of the
eight addresses). The loaded value's `WildPairV` uses it: a fragment run is `pp.2 ≠ none` against
`.val q`, and an address-bit run is `pp.2 = none` against `.noprov`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Bridge
open Equiv.Ops
open LLVM2Lean.IR
open Equiv.Sim.InstrF6Mem (memTyD6 PtrLeavesOne good6_of ptrLeaf6 cell_byteRel leaf_ok_nonptr)
set_option autoImplicit false

namespace Equiv.Sim.InstrF6MemW

/-- **`ptr_cell_frag` at `PtrBytesFrag … true`**: a Vellvm pointer byte of a mapped allocation, inside
its alive block, faces one of its fragments if it has a provenance, and its address byte if it has
the wildcard provenance. -/
theorem ptr_cell_fragW {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m true) {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} {n : Nat}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false) (hnk : n < k.size)
    {pp : VPtr} {j : N}
    (hr : read_byte_raw_mem (memV σ) (Z.ofInt (base.toInt + n)) = some (.BYTE_Pointer pp j, some aid)) :
    (pp.2 ≠ none → ∃ q, ∃ hj : j.toNat < 8, PtrRel μ.ι pp (.val q) ∧ m.byteAt b n = .frag q ⟨j.toNat, hj⟩ 0) ∧
    (pp.2 = none → m.byteAt b n = .bits (addrByte (BitVec.ofInt 64 pp.1.toInt) j.toNat) 0) := by
  have hoffn : ((Z.ofInt (base.toInt + n)).toInt - base.toInt).toNat = n := by
    rw [Z.toInt_ofInt]; omega
  have hPF' := hPF _ _ _ _ _ _ _ hr hι hk hal
  rw [hoffn] at hPF'
  refine ⟨fun hne => ?_, hPF'.2⟩
  obtain ⟨q0, j0, as0, hf⟩ := hPF'.1 hne
  obtain ⟨aid', b', base', k', haid, hb', hk', -, -, hcell, -, -⟩ :=
    hmem.bytesV' _ _ _ hr (VOnly.not_mapped hι)
  cases haid
  rw [hι] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  have hcell := hcell hal
  simp only [hoffn, hnk, ↓reduceIte] at hcell
  rcases hcell with h | ⟨hp, -⟩
  · rcases ptrbyte_cases h with ⟨q, hj, hq, he⟩ | ⟨v, he⟩
    · exact ⟨q, hj, hq, he⟩
    · rw [hf] at he; cases he
  · rw [hpad] at hp; cases hp

/-- **`ptr_leaf_run6` at `PtrBytesFrag … true`**: each `ptr` leaf of `t` is at address space 0 and
Vellvm's eight bytes under it are one pointer `pp`'s (`PtrLeavesOne`). If `pp` has a provenance,
LLVM2Lean's eight bytes are `q.frags 0` with `PtrRel pp (.val q)`. If it has the wildcard
provenance, they are the address bytes of `pp.1`. -/
theorem ptr_leaf_run6W {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m true) {dt : dtyp} {t : Ty} (hty : toTy? dt = some t)
    (hd : memTyD6 dt = true) {addr : Z} {aid : N} {b : BlockId} {base : Z} {k : BlockMeta}
    (hone : PtrLeavesOne σ dt addr)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false) {off : Nat} (hoffi : (off : Int) = addr.toInt - base.toInt)
    (hfitL : off + t.storeSize ≤ k.size) (hfitV : off + t.storeSize ≤ μ.size aid)
    {ol : Nat × Ty} (hm : ol ∈ Ty.leaves t 0) {as : AddrSpace} (has : ol.2 = .ptr as) :
    as = 0 ∧ ∃ pp : VPtr,
      (∀ j : Nat, j < 8 → read_byte_raw_mem (memV σ)
        (Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int))) =
          some (.BYTE_Pointer pp (N.ofNat j), some aid)) ∧
      ((pp.2 ≠ none ∧ ∃ q : Ptr, PtrRel μ.ι pp (.val q) ∧
          ((m.readBytes b off t.storeSize).drop ol.1).take 8 = q.frags 0) ∨
       (pp.2 = none ∧ ((m.readBytes b off t.storeSize).drop ol.1).take 8 =
          Bytes.ofRaw 8 (BitVec.ofInt 64 pp.1.toInt).toNat 0)) := by
  have hb := Equiv.Sim.InstrF6LoadAgg.leaves_bound t ol hm
  obtain ⟨rfl, o, ho, hoe⟩ := ptrLeaf6 dt t hty hd 0 ol hm as has
  rw [has] at hb
  have h8 : (Ty.ptr 0).storeSize = 8 := rfl
  rw [h8] at hb
  have haddr : ∀ j : Nat, Z.ofInt (addr.toInt + (o.toNat : Int) + (j : Int)) =
      Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int)) := by
    intro j; congr 1; push_cast; omega
  have hrd : ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (memV σ)
      (Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int))) = some (mb, some aid) :=
    fun j hj => hmem.bytesL aid b base k _ hι hk hal (by omega)
  obtain ⟨bs, hbs, -, hbi⟩ := Equiv.Sim.InstrF6Load.mapM_some_of
    (fun j : Nat => (read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + o.toNat + j))).map Prod.fst)
    (List.range 8) (by
      intro x hx
      obtain ⟨mb, hmb⟩ := hrd x (List.mem_range.mp hx)
      exact ⟨mb, by simp only [haddr x, hmb, Option.map_some]⟩)
  obtain ⟨pp, rfl⟩ := hone o ho bs hbs
  have hrdp : ∀ j : Nat, j < 8 → read_byte_raw_mem (memV σ)
      (Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int))) =
        some (.BYTE_Pointer pp (N.ofNat j), some aid) := by
    intro j hj
    obtain ⟨mb, hmb⟩ := hrd j hj
    have := hbi j (by simpa using hj) (by simpa using hj)
    simp only [List.getElem_range, List.getElem_map, haddr j, hmb, Option.map_some,
      Option.some.injEq] at this
    rw [hmb, this]
  refine ⟨rfl, pp, hrdp, ?_⟩
  have e : ∀ j : Nat, (N.ofNat j).toNat = j := Equiv.Bridge.Num.N_toNat_ofNat
  by_cases hn : pp.2 = none
  · -- the wildcard: eight address bytes
    refine .inr ⟨hn, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
        Equiv.Ops.readBytes_getElem _ _ _ _ _ (by omega)]
      have hc := (ptr_cell_fragW hmem hPF hι hk hal hpad (by omega) (hrdp j hj)).2 hn
      rw [e j] at hc
      rw [← Nat.add_assoc, hc, List.getElem?_eq_getElem (by rw [Equiv.Ops.ofRaw_length]; exact hj),
        Equiv.Ops.ofRaw_getElem, Equiv.Ops.addrByte_eq]
      simp
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by rw [Equiv.Ops.ofRaw_length]; omega)]
  · -- a provenance: one pointer's eight fragments (as `ptr_leaf_run6`)
    have hcell : ∀ j : Nat, j < 8 → ∃ q, PtrRel μ.ι pp (.val q) ∧
        ∃ hj : j < 8, m.byteAt b (off + ol.1 + j) = .frag q ⟨j, hj⟩ 0 := by
      intro j hj
      obtain ⟨q, hj', hq, he⟩ :=
        (ptr_cell_fragW hmem hPF hι hk hal hpad (by omega) (hrdp j hj)).1 hn
      refine ⟨q, hq, hj, ?_⟩
      rw [he]
      simp only [e]
    obtain ⟨q, hq, -⟩ := hcell 0 (by omega)
    refine .inl ⟨hn, q, hq, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
        Equiv.Ops.readBytes_getElem _ _ _ _ _ (by omega), Equiv.Ops.frags_getElem q j hj]
      obtain ⟨q', hq', _, he⟩ := hcell j hj
      rw [ptrRel_val_func hq' hq] at he
      rw [← he, Nat.add_assoc]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Address bytes are data bytes. -/
theorem ofRaw_allBits (k v pm : Nat) : Bytes.AllBits (Bytes.ofRaw k v pm) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [Equiv.Ops.ofRaw_getElem]
  exact ⟨_, _, rfl⟩

/-- **`refusal_none_ptr6` at `PtrBytesFrag … true`**: no refusal at a `ptr` or aggregate load. A
`ptr` leaf reads `q.frags 0` or, for a wildcard pointer, its address bytes (`ptr_leaf_run6W`). Data
bytes are neither `unspec` nor a hidden address (`Fixed.leafHidesAddr_of_allBits`). The other leaves
are as in `refusal_none_ptr6`. -/
theorem refusal_none_ptr6W {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m true) (hN : NullBlk m)
    (hlab : ∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → m.labelAt b' = false)
    {dt : dtyp} {t : Ty} (ht : TyRel dt t) (hd : memTyD6 dt = true)
    {addr : Z} {aid : N} {b : BlockId} {base : Z} {k : BlockMeta}
    (hone : PtrLeavesOne σ dt addr)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfitL : (blockPtr b addr base).off.toNat + t.storeSize ≤ k.size)
    (hfitV : (blockPtr b addr base).off.toNat + t.storeSize ≤ μ.size aid)
    (hun : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as → m.unnamedAt q.blk = false) :
    Fixed.loadRefusal m.fixedOf t (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none := by
  have hty : toTy? dt = some t := (good6_of ht hd).1
  rw [blockPtr_off_toNat b addr base hoff.1 hoff.2] at hfitL hfitV hun ⊢
  generalize hoffd : (addr.toInt - base.toInt).toNat = off at hfitL hfitV hun ⊢
  have hoffi : (off : Int) = addr.toInt - base.toInt := by rw [← hoffd]; omega
  apply Equiv.Sim.InstrF6LoadAgg.loadRefusal_of_leaves' (Mem.length_readBytes ..)
  intro ol hm
  have hb := Equiv.Sim.InstrF6LoadAgg.leaves_bound t ol hm
  have hwin : ∀ x ∈ ((m.readBytes b off t.storeSize).drop ol.1).take ol.2.storeSize,
      ∃ i < t.storeSize, x = m.byteAt b (off + i) := fun x hx =>
    Equiv.Sim.InstrF6Load.mem_readBytes (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  by_cases hp : ∃ as, ol.2 = .ptr as
  · obtain ⟨as, has⟩ := hp
    obtain ⟨rfl, pp, -, hrun⟩ :=
      ptr_leaf_run6W hmem hPF hty hd hone hι hk hal hpad hoffi hfitL hfitV hm has
    rw [has, show (Ty.ptr 0).storeSize = 8 from rfl]
    rcases hrun with ⟨-, q, -, hrun⟩ | ⟨-, hrun⟩
    · rw [hrun]
      have := Equiv.Sim.InstrF6LoadAgg.leaf_ok_frags m.fixedOf q
      simpa [show (Ty.ptr 0).storeSize = 8 from rfl, List.take_of_length_le] using this
    · rw [hrun]
      have hA := ofRaw_allBits 8 (BitVec.ofInt 64 pp.1.toInt).toNat 0
      refine ⟨?_, Fixed.leafHidesAddr_of_allBits hA⟩
      have hU : (Bytes.ofRaw 8 (BitVec.ofInt 64 pp.1.toInt).toNat 0).any Byte.isUnspec = false := by
        rw [List.any_eq_false]; intro x hx
        obtain ⟨v, pm, rfl⟩ := hA x hx
        simp [Byte.isUnspec]
      unfold Bytes.leafUnspec; simp only [hU, Bool.false_and]
  · have hnp : ∀ as, ol.2 ≠ .ptr as := fun as h => hp ⟨as, h⟩
    have hdp : dt ≠ .DTYPE_Base .DTYPE_Pointer := by
      rintro rfl
      simp only [toTy?, Option.some.injEq] at hty; subst hty
      simp only [Ty.leaves, List.mem_singleton] at hm; subst hm
      exact hnp 0 rfl
    have hrel : ∀ i < t.storeSize, ∃ mb, ByteRel μ.ι mb (m.byteAt b (off + i)) :=
      fun i hi => cell_byteRel hmem hι hk hal hpad (by omega) (by omega)
    refine leaf_ok_nonptr hnp (fun x hx => ?_) (fun x hx q j as hxe => ?_)
    · obtain ⟨i, hi, rfl⟩ := hwin x hx
      obtain ⟨mb, hr⟩ := hrel i hi
      exact Equiv.Sim.InstrF6Load.byteRel_not_unspec hr
    · obtain ⟨i, hi, rfl⟩ := hwin x hx
      obtain ⟨mb, hr⟩ := hrel i hi
      have hu := hun hdp i hi q j as hxe
      rw [hxe] at hr
      obtain ⟨rfl, htg, hmap⟩ := Equiv.Sim.InstrF6Load.byteRel_frag_tags hr
      obtain ⟨k', hk', hlb⟩ : ∃ k', m.meta? q.blk = some k' ∧ m.labelAt q.blk = false := by
        rcases hmap with ⟨aid', base', hb'⟩ | h0
        · obtain ⟨k', hk'⟩ := hmem.mapped _ _ _ hb'
          exact ⟨k', hk', hlab _ _ _ hb'⟩
        · obtain ⟨k0, hk0, -, -, hl0⟩ := hN
          rw [h0]; exact ⟨k0, hk0, by simp [Mem.labelAt, hk0, hl0]⟩
      rw [hxe]
      show m.resolveByte (.frag q j 0) ≠ Byte.poison
      rw [Mem.resolveByte_frag]
      have hif : Ptr.inrFree q = true := by simp [Ptr.inrFree, htg]
      simp only [hu, hlb, hif, Mem.addrOf, hk']
      simp [Byte.poison]

end Equiv.Sim.InstrF6MemW
