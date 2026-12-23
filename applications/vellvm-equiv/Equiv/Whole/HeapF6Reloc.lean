import Equiv.Whole.HeapF6Sites
import Equiv.Whole.PlaceInvReloc
import Equiv.Whole.RelF6AdCarry

/-!
# `malloc` on the relocation route

`HeapF6.memF6_malloc` and `PlaceF6.admissible_of_placeOk` at the relocation route's address
agreement `AdAA R relocK` (`RelF6AdCarry`) with the widened placement invariant `PlaceInvR R`
(`PlaceInvReloc`). The default instance is unchanged: these are AA copies.

* `admissible_of_placeOkAA`: `PlaceF6.admissible_of_placeOk` with the A5 Reloc branch. A relocated
  alive block lies in `RelocBand`, above `PlaceOk`'s `argvLow` (`reloc_disjoint_placeOk`); `argv`'s
  blocks are high (`PlaceInvR.argv`); every other block is at Vellvm's address (`AdAA.except`).
  `admissible_allocaAA` is the same statement for `alloca` (`AllocaF6Mem.admissible_alloca`'s use).
* `malloc_eq_vellvmAA`: an unrelocated `malloc` keeps Vellvm's address under `AdAA`.
* `memF6_malloc_at`: `memF6_malloc` generic in the address agreement (`[AdCarry Ad E New]`) and in
  LLVM2Lean's answer `x`: the new block's placement fact `New` is a premise (`hnew`).
* `memF6_mallocAA`: the split on Vellvm's base `c % 16 = 8` (`hRc`, the relocation test is on
  Vellvm's base, not on LLVM2Lean's address). A relocated `malloc` is answered `c + relocK`
  (`malloc_eq_reloc`, `RelocOk`); an unrelocated one `c` (`PlaceOk`). Both keep `MemF6 … (AdAA R
  relocK)` and `PlaceInvR R`.
* `malloc_step6AA`, `mallocSite_core6AA`, `mallocCall_sim6AA`: `HeapF6Step.malloc_step6` and
  `HeapF6Sites.mallocSite_core6`/`mallocCall_sim6` at `AdAA R relocK`, with `PlaceInvR R` added to the
  conclusion (in `CodeSim6L`'s side condition, next to `LibSide6`). `hplace` is the if-split
  `RelocOk`/`PlaceOk` on Vellvm's base, `hans` LLVM2Lean's answer `c + relocK` or `c`; `hmax` follows
  from `RelocOk`'s capacity or `PlaceOk`'s bound.

Rule 6: a reached relocated and unrelocated malloc on `heap_gap`, plus a mutation.
-/

namespace Equiv.Whole.RelF6.Reloc

open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.DynamicValues
open Equiv.Bridge (MemMap PtrMap VState VPtr ValRel)
open Equiv.Ops (runMemE PtrBytesOk FragsIn memV)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Placement under `AdAA` -/

/-- **The A5 Reloc branch of `admissible_of_placeOk`**: an unrelocated placement under `PlaceOk` is
admissible against LLVM2Lean's alive ranges at `AdAA R relocK` and `PlaceInvR R`. -/
theorem admissible_of_placeOkAA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R relocK)) (hP : PlaceInvR R μ m)
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    LLVM2Lean.IR.Layout.Admissible Mem.layout m.occupied size align c.toNat := by
  have hok' := hok
  obtain ⟨hc0, hst, hnl, hlow, -⟩ := hok
  refine ⟨hst, fun r hr => ?_⟩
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
  by_cases hR : R aid
  · exact reloc_disjoint_placeOk hP hR hab hk hok'
  simp only [LLVM2Lean.IR.Layout.Disjoint, BlockMeta.range, LLVM2Lean.IR.Layout.Range.stop]
  by_cases hA : ArgvAid aid
  · have := hP.argv aid b base k hA hab hk
    exact .inr (.inr (.inl (by omega)))
  have haddr := hM.addr.except aid b base k (fun h => h.elim hA hR) hab hk
  have hsz := hP.size aid b base k hA hab hk hkl
  obtain ⟨hb1, hb2⟩ := hM.vab.base aid b base k hab hk
  have hkn : k.addr.toNat = base.toInt.toNat := by
    rw [haddr, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hkn]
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

/-- **`alloca`'s placement under `AdAA`** (`AllocaF6Mem.admissible_alloca`'s use): the same
statement as `admissible_of_placeOkAA`. -/
theorem admissible_allocaAA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R relocK)) (hP : PlaceInvR R μ m)
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    LLVM2Lean.IR.Layout.Admissible Mem.layout m.occupied size align c.toNat :=
  admissible_of_placeOkAA hM hP hok

/-- **An unrelocated `malloc` at Vellvm's address under `AdAA`** (`PlaceF6.malloc_eq_vellvm`). -/
theorem malloc_eq_vellvmAA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R relocK)) (hP : PlaceInvR R μ m)
    {n : Nat} {c : Int} (hok : F6.PlaceOk σ n F6.mallocAlignL c) (hmax : n < Mem.maxAlloc) :
    ∃ m' k, m.malloc .malloc n F6.mallocAlignL true c.toNat = .ok (⟨m.blocks.size, 0, []⟩, m') ∧
      m'.meta? m.blocks.size = some k ∧ k.addr = BitVec.ofNat 64 c.toNat ∧ k.size = n ∧
      k.live = .alive ∧ k.kind = .heap .malloc ∧
      (∀ b, b ≠ m.blocks.size → m'.meta? b = m.meta? b) ∧ m'.frames = m.frames ∧
      m'.occupied = m.occupied ++ [⟨c.toNat, n⟩] :=
  malloc_eq_of_admissible hM.inv.wf.placed.marked (admissible_of_placeOkAA hM hP hok)
    (by have := hok.2.2.2.1; simp only [F6.argvLow] at this; omega) hmax

/-! ## `MemF6` at `malloc`, generic in the address agreement -/

/-- **`malloc` keeps `MemF6`, generic in `Ad`** (`HeapF6.memF6_malloc`'s proof). LLVM2Lean's
`malloc` is answered with any `x` (`hL16`); the new block's placement fact for Vellvm's new id is
the premise `hnew` (at the default instance: Vellvm's address), and `hb` is `VAddrBound`'s bound. -/
theorem memF6_malloc_at {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild Ad)
    (gs) (hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hb : c + n < 2 ^ 62)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    {σ' : VState} {v : VPtr} {xL : Nat} {m' : Mem}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] 8) σ = .raise_ret (σ', v))
    (hL16 : m.malloc .malloc n 16 true xL = .ok (⟨m.blocks.size, 0, []⟩, m'))
    (hnew : ∀ (base : Z) k', base.toInt = c → m'.meta? m.blocks.size = some k' →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) base k') :
    ∃ (aid : N) (addr : Z),
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance ∧
      μ.ι.blockOf aid = none ∧ v = (addr, some [aid]) ∧
      μ.Le (μ.extend aid m.blocks.size addr n) ∧
      MemF6 (μ.extend aid m.blocks.size addr n) σ' m' wild Ad ∧
      ValRel (μ.extend aid m.blocks.size addr n).ι Equiv.Ops.ptrT (Equiv.Ops.vptr v)
        (.ptr (.val ⟨m.blocks.size, 0, []⟩)) := by
  have hr0 := hr
  rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at hr0
  injection hr0 with hr0; injection hr0 with hσ hv
  subst hv
  have hA := Equiv.Ops.malloc_agree_ext μ gs σ m hM.inv.rel hM.inv.wf hM.inv.prov hpad sz x n
    xL hn hpos hmax (by rw [hL16]; simp [Except.map])
  rw [hr, hL16] at hA
  cases hA with
  | val a b hR =>
  obtain ⟨μ', hle, hrel, hpb, hval, aid, addr, haid, rfl, hva⟩ := hR
  simp only [Prod.mk.injEq] at hva
  obtain ⟨rfl, hva⟩ := hva
  injection hva with hva; injection hva with hva; subst hva
  have hqn : (⟨m.blocks.size, 0, []⟩ : Ptr) ≠ Ptr.null := by
    intro h0; have := congrArg Ptr.blk h0
    have h2 := hM.inv.wf.nonnull; change m.blocks.size = 0 at this; omega
  obtain ⟨-, hfresh, ⟨a0, hk⟩, hother, -, -⟩ := Mem.malloc_fresh hL16 hqn
  have hs := Equiv.Ops.malloc_side hM.inv.rel hM.inv.prov hM.inv.vframes hM.inv.vheap
    hM.inv.globs sz x hr
  have hb' : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      σ.state_memory_stack.Memory_stack_memory 8).toInt + n < 2 ^ 62 := by
    rw [← hc]; exact hb
  have hfree : ∀ (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte), ∀ i < bytes.length,
      read_byte_raw_mem (memV σ)
        (Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          σ.state_memory_stack.Memory_stack_memory 8).toInt + i)) = none := by
    intro bytes i _
    cases hr : read_byte_raw_mem (memV σ) _ with
    | none => rfl
    | some w =>
      exfalso
      have := (Equiv.Ops.next_key_fresh σ.state_memory_stack.Memory_stack_memory 8).2 _ w hr
      rw [Z.toInt_ofInt] at this; omega
  have hmapped := hM.inv.rel.mapped
  have hbm : ∀ y base, μ.ι.blockOf y ≠ some (m.blocks.size, base) := fun y base hy => by
    obtain ⟨k0, hk0⟩ := hmapped y _ base hy
    rw [hfresh] at hk0; cases hk0
  refine ⟨_, _, rfl, haid, rfl, hle, ⟨⟨hrel, hpb, hs.1, hs.2.1, hM.inv.wf.malloc hL16,
    hM.inv.heapNotDead.malloc hL16, hs.2.2, hM.inv.copyStack.malloc hL16⟩,
    Equiv.Ops.LiveBound.SizeBound.malloc hmapped hM.sb haid _ n hqn hL16,
    Equiv.Ops.LiveBound.NoCopy.malloc hM.nc hL16,
    lockF6_malloc hM.lock hM.inv.rel hM.inv.prov hM.inv.wf (fun y e he => ?_) sz x 8 hr hL16,
    Equiv.Ops.VAddrBound.malloc hM.vab hmapped hr hL16 hqn haid hb', ?_, ?_, ?_,
    hM.owned.malloc hM.inv.wf.nonnull hL16, ?_, ?_, ?_, hM.heap.malloc hM.inv.wf.nonnull hL16, ?_⟩,
    hval⟩
  · simp only [MemMap.extend] at he
    by_cases hy : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · exact .inr hy
    · rw [ite_eq_right hy] at he; exact .inl he
  · intro b o hp
    obtain ⟨k0, hk0, hks0⟩ := hM.padG b o hp
    have hbq : b ≠ m.blocks.size := fun he => by rw [he, hfresh] at hk0; cases hk0
    exact ⟨k0, by rw [hother b hbq]; exact hk0, hks0⟩
  · refine AdCarry.extend hM.addr (bn := m.blocks.size)
      (fun b hb k' hk' => ⟨k', (hother b hb) ▸ hk', rfl, rfl⟩)
      (fun y b base hy hbn => ?_) (fun y base k' hy hk' => ?_)
    · simp only [MemMap.extend] at hy
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      · rw [ite_eq_left hya] at hy; cases hy; exact absurd rfl hbn
      · rwa [ite_eq_right hya] at hy
    · simp only [MemMap.extend] at hy
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      · rw [ite_eq_left hya] at hy; cases hy; subst hya
        exact hnew _ k' hc.symm hk'
      · rw [ite_eq_right hya] at hy; exact absurd hy (hbm y base)
  · subst hσ
    exact LiveAgree.allocHeap (σ := { σ with state_provenance := _ }) hM.live hmapped _ _ _
      (by rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate,
        Equiv.Bridge.Num.Z_to_N_toNat, ← hn]; exact hpos) (hfree _) hL16 hqn n
  · subst hσ
    exact VFrameCover.allocHeap (s := { σ with state_provenance := _ }) hM.vcover _
      (Equiv.Ops.frames_not_fresh hM.inv.rel hM.inv.prov hM.inv.vframes) _ _
  · exact hM.place.extend hna hbm (fun k' hk' => by rw [hk] at hk'; cases hk'; rfl) hother
  · refine hM.glue.step hmapped hle (Equiv.Whole.GlueF6NullBlk.fixedKept_malloc hL16)
      (fun y b base hy0 hy => ?_)
    simp only [MemMap.extend] at hy
    by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · rw [ite_eq_left hya] at hy; cases hy
      exact Equiv.Whole.GlueF6NullBlk.label_malloc_new hL16 hqn
    · rw [ite_eq_right hya, hy0] at hy; cases hy
  · exact hM.stackSz.extend hbm (fun k' hk' hs => by rw [hk] at hk'; cases hk'; cases hs) hother


/-! ## `MemF6` at `malloc` on the relocation route -/

/-- **`malloc` keeps `MemF6 … (AdAA R relocK)` and `PlaceInvR R`**, split on Vellvm's base:
LLVM2Lean's `malloc` is answered `c + relocK` when `c % 16 = 8` (`RelocOk`, `malloc_eq_reloc`) and
`c` otherwise (`PlaceOk`, `malloc_eq_vellvmAA`), `c` being Vellvm's next address (`hc`). `hRc`: the
relocated set `R` contains Vellvm's new id exactly when its base is `8 mod 16` (the test is on
Vellvm's base `c`, not on LLVM2Lean's address, which is `0 mod 16` when relocated). -/
theorem memF6_mallocAA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R relocK)) (hP : PlaceInvR R μ m)
    (gs) (hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hRc : R (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) ↔
      c % 16 = 8)
    (hok : if c % 16 = 8 then RelocOk σ n c else F6.PlaceOk σ n F6.mallocAlignL c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    {σ' : VState} {v : VPtr} {q : Ptr} {m' : Mem}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] 8) σ = .raise_ret (σ', v))
    (hL : m.malloc .malloc n F6.mallocAlignL true
      (if c % 16 = 8 then c.toNat + relocK else c.toNat) = .ok (q, m')) :
    ∃ (aid : N) (addr : Z), μ.ι.blockOf aid = none ∧ v = (addr, some [aid]) ∧
      q ≠ Ptr.null ∧ μ.Le (μ.extend aid q.blk addr n) ∧
      MemF6 (μ.extend aid q.blk addr n) σ' m' wild (AdAA R relocK) ∧
      PlaceInvR R (μ.extend aid q.blk addr n) m' ∧
      ValRel (μ.extend aid q.blk addr n).ι Equiv.Ops.ptrT (Equiv.Ops.vptr v) (.ptr (.val q)) := by
  haveI := adCarry_AA R (relocK : Int)
  have hqn : (⟨m.blocks.size, 0, []⟩ : Ptr) ≠ Ptr.null := by
    intro h0; have := congrArg Ptr.blk h0
    have h2 := hM.inv.wf.nonnull; change m.blocks.size = 0 at this; omega
  have hbm : ∀ y base, μ.ι.blockOf y ≠ some (m.blocks.size, base) := fun y base hy => by
    obtain ⟨k0, hk0⟩ := hM.inv.rel.mapped y _ base hy
    simp [Mem.meta?] at hk0
  by_cases h8 : c % 16 = 8
  · rw [ite_eq_left h8] at hok hL
    obtain ⟨m'', k, hL', hk, hka, hks, -, -, hother, -, -⟩ :=
      malloc_eq_reloc (hP.toRelocHyp hM.inv hM.nc hM.vab hM.addr.1 hM.addr.2.1) hok hmax
    rw [hL] at hL'; injection hL' with hL'; injection hL' with hq hm; subst hq hm
    have hc0 : 0 ≤ c := hok.1
    have hcap := hok.2.2.2
    have hK := relocK_lt
    obtain ⟨aid, addr, rfl, haid, rfl, hle, hM', hval⟩ :=
      memF6_malloc_at hM gs hpad sz x n hn hpos hmax hc (by omega) hna hr hL
        (fun base k' hbase hk' => by
          rw [hk] at hk'; cases hk'
          refine ⟨fun h => absurd (.inr (hRc.2 h8)) h, fun _ => ?_,
            newR_of_relocOk hna (hRc.2 h8) hok hka hks⟩
          rw [hka, hbase]
          have : c + (relocK : Int) = ((c.toNat + relocK : Nat) : Int) := by omega
          rw [this, BitVec.ofInt_natCast])
    refine ⟨_, addr, haid, rfl, hqn, hle, hM', hP.extend hna hbm
      (fun k' hk' => by rw [hk] at hk'; cases hk'; exact hks) hother
      (fun hnR => absurd (hRc.2 h8) hnR) (fun _ k' hk' => ?_), hval⟩
    rw [hk] at hk'; cases hk'
    exact band_of_relocOk hok hka hks
  · rw [ite_eq_right h8] at hok hL
    obtain ⟨m'', k, hL', hk, hka, hks, -, -, hother, -, -⟩ := malloc_eq_vellvmAA hM hP hok hmax
    rw [hL] at hL'; injection hL' with hL'; injection hL' with hq hm; subst hq hm
    have hc0 : 0 ≤ c := hok.1
    have hlow := hok.2.2.2.1
    have hka' : k.addr = BitVec.ofInt 64 c := by
      rw [hka]
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
      simp
    obtain ⟨aid, addr, rfl, haid, rfl, hle, hM', hval⟩ :=
      memF6_malloc_at hM gs hpad sz x n hn hpos hmax hc
        (by simp only [F6.argvLow] at hlow; omega) hna hr hL
        (fun base k' hbase hk' => by
          rw [hk] at hk'; cases hk'
          exact ⟨fun _ => by rw [hka', hbase], fun h => absurd (hRc.1 h) h8,
            newR_of_placeOk hna (fun h => h8 (hRc.1 h)) hok hka' (Nat.le_of_eq hks)⟩)
    refine ⟨_, addr, haid, rfl, hqn, hle, hM', hP.extend hna hbm
      (fun k' hk' => by rw [hk] at hk'; cases hk'; exact hks) hother
      (fun _ k' hk' => ?_) (fun hR => absurd (hRc.1 hR) h8), hval⟩
    rw [hk] at hk'; cases hk'
    exact end_le_of_placeOk hok hka' (Nat.le_of_eq hks)


/-! ## The `malloc` call step on the relocation route -/

section step

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
open Equiv.Ops (blockPtr)
open Equiv.Ops.HeapSite (PlainActs NofreeYoung EnvPlain)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 MetaKeep4)
open LLVM2Lean.IR (Env Val Module St Who Ret M Decl DeclId Ty FnAttrs)
open FVM (Orc)
open Equiv.Whole.WalkOkF6 (StackPtr6 LivePtr6 LocalsLive6)

variable [Who]

/-- **`malloc` call step on the relocation route** (`HeapF6Step.malloc_step6` at `AdAA R relocK`
with `PlaceInvR R`). LLVM2Lean's placement read is answered `c + relocK` when Vellvm's next address
`c` is `8 mod 16` and `c` otherwise (`hans`); `hok` is the matching `RelocOk`/`PlaceOk` (the split of
`¬ BadPlaceAA`'s `malloc` arm). -/
theorem malloc_step6AA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Module} {genv}
    {ex : Option local_id} {l : local_env} {ρ : Env} (gs) (s : St) (o : Orc)
    (hM : MemF6 μ σ s.mem false (AdAA R relocK)) (hP : PlaceInvR R μ s.mem)
    (hL : LocalsLive6 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (sz : positive) (xv : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz xv).toInt.toNat) (hpos : 0 < nb.toNat)
    (hmax : nb.toNat < Mem.maxAlloc)
    (d : DeclId) (dc : Decl) (tys : List Ty) (site : FnAttrs)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hok1 : o.int (FVM.HasTicks.tick s .int) ≠ 1) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hRc : R (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) ↔
      c % 16 = 8)
    (hok : if c % 16 = 8 then RelocOk σ nb.toNat c else F6.PlaceOk σ nb.toNat F6.mallocAlignL c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
      (if c % 16 = 8 then c.toNat + relocK else c.toNat))
    (x : local_id) :
    ∃ (s' : St) (σ' : VState) (q : Ptr) (aid : N) (addr : Z),
      (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') ∧
      runMemE (handle_malloc [.DVALUE_I sz xv] 8) σ = .raise_ret (σ', (addr, some [aid])) ∧
      μ.Le (μ.extend aid q.blk addr nb.toNat) ∧
      MemF6 (μ.extend aid q.blk addr nb.toNat) σ' s'.mem false (AdAA R relocK) ∧
      PlaceInvR R (μ.extend aid q.blk addr nb.toNat) s'.mem ∧
      LocalsLive6 (μ.extend aid q.blk addr nb.toNat) s'.mem ex
        (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) (ρ.push (.ptr (.val q))) ∧
      GlobalsLive4 (μ.extend aid q.blk addr nb.toNat) m genv s' ∧
      ValRel (μ.extend aid q.blk addr nb.toNat).ι Equiv.Ops.ptrT
        (Equiv.Ops.vptr (addr, some [aid])) (.ptr (.val q)) ∧
      PlainActs s'.acts := by
  obtain ⟨m', hL'⟩ : ∃ m', s.mem.malloc .malloc nb.toNat F6.mallocAlignL true
      (if c % 16 = 8 then c.toNat + relocK else c.toNat) = .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by
    by_cases h8 : c % 16 = 8
    · rw [ite_eq_left h8] at hok ⊢
      obtain ⟨m', -, hL', -⟩ :=
        malloc_eq_reloc (hP.toRelocHyp hM.inv hM.nc hM.vab hM.addr.1 hM.addr.2.1) hok hmax
      exact ⟨m', hL'⟩
    · rw [ite_eq_right h8] at hok ⊢
      obtain ⟨m', -, hL', -⟩ := malloc_eq_vellvmAA hM hP hok hmax
      exact ⟨m', hL'⟩
  have hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by rw [hans]; exact hL'
  obtain ⟨s', hmc, hm, hac, -, -, -⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc nb tys site o s
    _ m' hd hb hrep hat hpa (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok1 hmax hM.inv.wf.nonnull hr
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.mallocSite_run_addrs m d dc nb tys site o s
    _ m' hd hb hrep hat hpa (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok1 hmax hM.inv.wf.nonnull hr
    hmc
  obtain ⟨σ', v, hv⟩ : ∃ σ' v, runMemE (handle_malloc [.DVALUE_I sz xv] 8) σ = .raise_ret (σ', v) := by
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]; exact ⟨_, _, rfl⟩
  obtain ⟨aid, addr, -, rfl, hqn, hle, hM', hP', hval⟩ :=
    memF6_mallocAA hM hP gs hpad sz xv nb.toNat hn hpos hmax hc hRc hok hna hv hL'
  obtain ⟨-, hfresh, ⟨a, hk0⟩, hother, -, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL' hqn
  have hmeta : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k hk => by
    have hne : b ≠ s.mem.blocks.size := fun he => by
      rw [he] at hk; rw [hfresh] at hk; cases hk
    rw [hother b hne]; exact hk
  have hpq : ∀ o, μ.pad s.mem.blocks.size o = false := fun o => by
    cases hp : μ.pad s.mem.blocks.size o
    · rfl
    · obtain ⟨k, hk, -⟩ := hM.padG _ _ hp
      rw [hfresh] at hk; cases hk
  refine ⟨s', σ', _, aid, addr, hmc, hv, hle, hm ▸ hM', hm ▸ hP', ?_, ?_, hval, hac ▸ hplain⟩
  · rw [hm]
    exact localsLive6_add_heap_extend hL hle (MetaKeep4.of_eq hmeta) hk0 rfl hpq
      (by simp [Equiv.Whole.RelF3.valNoprov]) x
  · exact hG.mono hle (MetaKeep4.of_eq (hm ▸ hmeta)) (by rw [haddrs])

end step


/-! ## The `malloc` call site (`CodeSim6L`) -/

section site

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (PtrMap TyRel)
open Equiv.Corr (codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.NoFrag4Sites (MallocNew)
open Equiv.Whole.WalkOkF6 (LocalsLive6 CodeLeaf6)
open Equiv.Whole.HeapF6Sites

variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `malloc` call site on the relocation route** (`HeapF6Sites.mallocSite_core6` at
`AdAA R relocK` with `PlaceInvR R`): the placement is answered `c + relocK` under `RelocOk` when
Vellvm's next address `c` is `8 mod 16`, and `c` under `PlaceOk` otherwise (`memF6_mallocAA`).
The conclusion adds `PlaceInvR` at the new map. -/
theorem mallocSite_core6AA {R : N → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild (AdAA R relocK)) (hP : PlaceInvR R μ s.mem)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (x : local_id) (hx : x ∉ sc.filterMap id)
    (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_malloc)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (sz : positive) (xv : Vellvm.Numeric.Integers.bit_int sz) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some [.DVALUE_Base (.DVALUE_I sz xv)])
    -- the request and its answers
    (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz xv).toInt.toNat) (hpos : 0 < nb.toNat)
    (hmax : nb.toNat < LLVM2Lean.IR.Mem.maxAlloc)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hRc : R (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) ↔
      c % 16 = 8)
    (hplace : if c % 16 = 8 then RelocOk σ nb.toNat c else F6.PlaceOk σ nb.toNat F6.mallocAlignL c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
      (if c % 16 = 8 then c.toNat + relocK else c.toNat))
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hbi : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .ptr)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (hev : ∀ p ∈ largs.zip [.int 64 (.val nb)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    ∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ' l' ρ' σ' s' wild (AdAA R relocK) ∧
      PlaceInvR R μ' s'.mem ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2 ∧
      s'.addrs = s.addrs ∧ MallocNew x nb.toNat μ μ' l' s' ∧
      (∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
        s'.mem.meta? b = some k → k.kind = .heap fam →
        k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size) ∧
      (∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
        s'.mem.unnamedAt b = false) := by
  -- LLVM2Lean's block, at Vellvm's address
  obtain ⟨m', hL'⟩ : ∃ m', s.mem.malloc .malloc nb.toNat F6.mallocAlignL true
      (if c % 16 = 8 then c.toNat + relocK else c.toNat) = .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by
    by_cases h8 : c % 16 = 8
    · rw [ite_eq_left h8] at hplace ⊢
      obtain ⟨m', -, hL', -⟩ :=
        malloc_eq_reloc (hP.toRelocHyp hM.inv hM.nc hM.vab hM.addr.1 hM.addr.2.1) hplace hmax
      exact ⟨m', hL'⟩
    · rw [ite_eq_right h8] at hplace ⊢
      obtain ⟨m', -, hL', -⟩ := malloc_eq_vellvmAA hM hP hplace hmax
      exact ⟨m', hL'⟩
  have hL16 : s.mem.malloc .malloc nb.toNat 16 true
      (if c % 16 = 8 then c.toNat + relocK else c.toNat) =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := hL'
  have hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by rw [hans]; exact hL16
  generalize hqdef : (⟨s.mem.blocks.size, 0, []⟩ : LLVM2Lean.IR.Ptr) = q at hr hL'
  -- LLVM2Lean's call
  obtain ⟨s', hmc, hm, hac, hk1, hk2, hk3⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr
  -- Vellvm's call
  obtain ⟨σ', v, hv⟩ : ∃ σ' v, Equiv.Ops.runMemE (handle_malloc [.DVALUE_I sz xv] 8) σ =
      .raise_ret (σ', v) := by
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]; exact ⟨_, _, rfl⟩
  have hVf : VFrameStep σ σ' := by
    have hv' := hv
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at hv'
    cases hv'
    intro fs fr h
    exact ⟨fr, by rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.1]; exact h⟩
  -- the memories
  obtain ⟨aid, addr, haid, rfl, hqn, hle, hM', hP', hval⟩ :=
    memF6_mallocAA hM hP gs hpad sz xv nb.toNat hn hpos hmax hc hRc hplace hna hv hL'
  have hr16 : s.mem.malloc .malloc nb.toNat 16 true
      (if c % 16 = 8 then c.toNat + relocK else c.toNat) = .ok (q, m') := hL'
  obtain ⟨hqb, hfresh, ⟨a, hk0⟩, hother, hfrm, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hr16 hqn
  have hmeta : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k hk => by
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk; cases hk
    rw [hother b hne]; exact hk
  have hpq : ∀ o, μ.pad q.blk o = false := fun o => by
    cases hp : μ.pad q.blk o
    · rfl
    · obtain ⟨k, hk, -⟩ := hM.padG _ _ hp
      rw [hfresh] at hk; cases hk
  -- the counter
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2 :=
    Equiv.Whole.LibSiteF5.mallocSite_run_tick m d dc nb (largs.map (·.ty)) {} o s q m' hd hbi hrep
      hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok hmax hM.inv.wf.nonnull hr hmc
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.mallocSite_run_addrs m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr hmc
  have haddr : addr = Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      σ.state_memory_stack.Memory_stack_memory 8 := by
    have h := hv
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at h
    cases h; rfl
  have hnew : MallocNew x nb.toNat μ (μ.extend aid q.blk addr nb.toNat)
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) s' := by
    refine ⟨addr, aid, q.blk, _, ?_, haid, by simp [MemMap.extend], by rw [hm]; exact hk0, rfl,
      by simp [MemMap.extend], ⟨2, rfl⟩, ?_, fun a' e h1 h2 => ?_⟩
    · rw [Equiv.Sim.RMLaw.lookup_add]; simp
    · rw [haddr]
      exact Equiv.Whole.RunHypF3.next_key_dvd _ 8 (by decide)
    · by_cases ha : a' = aid
      · exact ha
      · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2
  -- the block step
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hev' : ∀ p ∈ largs.zip [.int 64 (.val nb)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
    intro p hp'
    refine ⟨hev p hp', ?_⟩
    have h2 : p.2 ∈ [Val.int 64 (.val nb)] := (List.of_mem_zip hp').2
    rw [List.mem_singleton.1 h2]
    exact Equiv.Sim.HeapCallSim4.plainVAt_of (Equiv.Sim.HeapCallSim4.plainV_int nb) o s
  have hw : Equiv.Sim.HeapCallSim4.PlainVAt o s' (.ptr (.val q)) :=
    Equiv.Sim.HeapCallSim4.plainVAt_ptr (hm ▸ Equiv.Sim.HeapCallSim4.malloc_addrOf hmax hr)
  have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret), DeclCallOk m o call →
      ∀ (k : Val → LLVM2Lean.IR.BMl Ret),
        (FVM.blockStep (LLVM2Lean.IR.stepI cfg m call f fn lb ρ k
          (.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩))).run o s =
        (FVM.blockStep (k (.ptr (.val q)))).run o s' := by
    intro call hc k
    have hcm : (call ⟨.decl d, [.int 64 (.val nb)], largs.map (·.ty), {}⟩).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') := (hc _ _ _ _ _).trans hmc
    rw [Equiv.Sim.HeapCallSim4.blockStep_declCall (cfg := cfg) (call := call) (f := f)
      (caller := fn) (lb := lb) (k := k) (cc := cc) (vs := [.int 64 (.val nb)])
      (s₁ := s') (l := []) (w := .ptr (.val q)) hd hty hva hat hpa' hra' hrt htk hlen hev' hcm hw,
      FVM.T.prepend_nil]
  have hLf : LFrameStep s s' := by
    obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
      cases h : s.mem.frames with
      | nil => exact absurd h hfr
      | cons fr frs => exact ⟨fr, frs, rfl⟩
    exact ⟨⟨fr, fr, frs, hf, by rw [hm, hfrm, hf]⟩, hk1, hac, hk2, hk3, congrArg (·.errno) haddrs⟩
  refine ⟨_, Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l,
    ρ.push (.ptr (.val q)), σ', s', ⟨hle, ?_, hm ▸ hM', ?_, ?_, AllocaFresh.single (fun _ _ h => by cases h),
    Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3 (CodeKeep.add (hm ▸ hmeta)
      (fun fr h0 b hb => ⟨fr, by rw [hm, hfrm]; exact h0, hb⟩)
      (fun _ fr h0 b hb => ⟨fr, by rw [hm, hfrm] at h0; exact h0, hb⟩))),
    hVf, hLf, ?_, ?_, ?_⟩, hm ▸ hP', htick, haddrs, hnew, ?_, ?_⟩
  · have := WildPairsF6.EnvRel6.push (OpWildF6.envRel6_mono hle.ptrLe hE) hx Equiv.Bridge.TyRel.ptr
      hval fun _ => WildPairsF6.wildPair_alloc addr aid q
    simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
  · rw [hm]
    exact Equiv.Whole.RelF6.localsLive6_add_heap_extend hL0 hle
      (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hmeta) hk0 rfl hpq
      (by simp [Equiv.Whole.RelF3.valNoprov]) x
  · intro aid0 b0 base0 h0 h0'
    by_cases ha : aid0 = aid
    · subst ha
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h0'
      obtain ⟨rfl, rfl⟩ := h0'
      exact .inr ⟨by rw [hqb]; exact Nat.le_refl _, _, hm ▸ hk0, rfl⟩
    · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
  · intro T O r va kv st hs1 hs2 hs3
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
    have := Equiv.Sim.HeapCallVRun.VRun_malloc r (.IId x) dt fname args anns md va hint hpa hfa hra hmd
      (fun _ => kv ()) st [.DVALUE_I sz xv] hl (by rw [hs2]; exact hdvs) σ' (addr, some [aid])
      (by rw [hs1]; exact hv)
    simp only [Equiv.Sim.Call.callWrite] at this
    rw [← hs2]
    exact this
  · intro call hc t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB]
    exact hstep call hc _
  · intro y u hy hey addr' aid' hp
    rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, Option.some.injEq] at hy
      subst hy
      cases hp
      exact .inr (.inr (.inr haid))
    · simp only [hxy, ite_false] at hy
      exact .inl ⟨y, u, addr', hy, hey, hp⟩
  · intro aid' b base k fam h1 h2 hk hfam
    by_cases ha : aid' = aid
    · subst ha
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [hm, hk0] at hk
      cases hk
      simp [MemMap.extend]
    · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2
  · intro aid' b base h1 h2
    by_cases ha : aid' = aid
    · subst ha
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact hm ▸ Equiv.Whole.RelF6Unnamed.unnamed_malloc_new hr16 hqn
    · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2


open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
open Equiv.Sim.MallocSim4 in
/-- **F6's `malloc` call on the relocation route, decoded** (`HeapF6Sites.mallocCall_sim6` at
`AdAA R relocK`, with `PlaceInvR R` threaded into the side condition). `hplace` is the split of
`¬ BadPlaceAA`'s `malloc` arm at the literal, `hRc` the relocation test on Vellvm's
base, `hans` the oracle's answer `mallocAnsAA` unfolded. As in `HeapF6Sites.mallocCall_sim6`: from
`InstRel`'s `call`, `mallocCallOk` and the declarations' facts, `mallocSite_core6AA` at the literal's
size. `hmax` follows from `RelocOk`'s capacity on the relocated branch and from `PlaceOk`'s bound below
`argvLow` otherwise. `hP` is derivable as `AdAA.placeInvR hM.addr hM.place`; it is kept as a
binder so that the consumers' signature is unchanged. The conclusion is `CodeSim6L` at count `2` with
`LibSide6` at `malloc` and `PlaceInvR R` in the side condition. -/
theorem mallocCall_sim6AA {R : N → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) {wild : Bool}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild (AdAA R relocK)) (hP : PlaceInvR R μ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hplace : ∀ x dt fname t n anns pa, id = .IId x →
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) [((t, .EXP_Integer n), pa)] anns [] →
      if Equiv.Whole.RunHypF3.nextAddr σ 8 % 16 = 8 then
        RelocOk σ (Equiv.Corr.litInt n % 2 ^ 64).toNat (Equiv.Whole.RunHypF3.nextAddr σ 8)
      else F6.PlaceOk σ (Equiv.Corr.litInt n % 2 ^ 64).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr σ 8))
    (hRc : R (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) ↔
      Equiv.Whole.RunHypF3.nextAddr σ 8 % 16 = 8)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
      (if Equiv.Whole.RunHypF3.nextAddr σ 8 % 16 = 8 then
        (Equiv.Whole.RunHypF3.nextAddr σ 8).toNat + relocK
      else (Equiv.Whole.RunHypF3.nextAddr σ 8).toNat)) :
    WalkLibF6.CodeSim6L 2 (fun μ' l' ρ' σ' s' =>
        WalkLibF6.LibSide6 ((id, ins), md) (string.ofString "malloc") μ s μ' l' ρ' σ' s' ∧
        PlaceInvR R μ' s'.mem)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] wild (AdAA R relocK) := by
  obtain ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ := mallocCallOk_parts hcall
  have hpl := hplace x dt fname t n anns pa rfl rfl
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_malloc
  have hx : x ∉ sc.filterMap _root_.id := by
    intro hx
    simp only [List.filterMap_append, slotOf, List.filterMap_cons, id, List.filterMap_nil,
      List.nodup_append] at hN
    obtain ⟨-, -, hd⟩ := hN
    exact hd x hx x (by simp) rfl
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "malloc" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "malloc" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  generalize hLit : Equiv.Corr.litInt n % 2 ^ 64 = L at hn0 hpl
  have hun : (Vellvm.Numeric.Integers.unsigned sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))).toInt = L := by
    rw [Equiv.Bridge.Int.unsigned_repr_toInt]
    simp only [Equiv.Corr.litInt] at hLit
    simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
    exact_mod_cast hLit
  have hnb : (Equiv.Corr.litBV 64 n).toNat = L.toNat := by
    simp only [Equiv.Corr.litBV, BitVec.toNat_ofInt]
    simp only [Equiv.Corr.litInt] at hLit
    rw [← hLit]; norm_cast
  have hdvs : [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)].mapM
      (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_I sz
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n)))] := by
    simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
  have hpl' : if Equiv.Whole.RunHypF3.nextAddr σ 8 % 16 = 8 then
        RelocOk σ (Equiv.Corr.litBV 64 n).toNat (Equiv.Whole.RunHypF3.nextAddr σ 8)
      else F6.PlaceOk σ (Equiv.Corr.litBV 64 n).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr σ 8) := by rw [hnb]; exact hpl
  have hmax : (Equiv.Corr.litBV 64 n).toNat < LLVM2Lean.IR.Mem.maxAlloc := by
    have h3 : LLVM2Lean.IR.Mem.maxAlloc = 2 ^ 63 := rfl
    by_cases h8 : Equiv.Whole.RunHypF3.nextAddr σ 8 % 16 = 8
    · rw [ite_eq_left h8] at hpl'
      have h1 := hpl'.2.2.2
      have h4 := relocK_lt
      omega
    · rw [ite_eq_right h8] at hpl'
      have h1 := hpl'.2.2.2.1
      have h2 : F6.argvLow = 2 ^ 46 := rfl
      omega
  have hAt : ∀ μ' l' s', MallocNew x (Equiv.Corr.litBV 64 n).toNat μ μ' l' s' →
      Equiv.Sim.NoFrag4Sites.MallocNewAt
        ((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)] anns []) : instr_id × instr dtyp)
        μ μ' l' s' := by
    intro μ' l' s' h x' dt' fname' t' n' anns' pa' e1 e2
    cases e1; cases e2
    rw [hLit, ← hnb]; exact h
  have hev : ∀ p ∈ [a].zip [LLVM2Lean.IR.Val.int 64 (.val (Equiv.Corr.litBV 64 n))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    simp only [hav, const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int]
    rfl
  obtain ⟨μ', l', ρ', σ', s', hok', hP', htk, haddrs, hnew, hheap, hunn⟩ := mallocSite_core6AA hE hM hP hL hfr gs
    hpad hplain x hx dt _ _ anns md hint (by simpa using hpaI) hfa hra hmdv
    sz _ rfl hdvs (Equiv.Corr.litBV 64 n) (by rw [hnb, hun]) (by rw [hnb]; omega) hmax
    hok rfl hRc hpl' hna hans d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty])
    (by simp [hpsa]) hra' hrt htk rfl hev
  exact .inl ⟨μ', l', ρ', σ', s', hok', htk, ⟨haddrs,
    ⟨fun _ => hAt μ' l' s' hnew, fun h => absurd rfl h⟩, hheap, hunn⟩, hP'⟩


end site

end Equiv.Whole.RelF6.Reloc
