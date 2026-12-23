import Equiv.Whole.RelF6LiveAgreePres
import Equiv.Whole.RelF6FrameCover
import Equiv.Whole.RelF6
import Equiv.Ops.MemInvInitMain
import Equiv.Whole.RelF6AdCarry

/-!
# `MemF6` at `alloca`

`memF6_alloca` is the memory half of `alloca_sim6` (WalkOkF6's `allocaSim6`) and can be proved on
its own: Vellvm's `Alloca` and LLVM2Lean's `Mem.alloca`
answered with Vellvm's next address `c` (`hc`) under `PlaceOk` (the oracle's placement,
`F6.BadPlace`'s `alloca` disjunct excluded) keep `MemF6` at `μ.extend aid q.blk addr size`.

It is the F6 twin of `LiveBound.MemInv.alloca_sb'` plus the F3 fields that `InstrF5Mem.alloca_sim5`
rebuilds inline, without `nofrag`, with F6's fields:

* `inv`, `sb`: `MemInv.alloca_sb'`;
* `nc`, `vab`, `padG`: as in `alloca_sim5`;
* `lock` (`PtrBytesOk ∧ FragsIn`): Vellvm's new bytes are poison, LLVM2Lean's block is empty;
* `addr`: `AddrAgreeNoArgv.extend` with `alloca_hold`, the new block at `c` (`hc`, `PlaceOk`);
* `live`: `LiveAgree.allocStack` (Vellvm's bytes at `c` were free: `PlaceOk`'s third conjunct);
* `owned`: `StackOwned.alloca`;
* `vcover`: `VFrameCover.alloc_next` (Vellvm has a frame, `snoc_of_frames`);
* `place`: `PlaceInv.extend`, with `hna` (the new id is not `argv`'s; discharged at assembly by
  `provGe2_reach6`);
* `glue`: `GlueInvF6.step` with `fixedKept_alloca`, the new mapped block not a label block
  (`label_alloca_new`);
* `heap`: `HeapMalloc.alloca` (the new block is a stack block);
* `stackSz`: `StackSized.alloca` (`n × allocSize ≥ n × storeSize`).
-/

namespace Equiv.Whole.AllocaF6

open Equiv.Whole.RelF6
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.DynamicValues
open Equiv.Bridge (MemMap PtrMap VState VPtr ValRel TyRel)
open Equiv.Ops (runMemE StoreSizeAgree)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Ty)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- Vellvm's alignment of `Alloca dt n align` (`AllocaAux.alloca_run`'s `al`). -/
def vAllocaAlign (dt : Vellvm.Syntax.DynamicTypes.dtyp) (align : Option N) : N :=
  match align with
  | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
  | some a => a

/-! ## Helpers

`meta_of_frag'`, `lockF6_alloca'`, `admissible_alloca` and `place_alloca` are local copies of
`RelF6.meta_of_frag`, `RelF6.lockF6_alloca` (HeapF6) and `RelF6.admissible_of_placeOk`,
`RelF6.place_eq_vellvm` (PlaceF6).
They are named apart so that both can coexist. -/

/-- A byte that is not in the contents map reads as poison, so a fragment byte is stored and its
block exists (`Mem.Wf.contents`). -/
theorem meta_of_frag' {m : Mem} (hw : m.Wf) {b : BlockId} {o : Nat} {q j as}
    (h : m.byteAt b o = .frag q j as) : ∃ k, m.meta? b = some k ∧ o < k.size := by
  by_cases hin : (b, o) ∈ m.contents
  · exact hw.contents b o hin
  · rw [Mem.byteAt, Std.ExtTreeMap.getD_eq_fallback hin] at h; cases h

/-- **`alloca` keeps `LockF6`**: Vellvm's `alloca` adds only poison bytes
(`MemInvInitMain.alloca_bytes_back`), so a pointer byte after it was there before, and its owner is
not the fresh id (`fresh_owns_no_byte`); LLVM2Lean's `Mem.alloca` keeps the contents and adds one
block that held no byte (`Mem.alloca_fresh`, `Mem.meta?_alloca`). -/
theorem lockF6_alloca' {μ μ' : MemMap} {s s' : VState} {m m' : Mem} {wild : Bool}
    (h : LockF6 μ s m wild)
    (hmem : Equiv.Bridge.MemRel μ s m) (hprov : Equiv.Ops.ProvBound μ s) (hw : m.Wf)
    (hle : ∀ aid e, μ'.ι.blockOf aid = some e → μ.ι.blockOf aid = some e ∨
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) {va}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s =
      .raise_ret (s', va))
    {size al c : Nat} {d : Bool} {q : Ptr} (hL : m.alloca size al d c = .ok (q, m')) :
    LockF6 μ' s' m' wild := by
  obtain ⟨hback, -⟩ := Equiv.Ops.MemInvInitMain.alloca_bytes_back dt n align hv hr
  have hct : m'.contents = m.contents := by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Mem.alloca_eq_ok hL; rfl
  -- a pointer byte after the step was there before, under a mapped id of the old map
  have hold : ∀ y p i aid e, read_byte_raw_mem (Equiv.Ops.memV s') y =
      some (.BYTE_Pointer p i, some aid) → μ'.ι.blockOf aid = some e →
      read_byte_raw_mem (Equiv.Ops.memV s) y = some (.BYTE_Pointer p i, some aid) ∧
        μ.ι.blockOf aid = some e := by
    intro y p i aid e hy he
    have hy0 := hback y p i (some aid) hy
    rcases hle aid e he with he' | rfl
    · exact ⟨hy0, he'⟩
    · exact absurd hy0 (fresh_owns_no_byte hmem hprov y _)
  -- an old mapped block is not the new one, so its record and bytes are kept
  have hkeep : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m'.meta? b = some k →
      m.meta? b = some k ∧ ∀ o, m'.byteAt b o = m.byteAt b o := by
    intro aid b base k he' hk
    have hbq : b ≠ q.blk := by
      rintro rfl; obtain ⟨k0, hk0⟩ := hmem.mapped aid _ base he'
      rw [(Mem.alloca_fresh hL).2.1] at hk0; cases hk0
    rw [Mem.meta?_alloca hL hbq] at hk
    exact ⟨hk, fun o => by simp [Mem.byteAt, hct]⟩
  have hfr : Equiv.Ops.FragsIn m' := fun b k o q' j as hk hb => by
    have hb' : m.byteAt b o = .frag q' j as := by simpa [Mem.byteAt, hct] using hb
    by_cases hbq : b = q.blk
    · subst hbq
      obtain ⟨k0, hk0, -⟩ := meta_of_frag' hw hb'
      rw [(Mem.alloca_fresh hL).2.1] at hk0; cases hk0
    · rw [Mem.meta?_alloca hL hbq] at hk; exact h.2.1 b k o q' j as hk hb'
  cases wild
  · refine ⟨fun y p i aid e hy he => ?_, hfr, fun y p i aid b base k hy he hk hl => ?_⟩
    · obtain ⟨hy0, he'⟩ := hold y p i aid e hy he
      exact h.1 y p i aid e hy0 he'
    · obtain ⟨hy0, he'⟩ := hold y p i aid _ hy he
      obtain ⟨hk0, hb⟩ := hkeep aid b base k he' hk
      rw [hb]; exact h.2.2 y p i aid b base k hy0 he' hk0 hl
  · refine ⟨fun y p i aid e hy he => ?_, hfr, fun y p i aid b base k hy he hk hl => ?_⟩
    · obtain ⟨hy0, he'⟩ := hold y p i aid e hy he
      exact h.1 y p i aid e hy0 he'
    · obtain ⟨hy0, he'⟩ := hold y p i aid _ hy he
      obtain ⟨hk0, hb⟩ := hkeep aid b base k he' hk
      simp only [hb]; exact h.2.2 y p i aid b base k hy0 he' hk0 hl

/-- **The new block's range is admissible** against LLVM2Lean's alive ranges (`PlaceOk`, with
`MemF6`'s `addr`/`place`/`vab` for the mapped blocks and `nc`/`Placed.null` for the others). -/
theorem admissible_alloca {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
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

/-- **`Mem.place` takes Vellvm's address** under `PlaceOk` (`place_eq_decode`, `decode_complete`). -/
theorem place_alloca {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
    {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    m.place .alive size align c.toNat = some c.toNat := by
  rw [Mem.place_eq_decode hM.inv.wf.placed.marked, Mem.rivals, ite_eq_left rfl]
  exact LLVM2Lean.IR.Layout.decode_complete (admissible_alloca hM hok)

/-- `PlaceOk`'s alignment is at least `1`: at `0`, `Static.aligned` would make `c` null. -/
theorem max_one_of_placeOk {σ : VState} {size align : Nat} {c : Int}
    (hok : F6.PlaceOk σ size align c) : max align 1 = align := by
  obtain ⟨-, ⟨hnn, hal, -⟩, -⟩ := hok
  rcases Nat.eq_zero_or_pos align with h0 | h0
  · subst h0; rw [Nat.mod_zero] at hal; exact absurd hal hnn
  · omega

/-- `AllocaAux.alloca_run` with Vellvm's alignment named (`vAllocaAlign`). -/
theorem alloca_run6 (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N) (s : VState)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) :
    runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s =
      .raise_ret (VState.allocStack { s with
          state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance
            s.state_provenance }
          (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)
          (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
            s.state_memory_stack.Memory_stack_memory (vAllocaAlign dt align))
          (List.replicate (n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
            Vellvm.Semantics.MemoryBytes.poison_memory_byte),
        .DVALUE_Base (.DVALUE_Pointer (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
            s.state_memory_stack.Memory_stack_memory (vAllocaAlign dt align),
          some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance]))) := by
  rw [Equiv.Ops.AllocaAux.alloca_run dt n align s hv, Equiv.Ops.AllocaAux.bytes_eq]
  cases align <;> rfl

/-- **`alloca` keeps `MemF6`, generic in the address agreement** (F6's `LiveBound.MemInv.alloca_sb'` with every `MemF6` field):
Vellvm's `Alloca dt n align` and LLVM2Lean's `Mem.alloca` of `n × allocSize t` bytes at alignment
`al`, answered with Vellvm's next address `c` (`hc`) under `PlaceOk` (`F6.BadPlace`'s `alloca`
disjunct excluded). The map grows by Vellvm's new id, which is not `argv`'s (`hna`). `m` is the
memory after `Mem.charge` (`memF6_setUsed`).
Generic in `Ad` (`[AdCarry Ad E New]`):
LLVM2Lean's placement at `c` is the premise `hpl`, `hb` is `VAddrBound`'s bound, and the new
block's placement fact for Vellvm's new id is `hnew`, from its address `c`, size and kind. -/
theorem memF6_alloca_at {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild Ad)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t) (hsz : t.allocSize = t.storeSize)
    (n : N) (align : Option N) (al : Nat)
    (hpos : 0 < n.toNat * t.allocSize) (hmax : n.toNat * t.allocSize < Mem.maxAlloc) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory (vAllocaAlign dt align)).toInt)
    (hpl : m.place .alive (n.toNat * t.allocSize) (max al 1) c.toNat = some c.toNat)
    (hb : c + (n.toNat * t.allocSize : Nat) < 2 ^ 62)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hnew : ∀ (base : Z) (k' : BlockMeta), base.toInt = c → k'.addr = BitVec.ofInt 64 c →
      k'.size = n.toNat * t.allocSize → k'.kind = .stack →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) base k')
    {σ' : VState} {v : dvalue} {q : Ptr} {m' : Mem}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) σ =
      .raise_ret (σ', v))
    (hL : m.alloca (n.toNat * t.allocSize) al false c.toNat = .ok (q, m')) :
    ∃ (aid : N) (addr : Z), μ.ι.blockOf aid = none ∧
      v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])) ∧
      μ.Le (μ.extend aid q.blk addr (n.toNat * t.storeSize)) ∧
      MemF6 (μ.extend aid q.blk addr (n.toNat * t.storeSize)) σ' m' wild Ad ∧
      ValRel (μ.extend aid q.blk addr (n.toNat * t.storeSize)).ι Equiv.Ops.ptrT v
        (.ptr (.val q)) := by
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void hty hvoid
  obtain ⟨fr, frs, x, hfr, -, hplx, hq, hm'⟩ := Mem.alloca_eq_ok hL
  have hfrn : m.frames ≠ [] := by rw [hfr]; simp
  -- LLVM2Lean places the block at `c`.
  have hx : x = c.toNat := by
    simp only [Bool.false_eq_true, ite_false] at hplx
    rw [hpl] at hplx; exact (Option.some.inj hplx).symm
  -- Vellvm's side.
  have hr0 := hr
  rw [alloca_run6 dt n align σ hv] at hr0
  injection hr0 with hr0; injection hr0 with hσ hv0
  have hA := Equiv.Ops.LiveBound.MemInv.alloca_sb' μ σ m hM.inv hM.sb dt t hty hvoid hss n align
    al c.toNat hfrn hmax (by rw [hL]; simp [Except.map])
  rw [hr, hL] at hA
  cases hA with
  | val a b hR =>
  obtain ⟨μ', hle, hinv, hsb, hval, aid, addr, haid, rfl, rfl⟩ := hR
  injection hv0 with hv0; injection hv0 with hv0; injection hv0 with haddr hpr
  injection hpr with hpr; injection hpr with haid0
  rw [haddr, haid0] at hσ
  subst hσ haid0
  rw [haddr] at hc
  subst hc
  have hpos0 : 0 < addr.toInt :=
    haddr ▸ (Equiv.Ops.next_key_fresh σ.state_memory_stack.Memory_stack_memory _).1
  have hc0 : 0 ≤ addr.toInt := Int.le_of_lt hpos0
  have hfresh : m.meta? q.blk = none := (Mem.alloca_fresh hL).2.1
  have hother : ∀ b, b ≠ q.blk → m'.meta? b = m.meta? b := fun b hb => Mem.meta?_alloca hL hb
  obtain ⟨-, -, kq, hkq, hkqs, -, hkqk, -, -, -⟩ := LLVMKit.MemOps.alloca_new hL
  have hkqa : kq.addr = BitVec.ofInt 64 addr.toInt := by
    have h' := hkq
    rw [hm', hq] at h'
    simp [Mem.meta?] at h'
    subst h'
    rw [hx]
    obtain ⟨t', ht'⟩ := Int.eq_ofNat_of_zero_le hc0
    rw [ht']
    simp
  have hmapped := hM.inv.rel.mapped
  have hbm : ∀ y base, μ.ι.blockOf y ≠ some (q.blk, base) := fun y base hy => by
    obtain ⟨k0, hk0⟩ := hmapped y _ base hy
    rw [hfresh] at hk0; cases hk0
  have hsz' : n.toNat * t.allocSize = n.toNat * t.storeSize := by rw [hsz]
  have hfree : ∀ i < (List.replicate
      (n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
      Vellvm.Semantics.MemoryBytes.poison_memory_byte).length,
      read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + i)) = none := by
    intro i _
    cases hrd : read_byte_raw_mem (Equiv.Ops.memV σ) _ with
    | none => rfl
    | some w =>
      exfalso
      have := (Equiv.Ops.next_key_fresh σ.state_memory_stack.Memory_stack_memory
        (vAllocaAlign dt align)).2 _ w hrd
      rw [haddr, Z.toInt_ofInt] at this; omega
  have hblen : 0 < (List.replicate
      (n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
      Vellvm.Semantics.MemoryBytes.poison_memory_byte).length := by
    rw [List.length_replicate, hss, ← hsz']; exact hpos
  obtain ⟨fs, f, hst⟩ := Equiv.Ops.snoc_of_frames hM.inv.rel hfrn
  refine ⟨_, addr, haid, rfl, hle, ⟨hinv, hsb, Equiv.Ops.LiveBound.NoCopy.alloca hM.nc hL,
    lockF6_alloca' hM.lock hM.inv.rel hM.inv.prov hM.inv.wf (fun y e he => ?_) dt n align hv hr hL,
    ⟨fun y b base k hy hk => ?_, ?_⟩, fun b o hp => ?_, ?_, ?_, hM.owned.alloca hL, ?_, ?_, ?_, hM.heap.alloca hL,
    hM.stackSz.alloca hmapped addr n.toNat t hL⟩, hval⟩
  · -- lock: the map grows by the fresh id only
    simp only [MemMap.extend] at he
    by_cases hy : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · exact .inr hy
    · rw [ite_eq_right hy] at he; exact .inl he
  · -- vab.base
    simp only [MemMap.extend] at hy
    by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · rw [ite_eq_left hya] at hy; cases hy
      rw [hkq] at hk; cases hk
      rw [hkqs]; omega
    · rw [ite_eq_right hya] at hy
      obtain ⟨k0, hk0⟩ := hmapped _ _ _ hy
      have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk0; cases hk0
      rw [hother b hne] at hk
      exact hM.vab.base y b base k hy hk
  · -- vab.zero
    rw [Equiv.Bridge.read_allocStack_out]
    · exact hM.vab.zero
    · intro j _ e
      have := congrArg Z.toInt e
      simp only [Z.toInt_ofInt] at this
      omega
  · -- padG
    obtain ⟨k0, hk0, hks0⟩ := hM.padG b o hp
    have hbq : b ≠ q.blk := fun he => by rw [he, hfresh] at hk0; cases hk0
    exact ⟨k0, by rw [hother b hbq]; exact hk0, hks0⟩
  · -- addr
    refine AdCarry.extend hM.addr (bn := q.blk)
      (fun b hb k' hk' => ⟨k', (Mem.meta?_alloca hL hb) ▸ hk', rfl, rfl⟩)
      (fun y b base hy hbn => ?_) (fun y base k' hy hk' => ?_)
    · simp only [MemMap.extend] at hy
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      · rw [ite_eq_left hya] at hy; cases hy; exact absurd rfl hbn
      · rwa [ite_eq_right hya] at hy
    · simp only [MemMap.extend] at hy
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      · rw [ite_eq_left hya] at hy; cases hy; subst hya
        rw [hkq] at hk'; cases hk'
        exact hnew _ kq rfl hkqa hkqs hkqk
      · rw [ite_eq_right hya] at hy; exact absurd hy (hbm y base)
  · -- live
    exact LiveAgree.allocStack (σ := { σ with state_provenance := _ }) hM.live hmapped _ _ _
      hblen hfree hL _
  · -- vcover
    exact VFrameCover.alloc_next (s := σ) hM.vcover hM.inv.rel hM.inv.prov hM.inv.vframes hst _ _
  · -- place
    exact hM.place.extend hna hbm (fun k hk => by rw [hkq] at hk; cases hk; rw [hkqs, hsz'])
      hother
  · -- glue: the null block is kept and the one new mapped block is `alloca`'s, not a label block
    refine hM.glue.step hmapped hle (Equiv.Whole.GlueF6NullBlk.fixedKept_alloca hL)
      (fun y b base hy0 hy => ?_)
    simp only [MemMap.extend] at hy
    by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · rw [ite_eq_left hya] at hy; cases hy
      exact Equiv.Whole.GlueF6NullBlk.label_alloca_new hL
    · rw [ite_eq_right hya, hy0] at hy; cases hy

/-- **`alloca` keeps `MemF6`** at the default address agreement: `memF6_alloca_at` with `Mem.place`'s
answer and the bound from `PlaceOk` (`place_alloca`, `F6.BadPlace`'s `alloca` disjunct excluded),
and the new block at Vellvm's address. -/
theorem memF6_alloca {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t) (hsz : t.allocSize = t.storeSize)
    (n : N) (align : Option N) (al : Nat)
    (hpos : 0 < n.toNat * t.allocSize) (hmax : n.toNat * t.allocSize < Mem.maxAlloc) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory (vAllocaAlign dt align)).toInt)
    (hok : F6.PlaceOk σ (n.toNat * t.allocSize) al c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    {σ' : VState} {v : dvalue} {q : Ptr} {m' : Mem}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) σ =
      .raise_ret (σ', v))
    (hL : m.alloca (n.toNat * t.allocSize) al false c.toNat = .ok (q, m')) :
    ∃ (aid : N) (addr : Z), μ.ι.blockOf aid = none ∧
      v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])) ∧
      μ.Le (μ.extend aid q.blk addr (n.toNat * t.storeSize)) ∧
      MemF6 (μ.extend aid q.blk addr (n.toNat * t.storeSize)) σ' m' wild ∧
      ValRel (μ.extend aid q.blk addr (n.toNat * t.storeSize)).ι Equiv.Ops.ptrT v
        (.ptr (.val q)) :=
  memF6_alloca_at hM dt t hty hvoid hss hsz n align al hpos hmax hc
    (by have h1 := place_alloca hM hok; rwa [← max_one_of_placeOk hok] at h1)
    (by have := hok.2.2.2.1; simp only [F6.argvLow] at this; omega)
    hna (fun base k' hbase hka _ _ _ => by rw [hka, hbase]) hr hL

end Equiv.Whole.AllocaF6
