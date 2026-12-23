import Equiv.Whole.PlaceF6
import Equiv.Whole.RelF6LiveAgreePres
import Equiv.Whole.RelF6FrameCover
import Equiv.Sim.MallocSim4
import Equiv.Sim.FreeSim4
import Equiv.Ops.MemInvInitMain
import Equiv.Whole.RelF6AdCarry

/-!
# `MemF6` at `malloc` and `free`

The F6 versions of `MallocSim4.memF3_malloc` and `FreeSim4.memF3_free`, without `nofrag`, with
F6's fields (`MemF6`, including `place : PlaceInv`).

* `lockF6_malloc`, `lockF6_free`: `LockF6` (`PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag`).
  `malloc` writes only Vellvm poison bytes and makes an empty LLVM2Lean block; `free` deletes
  Vellvm bytes and keeps LLVM2Lean's contents and sizes, and an alive block after it was alive
  before (`FreeSim4.meta?_setLive_freed_alive`).
* `lockF6_alloca`: `alloca` adds only Vellvm poison bytes and an LLVM2Lean block that holds no
  byte (for `AllocaStep6`).
* `memF6_malloc`: Vellvm's `handle_malloc` and LLVM2Lean's `Mem.malloc` answered with Vellvm's next
  address `c` (`PlaceOk`, so `malloc_eq_vellvm`) keep `MemF6` at
  `μ.extend aid q.blk addr n`.
* `memF6_free`: `free` of a mapped heap block keeps `MemF6` at the same `μ`.
-/

namespace Equiv.Whole.RelF6

open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.DynamicValues
open Equiv.Bridge (MemMap PtrMap VState VPtr ValRel)
open Equiv.Ops (runMemE PtrBytesOk FragsIn memV)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

theorem mallocAlignL_eq : F6.mallocAlignL = 16 := rfl

/-- A byte that is not in the contents map reads as poison, so a fragment byte is stored and its
block exists (`Mem.Wf.contents`). -/
theorem meta_of_frag {m : Mem} (hw : m.Wf) {b : BlockId} {o : Nat} {q j as}
    (h : m.byteAt b o = .frag q j as) : ∃ k, m.meta? b = some k ∧ o < k.size := by
  by_cases hin : (b, o) ∈ m.contents
  · exact hw.contents b o hin
  · rw [Mem.byteAt, Std.ExtTreeMap.getD_eq_fallback hin] at h; cases h

/-! ## The lock -/

/-- **`malloc` keeps `LockF6`**: the new Vellvm bytes are poison, the new LLVM2Lean block is empty
and every other block is unchanged. -/
theorem lockF6_malloc {μ μ' : MemMap} {s s' : VState} {m m' : Mem} {wild : Bool} (h : LockF6 μ s m wild)
    (hmem : Equiv.Bridge.MemRel μ s m) (hprov : Equiv.Ops.ProvBound μ s) (hw : m.Wf) (hle : ∀ aid e, μ'.ι.blockOf aid = some e → μ.ι.blockOf aid = some e ∨
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (al : N) {v : VPtr}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] al) s = .raise_ret (s', v))
    {fam : Fam} {size align c : Nat} {sc : Bool} {q : Ptr}
    (hL : m.malloc fam size align sc c = .ok (q, m')) : LockF6 μ' s' m' wild := by
  rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at hr
  cases hr
  cases wild
  all_goals
    refine ⟨fun y p i aid e hy he => ?_, fun b k o q' j as hk hb => ?_,
      fun y p i aid b base k hy he hk hl => ?_⟩
    · rw [Equiv.Ops.generate_num_poison_bytes_eq] at hy
      by_cases hin : ∃ j : Nat, j < (List.replicate (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x)).toNat
          Vellvm.Semantics.MemoryBytes.poison_memory_byte).length ∧
          y = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
            s.state_memory_stack.Memory_stack_memory al).toInt + j)
      · obtain ⟨j, hj, rfl⟩ := hin
        rw [Equiv.Bridge.read_allocHeap_in _ _ _ _ j hj] at hy
        simp [Vellvm.Semantics.MemoryBytes.poison_memory_byte] at hy
      · rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)] at hy
        rcases hle aid e he with he' | rfl
        · exact h.1 y p i aid e hy he'
        · exact absurd hy (fresh_owns_no_byte hmem hprov y _)
    · by_cases hq : q = Ptr.null
      · subst hq; rw [Mem.malloc_null hL hw.nonnull] at hk hb; exact h.2.1 b k o q' j as hk hb
      obtain ⟨-, hnone, -, hoth, -, hct⟩ := Mem.malloc_fresh hL hq
      have hb' : m.byteAt b o = .frag q' j as := by simpa [Mem.byteAt, hct] using hb
      by_cases hbq : b = q.blk
      · subst hbq; obtain ⟨k0, hk0, -⟩ := meta_of_frag hw hb'; rw [hnone] at hk0; cases hk0
      · rw [hoth b hbq] at hk; exact h.2.1 b k o q' j as hk hb'
    · rw [Equiv.Ops.generate_num_poison_bytes_eq] at hy
      by_cases hin : ∃ j : Nat, j < (List.replicate (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x)).toNat
          Vellvm.Semantics.MemoryBytes.poison_memory_byte).length ∧
          y = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
            s.state_memory_stack.Memory_stack_memory al).toInt + j)
      · obtain ⟨j, hj, rfl⟩ := hin
        rw [Equiv.Bridge.read_allocHeap_in _ _ _ _ j hj] at hy
        simp [Vellvm.Semantics.MemoryBytes.poison_memory_byte] at hy
      · rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)] at hy
        rcases hle aid _ he with he' | rfl
        · by_cases hq : q = Ptr.null
          · subst hq; rw [Mem.malloc_null hL hw.nonnull] at hk ⊢
            exact h.2.2 y p i aid b base k hy he' hk hl
          obtain ⟨-, hnone, -, hoth, -, hct⟩ := Mem.malloc_fresh hL hq
          have hbq : b ≠ q.blk := by
            rintro rfl; obtain ⟨k0, hk0⟩ := hmem.mapped aid _ base he'
            rw [hnone] at hk0; cases hk0
          rw [hoth b hbq] at hk
          have hf := h.2.2 y p i aid b base k hy he' hk hl
          simpa [Mem.byteAt, hct] using hf
        · exact absurd hy (fresh_owns_no_byte hmem hprov y _)

/-- **`free` keeps `LockF6`**: Vellvm's `handle_free` only deletes bytes (`Ops.free_okV`), and
LLVM2Lean's `Mem.free` changes at most one block's liveness (`Ops.free_ok_cases`), keeping contents
and sizes. -/
theorem lockF6_free {μ : MemMap} {s s' : VState} {m m' : Mem} {wild : Bool} (h : LockF6 μ s m wild)
    {addr : Z} {pr} (hr : runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ret (s', ()))
    {fam : Fam} {p : LLVM2Lean.IR.PPtr} (hL : m.free fam p = .ok m') : LockF6 μ s' m' wild := by
  cases wild
  all_goals
    refine ⟨fun y p i aid e hy he => h.1 y p i aid e (Equiv.Ops.free_okV hr y _ hy) he,
      fun b k o q j as hk hb => ?_, fun y p i aid b base k hy he hk hl => ?_⟩
    · rcases Equiv.Ops.free_ok_cases hL with rfl | ⟨b0, rfl⟩
      · exact h.2.1 b k o q j as hk hb
      · obtain ⟨k0, hk0, hf, -, -⟩ := Equiv.Sim.FreeSim4.meta?_setLive_freed hk
        have hs : k.size = k0.size := congrArg LLVM2Lean.IR.Fixed.size hf
        rw [hs]; exact h.2.1 b k0 o q j as hk0 hb
    · have hy0 := Equiv.Ops.free_okV hr y _ hy
      rcases Equiv.Ops.free_ok_cases hL with rfl | ⟨b0, rfl⟩
      · exact h.2.2 y p i aid b base k hy0 he hk hl
      · obtain ⟨k0, hk0, -, hl0⟩ := Equiv.Sim.FreeSim4.meta?_setLive_freed_alive hk hl
        exact h.2.2 y p i aid b base k0 hy0 he hk0 hl0

/-- **`alloca` keeps `LockF6`** (for `AllocaStep6`): Vellvm's
`alloca` adds only poison bytes (`MemInvInitMain.alloca_bytes_back`), so a pointer byte after it was
there before, and its owner is not the fresh id (`fresh_owns_no_byte`); LLVM2Lean's `Mem.alloca`
keeps the contents and adds one block that held no byte (`Mem.alloca_fresh`, `Mem.meta?_alloca`). -/
theorem lockF6_alloca {μ μ' : MemMap} {s s' : VState} {m m' : Mem} (h : LockF6 μ s m)
    (hmem : Equiv.Bridge.MemRel μ s m) (hprov : Equiv.Ops.ProvBound μ s) (hw : m.Wf)
    (hle : ∀ aid e, μ'.ι.blockOf aid = some e → μ.ι.blockOf aid = some e ∨
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) {va}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s =
      .raise_ret (s', va))
    {size al c : Nat} {d : Bool} {q : Ptr} (hL : m.alloca size al d c = .ok (q, m')) :
    LockF6 μ' s' m' := by
  obtain ⟨hback, -⟩ := Equiv.Ops.MemInvInitMain.alloca_bytes_back dt n align hv hr
  refine ⟨fun y p i aid e hy he => ?_, fun b k o q' j as hk hb => ?_,
    fun y p i aid b base k hy he hk hl => ?_⟩
  · have hy0 := hback y p i (some aid) hy
    rcases hle aid e he with he' | rfl
    · exact h.1 y p i aid e hy0 he'
    · exact absurd hy0 (fresh_owns_no_byte hmem hprov y _)
  · have hct : m'.contents = m.contents := by
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Mem.alloca_eq_ok hL; rfl
    have hb' : m.byteAt b o = .frag q' j as := by simpa [Mem.byteAt, hct] using hb
    by_cases hbq : b = q.blk
    · subst hbq
      obtain ⟨k0, hk0, -⟩ := meta_of_frag hw hb'
      rw [(Mem.alloca_fresh hL).2.1] at hk0; cases hk0
    · rw [Mem.meta?_alloca hL hbq] at hk; exact h.2.1 b k o q' j as hk hb'
  · have hy0 := hback y p i (some aid) hy
    rcases hle aid _ he with he' | rfl
    · have hbq : b ≠ q.blk := by
        rintro rfl; obtain ⟨k0, hk0⟩ := hmem.mapped aid _ base he'
        rw [(Mem.alloca_fresh hL).2.1] at hk0; cases hk0
      have hct : m'.contents = m.contents := by
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Mem.alloca_eq_ok hL; rfl
      rw [Mem.meta?_alloca hL hbq] at hk
      obtain ⟨q', j, as, hf⟩ := h.2.2 y p i aid b base k hy0 he' hk hl
      exact ⟨q', j, as, by simpa [Mem.byteAt, hct] using hf⟩
    · exact absurd hy0 (fresh_owns_no_byte hmem hprov y _)

/-! ## `MemF6` at `free` -/

/-- `free` changes only liveness, so every block keeps its address (`AddrAgreeNoArgv`'s carry). -/
theorem addrAgreeNoArgv_free {ι : PtrMap} {m m' : Mem} {fam : Fam} {p : LLVM2Lean.IR.PPtr}
    (h : AddrAgreeNoArgv ι m) (hF : m.free fam p = .ok m') : AddrAgreeNoArgv ι m' := by
  rcases Equiv.Ops.free_ok_cases hF with rfl | ⟨b0, rfl⟩
  · exact h
  · refine h.of_addr fun b k' hk' => ?_
    obtain ⟨k0, hk0, hf, -, -⟩ := Equiv.Sim.FreeSim4.meta?_setLive_freed hk'
    exact ⟨k0, hk0, (congrArg LLVM2Lean.IR.Fixed.addr hf).symm⟩

/-- **`free` keeps `MemF6`** (F6's `FreeSim4.memF3_free`): LLVM2Lean's `Mem.free` of the non-null
`q` and Vellvm's `handle_free` of the heap root `addr` whose pointers `ps` all belong to `aidF`,
mapped to `q`'s block (`freeSite_close`'s `hroot`/`hι`), with `MemInv` after. -/
theorem memF6_free {μ : MemMap} {σ σ' : VState} {m m' : Mem} {wild : Bool}
    {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop} [AdCarry Ad E New]
    (hM : MemF6 μ σ m wild Ad) (hinv : Equiv.Ops.MemInv μ σ' m')
    {addr : Z} {pr} {fam : Fam} {q : Ptr} (hqn : q ≠ Ptr.null)
    (hv : runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) σ = .raise_ret (σ', ()))
    (hr : m.free fam (.val q) = .ok m')
    (h0 : addr.toInt ≠ 0) {ps : List VPtr}
    (hl : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps)
    {aidF : N} {baseF : Z} (hι : μ.ι.blockOf aidF = some (q.blk, baseF))
    (hroot : ∀ p ∈ ps, VPtr.aid? p = some aidF) : MemF6 μ σ' m' wild Ad := by
  have hσ : σ' = Equiv.Ops.VState.freeHeap σ addr ps := by
    rw [Equiv.Ops.runMemE_free_some σ addr pr h0 ps hl] at hv; cases hv; rfl
  obtain ⟨k0, hk0, -, -, hkind0, rfl⟩ := LLVM2Lean.IR.Mem.free_eq_ok hr hqn
  have hfix : ∀ b k', (m.setLive q.blk .freed).meta? b = some k' → ∃ k, m.meta? b = some k ∧
      k.fixed = k'.fixed ∧ (k'.live = .alive → k.live = .alive) := by
    intro b k' hk'
    obtain ⟨k1, hk1, hf, -, hl1⟩ := Equiv.Sim.FreeSim4.meta?_setLive_freed hk'
    refine ⟨k1, hk1, hf.symm, fun ha => ?_⟩
    rcases hl1 with hl1 | hl1
    · rw [← hl1]; exact ha
    · rw [ha] at hl1; cases hl1
  refine ⟨hinv, ?_, ?_, lockF6_free hM.lock hv hr, Equiv.Ops.VAddrBound.free hM.vab hv hr, ?_,
    AdCarry.free hM.addr hr, ?_, hM.owned.free hr, ?_, hM.place.of_fixed hfix,
    hM.glue.step hM.inv.rel.mapped (MemMap.Le.refl μ)
      (Equiv.Whole.GlueF6NullBlk.fixedKept_setLive m q.blk .freed)
      (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2),
    hM.heap.free hr, hM.stackSz.free hr⟩
  · intro aid b base k hb hk hl'
    obtain ⟨k1, hk1, hf, hl1⟩ := Equiv.Sim.FreeSim4.meta?_setLive_freed_alive hk hl'
    have hs : k.size = k1.size := congrArg (·.size) hf
    rw [hs]; exact hM.sb aid b base k1 hb hk1 hl1
  · intro b k hk hl'
    obtain ⟨k1, hk1, hf, hl1⟩ := Equiv.Sim.FreeSim4.meta?_setLive_freed_alive hk hl'
    have hc : k.copy = k1.copy := congrArg (·.copy) hf
    rw [hc]; exact hM.nc b k1 hk1 hl1
  · intro b o' hp
    obtain ⟨k1, hk1, hs1⟩ := hM.padG b o' hp
    have := LLVM2Lean.IR.Mem.kind_setLive m q.blk .freed b
    rw [hk1] at this
    obtain ⟨k2, hk2, hkk⟩ := Option.map_eq_some_iff.1 this
    exact ⟨k2, hk2, by rw [hkk]; exact hs1⟩
  · subst hσ
    exact hM.live.freeHeap_vheap hM.inv.rel.inj hM.inv.vheap hι hl hroot
  · subst hσ; exact hM.vcover.freeHeap addr ps

/-! ## `MemF6` at `malloc` -/

/-- Vellvm's allocation ids after `argv`'s: once the counter is at least `2` (`build_main_args`
made ids `1` and `2`), the next id is not `argv`'s. -/
theorem not_argvAid_next {p : N} (h : 2 ≤ p.toNat) :
    ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance p) := by
  have := Equiv.Ops.next_provenance_toNat_gt p
  have h1 : (N.ofNat 1).toNat = 1 := rfl
  have h2 : (N.ofNat 2).toNat = 2 := rfl
  rintro (he | he) <;> rw [he] at this
  · rw [h1] at this; omega
  · rw [h2] at this; omega

/-- **`malloc` keeps `MemF6`** (F6's `MallocSim4.memF3_malloc`): Vellvm's `handle_malloc` of `n`
bytes and LLVM2Lean's `Mem.malloc` at `F6.mallocAlignL` answered with Vellvm's next address `c`
(`hc`) under `PlaceOk` (the oracle's placement, `F6.BadPlace`'s `malloc` disjunct excluded). The map
grows by Vellvm's new id, which is not `argv`'s (`hna`, `not_argvAid_next`). `PlaceOk`'s bound below
`argvLow` gives `VAddrBound`'s `2^62` bound, so there is no separate address premise. -/
theorem memF6_malloc {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} (hM : MemF6 μ σ m wild)
    (gs) (hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hok : F6.PlaceOk σ n F6.mallocAlignL c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    {σ' : VState} {v : VPtr} {q : Ptr} {m' : Mem}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] 8) σ = .raise_ret (σ', v))
    (hL : m.malloc .malloc n F6.mallocAlignL true c.toNat = .ok (q, m')) :
    ∃ (aid : N) (addr : Z), μ.ι.blockOf aid = none ∧ v = (addr, some [aid]) ∧
      q ≠ Ptr.null ∧ μ.Le (μ.extend aid q.blk addr n) ∧
      MemF6 (μ.extend aid q.blk addr n) σ' m' wild ∧
      ValRel (μ.extend aid q.blk addr n).ι Equiv.Ops.ptrT (Equiv.Ops.vptr v) (.ptr (.val q)) := by
  -- LLVM2Lean's side: block `m.blocks.size` at `c`.
  obtain ⟨m'', k, hL', hk, hka, hks, -, hkind, -, -, -⟩ := malloc_eq_vellvm hM hok hmax
  rw [hL] at hL'; injection hL' with hL'; injection hL' with hq hm; subst hq hm
  have hL16 : m.malloc .malloc n 16 true c.toNat = .ok (⟨m.blocks.size, 0, []⟩, m') := hL
  -- Vellvm's side.
  have hr0 := hr
  rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at hr0
  injection hr0 with hr0; injection hr0 with hσ hv
  subst hv
  have hA := Equiv.Ops.malloc_agree_ext μ gs σ m hM.inv.rel hM.inv.wf hM.inv.prov hpad sz x n
    c.toNat hn hpos hmax (by rw [hL16]; simp [Except.map])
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
  obtain ⟨-, hfresh, -, hother, -, -⟩ := Mem.malloc_fresh hL16 hqn
  have hs := Equiv.Ops.malloc_side hM.inv.rel hM.inv.prov hM.inv.vframes hM.inv.vheap
    hM.inv.globs sz x hr
  have hc0 : 0 ≤ c := hok.1
  have hlow := hok.2.2.2.1
  have hb : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      σ.state_memory_stack.Memory_stack_memory 8).toInt + n < 2 ^ 62 := by
    rw [← hc]; simp only [F6.argvLow] at hlow; omega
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
  refine ⟨_, _, haid, rfl, hqn, hle, ⟨⟨hrel, hpb, hs.1, hs.2.1, hM.inv.wf.malloc hL16,
    hM.inv.heapNotDead.malloc hL16, hs.2.2, hM.inv.copyStack.malloc hL16⟩,
    Equiv.Ops.LiveBound.SizeBound.malloc hmapped hM.sb haid _ n hqn hL16,
    Equiv.Ops.LiveBound.NoCopy.malloc hM.nc hL16,
    lockF6_malloc hM.lock hM.inv.rel hM.inv.prov hM.inv.wf (fun y e he => ?_) sz x 8 hr hL16,
    Equiv.Ops.VAddrBound.malloc hM.vab hmapped hr hL16 hqn haid hb, ?_, ?_, ?_,
    hM.owned.malloc hM.inv.wf.nonnull hL16, ?_, ?_, ?_, hM.heap.malloc hM.inv.wf.nonnull hL16, ?_⟩, hval⟩
  · simp only [MemMap.extend] at he
    by_cases hy : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · exact .inr hy
    · rw [ite_eq_right hy] at he; exact .inl he
  · intro b o hp
    obtain ⟨k0, hk0, hks0⟩ := hM.padG b o hp
    have hbq : b ≠ m.blocks.size := fun he => by rw [he, hfresh] at hk0; cases hk0
    exact ⟨k0, by rw [hother b hbq]; exact hk0, hks0⟩
  · refine hM.addr.extend (bn := m.blocks.size) (fun b hb k' hk' => ⟨k', (hother b hb) ▸ hk', rfl⟩)
      (fun y b base hy hbn => ?_) (fun y base k' _ hy hk' => ?_)
    · simp only [MemMap.extend] at hy
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      · rw [ite_eq_left hya] at hy; cases hy; exact absurd rfl hbn
      · rwa [ite_eq_right hya] at hy
    · simp only [MemMap.extend] at hy
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      · rw [ite_eq_left hya] at hy; cases hy
        rw [hk] at hk'; cases hk'
        rw [hka, ← hc]
        obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
        simp
      · rw [ite_eq_right hya] at hy; exact absurd hy (hbm y base)
  · subst hσ
    exact LiveAgree.allocHeap (σ := { σ with state_provenance := _ }) hM.live hmapped _ _ _
      (by rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate,
        Equiv.Bridge.Num.Z_to_N_toNat, ← hn]; exact hpos) (hfree _) hL16 hqn n
  · subst hσ
    exact VFrameCover.allocHeap (s := { σ with state_provenance := _ }) hM.vcover _
      (Equiv.Ops.frames_not_fresh hM.inv.rel hM.inv.prov hM.inv.vframes) _ _
  · exact hM.place.extend hna hbm (fun k' hk' => by rw [hk] at hk'; cases hk'; exact hks)
      hother
  · refine hM.glue.step hmapped hle (Equiv.Whole.GlueF6NullBlk.fixedKept_malloc hL16)
      (fun y b base hy0 hy => ?_)
    simp only [MemMap.extend] at hy
    by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
    · rw [ite_eq_left hya] at hy; cases hy
      exact Equiv.Whole.GlueF6NullBlk.label_malloc_new hL16 hqn
    · rw [ite_eq_right hya, hy0] at hy; cases hy
  · exact hM.stackSz.extend hbm (fun k' hk' hs => by rw [hk] at hk'; cases hk'; rw [hkind] at hs; cases hs)
      hother

end Equiv.Whole.RelF6
