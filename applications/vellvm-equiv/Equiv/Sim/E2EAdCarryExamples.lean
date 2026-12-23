import Equiv.Whole.HeapF6Reloc
import Equiv.Sim.PassAdCarryExamples
import Equiv.Sim.InstrF6StoreSerFrag
import Equiv.Sim.InstrF6Mem
import Equiv.Ops.VHeapExamples
import Equiv.Ops.MemInvVOnlyExamples
import Equiv.Ops.MemLoadExamples

/-!
# Rule 6 end to end over the `AdCarry`-generic layer at `AdAA`

One run, every step at the relocation route's `Ad := AdAA R K` (`R = (· = 3)`,
`K = 2^46 + 2^34 + 8`, `RelF6AddrExceptExamples`), with `adCarry_AA` as a local instance:

1. **Start** (`memF6_σ0`): F6's empty start at `AdAA` (`CarryExamples.memF6AA_empty`), with
   Vellvm's provenance counter at `2`.
2. **Relocated malloc** (`memF6_1`): `malloc(24)` through `Reloc.memF6_malloc_at` (the
   `AdCarry`-generic malloc core). Vellvm puts allocation `3` at `8`
   (`8 mod 16 = 8`, `hr1`); LLVM2Lean's answer is `8 + K` (`hL1`, `m1_addr`), so the new block is in
   the exemption `R` and `New`'s `R` branch is used. Its `NewR` conjunct (the placement regions of
   `AdAA`'s `RegionsR`) is checked on the concrete block: `8 + K` with `24` bytes lies in the
   relocated band `[argvLow + 2^34, 2^47]`.
3. **Plain malloc** (`memF6_2`): `malloc(8)`, allocation `4` at `32` on both sides (`hr2`, `hL2`),
   `New`'s non-`R` branch; its `NewR` conjunct is the low region (`32 + 8 ≤ argvLow`).
4. **Store** (`store_strict`, `memF6_3`): `store i64 42` to allocation `3` at `8` through
   `InstrF6Mem.store_core6` at `Ad := AdAA R K` (the generic pass).
5. **Load back** (`load_strict`, `loadL`, `loadV`): Vellvm's `load i64` at `8` returns a value
   related to LLVM2Lean's `42`, read from block `1` at `8 + K` (`addr_c_cK`, `reloc3`: `MemF6.addr`
   at `AdAA` pins that address through `AdAA`'s reloc clause).
6. **ptrtoint of the non-relocated block** (`ptrtoint4`, `ptrtoint4_ok`): `NotExemptVal (ArgvAid ∨ R)`
   holds of allocation `4`'s pointer (`notExempt_p4`), `addrAt_of_except` reads its address through
   `AdCarry.read memF6_3.addr`, and `ptrtoint_agree` gives the related `32`.

Mutations, at the same state:
* `not_notExempt_p3`: allocation `3`'s pointer is `NotArgvVal` but not `NotExemptVal (ArgvAid ∨ R)`;
* `not_addrAt_p3`: the address agreement at it is false (block `1` is at `8 + K`, Vellvm's `8`);
* `ptrtoint3_mut`: the pointers are related, yet `ptrtoint_agree`'s conclusion is false there
  (Vellvm `8`, LLVM2Lean `8 + K`, `ptrtoint3_run`), so the reader cannot be proved without
  `NotExemptVal`;
* `not_noArgv_3`: the default `Ad` (`AddrAgreeNoArgv`) fails at the state, so `memF6_3` exists only
  at `AdAA`.

Not here: the whole-step readers `ptrtoint_step6` (needs `EnvRel`/`Orc`
plumbing; the run uses `ptrtoint_agree`, which it wraps) and `load_core6` (default `Ad` only; the
`AdCarry` form `load_core6_except` is in `RelF6AddrExceptSites`). The load uses `load_agree_scalar`
on `memF6_3.inv.rel`.
-/

namespace Equiv.Sim.E2EAdCarryExamples
open Equiv.Bridge Equiv.Ops Equiv.Whole.RelF6 Equiv.Whole.RelF6.AddrExceptExamples
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open LLVM2Lean.IR (Mem BlockMeta)
open Equiv.Whole.RelF6.Reloc
attribute [local instance] adCarry_AA IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

def σ0 : VState := { state_memory_stack := initial_state.state_memory_stack, state_provenance := N.ofNat 2 }
def pad0 : LLVM2Lean.IR.BlockId → Nat → Bool := fun _ _ => false

theorem memF6_σ0 : MemF6 (MemMap.empty pad0) σ0 Mem.empty false (AdAA R K) :=
  have h := Equiv.Whole.RelF6.CarryExamples.memF6AA_empty pad0 (fun _ _ => rfl)
  { h with inv := h.inv.bump_prov _ (by decide), vab := ⟨h.vab.base, h.vab.zero⟩, lock := h.lock, live := h.live, vcover := h.vcover }


def bi (n : Int) : Vellvm.Numeric.Integers.bit_int 64 := Vellvm.Numeric.Integers.repr 64 (Z.ofInt n)

def xL1 : Nat := (8 + K).toNat
def m1 : Mem := ((Mem.empty.malloc .malloc 24 16 true xL1).toOption.map (·.2)).getD Mem.empty

theorem hL1 : Mem.empty.malloc .malloc 24 16 true xL1 = .ok (⟨Mem.empty.blocks.size, 0, []⟩, m1) := by
  have h : (match Mem.empty.malloc .malloc 24 16 true xL1 with
    | .ok (p, _) => decide (p = ⟨1, 0, []⟩) | .error _ => false) = true := by decide +kernel
  unfold m1; revert h
  cases Mem.empty.malloc .malloc 24 16 true xL1 with
  | error e => intro h; cases h
  | ok r => intro h; obtain ⟨p, m⟩ := r; simp at h; subst h; rfl

theorem m1_addr : (m1.meta? 1).map (·.addr) = some (BitVec.ofInt 64 (8 + K)) := by decide +kernel

theorem m1_size : (m1.meta? 1).map (·.size) = some 24 := by decide +kernel

theorem hc1 : (8 : Int) = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ0.state_memory_stack.Memory_stack_memory 8).toInt := by
  simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem hc1' : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ0.state_memory_stack.Memory_stack_memory 8 = Z.ofInt 8 := by
  rw [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

def σ1 : VState := Equiv.Bridge.VState.allocHeap { σ0 with state_provenance := N.ofNat 3 } (N.ofNat 3) (Z.ofInt 8)
  (generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned 64 (bi 24))))

theorem hr1 : runMemE (handle_malloc [.DVALUE_I 64 (bi 24)] 8) σ0 = .raise_ret (σ1, (Z.ofInt 8, some [N.ofNat 3])) := by
  rw [handle_malloc_I, runMemE_malloc_bytes, hc1']
  rfl

theorem hnp3 : Vellvm.Semantics.Interfaces.Provenance.next_provenance σ0.state_provenance = N.ofNat 3 := rfl

def μ1 : MemMap := (MemMap.empty pad0).extend (N.ofNat 3) 1 (Z.ofInt 8) 24

theorem memF6_1 : MemF6 μ1 σ1 m1 false (AdAA R K) := by
  obtain ⟨aid, addr, haid, -, hv, -, hM, -⟩ := memF6_malloc_at memF6_σ0 [] (fun _ _ h => nomatch h) 64 (bi 24) 24
    (by decide +kernel) (by decide) (by decide) hc1 (by decide +kernel) (by rw [hnp3]; unfold ArgvAid; decide)
    hr1 hL1 (fun base k' hb hk => by
      rw [hnp3]
      have h1 : Mem.empty.blocks.size = 1 := by decide
      rw [h1] at hk
      have := m1_addr; rw [hk] at this; simp only [Option.map_some, Option.some.injEq] at this
      have hs := m1_size; rw [hk] at hs; simp only [Option.map_some, Option.some.injEq] at hs
      refine ⟨fun h => absurd (.inr rfl) h, fun _ => by rw [this, hb], fun _ hR => absurd rfl hR,
        fun h => absurd h not_argv3, fun _ => ?_⟩
      rw [this, hs]; decide +kernel)
  rw [hnp3] at haid; subst haid
  simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, -⟩ := hv
  exact hM

def m2 : Mem := ((m1.malloc .malloc 8 16 true 32).toOption.map (·.2)).getD Mem.empty

theorem hL2 : m1.malloc .malloc 8 16 true 32 = .ok (⟨m1.blocks.size, 0, []⟩, m2) := by
  have h : (match m1.malloc .malloc 8 16 true 32 with
    | .ok (p, _) => decide (p = ⟨2, 0, []⟩) | .error _ => false) = true := by decide +kernel
  have h2 : m1.blocks.size = 2 := by decide +kernel
  rw [h2]; unfold m2; revert h
  cases m1.malloc .malloc 8 16 true 32 with
  | error e => intro h; cases h
  | ok r => intro h; obtain ⟨p, m⟩ := r; simp at h; subst h; rfl

theorem m2_addr : (m2.meta? 2).map (·.addr) = some (BitVec.ofInt 64 32) := by decide +kernel

theorem m2_size : (m2.meta? 2).map (·.size) = some 8 := by decide +kernel

theorem hc2' : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ1.state_memory_stack.Memory_stack_memory 8 = Z.ofInt 32 := by
  rw [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem hc2 : (32 : Int) = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ1.state_memory_stack.Memory_stack_memory 8).toInt := by rw [hc2']; rfl

def σ2 : VState := Equiv.Bridge.VState.allocHeap { σ1 with state_provenance := N.ofNat 4 } (N.ofNat 4) (Z.ofInt 32)
  (generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned 64 (bi 8))))

theorem hr2 : runMemE (handle_malloc [.DVALUE_I 64 (bi 8)] 8) σ1 = .raise_ret (σ2, (Z.ofInt 32, some [N.ofNat 4])) := by
  rw [handle_malloc_I, runMemE_malloc_bytes, hc2']
  rfl

theorem hnp4 : Vellvm.Semantics.Interfaces.Provenance.next_provenance σ1.state_provenance = N.ofNat 4 := rfl

def μ2 : MemMap := μ1.extend (N.ofNat 4) 2 (Z.ofInt 32) 8

theorem memF6_2 : MemF6 μ2 σ2 m2 false (AdAA R K) := by
  obtain ⟨aid, addr, haid, -, hv, -, hM, -⟩ := memF6_malloc_at memF6_1 [] (fun _ _ h => nomatch h) 64 (bi 8) 8
    (by decide +kernel) (by decide) (by decide) hc2 (by decide +kernel) (by rw [hnp4]; unfold ArgvAid; decide)
    hr2 hL2 (fun base k' hb hk => by
      rw [hnp4]
      have hR4 : ¬ R (N.ofNat 4) := by unfold R; decide
      have hA4 : ¬ ArgvAid (N.ofNat 4) := by unfold ArgvAid; decide
      have h1 : m1.blocks.size = 2 := by decide +kernel
      rw [h1] at hk
      have := m2_addr; rw [hk] at this; simp only [Option.map_some, Option.some.injEq] at this
      have hs := m2_size; rw [hk] at hs; simp only [Option.map_some, Option.some.injEq] at hs
      refine ⟨fun _ => by rw [this, hb], fun h => absurd h hR4, fun _ _ => ?_,
        fun h => absurd h hA4, fun h => absurd h hR4⟩
      rw [this, hs]; decide +kernel)
  rw [hnp4] at haid; subst haid
  simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, -⟩ := hv
  have h1 : m1.blocks.size = 2 := by decide +kernel
  rw [h1] at hM
  exact hM

def i64T : Vellvm.Syntax.DynamicTypes.dtyp := .DTYPE_Base (.DTYPE_I 64)
def v42 : Vellvm.Semantics.DynamicValues.dvalue := .DVALUE_Base (.DVALUE_I 64 (bi 42))
def w42 : LLVM2Lean.IR.Val := .int 64 (.val (Equiv.Bridge.Int.toBV 64 (bi 42)))

local instance : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main

def k1 : BlockMeta := ((m2.meta? 1).getD (Equiv.Ops.MemF3Examples.blk (.heap .malloc)))

theorem store_strict : Equiv.Ops.MemResultRel.Strict (fun (s', _) (_, m') => MemF6 μ2 s' m' false (AdAA R K))
      (Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store i64T (Equiv.Ops.vptr (Z.ofInt 8, some [N.ofNat 3])) v42)) σ2)
      ((LLVM2Lean.IR.Mem.store m2 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) w42 8).map ((), ·)) :=
  Equiv.Sim.InstrF6Mem.store_core6 (Ad := AdAA R K) (k := k1) memF6_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (.int 64 (bi 42)) (by decide +kernel) (fun a h => by simp [v42, Equiv.Whole.F6.ptrLeaves] at h) (fun a h => by simp [v42, Equiv.Whole.F6.ptrLeaves] at h)
  (by decide +kernel) Equiv.Sim.InstrF6StoreSerFrag.serFragFacing (by decide +kernel) (by decide +kernel) (by unfold ArgvAid; decide) (by decide +kernel)

def m3 : Mem := ((LLVM2Lean.IR.Mem.store m2 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) w42 8).toOption).getD Mem.empty

theorem hL3 : LLVM2Lean.IR.Mem.store m2 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) w42 8 = .ok m3 := by
  have h : (LLVM2Lean.IR.Mem.store m2 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) w42 8).toOption.isSome = true := by decide +kernel
  unfold m3; revert h
  cases LLVM2Lean.IR.Mem.store m2 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) w42 8 with
  | error e => intro h; cases h
  | ok r => intro _; rfl

def σ3 : VState := ((Equiv.Bridge.MemExamples.runMem (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store i64T
      (Equiv.Ops.vptr (Z.ofInt 8, some [N.ofNat 3])) v42)) σ2).map Prod.fst).getD σ0

theorem hr3 : Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store i64T
      (Equiv.Ops.vptr (Z.ofInt 8, some [N.ofNat 3])) v42)) σ2 = .raise_ret (σ3, ()) := by
  have h := Equiv.Ops.MemInvVOnlyExamples.eq_some_getD (σ0, ())
    (o := Equiv.Bridge.MemExamples.runMem (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store i64T
      (Equiv.Ops.vptr (Z.ofInt 8, some [N.ofNat 3])) v42)) σ2) (by decide +kernel)
  have e : ∀ o : Option (VState × Unit), o.getD (σ0, ()) = ((o.map Prod.fst).getD σ0, ()) := by
    intro o; cases o <;> rfl
  rw [e] at h
  exact Equiv.Ops.VHeapExamples.runMemE_of_runMem _ _ h

theorem memF6_3 : MemF6 μ2 σ3 m3 false (AdAA R K) := by
  have h := store_strict
  rw [hL3] at h
  rw [hr3] at h
  cases h with | val a _ hM => exact hM

theorem loadL : LLVM2Lean.IR.Mem.loadU m3 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) 8 = .ok w42 := by
  decide +kernel

/-- `load_agree_scalar` at `memF6_3`'s `MemRel`: Vellvm's `load i64` at `(8, [3])`. -/
theorem load_strict : Equiv.Ops.MemResultRel.Strict
      (fun (s', v) (w, m') => s' = σ3 ∧ m' = m3 ∧ ValRel μ2.ι i64T v w)
      (Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Load i64T
        (Equiv.Ops.vptr (Z.ofInt 8, some [N.ofNat 3])))) σ3)
      ((LLVM2Lean.IR.Mem.loadU m3 (.int 64) (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))) 8).map (·, m3)) :=
  load_agree_scalar μ2 σ3 m3 memF6_3.inv.rel (.DTYPE_I 64) (.int 64)
    (.int _) (.inl ⟨_, rfl, by decide⟩) (by decide) (by unfold StoreSizeAgree; decide +kernel)
    (by decide) (Z.ofInt 8) (N.ofNat 3) 1 (Z.ofInt 8) (by decide +kernel) (by decide +kernel) 8
    (Equiv.Ops.LoadExamples.accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (Equiv.Ops.LoadExamples.noFrag_of _ (by decide +kernel))

/-- Vellvm reads back a value related to `42`. -/
theorem loadV : ∃ v, Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Load i64T
        (Equiv.Ops.vptr (Z.ofInt 8, some [N.ofNat 3])))) σ3 = .raise_ret (σ3, v) ∧ ValRel μ2.ι i64T v w42 := by
  have h := load_strict; rw [loadL] at h
  obtain ⟨⟨s', v⟩, hr, hs, -, hv⟩ := Equiv.Ops.LoadExamples.strict_val h
  subst hs; exact ⟨v, hr, hv⟩

theorem reloc3 : ∀ k, m3.meta? 1 = some k → k.addr = BitVec.ofInt 64 ((Z.ofInt 8).toInt + K) :=
  fun _ hk => memF6_3.addr.reloc (aid := N.ofNat 3) rfl (by decide +kernel) hk

theorem addr_c_cK : (m3.meta? 1).map (·.addr) = some (BitVec.ofInt 64 (8 + K)) := by decide +kernel

section PT
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.LLVMAst (Ptrtoint)
open LLVM2Lean.IR (St CastFlags castVal M Val Ptr)
open FVM (Orc)
open Equiv.Ops.PtrIntAgree (OkOrNoClaim AddrAgreeAt)
open Equiv.Sim.InstrF6Ptr (NotArgvVal NotExemptVal)

def s3 : St := { mem := m3 }
def p4 : VPtr := (Z.ofInt 32, some [N.ofNat 4])
def p3 : VPtr := (Z.ofInt 8, some [N.ofNat 3])
def q4 : Ptr := ⟨2, 0, []⟩
def q3 : Ptr := ⟨1, 0, []⟩

theorem nullBlk_s3 : LLVM2Lean.IR.NullBlk s3.mem := ⟨_, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem blockOf_4 : μ2.ι.blockOf (N.ofNat 4) = some (2, Z.ofInt 32) := by decide +kernel
theorem blockOf_3 : μ2.ι.blockOf (N.ofNat 3) = some (1, Z.ofInt 8) := by decide +kernel

theorem valRel_p4 : ValRel μ2.ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer p4)) (.ptr (.val q4)) := by
  have h := PtrRel.alloc (Z.ofInt 32) (N.ofNat 4) 2 (Z.ofInt 32) blockOf_4
  exact .ptr _ _ h

theorem notExempt_p4 : Equiv.Sim.InstrF6Ptr.NotExemptVal (fun a => ArgvAid a ∨ R a) (DVALUE_Base (DVALUE_Pointer p4)) := by
  intro p aid hv hp
  cases hv; cases hp
  unfold ArgvAid R; decide

theorem ptrtoint4 (o : Orc) (fl : CastFlags) :
    ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer p4)) (DTYPE_Base (DTYPE_I 64)) = pure vres ∧
      ∃ x s', (castVal .ptrtoint fl .ptr (.int (64 : positive).toNat) (.ptr (.val q4)) : M Val).run o s3 =
          .ret [] (x, s') ∧ OkOrNoClaim μ2.ι (DTYPE_Base (DTYPE_I 64)) vres x ∧
        (s' = s3 ∨ ∃ q, LLVM2Lean.IR.PPtr.val q4 = .val q ∧ s' = s3.expose q) :=
  Equiv.Ops.PtrIntAgree.ptrtoint_agree 64 fl o s3
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (AdCarry.read memF6_3.addr) notExempt_p4)
    nullBlk_s3 memF6_3.inv.rel.mapped valRel_p4 (.inl (by decide))

/-- LLVM2Lean's `ptrtoint` of block 2 reads `32`, Vellvm's address of allocation `4`. -/
theorem ptrtoint4_ok (o : Orc) (fl : CastFlags) :
    (castVal .ptrtoint fl .ptr (.int 64) (.ptr (.val q4)) : M Val).run o s3 =
      .ret [] (.ok (.int 64 (.val 32)), s3.expose q4) := by
  rw [Equiv.Ops.PtrIntAgree.castVal_ptrtoint_val_run]; rfl

/-- **Mutation, premise**: allocation `3`'s pointer is not `argv` but is exempt at `AdAA`. -/
theorem not_notExempt_p3 : NotArgvVal (DVALUE_Base (DVALUE_Pointer p3)) ∧
    ¬ Equiv.Sim.InstrF6Ptr.NotExemptVal (fun a => ArgvAid a ∨ R a) (DVALUE_Base (DVALUE_Pointer p3)) := by
  refine ⟨fun p aid hv hp => ?_, fun h => h _ (N.ofNat 3) rfl rfl (.inr rfl)⟩
  cases hv; cases hp; unfold ArgvAid; decide

/-- **Mutation, read**: the address agreement fails at allocation `3`'s pointer (block 1 is at
`8 + K`, Vellvm's allocation at `8`). -/
theorem not_addrAt_p3 : ¬ AddrAgreeAt μ2.ι m3 p3 := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 8) _ rfl blockOf_3 rfl
  revert this; decide +kernel

/-- **Mutation, default `Ad`**: the same state fails `MemF6.addr` at the default
(`AddrAgreeNoArgv`), so `memF6_3` holds only at `AdAA`. -/
theorem not_noArgv_3 : ¬ AddrAgreeNoArgv μ2.ι m3 := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 8) _ (by unfold ArgvAid; decide) blockOf_3 rfl
  revert this; decide +kernel

/-- **Mutation, conclusion**: LLVM2Lean's `ptrtoint` of block 1 reads `8 + K`. -/
theorem ptrtoint3_run (o : Orc) (fl : CastFlags) :
    (castVal .ptrtoint fl .ptr (.int 64) (.ptr (.val q3)) : M Val).run o s3 =
      .ret [] (.ok (.int 64 (.val (BitVec.ofInt 64 (8 + K)))), s3.expose q3) := by
  rw [Equiv.Ops.PtrIntAgree.castVal_ptrtoint_val_run]; rfl

/-- ... while Vellvm's reads `8`: `ptrtoint_agree`'s conclusion is false at allocation `3`. -/
theorem ptrtoint3_mut (o : Orc) (fl : CastFlags) :
    ValRel μ2.ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer p3)) (.ptr (.val q3)) ∧
    ¬ ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer p3))
        (DTYPE_Base (DTYPE_I 64)) = pure vres ∧
      ∃ x s', (castVal .ptrtoint fl .ptr (.int (64 : positive).toNat) (.ptr (.val q3)) : M Val).run o s3 =
          .ret [] (x, s') ∧ OkOrNoClaim μ2.ι (DTYPE_Base (DTYPE_I 64)) vres x := by
  refine ⟨.ptr _ _ (by
    have h := PtrRel.alloc (Z.ofInt 8) (N.ofNat 3) 1 (Z.ofInt 8) blockOf_3
    have h0 : BitVec.ofInt 64 ((Z.ofInt 8).toInt - (Z.ofInt 8).toInt) = 0 := by decide
    rw [h0] at h; exact h), ?_⟩
  rintro ⟨vres, hc, x, s', hr, hok⟩
  rw [Equiv.Ops.PtrIntAgree.conv_ptrtoint] at hc
  cases hc
  have hr' := (ptrtoint3_run o fl).symm.trans hr
  cases hr'
  simp only [OkOrNoClaim] at hok
  revert hok; decide +kernel

end PT

end Equiv.Sim.E2EAdCarryExamples
