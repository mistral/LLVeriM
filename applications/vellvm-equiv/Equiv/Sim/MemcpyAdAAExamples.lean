import Equiv.Sim.E2EAdCarryExamples
import Equiv.Sim.MemIntrF6Copy

/-!
# Rule 6 for the memory-intrinsic class at `AdAA`

A reached relocated `memcpy`, continuing `E2EAdCarryExamples`' run at
`Ad := AdAA R K` (`R = (· = 3)`), with `adCarry_AA` as a local instance. Allocation `3` (block 1) is
the relocated one: Vellvm puts it at `8`, LLVM2Lean at `8 + K`.

* **Instance.**
  - `store4_strict`, `memF6_4`: `store ptr p3, ptr p4` (allocation `3`'s own pointer into the plain
    block 2) through the generic `store_core6` at `AdAA`.
  - `memF6_5`: `memcpy(p3 + 16, p4, 8)` copies those 8 pointer bytes into the relocated block,
    through the generic `MemIntrF6Copy.MemF6.memcpy` at `AdAA` (`MemInv` by
    `MemInv.memcpy`, both runs closed by the kernel: `hr5`, `hL5`).
  - `ptr_run5`, `load5_strict`, `loadL5`, `loadV5`: the copied fragment reads back as a pointer on
    both sides (`load_agree_ptr` on `memF6_5.inv.rel`): LLVM2Lean's `q3`, related to Vellvm's value.
  - `reloc5`, `dst_cK`: `memF6_5.addr`'s reloc clause puts block 1 at `8 + K`, so the copied bytes
    sit at LLVM2Lean's `24 + K` (Vellvm's `24`).
* **Mutations.**
  - `not_noArgv_5`: the state after the copy fails the default `AddrAgreeNoArgv`, so the copy step
    holds there only at `AdAA` (the generic `{Ad} [AdCarry]` form).
  - `not_ptrRun6`: a `memset(p3 + 16, 0, 8)` over the copied bytes (`hr6`) leaves no pointer
    fragment at `24`, so the pointer read's premise `PtrRun` fails for every pointer.

The class wrapper at these parameters is `MemIntrF6.memIntrStep6W_AA` / `_AA_field`
(`Whole/MemIntrF6WAA`): `memIntrStep6W_rq` at `Rq6AA`, `AdAA R K`, any `Bx`. Its memcpy arm ends in
`MemF6.memcpy` at `Ad`, which this run instantiates at `AdAA` on a relocated destination.
-/

namespace Equiv.Sim.MemcpyAdAAExamples
open Equiv.Bridge Equiv.Ops Equiv.Whole.RelF6 Equiv.Whole.RelF6.AddrExceptExamples
open Equiv.Sim.E2EAdCarryExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open LLVM2Lean.IR (Mem BlockMeta Ptr)
open Vellvm.Semantics.DynamicValues (dvalue_base)
attribute [local instance] adCarry_AA IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

local instance : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main

def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer
def vP3 : dvalue := .DVALUE_Base (.DVALUE_Pointer p3)
def wQ3 : LLVM2Lean.IR.Val := .ptr (.val q3)

theorem valRel_p3 : ValRel μ2.ι ptrT vP3 wQ3 := by
  refine .ptr _ _ ?_
  have h := PtrRel.alloc (Z.ofInt 8) (N.ofNat 3) 1 (Z.ofInt 8) blockOf_3
  have h0 : BitVec.ofInt 64 ((Z.ofInt 8).toInt - (Z.ofInt 8).toInt) = 0 := by decide
  rw [h0] at h; exact h

def k2 : BlockMeta := ((m3.meta? 2).getD (Equiv.Ops.MemF3Examples.blk (.heap .malloc)))

theorem store4_strict : Equiv.Ops.MemResultRel.Strict (fun (s', _) (_, m') => MemF6 μ2 s' m' false (AdAA R K))
      (Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store ptrT (Equiv.Ops.vptr p4) vP3)) σ3)
      ((LLVM2Lean.IR.Mem.store m3 (.ptr 0) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) wQ3 8).map ((), ·)) :=
  Equiv.Sim.InstrF6Mem.store_core6 (Ad := AdAA R K) (k := k2) memF6_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  valRel_p3 (by decide +kernel)
  (fun a h => by simp [vP3, Equiv.Whole.F6.ptrLeaves] at h; subst h; unfold InRange64 p3; decide)
  (fun a h => by simp [vP3, Equiv.Whole.F6.ptrLeaves] at h; subst h; simp [p3])
  (by decide +kernel) Equiv.Sim.InstrF6StoreSerFrag.serFragFacing blockOf_4 (by decide +kernel) (by unfold ArgvAid; decide) (by decide +kernel)

def m4 : Mem := ((LLVM2Lean.IR.Mem.store m3 (.ptr 0) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) wQ3 8).toOption).getD Mem.empty

theorem hL4 : LLVM2Lean.IR.Mem.store m3 (.ptr 0) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) wQ3 8 = .ok m4 := by
  have h : (LLVM2Lean.IR.Mem.store m3 (.ptr 0) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) wQ3 8).toOption.isSome = true := by decide +kernel
  unfold m4; revert h
  cases LLVM2Lean.IR.Mem.store m3 (.ptr 0) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) wQ3 8 with
  | error e => intro h; cases h
  | ok r => intro _; rfl

def σ4 : VState := ((Equiv.Bridge.MemExamples.runMem (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store ptrT
      (Equiv.Ops.vptr p4) vP3)) σ3).map Prod.fst).getD σ0

theorem runMemE_some {X : Type} (c : Vellvm.Semantics.Interfaces.Memory.memM X) (s : VState) (d : VState) (x : X)
    (h : (Equiv.Bridge.MemExamples.runMem c s).isSome = true) :
    Equiv.Ops.runMemE c s = .raise_ret (((Equiv.Bridge.MemExamples.runMem c s).map Prod.fst).getD d,
      ((Equiv.Bridge.MemExamples.runMem c s).map Prod.snd).getD x) := by
  apply Equiv.Ops.VHeapExamples.runMemE_of_runMem
  revert h; cases Equiv.Bridge.MemExamples.runMem c s <;> simp

theorem hr4 : Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store ptrT
      (Equiv.Ops.vptr p4) vP3)) σ3 = .raise_ret (σ4, ()) :=
  runMemE_some _ _ σ0 () (by decide +kernel)

theorem memF6_4 : MemF6 μ2 σ4 m4 false (AdAA R K) := by
  have h := store4_strict
  rw [hL4, hr4] at h
  cases h with | val a _ hM => exact hM

/-! ## memcpy(p3 + 16, p4, 8): the stored pointer copied into the relocated block -/

def i1z : Vellvm.Numeric.Integers.bit_int 1 := Vellvm.Numeric.Integers.repr 1 (Z.ofInt 0)
def cpyArgs : List dvalue_base :=
  [.DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3]), .DVALUE_Pointer (Z.ofInt 32, some [N.ofNat 4]),
    .DVALUE_I 64 (bi 8), .DVALUE_I 1 i1z]

def dstL : Ptr := Equiv.Ops.blockPtr 1 (Z.ofInt 24) (Z.ofInt 8)
def srcL : Ptr := Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32)

def m5 : Mem := ((Mem.memcpy m4 (.val dstL) (.val srcL) 8).toOption).getD Mem.empty

theorem hL5 : Mem.memcpy m4 (.val dstL) (.val srcL) 8 = .ok m5 := by
  have h : (Mem.memcpy m4 (.val dstL) (.val srcL) 8).toOption.isSome = true := by decide +kernel
  unfold m5; revert h
  cases Mem.memcpy m4 (.val dstL) (.val srcL) 8 with
  | error e => intro h; cases h
  | ok r => intro _; rfl

def σ5 : VState := ((Equiv.Bridge.MemExamples.runMem (handle_memcpy cpyArgs) σ4).map Prod.fst).getD σ0

theorem hr5 : Equiv.Ops.runMemE (handle_memcpy cpyArgs) σ4 = .raise_ret (σ5, ()) :=
  runMemE_some _ _ σ0 () (by decide +kernel)

theorem padOf2 : μ2.PadOf [] := fun _ _ h => by cases h

theorem memInv_5 : MemInv μ2 σ5 m5 := by
  have h := MemInv.memcpy μ2 [] σ4 m4 memF6_4.inv padOf2 (Z.ofInt 24) (N.ofNat 3) 1 (Z.ofInt 8) blockOf_3
    (by decide) (by decide) (Z.ofInt 32) (N.ofNat 4) 2 (Z.ofInt 32) blockOf_4 (by decide) (by decide)
    64 (bi 8) 1 i1z 8 (by decide +kernel)
    (fun _ => Equiv.Ops.LoadExamples.accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))
    (fun _ => Equiv.Ops.LoadExamples.accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))
    (fun _ _ => rfl)
  have e : (Mem.memcpy m4 (.val (Equiv.Ops.blockPtr 1 (Z.ofInt 24) (Z.ofInt 8)))
      (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) 8) = .ok m5 := hL5
  have e2 : runMemE (handle_memcpy [.DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3]),
      .DVALUE_Pointer (Z.ofInt 32, some [N.ofNat 4]), .DVALUE_I 64 (bi 8), .DVALUE_I 1 i1z]) σ4 =
      .raise_ret (σ5, ()) := hr5
  rw [e, e2] at h
  cases h with | val a _ hI => exact hI

/-- **Instance, the copy**: `MemF6.memcpy` (the generic pass row) at `AdAA R K`. -/
theorem memF6_5 : MemF6 μ2 σ5 m5 false (AdAA R K) :=
  Equiv.Sim.MemIntrF6Copy.MemF6.memcpy memF6_4 memInv_5 (Z.ofInt 24) (N.ofNat 3) 1 (Z.ofInt 8) blockOf_3
    (by decide) (by decide) (Z.ofInt 32) (N.ofNat 4) 2 (Z.ofInt 32) blockOf_4 (by decide) (by decide)
    64 (bi 8) 1 i1z 8 (by decide +kernel) hr5 (fun _ ks hk => by
      have : (m4.meta? 2).map (·.live) = some .alive := by decide +kernel
      rw [hk] at this; simp at this; rw [this]; decide) hL5

/-! ## Read-back of the copied pointer, from the relocated block -/

/-- Whether Vellvm's byte at `a` is the `j`-th fragment of `(8, [3])`. -/
def isP3At (vm : @Vellvm.Semantics.Implementations.Memory.memory Vellvm.Semantics.Implementations.ParamsV.ParamsV)
    (a : Int) (j : Nat) : Bool :=
  match read_byte_raw_mem vm (Z.ofInt a) with
  | some (b, _) => Equiv.Ops.LoadExamples.isPtrByte 8 3 j b
  | none => false

theorem isP3At_sound {vm} {a : Int} {j : Nat} (h : isP3At vm a j = true) :
    ∃ o, read_byte_raw_mem vm (Z.ofInt a) = some (.BYTE_Pointer p3 (N.ofNat j), o) := by
  unfold isP3At at h
  split at h
  · rename_i b o hb
    exact ⟨o, by rw [hb, Equiv.Ops.LoadExamples.isPtrByte_eq h]; rfl⟩
  · cases h

theorem ptr_run5 : PtrRun (memV σ5) (Z.ofInt 24) p3 := by
  have h : (List.range 8).all (fun j => isP3At (memV σ5) (24 + j) j) = true := by decide +kernel
  intro j hj
  exact isP3At_sound (List.all_eq_true.1 h j (List.mem_range.2 hj))

/-- `load ptr` at `(24, [3])`: Vellvm and LLVM2Lean (block 1, offset 16) agree. -/
theorem load5_strict : Equiv.Ops.MemResultRel.Strict
      (fun (s', v) (w, m') => s' = σ5 ∧ m' = m5 ∧ ValRel μ2.ι ptrT v w)
      (Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Load ptrT
        (Equiv.Ops.vptr (Z.ofInt 24, some [N.ofNat 3])))) σ5)
      ((LLVM2Lean.IR.Mem.loadU m5 (.ptr 0) (.val dstL) 8).map (·, m5)) :=
  load_agree_ptr μ2 σ5 m5 memF6_5.inv.rel (by decide +kernel) (by unfold StoreSizeAgree; decide +kernel)
    (Z.ofInt 24) (N.ofNat 3) 1 (Z.ofInt 8) blockOf_3 (by decide +kernel) 8
    (Equiv.Ops.LoadExamples.accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    p3 ptr_run5 (by decide +kernel)

/-- LLVM2Lean reads back block 1's own pointer `q3` from block 1 at offset 16. -/
theorem loadL5 : LLVM2Lean.IR.Mem.loadU m5 (.ptr 0) (.val dstL) 8 = .ok (.ptr (.val q3)) := by
  decide +kernel

/-- Vellvm reads back a value related to `q3` (by `load5_strict` at `loadL5`). -/
theorem loadV5 : ∃ v, Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Load ptrT
      (Equiv.Ops.vptr (Z.ofInt 24, some [N.ofNat 3])))) σ5 = .raise_ret (σ5, v) ∧
      ValRel μ2.ι ptrT v (.ptr (.val q3)) := by
  have h := load5_strict; rw [loadL5] at h
  obtain ⟨⟨s', v⟩, hr, hs, -, hv⟩ := Equiv.Ops.LoadExamples.strict_val h
  subst hs; exact ⟨v, hr, hv⟩

/-- The destination is the relocated block: `MemF6.addr`'s reloc clause at `memF6_5` puts block 1
at `8 + K`, so the copied fragment sits at LLVM2Lean's address `24 + K`, Vellvm's `24`. -/
theorem reloc5 : ∀ k, m5.meta? 1 = some k → k.addr = BitVec.ofInt 64 ((Z.ofInt 8).toInt + K) :=
  fun _ hk => memF6_5.addr.reloc (aid := N.ofNat 3) rfl (by decide +kernel) hk

theorem dst_cK : (m5.meta? 1).map (fun k => k.addr + BitVec.ofNat 64 dstL.off.toNat) =
    some (BitVec.ofInt 64 (24 + K)) := by decide +kernel

/-! ## Mutations -/

/-- **Mutation, default `Ad`**: the state after the copy fails `AddrAgreeNoArgv`, so `memF6_5` and
the copy step exist only at `AdAA`. -/
theorem not_noArgv_5 : ¬ AddrAgreeNoArgv μ2.ι m5 := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 8) _ (by unfold ArgvAid; decide) blockOf_3 rfl
  revert this; decide +kernel

/-- `memset(p3 + 16, 0, 8)` over the copied pointer's bytes. -/
def setArgs : List dvalue_base :=
  [.DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3]), .DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Z.ofInt 0)),
    .DVALUE_I 64 (bi 8), .DVALUE_I 1 i1z]

def σ6 : VState := ((Equiv.Bridge.MemExamples.runMem (handle_memset setArgs) σ5).map Prod.fst).getD σ0

theorem hr6 : Equiv.Ops.runMemE (handle_memset setArgs) σ5 = .raise_ret (σ6, ()) :=
  runMemE_some _ _ σ0 () (by decide +kernel)

/-- **Mutation, ptr-read**: after the `memset` over the copied bytes, Vellvm's byte at `24` is no
longer a pointer fragment, so `PtrRun` (and with it `load_agree_ptr`'s premise) fails for every
pointer. -/
theorem not_ptrRun6 : ∀ p, ¬ PtrRun (memV σ6) (Z.ofInt 24) p := fun p h => by
  obtain ⟨o, ho⟩ := h 0 (by decide)
  have : (match read_byte_raw_mem (memV σ6) (Z.ofInt 24) with
      | some (.BYTE_Pointer _ _, _) => true | _ => false) = false := by decide +kernel
  rw [show (Z.ofInt ((Z.ofInt 24).toInt + ((0 : Nat) : Int))) = Z.ofInt 24 from rfl] at ho
  rw [ho] at this; cases this

end Equiv.Sim.MemcpyAdAAExamples
