import Equiv.Ops.MemInvVOnly
import Equiv.Ops.MemInvExamples
import Equiv.Ops.MemInvInit

/-!
# `@main`'s varargs block on a real state

From `gep2.ll`'s state `sPre`/`mPre` (`MemInvExamples.pre_memInv`), a call of `define i32 @main()`
in Vellvm pushes a frame, allocates the varargs block `<{i32, ptr}>` (`Sim/VVarargs.mainVaT`) and
stores `(argc, argv)` into it (`va_ok`). LLVM2Lean only pushes a frame.

* `vaRun` / `stRun`: the two Vellvm runs succeed (kernel).
* `main_varargs_inv`: `MemInv.main_varargs` applies with every hypothesis discharged, so `MemInv`
  holds after the three events against `mPre.pushFrame`, at an extension of `μPre`.
* `va_fresh`: the block is allocation 5, which `μPre` does not map; its 12 bytes are in memory.

Mutation (`no_vo_fails`): the same states are **not** related by `μPre` itself (whose `vo` is
empty; `memRel?` checks the `vo`-free relation). The varargs bytes and the frame's pointers have
no LLVM2Lean counterpart, so the ghost set is needed.
-/

namespace Equiv.Ops.MemInvVOnlyExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.MemAllocaExamples
  Equiv.Ops.MemInvExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.LLVMEvents (Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Interfaces.Memory (memM Mret Moom Mub Merr Mget Mput Mchoose Cnext_key
  Cfresh_prov Cexposed_prov)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `Sim/VVarargs.mainVaT`: Vellvm's varargs block for `@main`, `<{i32, ptr}>`. -/
def mainVaT : dtyp := .DTYPE_Struct true [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base .DTYPE_Pointer]

/-- `(argc, argv)` = `(1, argv)`, with `argv` at address 8 of allocation 2 (any pointer will do;
`VMain.mainArgs`). -/
def vaArgs : dvalue := .DVALUE_Struct true
  [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt 1))),
   .DVALUE_Base (.DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 2]))]

/-- `runMem` (the kernel-reducible run of `MemExamples`) agrees with `runMemE` on success. -/
theorem runMemE_of_runMem {X : Type} (m : memM X) (s : VState) {r : VState × X}
    (h : runMem m s = some r) : runMemE m s = .raise_ret r := by
  induction m generalizing s with
  | Mret x => simp only [runMem] at h; cases h; rfl
  | Moom e => simp [runMem] at h
  | Mub e => simp [runMem] at h
  | Merr e => simp [runMem] at h
  | Mget k ih => exact ih _ _ h
  | Mput s' k ih => exact ih _ _ h
  | Mchoose c k ih =>
    cases c with
    | Cnext_key _ _ => simp only [runMem, nextKey_eq] at h; exact ih _ _ h
    | Cexposed_prov => exact ih _ _ h
    | Cfresh_prov => exact ih _ _ h

theorem eq_some_getD {α} (d : α) {o : Option α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

/-- Vellvm's `alloca <{i32, ptr}>` after `@main`'s push. -/
def vaR : Option (VState × dvalue) := runMem (handle_memoryM (Alloca mainVaT (N.ofNat 1) none)) sPre.push
def s1 : VState := (vaR.getD (sPre, iv 0)).1
def va : dvalue := (vaR.getD (sPre, iv 0)).2

theorem vaRun : runMemE (handle_memoryM (Alloca mainVaT (N.ofNat 1) none)) sPre.push =
    .raise_ret (s1, va) := runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

/-- Vellvm's store of `(argc, argv)` into the block. -/
def stR : Option (VState × Unit) := runMem (handle_memoryM (Store mainVaT va vaArgs)) s1
def s2 : VState := (stR.getD (sPre, ())).1

theorem stRun : runMemE (handle_memoryM (Store mainVaT va vaArgs)) s1 = .raise_ret (s2, ()) :=
  runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

/-- **The instance**: `MemInv.main_varargs` on the real runs. -/
theorem main_varargs_inv : ∃ μ', μPre.Le μ' ∧ MemInv μ' s2 mPre.pushFrame :=
  pre_memInv.main_varargs mainVaT (N.ofNat 1) none (by decide +kernel) vaRun vaArgs stRun

/-- The block is allocation 5 (`sPre`'s counter is 4), which `μPre` does not map, and after the
store it holds 12 bytes (`<{i32, ptr}>`, packed). -/
example : s1.state_provenance.toNat = 5 := by decide +kernel

theorem va_fresh : μPre.ι.blockOf (N.ofNat 5) = none := by decide +kernel

example : ((Vellvm.Utils.IntMaps.IM.elements (memV s2)).filter
    (fun x => x.2.2 == some (N.ofNat 5))).length = 12 := by decide +kernel

/-- **Mutation**: without the ghost set (`μPre`, `vo` empty) the states are not related. -/
theorem no_vo_fails : memRel? preTab gep2Size [] gep2Gs s2 mPre.pushFrame = false := by
  decide +kernel

/-- …while before the varargs allocation (push only) they are. -/
example : memRel? preTab gep2Size [] gep2Gs sPre.push mPre.pushFrame = true := by decide +kernel

/-! ## `build_main_args ["todo"]` in the globals' frame, for `i32 @main()`

`interpreter ["todo"]` runs `build_main_args` from `initial_state` whatever `@main`'s type, before
the globals (`TopLevel.interpreter_gen`): `allocate_args` allocates `argv`'s array (`alloca ptr, 1`),
then the string (`alloca i8, 5`), stores `"todo\0"` into the string and the string's pointer into
the array, all in Vellvm's globals' frame. For `i32 @main()` LLVM2Lean allocates no `argv`
(`mainArgs`' second branch, `Interp.lean:517`), so these allocations are Vellvm-only, which is the
instance below. For `i32 @main(i32, ptr)` LLVM2Lean's `argvSetupL` allocates the string and a
16-byte array: there `argv` and its string are *mapped* to those blocks (under H13's same
`argv[0]`), which is `memInv_init`'s argc form, not this. -/

/-- `argv`'s array: `alloca ptr, 1` from `initial_state`. -/
def avR : Option (VState × dvalue) :=
  runMem (handle_memoryM (Alloca ptrT (N.ofNat 1) none)) Vellvm.Semantics.Interfaces.Memory.initial_state
def a1 : VState := (avR.getD (sPre, iv 0)).1
def av : dvalue := (avR.getD (sPre, iv 0)).2

theorem avRun : runMemE (handle_memoryM (Alloca ptrT (N.ofNat 1) none))
    Vellvm.Semantics.Interfaces.Memory.initial_state = .raise_ret (a1, av) :=
  runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

def i8T : dtyp := .DTYPE_Base (.DTYPE_I 8)
def strT : dtyp := .DTYPE_Array false (N.ofNat 5) i8T

/-- The string `"todo"`: `alloca i8, 5`. -/
def stR' : Option (VState × dvalue) := runMem (handle_memoryM (Alloca i8T (N.ofNat 5) none)) a1
def a2 : VState := (stR'.getD (sPre, iv 0)).1
def sv : dvalue := (stR'.getD (sPre, iv 0)).2

theorem svRun : runMemE (handle_memoryM (Alloca i8T (N.ofNat 5) none)) a1 = .raise_ret (a2, sv) :=
  runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

/-- `i8_array_of_string "todo"`. -/
def todoV : dvalue := .DVALUE_Array false
  ([116, 111, 100, 111, 0].map fun n => .DVALUE_Base (.DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Z.ofInt n))))

def s3R : Option (VState × Unit) := runMem (handle_memoryM (Store strT sv todoV)) a2
def a3 : VState := (s3R.getD (sPre, ())).1

theorem s3Run : runMemE (handle_memoryM (Store strT sv todoV)) a2 = .raise_ret (a3, ()) :=
  runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

def argvT : dtyp := .DTYPE_Array false (N.ofNat 1) ptrT

def s4R : Option (VState × Unit) := runMem (handle_memoryM (Store argvT av (.DVALUE_Array false [sv]))) a3
def a4 : VState := (s4R.getD (sPre, ())).1

theorem s4Run : runMemE (handle_memoryM (Store argvT av (.DVALUE_Array false [sv]))) a3 =
    .raise_ret (a4, ()) :=
  runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

theorem a1_singleton : ∃ g, Vellvm.Semantics.Implementations.Memory.Memory_stack_frame_stack
    (Vellvm.Semantics.Implementations.Memory.state_memory_stack a1) = .Singleton g := by
  have h : (match Vellvm.Semantics.Implementations.Memory.Memory_stack_frame_stack
      (Vellvm.Semantics.Implementations.Memory.state_memory_stack a1) with
    | .Singleton _ => true | _ => false) = true := by decide +kernel
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- **The instance** (`i32 @main()`): `MemInv` holds after `build_main_args ["todo"]`'s two
allocations and two stores against LLVM2Lean's empty memory, at the empty map extended by the two
Vellvm-only ids; neither is mapped. -/
theorem main_args_inv : ∃ μ, MemMap.empty.Le μ ∧ MemInv μ a4 Mem.empty ∧
    ∃ p1 p2, av = vptr p1 ∧ sv = vptr p2 ∧ VOnlyPtr μ.ι μ.vo p1 ∧ VOnlyPtr μ.ι μ.vo p2 := by
  have h0 := memInv_empty (fun _ _ => false)
  obtain ⟨ad1, id1, e1, hle1, h1, hv1⟩ := h0.alloca_vonly_global ptrT (N.ofNat 1) none
    (by decide +kernel) rfl avRun
  obtain ⟨g1, hg1⟩ := a1_singleton
  obtain ⟨ad2, id2, e2, hle2, h2, hv2⟩ := h1.alloca_vonly_global i8T (N.ofNat 5) none
    (by decide +kernel) hg1 svRun
  have hv1' := hle2.vo _ hv1
  have h3 := h2.store_vonly strT ad2 hv2 todoV (by rw [← e2]; exact s3Run)
  have h4 := h3.store_vonly argvT ad1 hv1' _ (by rw [← e1]; exact s4Run)
  exact ⟨_, MemMap.Le.trans hle1 hle2, h4, _, _, e1, e2, ⟨_, rfl, hv1'⟩, ⟨_, rfl, hv2⟩⟩

/-- Mutation: without the ghost set the states are not related (`memRel?` checks the `vo`-free
relation): the bytes of `argv` and of the string have no LLVM2Lean block. -/
theorem no_vo_args_fails : memRel? [] [] [] [] a4 Mem.empty = false := by decide +kernel

/-! ## Mutation: a Vellvm-only id that is also mapped -/

/-- `μPre` (which maps id 2 to `@main`'s code block) with id 2 put in `vo` as well. -/
def μBad : MemMap := μPre.addVo (N.ofNat 2)

/-- **A `vo` id that is mapped is not `VOnly`**: the ghost set only exempts unmapped ids, so a
mapped block in `vo` gains nothing; `VOnly` is false for it. -/
theorem mapped_vo_not_vonly : ¬ VOnly μBad.ι μBad.vo (N.ofNat 2) :=
  VOnly.not_mapped (e := (2, Z.ofInt 8)) (by decide +kernel)

/-- A mapped id in `vo` still has related pointers, so it must not be treated as Vellvm-only. -/
example : PtrRel μBad.ι (Z.ofInt 8, some [N.ofNat 2]) (.val ⟨2, 0, []⟩) := by
  have := PtrRel.alloc (ι := μBad.ι) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8) (by decide +kernel)
  simpa using this

end Equiv.Ops.MemInvVOnlyExamples
