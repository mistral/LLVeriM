import Equiv.Ops.MemInvVOnlyExamples
import Equiv.Ops.MemInvLate

/-!
# The `main(i32, ptr)` entry with `argv` paired late (rule 6)

`stage0/fidelity/mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv)`), run with file `"todo"`
(Vellvm's `interpreter ["todo"]` and LLVM2Lean's `argv[0]` are
the same string).

* Vellvm (`vonly_chain`): `build_main_args ["todo"]` (`argv`'s `[1 x ptr]`, id 1 at 8; the string
  `"todo\0"`, id 2 at 16; the two stores; `MemInvVOnlyExamples`' runs), then `@main`'s slot of
  `build_global_environment` (`alloca ptr`, id 3 at 24). All three are Vellvm-only at first
  (`MemInv.alloca_vonly_global`, `MemInv.store_vonly`).
* LLVM2Lean: `initModule`'s `allocFunc` for `@main` (block 1), then `argvSetup`'s two blocks
  (`Interp.lean:504`, `Sim/LCfg.argvSetupL`): the string (`allocGlobal 5 8`, block 2, written
  with `"todo\0"`) and the 16-byte array (`allocGlobal 16 8`, block 3, written with the string's
  pointer and 8 zero bytes).
* `argc_entry`: the three late pairings (`MemInv.pair_late_func`, then `MemInv.pair_late` twice;
  every byte hypothesis discharged by a kernel checker) give `MemInv` at the end, with Vellvm's
  `argv` related to LLVM2Lean's (`PtrRel`). The array pairing is 8 Vellvm bytes against LLVM2Lean's
  16: `n ≤ size`.
* Cross-check: `memRel?` (the `vo`-free checker) accepts the final states under the same table.
* Mutation (`tods_hrel_fails`, `tods_memRel_fails`): with file `"tods"` the string's byte
  hypothesis is false, and so is `memRel?` on the final states.

The allocation choices are `c = 0` (the first fit), as `chooseInt` may return.
-/

namespace Equiv.Ops.MemInvLateExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.MemInvVOnlyExamples Equiv.Bridge.MemExamples
open Equiv.Ops.MemAllocaExamples (iv)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV read_byte_raw_mem
  Memory_stack_memory state_memory_stack Memory_stack_frame_stack)
open Vellvm.Semantics.LLVMEvents (Alloca Store)
open LLVM2Lean.IR (Mem Byte encode)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ### Checkers for `pair_late`'s hypotheses on a concrete state -/

theorem hown_of {s : VState} {aid : N} {base : Z} {n : Nat}
    (h : (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (state_memory_stack s))).all
      (fun x => !(x.2.2.any fun (a : N) => a == aid) ||
        (decide (base.toInt ≤ x.1.toInt) && decide ((x.1.toInt - base.toInt).toNat < n))) = true) :
    ∀ a mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid) →
      base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < n := by
  intro a mb ha
  have := List.all_eq_true.1 h _ (IM_mem_elements ha)
  have e : (some aid : Option N).any (fun (a : N) => a == aid) = true := by simp
  simp only at this; rw [e] at this; simpa using this

theorem hfull_of {s : VState} {aid : N} {base : Z} {n : Nat}
    (h : (List.range n).all (fun o =>
      match read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (base.toInt + o)) with
      | some (_, some a) => a == aid
      | _ => false) = true) :
    ∀ o < n, ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
      (Z.ofInt (base.toInt + o)) = some (mb, some aid) := by
  intro o ho
  have := List.all_eq_true.1 h o (List.mem_range.2 ho)
  revert this
  split
  · rename_i mb a he; intro hb; simp only [beq_iff_eq] at hb; subst hb; exact ⟨mb, he⟩
  · simp

theorem hrel_of {s : VState} {aid : N} {base : Z} {n size : Nat} {ι : PtrMap} {lbs : List Byte}
    (h : (List.range n).all (fun o =>
      match read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (base.toInt + o)) with
      | some (mb, _) => byteRel? ι mb (lbs.getD o Byte.poison)
      | none => true) = true) :
    ∀ (o : Nat) mb, o < n → o < size →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (base.toInt + o)) =
        some (mb, some aid) → ByteRel ι mb (lbs.getD o Byte.poison) := by
  intro o mb ho _ he
  have := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [he] at this
  exact byteRel?_sound this

/-! ### The Vellvm side -/

def ptrOf : Vellvm.Semantics.DynamicValues.dvalue → Option VPtr
  | .DVALUE_Base (.DVALUE_Pointer p) => some p
  | _ => none


def a5R : Option (VState × Vellvm.Semantics.DynamicValues.dvalue) :=
  runMem (handle_memoryM (Alloca Equiv.Ops.ptrT (N.ofNat 1) none)) a4
def a5 : VState := (a5R.getD (a4, iv 0)).1
def fv : Vellvm.Semantics.DynamicValues.dvalue := (a5R.getD (a4, iv 0)).2

theorem a5Run : runMemE (handle_memoryM (Alloca Equiv.Ops.ptrT (N.ofNat 1) none)) a4 = .raise_ret (a5, fv) :=
  runMemE_of_runMem _ _ (eq_some_getD _ (by decide +kernel))

theorem singleton_of {s : VState}
    (h : (match Memory_stack_frame_stack (state_memory_stack s) with
      | .Singleton _ => true | _ => false) = true) :
    ∃ g, Memory_stack_frame_stack (state_memory_stack s) = .Singleton g := by
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-! ### The LLVM2Lean side -/

def r1 := (Mem.empty.allocFunc 0).toOption.get!
def strBytes (file : String) : List Byte :=
  (file.toUTF8.toList ++ [0]).map fun (b : UInt8) => Byte.ofBits (BitVec.ofNat 8 b.toNat)
def r2 (file : String) := (r1.2.allocGlobal (file.toUTF8.toList.length + 1) 8 false 0).toOption.get!
def m2 (file : String) := (r2 file).2.writeBytes (r2 file).1.blk 0 (strBytes file)
def r3 (file : String) := ((m2 file).allocGlobal 16 8 false 0).toOption.get!
def arrBytes (file : String) : List Byte :=
  encode .ptr (.ptr (.val (r2 file).1)) ++ List.replicate 8 (Byte.ofBits 0)
def m3 (file : String) := (r3 file).2.writeBytes (r3 file).1.blk 0 (arrBytes file)

def μ0 : MemMap := ((MemMap.empty.addVo (N.ofNat 1)).addVo (N.ofNat 2)).addVo (N.ofNat 3)
def μ1 : MemMap := μ0.extend (N.ofNat 3) r1.1.blk (Z.ofInt 24) 8
def μ2 : MemMap := μ1.extend (N.ofNat 2) (r2 "todo").1.blk (Z.ofInt 16) 5
def μ3 : MemMap := μ2.extend (N.ofNat 1) (r3 "todo").1.blk (Z.ofInt 8) 8

theorem fvP : ptrOf fv = some (Z.ofInt 24, some [N.ofNat 3]) := by decide +kernel

/-- `build_main_args [\"todo\"]` and `@main`'s slot of `build_global_environment`, all
Vellvm-only, from the empty states (`MemInvVOnlyExamples.main_args_inv`'s chain, plus `@main`'s
`alloca ptr`). -/
theorem vonly_chain : MemInv μ0 a5 Mem.empty := by
  have h0 := memInv_empty (fun _ _ => false)
  obtain ⟨ad1, id1, e1, -, h1, -⟩ := h0.alloca_vonly_global Equiv.Ops.ptrT (N.ofNat 1) none
    (by decide +kernel) rfl avRun
  obtain ⟨g1, hg1⟩ := a1_singleton
  obtain ⟨ad2, id2, e2, -, h2, hv2⟩ := h1.alloca_vonly_global i8T (N.ofNat 5) none
    (by decide +kernel) hg1 svRun
  have hav : ptrOf av = some (Z.ofInt 8, some [N.ofNat 1]) := by decide +kernel
  have hsv : ptrOf sv = some (Z.ofInt 16, some [N.ofNat 2]) := by decide +kernel
  rw [e1] at hav; rw [e2] at hsv
  simp only [ptrOf, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hav hsv
  obtain ⟨-, rfl⟩ := hav; obtain ⟨-, rfl⟩ := hsv
  have hv1 : VOnly ((MemMap.empty.addVo (N.ofNat 1)).addVo (N.ofNat 2)).ι
      ((MemMap.empty.addVo (N.ofNat 1)).addVo (N.ofNat 2)).vo (N.ofNat 1) :=
    ⟨by simp [MemMap.addVo], rfl⟩
  have h3 := h2.store_vonly strT ad2 hv2 todoV (by rw [← e2]; exact s3Run)
  have h4 := h3.store_vonly argvT ad1 hv1 _ (by rw [← e1]; exact s4Run)
  obtain ⟨g4, hg4⟩ := singleton_of (s := a4) (by decide +kernel)
  obtain ⟨ad3, id3, e3, -, h5, -⟩ := h4.alloca_vonly_global Equiv.Ops.ptrT (N.ofNat 1) none
    (by decide +kernel) hg4 a5Run
  have hfv := fvP; rw [e3] at hfv
  simp only [ptrOf, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hfv
  obtain ⟨-, rfl⟩ := hfv
  exact h5

theorem eq_ok_get {ε α : Type} [Inhabited α] {e : Except ε α} (h : e.toOption.isSome = true) :
    e = .ok e.toOption.get! := by
  cases e with
  | error _ => cases h
  | ok a => rfl

/-- **The instance** (`mainargs.ll`, `define i32 @main(i32 %argc, ptr %argv)`, file `"todo"`):
after the late pairings of `@main`'s slot with its code block, of the string with `argvSetup`'s
string block and of `argv`'s array with its 16-byte array, `MemInv` holds and Vellvm's `argv` is
related to LLVM2Lean's. -/
theorem argc_entry : MemInv μ3 a5 (m3 "todo") ∧
    PtrRel μ3.ι (Z.ofInt 8, some [N.ofNat 1]) (.val (r3 "todo").1) := by
  have h0 := vonly_chain
  have e1 : Mem.empty.allocFunc 0 false false = .ok (r1.1, r1.2) := eq_ok_get (by decide +kernel)
  have e2 : r1.2.alloc ("todo".toUTF8.toList.length + 1) 8 .global .alive 0 false false 0 .all false =
      .ok ((r2 "todo").1, (r2 "todo").2) := by
    have := eq_ok_get (e := r1.2.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false 0)
      (by decide +kernel)
    exact this
  have e3 : (m2 "todo").alloc 16 8 .global .alive 0 false false 0 .all false =
      .ok ((r3 "todo").1, (r3 "todo").2) := by
    have := eq_ok_get (e := (m2 "todo").allocGlobal 16 8 false 0) (by decide +kernel)
    exact this
  obtain ⟨g, hg⟩ := singleton_of (s := a5) (by decide +kernel)
  have h1 : MemInv μ1 a5 r1.2 := h0.pair_late_func hg ⟨by decide +kernel, rfl⟩ (Z.ofInt 24) 8
    (hown_of (by decide +kernel)) (hfull_of (by decide +kernel)) e1
  have h2 : MemInv μ2 a5 (m2 "todo") := h1.pair_late hg ⟨by decide +kernel, by decide +kernel⟩
    (Z.ofInt 16) 5 (hown_of (by decide +kernel)) (hfull_of (by decide +kernel))
    e2 (Or.inl rfl) (Or.inl (by decide +kernel)) (strBytes "todo")
    (by decide +kernel) (hrel_of (by decide +kernel))
  have h3 : MemInv μ3 a5 (m3 "todo") := h2.pair_late hg ⟨by decide +kernel, by decide +kernel⟩
    (Z.ofInt 8) 8 (hown_of (by decide +kernel)) (hfull_of (by decide +kernel))
    e3 (Or.inl rfl) (Or.inl (by decide +kernel)) (arrBytes "todo")
    (by decide +kernel) (hrel_of (by decide +kernel))
  refine ⟨h3, ?_⟩
  have := PtrRel.alloc (ι := μ3.ι) (Z.ofInt 8) (N.ofNat 1) (r3 "todo").1.blk (Z.ofInt 8)
    (by decide +kernel)
  have e : (⟨(r3 "todo").1.blk, BitVec.ofInt 64 ((Z.ofInt 8).toInt - (Z.ofInt 8).toInt), []⟩ :
    LLVM2Lean.IR.Ptr) = (r3 "todo").1 := by decide +kernel
  rwa [e] at this

/-- `μ3` as a `memRel?` table (`vo` empty: after the pairings no id is Vellvm-only). -/
def tab3 : List (N × LLVM2Lean.IR.BlockId × Z) :=
  [(N.ofNat 1, 3, Z.ofInt 8), (N.ofNat 2, 2, Z.ofInt 16), (N.ofNat 3, 1, Z.ofInt 24)]
def size3 : List (N × Nat) := [(N.ofNat 1, 8), (N.ofNat 2, 5), (N.ofNat 3, 8)]

/-- The block numbers are LLVM2Lean's (`@main`'s code block 1, the string 2, `argv` 3). -/
example : (r1.1.blk, (r2 "todo").1.blk, (r3 "todo").1.blk) = (1, 2, 3) := by decide +kernel

/-- Cross-check: the vo-free checker accepts the paired states. -/
example : memRel? tab3 size3 [] [] a5 (m3 "todo") = true := by decide +kernel

/-- **Mutation** (H13): with another file name, `"tods"`, LLVM2Lean's string block differs from
Vellvm's `"todo\0"` at byte 3, so `pair_late`'s byte hypothesis fails for the string… -/
theorem tods_hrel_fails : (List.range 5).all (fun o =>
    match read_byte_raw_mem (Memory_stack_memory (state_memory_stack a5)) (Z.ofInt (16 + o)) with
    | some (mb, _) => byteRel? (μ1.extend (N.ofNat 2) (r2 "tods").1.blk (Z.ofInt 16) 5).ι mb
        ((strBytes "tods").getD o Byte.poison)
    | none => true) = false := by decide +kernel

/-- …and the states are not related under the same pairing. -/
theorem tods_memRel_fails : memRel? tab3 size3 [] [] a5 (m3 "tods") = false := by decide +kernel

end Equiv.Ops.MemInvLateExamples

