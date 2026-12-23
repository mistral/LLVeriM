import LLVM2Lean.Tests.Bench.B2.AddAll
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.AttrContract
import LLVM2Lean.Tests.Bench.B2.StrLen
import LLVM2Lean.Tests.Bench.B2.SumCaller

/-!
# The owned contracts apply: their preconditions on a concrete state

A local triple whose precondition no state meets says nothing. Each test here takes a contract
proved over owned memory and shows its precondition, nothing framed, at one concrete state with a
well-formed memory (`Applies`, `concrete_applies`): one writable global block, aligned to 4,
holding the `i32` array `[5, 7]` (`globalsMem`, `IR/Own/Concrete.lean`). The memory is well-formed
by construction, the owned array is checked against its cells, the guards (`ArrW`, the write
guards `IntsOK … .write` of `ownIntsG`) and the caller's facts are decided on the concrete state.

* `add_all_local`, `add_all_local_env` (B2 `add_all` at call level, the array by its values);
* the owned array's load and store at a byte offset, `ltripleL_loadInt32`, `ltripleL_storeInt32`,
  and over the guarded array, `ltripleL_loadInt32G`, `ltripleL_storeInt32G`, and their
  element-wise forms, `ltripleL_loadInt_ownIntsG`, `ltripleL_storeInt_ownIntsG`;
* the store into an owned array of integers, `ltripleL_storeInt_ownInts`;
* `sum_call_local` (B2 `sum` at call level, a reader) and `twice_spec_local` (its caller
  `twice`), at the same state;
* the grants a declaration's attributes give (`argGrants`, `IR/Own/AttrContract.lean`): `add_all`'s
  (`memory(argmem: readwrite)`) grants reads and writes; `str_len`'s (`memory(argmem: read)`,
  `%s readonly`), weaker, grants reads and no write, and its activation indeed refuses a write
  through any parameter, whatever the arguments and the caller.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel
open BenchProofs.B2.AddAll (addMod)

namespace BenchProofs.OwnTests.Concrete

export FVM.Memory (Applies)

/-- The array. -/
def xs : List (BitVec 32) := [5, 7]

/-- The memory: one writable global block, aligned to 4, holding `xs`. -/
def arrMem : Mem := globalsMem [.ints 32 xs 4]

/-- The array's pointer: the block's start. -/
def a : Ptr := gptr 0

/-- The state: the memory holding the array, every other field at its start value (no active
function, no activation, no root made). -/
def s₁ : St := { mem := arrMem }

theorem hov : ∀ x ∈ xs, x.saddOverflow 1#32 = false := by simp [xs, BitVec.saddOverflow]

section
variable {w : Who}

theorem wf_arrMem : arrMem.Wf := globalsMem_wf _ _

theorem own_arr : own (ownInts 32 a Perm.full xs) arrMem :=
  own_ownArr_of_holds (by decide +kernel)

theorem arrW : ArrW arrMem a xs.length := by decide +kernel

/-- No activation: the ids are fresh. -/
theorem ids : s₁.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

/-! ## `add_all` -/

/-- `add_all_local`'s precondition at `s₁`: `add_all` (function 0 of its module) not active, the
caller's activations (none) letting the reads and writes through `a` pass, the guards, the array
owned. -/
theorem add_all_local_applies :
    Applies (B2.AddAll.add_all_local (w := w) addMod 0 addMod.get_f0 a xs 2#32 1#32 rfl
      (by decide) hov [] arrMem s₁) s₁ := by
  concrete_applies

/-- `add_all_local_env`'s precondition at `s₁`. -/
theorem add_all_local_env_applies :
    Applies (B2.AddAll.add_all_local_env (w := w) a rfl xs 2#32 1#32 rfl (by decide) hov [])
      s₁ := by
  concrete_applies

/-! ## `sum` and its caller `twice` -/

/-- A reader's range guards at a concrete memory, decided (`ArrOK`: the range readable, aligned
to 4, with room). -/
instance (m : Mem) (q : Ptr) (n : Nat) : Decidable (B2.Sum.ArrOK m q n) :=
  inferInstanceAs (Decidable (RangeOK (globOf m) q n ∧ AlignOK (globOf m) q 4 ∧ Room m q n))

theorem hovS : BenchProofs.B2.Sum.NoOv xs := by unfold BenchProofs.B2.Sum.NoOv; decide

/-- `sum_call_local`'s precondition at `s₁`: `sum` (function 0 of `twice`'s module) not active, the
caller's activations (none) letting the reads through `a` pass, the range guards, the array
owned. -/
theorem sum_call_local_applies :
    Applies (B2.Sum.sum_call_local (w := w) BenchProofs.B2.SumCaller.twiceMod 0
      BenchProofs.B2.SumCaller.get_sum a Perm.full xs 2#32 (by decide) (by decide) hovS [] s₁)
      s₁ := by
  concrete_applies

/-- `twice_spec_local`'s precondition at `s₁`: neither function active, untagged and fresh ids, the
range guards, the array owned. -/
theorem twice_spec_local_applies :
    Applies (B2.SumCaller.twice_spec_local (w := w) a rfl Perm.full xs 2#32 (by decide) (by decide) hovS
      (by decide) [] s₁) s₁ := by
  concrete_applies

/-! ## The owned array's load and store -/

/-- The fact on the state the specifications take: the array's guards. -/
abbrev Φ (s : St) : Prop := ArrW s.mem a 2

theorem Φ_keep (s : St) (m : Mem) (h : Φ s) (hg : glob m = glob (stL.get s)) :
    Φ (stL.set m s) :=
  ArrW.of_globBlocks h (congrArg Glob.blocks hg)

/-- The load of element 1 (byte offset 4). -/
theorem loadInt32_applies :
    Applies (ltripleL_loadInt32 (π := Perm.full) (a := a) Φ 2 (fun _ h => h) xs 4 MProp.emp
      (fun _ _ _ _ => False) DivPost.total (by decide) (by decide) rfl) s₁ := by
  concrete_applies

/-- The store of `9` into element 1 (byte offset 4). -/
theorem storeInt32_applies :
    Applies (ltripleL_storeInt32 (a := a) Φ 2 (fun _ h => h) Φ_keep xs 4 (.int 32 (.val 9))
      MProp.emp (fun _ _ _ _ => False) DivPost.total (by decide) (by decide) rfl rfl) s₁ := by
  concrete_applies

/-- The store of `9` into element 1 of the array of integers. -/
theorem storeInt_ownInts_applies :
    Applies (@ltripleL_storeInt_ownInts 32 (by decide) a xs 1 4 (.int 32 (.val 9)) 9
      (by decide) (by decide) rfl Φ (fun _ h => h.2 1 (by decide)) Φ_keep MProp.emp
      (fun _ _ _ _ => False) DivPost.total) s₁ := by
  concrete_applies

/-! ## The guarded array's load and store -/

/-- The fact on the state the guarded specifications take: the guards of `arrMem` hold. -/
def ΦG (s : St) : Prop := GuardsKept arrMem s.mem

theorem ΦG_keep (s : St) (m : Mem) (h : ΦG s) (hg : glob m = glob (stL.get s)) :
    ΦG (stL.set m s) :=
  h.trans (.of_blocks (congrArg Glob.blocks hg))

/-- The guarded load of element 1 (byte offset 4). -/
theorem loadInt32G_applies :
    Applies (ltripleL_loadInt32G (π := Perm.full) (acc := .write) (a := a) ΦG (fun _ h => h) xs 4
      MProp.emp (fun _ _ _ _ => False) DivPost.total (by decide) (by decide) rfl) s₁ := fun _ _ =>
  ⟨wf_arrMem, own_mono (fun _ h => ⟨.refl _, arrW, by rw [sep_emp]; exact h⟩) own_arr⟩

/-- The guarded store of `9` into element 1 (byte offset 4). -/
theorem storeInt32G_applies :
    Applies (ltripleL_storeInt32G (a := a) ΦG (fun _ h => h) ΦG_keep xs 4 (.int 32 (.val 9))
      MProp.emp (fun _ _ _ _ => False) DivPost.total (by decide) (by decide) rfl rfl) s₁ :=
  fun _ _ => ⟨wf_arrMem, own_mono (fun _ h => ⟨.refl _, arrW, by rw [sep_emp]; exact h⟩) own_arr⟩

/-- The element-wise guarded load of element 1. -/
theorem loadInt_ownIntsG_applies :
    Applies (ltripleL_loadInt_ownIntsG (w := 32) (q := a) (π := Perm.full) (acc := .write) (al := 4)
      (by decide) (show 1 < xs.length by decide) ΦG (fun _ h => h) MProp.emp
      (fun _ _ _ _ => False) DivPost.total) s₁ :=
  fun _ _ => ⟨wf_arrMem, own_mono (fun _ h => ⟨.refl _, arrW, by rw [sep_emp]; exact h⟩) own_arr⟩

/-- The element-wise guarded store of `9` into element 1. -/
theorem storeInt_ownIntsG_applies :
    Applies (ltripleL_storeInt_ownIntsG (w := 32) (q := a) (al := 4) (xs := xs) (i := 1) (x := 9)
      (by decide) (by decide) rfl ΦG (fun _ h => h) ΦG_keep MProp.emp (fun _ _ _ _ => False)
      DivPost.total) s₁ :=
  fun _ _ => ⟨wf_arrMem, own_mono (fun _ h => ⟨.refl _, arrW, by rw [sep_emp]; exact h⟩) own_arr⟩

/-! ## Grants from attributes -/

theorem addMod_grants_read : argGrants addMod.f0 {} false = true := by decide
theorem addMod_grants_write : argGrants addMod.f0 {} true = true := by decide
theorem lenMod_grants_read : argGrants BenchProofs.B2.StrLen.lenMod.f0 {} false = true := by
  decide

/-- **Weaker attributes, no claim**: `str_len`'s declaration grants no write. -/
theorem lenMod_no_write : argGrants BenchProofs.B2.StrLen.lenMod.f0 {} true = false := by decide

/-- **…and the claim would be false**: `str_len`'s own activation refuses a write through any
parameter, for every argument list and caller state (`rootAct_passesArg_write_argmem_read`, at its
declaration's `memory(argmem: read)`). -/
theorem lenMod_refuses_write (cfg : SemCfg) (args : List Val) (s₀ : St) (i : Nat) :
    (rootAct cfg BenchProofs.B2.StrLen.lenMod.f0 {} args s₀).passesArg i true = false :=
  rootAct_passesArg_write_argmem_read cfg args s₀ i rfl

/-- The guarded array at `s₁`, as the contracts take it. -/
theorem own_arrG : own (ownIntsG arrMem 32 a Perm.full .write 4 xs) arrMem :=
  own_mono (fun _ h => ⟨arrW, h⟩) own_arr

end

end BenchProofs.OwnTests.Concrete
