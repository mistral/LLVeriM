import Equiv.Whole.ArgvStrStepOpsCast
import Equiv.Whole.ArgvStrStepOpsExamples

/-!
# Rule 6 for the cast arm of the `.ops` step

As in `ArgvStrStepOpsExamples`, the casts are run at `mainargs.ll`'s entry memories (`memE`): the
oracle `oM`, the state `s1M` after `initModule`, the string block `sb = 3` (5 bytes for `"todo"`, 2
for `"x"`, both at `argvLow`) and `argv`'s array block `4`. Every run is evaluated in the kernel
(`decide +kernel`).

**Instances.**
- `p2i_arr_eq`: `ptrtoint` of a pointer into the array block (off `sb`) gives the same integer at
  both names, as `SS.castVal_ptrtoint` proves in general.
- `res_arr_eq`: `inttoptr`'s provenance resolution (`provRes`) with one contributor, a local holding
  a pointer into the array block, resolves to that block at both names (`SS.provRes`).

**Mutation** (`res_str_ne`): the same resolution with the contributor in the **string** block, at
address `argvLow + 4`, resolves to block `3` for `"todo"` (the address is inside its 5 bytes) and to
nothing for `"x"` (outside its 2). So `SS.provRes`'s premise, that the frame env is off `sb`
(`ValOffSb`, through `ctrIn_off`), is load-bearing.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepOpsCastExamples

open Equiv.Whole.ArgvStrSimExamples (oM s1M)
open Equiv.Whole.ArgvStrStepOpsExamples (memE)
open Equiv.Whole.F6 (argvLow)

/-- `ptrtoint ptr p to i64` at the entry state of `mainargs.ll` for `file`. -/
def p2iAt (file : String) (p : Ptr) : Option (BitVec 64) :=
  match (letI : Who := Who.main;
      (castVal .ptrtoint {} .ptr (.int 64) (.ptr (.val p)) : M Val)).run oM (s1M.setMem (memE file)) with
  | .ret _ (.ok (.int 64 (.val k)), _) => some k
  | _ => none

/-- **Instance**: `ptrtoint` of `argv`'s array block is the same at both names. -/
theorem p2i_arr_eq :
    p2iAt "x" ⟨4, 0, []⟩ = some (BitVec.ofNat 64 (argvLow + 2 ^ 33)) ∧
      p2iAt "todo" ⟨4, 0, []⟩ = some (BitVec.ofNat 64 (argvLow + 2 ^ 33)) := by
  decide +kernel

/-- `provRes` of the address `a` with one contributor, the local `0` holding the pointer `q`. -/
def resAt (file : String) (q : Ptr) (a : Nat) : Option PPtr :=
  match (letI : Who := Who.main;
      (provRes #[.ptr (.val q)] ⟨[.loc 0], true⟩
        (.ptr (.noprov (BitVec.ofNat 64 a) none false none)) : M Val)).run
      oM (s1M.setMem (memE file)) with
  | .ret _ (.ok (.ptr r), _) => some r
  | _ => none

/-- **Instance**: a contributor in the array block resolves alike at both names. -/
theorem res_arr_eq :
    resAt "x" ⟨4, 0, []⟩ (argvLow + 2 ^ 33 + 8) =
        some (.noprov (BitVec.ofNat 64 (argvLow + 2 ^ 33 + 8)) (some ⟨4, 0, []⟩) true none) ∧
      resAt "todo" ⟨4, 0, []⟩ (argvLow + 2 ^ 33 + 8) =
        some (.noprov (BitVec.ofNat 64 (argvLow + 2 ^ 33 + 8)) (some ⟨4, 0, []⟩) true none) := by
  decide +kernel

/-- **Mutation**: a contributor in the string block resolves by the name's length. -/
theorem res_str_ne :
    resAt "x" ⟨3, 0, []⟩ (argvLow + 4) =
        some (.noprov (BitVec.ofNat 64 (argvLow + 4)) none false none) ∧
      resAt "todo" ⟨3, 0, []⟩ (argvLow + 4) =
        some (.noprov (BitVec.ofNat 64 (argvLow + 4)) (some ⟨3, 0, []⟩) true none) := by
  decide +kernel

end Equiv.Whole.ArgvStrStepOpsCastExamples
