import Equiv.Ops.HeapCallExec
import Equiv.Ops.MemInvInit
import Equiv.Ops.MemHeapExamples

/-!
# `mallocExec_agree` / `freeExec_agree` on real states

* `malloc_inst`: `mallocExec_agree` applies at the entry states (`memInv_empty`, LLVM2Lean's
  `Mem.empty`) for `malloc(16)` under the zero oracle, and its result is not the out-of-memory
  no-claim (`malloc_inst_ok`), so the `MemResultRel.Strict` disjunct is the one that holds.
* `free_hff`, `free_hcut`, `free_hpa`: `freeExec_run`'s side conditions hold on LLVM2Lean's state
  after `malloc(16)` (`HeapExamples.malloc16L`, block 1) with no activation and a declaration
  without parameter attributes; `free_inst` is then `freeExec_run` on it, and `Mem.free`'s answer
  is `ok` there.
* Mutation (`free_mut`): one live activation of a `nofree` function entered before block 1 existed
  makes `freeForbiddenVia` true, so `hff` fails; the built-in's run is then UB, not `Mem.free`'s
  answer (`free_mut_ub`).
-/

namespace Equiv.Ops.HeapCallExecExamples

open Equiv.Bridge Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV handle_malloc)
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

local instance : Who := Who.main

/-- LLVM2Lean's entry state. -/
def s0 : St := { mem := Mem.empty }

theorem empty_padOf : (MemMap.empty).PadOf [] := fun _ _ h => by cases h

/-- **Instance**: `malloc(16)` from the entry states. -/
theorem malloc_inst :
    let x := Vellvm.Numeric.Integers.repr 64 (Z.ofInt 16)
    ∃ r, (Libc.execAlloc {} .malloc default default [.int 64 (.val 16#64)] : M Libc.Res).run
          Orc.zero s0 = mallocOut (HasTicks.bump (HasTicks.bump s0 .int) .int) r ∧
      (r = .error .oom ∨
       MemResultRel.Strict
        (fun (vs', v) (q, m') => ∃ μ', MemMap.empty.Le μ' ∧ MemInv μ' vs' m' ∧
          ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)))
        (runMemE (handle_malloc [.DVALUE_I 64 x] 8) initial_state) r) :=
  mallocExec_agree (MemMap.empty) [] initial_state s0 (memInv_empty _) empty_padOf {} rfl default
    default 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt 16)) 16#64 (by decide +kernel)
    (by decide) (by decide) Orc.zero (by decide)

/-- The answer `malloc_inst` is about is `Mem.malloc`'s success: at `Orc.zero`,
`o.int (HasTicks.tick …)` is `0`, so `malloc_inst`'s `r` is
`Mem.empty.malloc .malloc 16 16 true 0`, which is the call below. -/
theorem malloc_inst_ok : (Mem.empty.malloc .malloc (16#64).toNat 16 true 0).toOption.isSome = true := by
  decide +kernel

/-- LLVM2Lean's state after `malloc(16)`. -/
def s1 : St := { mem := HeapExamples.malloc16L }
/-- `free`'s argument: block 1 at offset 0. -/
abbrev q1 : Ptr := blockPtr 1 (Z.ofInt 8) (Z.ofInt 8)

theorem free_hff : s1.freeForbiddenVia q1.blk (some q1) = false := by decide +kernel
theorem free_hcut : ∀ m : Mem, (s1.setMem m).extFreeCut? q1.blk = none := fun _ => rfl
theorem free_hpa : (paramAt (default : Decl).paramAttrs 0).nofree = false ∧
    (paramAt (default : Decl).paramAttrs 0).nofreeobj = false := ⟨rfl, rfl⟩

/-- **Instance**: `free(p)` after `p = malloc(16)` runs `Mem.free`. -/
theorem free_inst (cfg : SemCfg) (e : EnvFrame) :
    (Libc.execAlloc cfg .free e default [.ptr (.val q1)] : M Libc.Res).run Orc.zero s1 =
      freeOut s1 (s1.mem.free .malloc (.val q1)) :=
  freeExec_run cfg e default q1 Orc.zero s1 (by decide +kernel) free_hpa free_hff free_hcut
    (fun k fam hk hkind => by
      have : (HeapExamples.malloc16L.fixedOf 1).map (fun k => decide (k.kind = .heap .malloc)) =
        some true := by decide +kernel
      simp only [s1] at hk
      rw [hk] at this; simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at this
      rw [this] at hkind; cases hkind; rfl)
    (by decide +kernel)

example : (s1.mem.free .malloc (.val q1)).toOption.isSome = true := by decide +kernel

/-- **Mutation**: a live `nofree` activation older than block 1. -/
def s1nf : St := { s1 with acts := [{ nofree := true, mark := 2 }] }

theorem free_mut : s1nf.freeForbiddenVia q1.blk (some q1) = true := by decide +kernel

/-- Whether a built-in's run ends in UB. -/
def isUb : T Event (Except Outcome Libc.Res × St) → Bool
  | .ret _ (.error (.ub _), _) => true
  | _ => false

/-- **The mutation is UB**: with the `nofree` activation the built-in raises UB (`checkFree`), where
`free_inst`'s run is `Mem.free`'s `ok` answer. -/
theorem free_mut_ub :
    isUb ((Libc.execAlloc {} .free default default [.ptr (.val q1)] : M Libc.Res).run Orc.zero s1nf)
      = true := by
  decide +kernel

end Equiv.Ops.HeapCallExecExamples
