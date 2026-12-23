import Equiv.Corr.MemIntrCall
import Equiv.Ops.MemIntrStepExamples
import Equiv.Ops.MemIntrCopyExamples

/-!
# `memIntrCallOk` on the memory-intrinsic pairs

Every call of a memory intrinsic in the lowered `memset.ll`, `memset_poison.ll`, `memcpy.ll` and
`memmove.ll` satisfies `memIntrCallOk` (`memIntrCallsOkD`, by `decide +kernel`). Mutations: the
lowered `mut/memset_volatile.ll` (isvolatile `true`) fails `memIntrCallsOkD`, and so does
`memset.ll`'s own lowered call with a `noalias` destination, with a `memory(none)` function
attribute, or with `isvolatile = true` (`editCall`). The widened clauses: `immarg` on `isvolatile`
and `i1 0` are admitted, `i1 1` and a `noundef` on `isvolatile` are not.
-/

namespace Equiv.Corr.MemIntrCallExamples
open Equiv.Corr
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst

theorem memIntrCallsOk_memset :
    memIntrCallsOkD Equiv.Ops.MemIntrStepExamples.memsetV = true := by decide +kernel
theorem memIntrCallsOk_memsetPoison :
    memIntrCallsOkD Equiv.Ops.MemIntrStepExamples.memsetPoisonV = true := by decide +kernel
theorem memIntrCallsOk_memcpy :
    memIntrCallsOkD Equiv.Ops.MemIntrCopyExamples.memcpyV = true := by decide +kernel
theorem memIntrCallsOk_memmove :
    memIntrCallsOkD Equiv.Ops.MemIntrCopyExamples.memmoveV = true := by decide +kernel

def memsetVolatileV : VProg := vellvm_prog% "data/p3d-programs/F4/mut/memset_volatile.ll.v.ast"

/-- Mutation: `isvolatile = true`. -/
theorem not_memIntrCallsOk_memsetVolatile : memIntrCallsOkD memsetVolatileV = false := by
  decide +kernel

/-- The first call of a memory intrinsic in a lowered program. -/
def firstMemIntrCall (q : VProg) : Option (instr_id × instr dtyp) :=
  (q.m_definitions.flatMap fun d => d.df_instrs.blks.flatMap fun b =>
    (b.blk_code.map (·.1)).filter (isMemIntrCall ·.2)).head?

/-- Change a call: `fa` on the first argument's attributes, `fv` on the last argument, `fn` on the
annotations. -/
def editCall (fa : List param_attr → List param_attr)
    (fv : (dtyp × exp dtyp) × List param_attr → (dtyp × exp dtyp) × List param_attr)
    (fn : List (annotation dtyp) → List (annotation dtyp)) : instr_id × instr dtyp → instr_id × instr dtyp
  | (id, INSTR_Call f (a0 :: args) anns obs) =>
      (id, INSTR_Call f ((a0.1, fa a0.2) :: (args.dropLast ++ (args.getLast?.map fv).toList)) (fn anns) obs)
  | i => i

/-- `memset.ll`'s lowered call `call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 4, i1 false)`. -/
def memsetCall : instr_id × instr dtyp :=
  (firstMemIntrCall Equiv.Ops.MemIntrStepExamples.memsetV).getD (IVoid 0, INSTR_Comment (string% "none"))

theorem memIntrCallOk_memsetCall : memIntrCallOk memsetCall = true := by decide +kernel

/-- Control: `editCall` with identities keeps the condition. -/
theorem memIntrCallOk_editCall_id : memIntrCallOk (editCall id id id memsetCall) = true := by
  decide +kernel

/-- Mutation: a `noalias` destination (LLVM2Lean tags the pointer). -/
theorem not_memIntrCallOk_noalias :
    memIntrCallOk (editCall (PARAMATTR_Noalias :: ·) id id memsetCall) = false := by decide +kernel

/-- Mutation: a `memory(none)` call (LLVM2Lean pushes a restricted activation). -/
theorem not_memIntrCallOk_memoryAttr :
    memIntrCallOk (editCall id id (ANN_fun_attribute (FNATTR_Memory []) :: ·) memsetCall) = false := by
  decide +kernel

/-- Mutation: `isvolatile = true`. -/
theorem not_memIntrCallOk_volatile :
    memIntrCallOk (editCall id (fun ((t, _), a) => ((t, EXP_Bool true), a)) id memsetCall) = false := by
  decide +kernel

/-- Mutation: a `tail` call (LLVM2Lean hides the caller's frame around a `tail` memory intrinsic). -/
theorem not_memIntrCallOk_tail :
    memIntrCallOk (editCall id id (ANN_tail Tail :: ·) memsetCall) = false := by decide +kernel

/-- Instance (widened rule): `immarg` on `isvolatile`, as Vellvm merges it in from clang's
declaration. -/
theorem memIntrCallOk_immarg :
    memIntrCallOk (editCall id (fun (e, a) => (e, PARAMATTR_Immarg :: a)) id memsetCall) = true := by
  decide +kernel

/-- Instance (widened rule): `isvolatile` written `i1 0`. -/
theorem memIntrCallOk_int0 :
    memIntrCallOk (editCall id (fun ((t, _), a) =>
      ((t, EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))), a)) id memsetCall) = true := by
  decide +kernel

/-- Mutation: `isvolatile` written `i1 1`. -/
theorem not_memIntrCallOk_int1 :
    memIntrCallOk (editCall id (fun ((t, _), a) =>
      ((t, EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))), a)) id memsetCall) = false := by
  decide +kernel

/-- Mutation: a `noundef` on `isvolatile` (an attribute Vellvm's `apply_attrs` acts on). -/
theorem not_memIntrCallOk_noundefVol :
    memIntrCallOk (editCall id (fun (e, a) => (e, PARAMATTR_Noundef :: a)) id memsetCall) = false := by
  decide +kernel

/-- Control: `notail` is admitted. -/
theorem memIntrCallOk_notail :
    memIntrCallOk (editCall id id (ANN_tail Notail :: ·) memsetCall) = true := by decide +kernel

end Equiv.Corr.MemIntrCallExamples
