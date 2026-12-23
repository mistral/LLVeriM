import LLVM2Lean.Tests.IR.Logic.Support
import LLVM2Lean.IR.Refine

/-!
# Support for the refinement tests

`refine_norm` rewrites a call of a literal one-block function (after `Module.call_fn_entry` and
`runBM_unfold`) to its normal form in `M`: the entry (`enterActive`, the frame push), the internal
choices the body makes, the effects of its built-in calls, the frame pop and the result. The two
sides of an optimisation are normalised by the same set, then related by the choice lemmas of
`Refine/Inst.lean` (`refines_choose_left`, `refines_drop_choose`) and `refines_refl`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Logic

namespace LLVM2Lean.Tests.IR.Refine
variable {w : Who}

/-- A parameter without `dead_on_*` and `initializes` has no end (`exitParams`); the side
conditions are decided on a literal by the simplifier. -/
theorem exitParams_cons_empty (fin u : Bool) (arg : Nat → Option Val) (a : ParamAttrs)
    (ps : List ParamAttrs) (i : Nat) (h1 : a.deadOnReturn = false) (h2 : a.deadOnUnwind = false)
    (h3 : a.initializes = []) :
    exitParams fin u arg (a :: ps) i = exitParams fin u arg ps (i + 1) := by
  simp [exitParams, h1, h2, h3]

theorem exitParams_nil (fin u : Bool) (arg : Nat → Option Val) (i : Nat) :
    exitParams fin u arg [] i = pure () := rfl

theorem argAtExit_empty (u : Bool) (x : Val) : argAtExit {} u x = pure () := by cases u <;> rfl

/-- The normalisation set of the refinement tests. Full capture keeps the named `.all` form,
as in the LLVM simplification set (`IR/Spec/Tactic.lean`) and ordinary `simp`. -/
macro "refine_norm" : tactic => `(tactic| simp only [Captures.mk_all, Captures.beq_all, Captures.all_address, Captures.all_provenance, capRestr_nil, capRestr_cons, CaptureAddress.all_beq_none, Val.argRooted_int, Val.argRooted_unit, fnBody, Func.block?, blockB, instsB, stepI,
    LLVM2Lean.IR.execK, termB, leaveB, Inst.exec, fbinCVal_nil, Opd.eval, blockStep_lift_bind, blockStep_pure,
    List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, bind_assoc,
    Const.eval_int, Val.binOp_int, freezeVal, chooseInts, Val.leaves, Val.freezeWith,
    PVal.freezeWith, List.push_toArray, List.cons_append, List.nil_append, IBinOp.run, ubDec_add,
    ubDec_mul, ubDec_shl, leaveU, vaExit, Func.outerWhy?, retViol, Option.isSome_none,
    List.any_cons, List.any_nil, Bool.false_or,
    exitParams_cons_empty, exitParams_nil, List.isEmpty_nil,
    Bool.not_true,
    checkAttrs_int_eq _ (show ParamAttrs.plain {} = true from rfl),
    map_eq_pure_bind, Bool.false_eq_true, ite_false, Bool.false_and, Val.hasPoison, List.zip,
    List.range, List.range.loop, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.zipWith_nil_right, List.length_cons, List.length_nil, List.forIn_cons, List.forIn_nil,
    kont_inr, List.toArray])

theorem unchecked_empty : ParamAttrs.unchecked {} = none := rfl
theorem builtinChecks_empty : Libc.builtinChecks {} = {} := rfl
theorem tk_none : (TailKind.none == TailKind.tail || TailKind.none == TailKind.musttail) = false := rfl

theorem valueChecks_empty : ParamAttrs.valueChecks {} = {} := rfl

/-- A call none of whose arguments is `byval` charges no copy (`chargeCopies`, `releaseCopies`). -/
theorem byval_empty : ParamAttrs.byval {} = none := rfl

/-- The calls of a literal block: callee resolution, argument and result checks
(`checkAttrsAll`), callee lookups and built-in calls (instantiated per test). -/
macro "refine_norm_calls" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp +decide only [Captures.mk_all, Captures.beq_all, Captures.all_address, Captures.all_provenance, capRestr_nil, capRestr_cons, CaptureAddress.all_beq_none, Val.argRooted_int, Val.argRooted_unit, beginCall, Callee.resolve, codeTy, Module.decl?, unchecked_empty, tk_none,
    Code.paramAttrs, Call.targetRefusal?, Call.intrinsicWriteRefusal?, Call.intrinsicRefusal?,
    Call.refusal?, Code.returnsTwice, bne_self_eq_false,
    evalCallArgs, checkCallArgs, checkArg, checkStoreBacks, raiseRefused, makeCopies, argsRefusal?,
    argPre_eq_val, ParamAttrs.needOf, ParamAttrs.derefBytes, abiMismatch, abiMismatchArgs, ParamAttrs.abiDiff, AbiAttrs.diff, ParamAttrs.valueChecks,
    ParamAttrs.unchecked, List.take_succ_cons, List.take_zero, List.take_nil, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse, List.length_cons, List.length_nil, List.take,
    abiMismatchReads, abiMismatchReadsArgs, ParamAttrs.abiDiffReads, Option.isSome_none,
    checkAbi_noAbi_eq, callResult, checkReturnedArgs, returnedArgsBad, CalleeLate.why?, CalleeLate.retdBad,
    CalleeLate.of, CalleeLate.norm, returnedParams, CallTarget.retAttrs, vaNoteCall, vaExit, vaTailTag,
    Code.retAttrs, checkAttrsAll_plain_ptr, checkAttrsAll_unit_eq, checkAttrsAll_int_eq, resumeI, Opd.eval,
    Const.eval_int, pure_bind, bind_assoc, blockStep_lift_bind, blockStep_pure, ↓reduceIte,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, exitParams_cons_empty, exitParams_nil, argAtExit_empty, List.any_cons, List.any_nil, List.getD_cons_zero, List.getElem?_toArray,
    List.getElem?_cons_zero, ite_bind', Val.hasPoison_int_val, Bool.and_false, Bool.false_and,
    valueChecks_empty, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, kont_inr,
    ptrCheck, getMem_bind_getMem, getMem_bind_const, PPtr.addr?_check, ite_check,
    Val.hasPoison_check, Val.hasPoisonList, Bool.or_false, Val.asPtr, List.mapM_cons, List.mapM_nil,
    Option.getD_some, checkAttrs_empty_ptr, checkAttrs_empty_unit,
    checkAttrs_int_eq _ (show ParamAttrs.plain {} = true from rfl), Call.copyCharge, byvalBytes,
    List.foldl_cons, List.foldl_nil, byval_empty, Option.map_none, Option.getD_none, Nat.add_zero,
    chargeCopies_zero, releaseCopies_zero, $ls,*])

end LLVM2Lean.Tests.IR.Refine
