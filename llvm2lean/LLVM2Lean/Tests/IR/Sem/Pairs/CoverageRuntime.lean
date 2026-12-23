import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs for the C++ runtime, exit processing and environment frames

A coverage measurement of the interpreter on the differential corpus, over `Sem/Eh.lean`,
`Sem/Callback.lean` and `Sem/Env.lean`, found the rules below unreached: llubi implements neither
the C++ runtime (`__cxa_*`, `llvm.eh.typeid.for`) nor unknown external functions, so it judges none
of these programs (`unsupported`), and every rule is pinned by a pair. Each pair: the UB side with
the message of the check that fires, and a control that changes one operand or attribute.

The exception programs throw an `int` (`@_ZTIi`) and catch it with `catch ptr null`; the header of
an exception object is the 32 bytes before its thrown value (`Eh.hdrSize`), type-info pointer
first.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.CoverageRuntime

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## Exception objects (`Eh.excBlock`, `Eh.getPtrField`, `Eh.thrownType`) -/

/-- `__cxa_free_exception` of a `malloc` block: only `__cxa_allocate_exception` makes exception
objects; the control frees one. -/
def notExc : Pair := ⟨include_str "eh_not_exc.ub.ll", include_str "eh_not_exc.ok.ll"⟩
#guard ubWith "__cxa_free_exception: not an exception object" notExc.ub
#guard verdict notExc.ok == .ret 0

/-- An integer stored over the header's type-info field (C++ UB, outside the object): the field
reads as a pointer without provenance. The control stores it in the thrown value. -/
def corruptHdr : Pair := ⟨include_str "eh_corrupt_hdr.ub.ll", include_str "eh_corrupt_hdr.ok.ll"⟩
#guard ubWith "__cxa_free_exception: corrupted exception header" corruptHdr.ub
#guard verdict corruptHdr.ok == .ret 0

/-- A stack address stored over the type-info field of a caught exception: not a type-info global
when `__cxa_begin_catch` reads the thrown type. The control stores `@_ZTIi` back. -/
def corruptType : Pair :=
  ⟨include_str "eh_corrupt_type.ub.ll", include_str "eh_corrupt_type.ok.ll"⟩
#guard ubWith "__cxa_begin_catch: corrupted exception header" corruptType.ub
#guard verdict corruptType.ok == .ret 9

/-- `__cxa_begin_catch` of an exception never thrown: its type-info field is still null. The
control releases it with `__cxa_free_exception`. -/
def neverThrown : Pair := ⟨include_str "eh_never_thrown.ub.ll", include_str "eh_never_thrown.ok.ll"⟩
#guard ubWith "__cxa_begin_catch: the exception was never thrown" neverThrown.ub
#guard verdict neverThrown.ok == .ret 0

/-! ## The ABI functions (`Eh.free`, `Eh.throw_`, `Eh.endCatch`, `Eh.typeidFor`, `Eh.exec`) -/

/-- `__cxa_free_exception` of a thrown exception (only the runtime releases one, at
`__cxa_end_catch`); the control catches it. -/
def freeThrown : Pair := ⟨include_str "eh_free_thrown.ub.ll", include_str "eh_free_thrown.ok.ll"⟩
#guard ubWith "__cxa_free_exception: the exception was thrown" freeThrown.ub
#guard verdict freeThrown.ok == .ret 9

/-- `__cxa_throw` of the exception the landing pad received (C++ rethrows with `__cxa_rethrow`,
which is `unsupported`); the control throws a fresh exception and catches it again. -/
def throwTwice : Pair := ⟨include_str "eh_throw_twice.ub.ll", include_str "eh_throw_twice.ok.ll"⟩
#guard ubWith "__cxa_throw: the exception was already thrown" throwTwice.ub
#guard verdict throwTwice.ok == .ret 9

/-- `__cxa_throw` with a stack address as the type-info (a pointer into a block that is not a
global); the control throws `@_ZTIi`. -/
def tinfoLocal : Pair := ⟨include_str "eh_tinfo_local.ub.ll", include_str "eh_tinfo_local.ok.ll"⟩
#guard ubWith "__cxa_throw: not a type-info object" tinfoLocal.ub
#guard verdict tinfoLocal.ok == .ret 9

/-- `__cxa_throw` with a type-info pointer without provenance (`inttoptr`), the other site of the
same message. -/
def tinfoNoprov : Pair := ⟨include_str "eh_tinfo_noprov.ub.ll", include_str "eh_tinfo_noprov.ok.ll"⟩
#guard ubWith "__cxa_throw: not a type-info object" tinfoNoprov.ub
#guard verdict tinfoNoprov.ok == .ret 9

/-- `__cxa_throw` with a destructor pointer without provenance; the control's is null. -/
def dtorNoprov : Pair := ⟨include_str "eh_dtor_noprov.ub.ll", include_str "eh_dtor_noprov.ok.ll"⟩
#guard ubWith "__cxa_throw: invalid destructor pointer" dtorNoprov.ub
#guard verdict dtorNoprov.ok == .ret 9

/-- A second `__cxa_end_catch` after one `__cxa_begin_catch`: nothing is caught any more. -/
def endCatchNone : Pair :=
  ⟨include_str "eh_end_catch_none.ub.ll", include_str "eh_end_catch_none.ok.ll"⟩
#guard ubWith "__cxa_end_catch: no caught exception" endCatchNone.ub
#guard verdict endCatchNone.ok == .ret 9

/-- `llvm.eh.typeid.for` of a stack address; the control's argument is `@_ZTIi`. -/
def typeidLocal : Pair := ⟨include_str "eh_typeid_local.ub.ll", include_str "eh_typeid_local.ok.ll"⟩
#guard ubWith "llvm.eh.typeid.for: not a type-info global" typeidLocal.ub
#guard verdict typeidLocal.ok == .ret 0

/-- `llvm.eh.typeid.for` of a pointer without provenance, the other site of the same message. -/
def typeidNoprov : Pair :=
  ⟨include_str "eh_typeid_noprov.ub.ll", include_str "eh_typeid_noprov.ok.ll"⟩
#guard ubWith "llvm.eh.typeid.for: not a type-info global" typeidNoprov.ub
#guard verdict typeidNoprov.ok == .ret 0

/-- `__cxa_free_exception(ptr poison)`: a poison argument to a C++ runtime function. -/
def poisonArg : Pair := ⟨include_str "eh_poison_arg.ub.ll", include_str "eh_poison_arg.ok.ll"⟩
#guard ubWith "poison argument to a C++ runtime function" poisonArg.ub
#guard verdict poisonArg.ok == .ret 0

/-- `__cxa_throw` declared `nounwind` (`envStep`; LangRef `nounwind`); the control is not. -/
def nounwind : Pair := ⟨include_str "eh_nounwind.ub.ll", include_str "eh_nounwind.ok.ll"⟩
#guard ubWith "@__cxa_throw unwound, but is nounwind" nounwind.ub
#guard verdict nounwind.ok == .ret 9

/-! ## Exit processing (`Callback.beginExit`, `Callback.exitStep`) -/

/-- An exit handler that calls `exit`: exit processing began when `main` returned, so this is a
second call of `exit` (C17 7.22.4.4p2); the control's handler returns. -/
def exitTwice : Pair := ⟨include_str "exit_twice.ub.ll", include_str "exit_twice.ok.ll"⟩
#guard ubWith "exit: exit processing has already begun (C17 7.22.4.4p2)" exitTwice.ub
#guard verdict exitTwice.ok == .ret 0

/-- `exit` declared `nocallback` with a handler registered: running it calls back into the module;
the control's `exit` runs the handler and exits with status 3. -/
def exitNocallback : Pair :=
  ⟨include_str "exit_nocallback.ub.ll", include_str "exit_nocallback.ok.ll"⟩
#guard ubWith "exit: the exit handlers call back into the module, but nocallback forbids it"
  exitNocallback.ub
#guard verdict exitNocallback.ok == .exit 3

/-- A global variable registered as an exit handler; the control registers a function. -/
def atexitGlobal : Pair := ⟨include_str "atexit_global.ub.ll", include_str "atexit_global.ok.ll"⟩
#guard ubWith "exit handler: not a function" atexitGlobal.ub
#guard verdict atexitGlobal.ok == .ret 0

/-- Whether the run of `src` is `unsupported` with a message containing `needle`. -/
def unsuppWith (needle src : String) : Bool :=
  match verdict src with
  | .unsupported what => hasSub what needle
  | _ => false

/-- A handler pointer without provenance at a nonzero address, which `inttoptr` may have based on a
function the semantics does not track: `unsupported`, as a call through one is
(`Callback.handlerRefusal`); at address 0 it designates no function: UB (an invalid argument of
`__cxa_atexit`, C17 7.1.4p1), and so is a null pointer. -/
def atexitNoprov : Pair := ⟨include_str "atexit_noprov.ub.ll", include_str "atexit_noprov.ok.ll"⟩
#guard unsuppWith "exit handler: a pointer without provenance (inttoptr)" atexitNoprov.ub
#guard verdict atexitNoprov.ok == .ret 0
#guard ubWith "exit handler: not a function, a null pointer"
  (atexitNoprov.ub.replace "inttoptr i64 8" "inttoptr i64 0")
#guard ubWith "exit handler: not a function (an invalid argument of __cxa_atexit"
  (atexitNoprov.ub.replace "ptr %t, ptr null, ptr null" "ptr null, ptr null, ptr null")

/-- A handler of type `i32 (i32)`, which the runtime calls as `void (ptr)`: LangRef leaves a call
at another type to the target and C17's rule is on C types, so `unsupported`, as for a start
routine (`startPending`); the control's is `void (ptr)`. -/
def atexitTy : Pair := ⟨include_str "atexit_ty.ub.ll", include_str "atexit_ty.ok.ll"⟩
#guard unsuppWith "exit handler: a function whose type is not void (ptr)" atexitTy.ub
#guard verdict atexitTy.ok == .ret 0

/-! ## Environment frames (`EnvFrame.step`, `envExcEffects`) -/

/-- The C++ runtime's unmodelled exit functions (`Eh.unmodelled?`) are refused after the boundary
checks of the call (`Decl.envRefusal?`, `EnvFrame.step`): a poison argument of a `noundef`
parameter is UB first; without it, `unsupported`. -/
def threadAtexit (arg : String) : String := s!"
declare i32 @__cxa_thread_atexit(ptr noundef, ptr, ptr)
define void @h(ptr %o) \{
  ret void
}
define i32 @main() \{
  %r = call i32 @__cxa_thread_atexit(ptr {arg}, ptr null, ptr null)
  ret i32 0
}"
#guard ubWith "violates noundef" (threadAtexit "poison")
#guard unsuppWith "call to @__cxa_thread_atexit: thread_local destructors" (threadAtexit "@h")

/-- An external function declared `noreturn`, `willreturn` and `nounwind`: no end of the call is
defined (`FnAttrs.envNoAction`: a return breaks `noreturn`, an unwind `nounwind`, anything else
`willreturn`), so the call is UB whatever the environment answers, judged in the first step's
checks; without `noreturn` it returns. -/
def noActions : Pair :=
  ⟨include_str "env_noreturn_willreturn.ub.ll", include_str "env_noreturn_willreturn.ok.ll"⟩
#guard ubWith "no action ends it" noActions.ub
#guard verdict noActions.ok == .ret 0

/-- The interpreter-only cap on the environment's writes to a caught exception's thrown value
(`envGuard`, `SemCfg.bulkLimit`). `havoc_exc_cap.ll` holds a 5,000,000-byte exception at a call
of an external function, over `llvm2lean-run`'s 4 MiB cap (its run in the coverage measurement); here
a 100-byte one meets a 64-byte cap, and the reference semantics, without the cap, returns 9. -/
def excCap : String := (include_str "havoc_exc_cap.ll").replace "i64 5000000" "i64 100"
#guard verdict excCap { bulkLimit := some 64 } ==
  .unsupported "environment havoc of 100 bytes: too large for the interpreter"
#guard verdict excCap == .ret 9

end LLVM2Lean.Tests.IR.Sem.Pairs.CoverageRuntime
