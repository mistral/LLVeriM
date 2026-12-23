import LLVM2Lean.Tests.IR.Sem.EndToEnd

/-!
# Atomics on one thread: `nosync` at both orderings of a `cmpxchg`, spurious failure through the step

Programs run end to end (`EndToEnd.runText`: parse, elaborate, check, run), as in
`LLVM2Lean/Tests/IR/Sem/Atomic.lean`:

* `nosync` (`nosyncLate`, `cmpxchgSync`): an atomic access inside a `nosync` function that may
  synchronise, a `cmpxchg` when either of its orderings may, the failure ordering included (LLVM
  accepts a failure ordering stronger than the success one, `monotonic seq_cst`; a failed `cmpxchg`
  is an atomic load at it, `LangRef c46feed:12711-12713`), is `unsupported` in a module that may run
  another thread (`Module.mayRunThreads`: here it declares an external function), after the access's
  own UB, and defined in one that cannot; at `syncscope("singlethread")` neither ordering
  synchronises;
* a `weak` `cmpxchg` whose comparison succeeds fails spuriously at an odd internal answer
  (`spuriousOf`), through the instruction's step and not only through its update.
-/

namespace LLVM2Lean.Tests.IR.Sem.AtomicSync

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.EndToEnd

/-- `inst` inside a `nosync` function, on a location holding `0`, in a module that may run another
thread (`thr`: it declares an external function, which may start one, `Module.mayRunThreads`) or
not. -/
def nosyncProg (inst : String) (thr : Bool := true) : String :=
  (if thr then "declare void @ext()\n" else "") ++ "
define internal i32 @g(ptr %p) nosync {
  " ++ inst ++ "
  ret i32 0
}
define i32 @main() {
  %p = alloca i32, align 4
  store i32 0, ptr %p, align 4
  %r = call i32 @g(ptr %p)
  ret i32 %r
}"

/-- The run is `unsupported` by the `nosync` check (`nosyncLate`, `nosyncWhy`). -/
def nosyncUnsup (r : Except String (Except Outcome Ret)) : Bool :=
  match r with
  | .ok (.error (.unsupported why)) => why == nosyncWhy
  | _ => false

/-! ## `nosync` reads both orderings of a `cmpxchg` -/

-- The comparison fails (memory holds `0`): the access is an atomic load at the failure ordering.
#guard nosyncUnsup (runText (nosyncProg "%x = cmpxchg ptr %p, i32 1, i32 2 monotonic seq_cst") "main")
#guard nosyncUnsup (runText (nosyncProg "%x = cmpxchg ptr %p, i32 1, i32 2 monotonic acquire") "main")
-- The success ordering alone may synchronise: whatever the outcome (the check is static).
#guard nosyncUnsup (runText (nosyncProg "%x = cmpxchg ptr %p, i32 1, i32 2 acquire monotonic") "main")
#guard nosyncUnsup (runText (nosyncProg "%x = cmpxchg ptr %p, i32 0, i32 2 release monotonic") "main")
-- Neither may: defined, whether the comparison fails or succeeds.
#guard result (runText (nosyncProg "%x = cmpxchg ptr %p, i32 1, i32 2 monotonic monotonic") "main") ==
  "0"
#guard result (runText (nosyncProg "%x = cmpxchg ptr %p, i32 0, i32 2 monotonic monotonic") "main") ==
  "0"
-- At the thread's own scope neither ordering synchronises with another thread.
#guard result (runText (nosyncProg
  "%x = cmpxchg ptr %p, i32 1, i32 2 syncscope(\"singlethread\") monotonic seq_cst") "main") == "0"
#guard result (runText (nosyncProg
  "%x = cmpxchg ptr %p, i32 1, i32 2 syncscope(\"singlethread\") seq_cst seq_cst") "main") == "0"

/-! ## `nosync` in a module that cannot run another thread, and the check's order -/

-- No other thread to synchronise with: defined, for every atomic access and a fence.
#guard result (runText (nosyncProg "%x = cmpxchg ptr %p, i32 1, i32 2 monotonic seq_cst" false)
  "main") == "0"
#guard result (runText (nosyncProg "%x = load atomic i32, ptr %p seq_cst, align 4" false) "main") ==
  "0"
#guard result (runText (nosyncProg "store atomic i32 1, ptr %p release, align 4" false) "main") == "0"
#guard result (runText (nosyncProg "%x = atomicrmw add ptr %p, i32 1 acq_rel" false) "main") == "0"
#guard result (runText (nosyncProg "fence seq_cst" false) "main") == "0"
-- The same accesses where another thread may run: `unsupported`.
#guard nosyncUnsup (runText (nosyncProg "%x = load atomic i32, ptr %p seq_cst, align 4") "main")
#guard nosyncUnsup (runText (nosyncProg "store atomic i32 1, ptr %p release, align 4") "main")
#guard nosyncUnsup (runText (nosyncProg "%x = atomicrmw add ptr %p, i32 1 acq_rel") "main")
#guard nosyncUnsup (runText (nosyncProg "fence seq_cst") "main")
-- `monotonic` does not synchronise: defined there too.
#guard result (runText (nosyncProg "%x = load atomic i32, ptr %p monotonic, align 4") "main") == "0"
-- The access's own UB comes first: a misaligned atomic load, then the `nosync` answer.
#guard result (runText (nosyncProg
  "%q = getelementptr i8, ptr %p, i64 1\n  %x = load atomic i32, ptr %q seq_cst, align 4") "main") ==
  "ub"
#guard result (runText (nosyncProg
  "%x = atomicrmw add ptr null, i32 1 seq_cst") "main") == "ub"
-- Outside a `nosync` function the same `cmpxchg` is defined.
#guard result (runText "
define i32 @main() {
  %p = alloca i32, align 4
  store i32 0, ptr %p, align 4
  %x = cmpxchg ptr %p, i32 1, i32 2 monotonic seq_cst
  %v = extractvalue { i32, i1 } %x, 0
  ret i32 %v
}" "main") == "0"

-- `cmpxchgSync`'s classification is that of either ordering.
#guard (cmpxchgSync .monotonic .seqCst .system).maySync
#guard (cmpxchgSync .acquire .monotonic .system).maySync
#guard !(cmpxchgSync .monotonic .monotonic .system).maySync
#guard !(cmpxchgSync .seqCst .seqCst .singleThread).maySync
example : (cmpxchgSync .monotonic .seqCst .system).maySync = true := by
  rw [cmpxchgSync_maySync]; rfl

/-! ## A `weak` `cmpxchg`'s spurious failure, through the step -/

/-- `runText` at oracle `o`. -/
def runTextAt (o : Orc) (src fname : String) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt {} m f [] o with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- A `weak` `cmpxchg 5 → 6` on a location holding `5`: `10 * success + the value after`. -/
def weakCas : String := "
define i32 @main() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %r = cmpxchg weak ptr %p, i32 5, i32 6 monotonic monotonic, align 4
  %ok = extractvalue { i32, i1 } %r, 1
  %n = load i32, ptr %p, align 4
  %z = zext i1 %ok to i32
  %s = mul i32 %z, 10
  %t = add i32 %s, %n
  ret i32 %t
}"

/-- The oracle whose internal answers are all `c`. -/
def intOrc (c : Nat) : Orc := { Orc.zero with int := fun _ => c }

-- At an even answer the comparison's success writes `6`; at an odd one the `cmpxchg` fails
-- spuriously: the flag is clear and memory keeps `5`.
#guard result (runTextAt (intOrc 0) weakCas "main") == "16"
#guard result (runTextAt (intOrc 2) weakCas "main") == "16"
#guard result (runTextAt (intOrc 1) weakCas "main") == "5"
#guard result (runTextAt (intOrc 3) weakCas "main") == "5"
-- A strong `cmpxchg` never fails spuriously.
#guard result (runTextAt (intOrc 1) (weakCas.replace "cmpxchg weak" "cmpxchg") "main") == "16"

end LLVM2Lean.Tests.IR.Sem.AtomicSync
