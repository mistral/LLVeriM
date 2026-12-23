import LLVM2Lean.Tests.IR.Sem.EndToEnd

/-!
# A volatile access may end the run

"Volatile operations are permitted to trap. The compiler may not assume that execution will
continue after a volatile operation" (`LangRef c46feed:4076-4077`). Each volatile access the
semantics runs (`load`, `store`, `cmpxchg`, `atomicrmw`, and `llvm.memcpy`, `llvm.memmove` or
`llvm.memset` with `isvolatile`) emits its `sideeffect` event, then reads one environment answer
(`volatileTraps`, `IR/Sem/Inst.lean`; a memory intrinsic after the plain operation's checks,
`volatileAfter`): an answer that decodes to `EnvAct.abort` (`3` modulo `6`)
ends the run with a trap, any other continues. A trap is a defined end of the run, not UB.

So `store volatile; unreachable` is not refined by `unreachable`: under an environment oracle that
answers `3`, the source traps after its event, a run that is not UB, while the target is UB under
every oracle; refinement shares the environment oracle (`FVM.SemM.RefinedBy`). The plain store is
refined by `unreachable`: it reads no answer, so it is UB under every oracle. LLVM 23.1.6 agrees:
`opt -O2` keeps each volatile access before an `unreachable` and deletes the plain ones
(`Instruction::willReturn` is false for a volatile operation).
-/

namespace LLVM2Lean.Tests.IR.Sem.VolatileTrap

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The oracles: internal choices zero, every environment answer `k`. -/
def orc (k : Nat) : Orc := ⟨fun _ => 0, fun _ => k⟩

/-- How a run of `@f` (no arguments) of the module `body` ends under the oracles `o`: its events
and its outcome, or `none` if the module does not elaborate or the run diverges. -/
def runF (body : String) (o : Orc) : Option (List Event × Except Outcome Ret) := do
  let .ok m := elaborateText body | none
  let .ok () := m.wf | none
  let some f := m.funcs.findIdx? (·.name == "f") | none
  match runAt {} m f [] o with
  | .ret l (r, _) => some (l, r)
  | .div _ => none

/-- The run is UB, whatever it emitted first. -/
def ub? : Option (List Event × Except Outcome Ret) → Bool
  | some (_, .error (.ub _)) => true
  | _ => false

/-- The run traps after emitting exactly `es`. -/
def trapAfter (es : List Event) : Option (List Event × Except Outcome Ret) → Bool
  | some (l, .error .trap) => l == es
  | _ => false

/-- The run returns after emitting exactly `es`. -/
def retAfter (es : List Event) : Option (List Event × Except Outcome Ret) → Bool
  | some (l, .ok _) => l == es
  | _ => false

def wrap (insts : String) : String := s!"
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
define void @f() \{
  %p = alloca i32, align 4
{insts}
}"

def volStore : String := wrap "  store volatile i32 1, ptr %p, align 4\n  unreachable"
def plainStore : String := wrap "  store i32 1, ptr %p, align 4\n  unreachable"
def volLoad : String := wrap "  %v = load volatile i32, ptr %p, align 4\n  unreachable"
def plainLoad : String := wrap "  %v = load i32, ptr %p, align 4\n  unreachable"
def volMemset : String :=
  wrap "  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 4, i1 true)\n  unreachable"
def plainMemset : String :=
  wrap "  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 4, i1 false)\n  unreachable"
def onlyUnreachable : String := wrap "  unreachable"

/-! ## The target: `unreachable` is UB under every environment oracle -/

#guard ub? (runF onlyUnreachable (orc 0))
#guard ub? (runF onlyUnreachable (orc 3))

/-! ## `store volatile; unreachable` is not refined by `unreachable` -/

-- The zero answer continues to the `unreachable`: UB, as without the answer (the interpreter's
-- default).
#guard ub? (runF volStore (orc 0))
-- Answer `3` ends the run with a trap after the store's event: not UB, so the target's UB run
-- under the same environment oracle is not admitted.
#guard trapAfter [.sideeffect] (runF volStore (orc 3))
#guard !ub? (runF volStore (orc 3))
-- Control: the plain store reads no answer; UB under both oracles, so `unreachable` refines it.
#guard ub? (runF plainStore (orc 0))
#guard ub? (runF plainStore (orc 3))

/-! ## The same for a volatile `load` and a volatile `llvm.memset` -/

#guard ub? (runF volLoad (orc 0))
#guard trapAfter [.sideeffect] (runF volLoad (orc 3))
#guard ub? (runF plainLoad (orc 0))
#guard ub? (runF plainLoad (orc 3))

#guard ub? (runF volMemset (orc 0))
#guard trapAfter [.sideeffect] (runF volMemset (orc 3))
#guard ub? (runF plainMemset (orc 0))
#guard ub? (runF plainMemset (orc 3))

/-! ## The answer comes after the access's event, one per access -/

-- Two volatile stores, then a return: the zero answers continue, both events are emitted.
def twoStores : String := wrap "  store volatile i32 1, ptr %p, align 4
  store volatile i32 2, ptr %p, align 4
  ret void"
#guard retAfter [.sideeffect, .sideeffect] (runF twoStores (orc 0))
-- The first answer continues, the second ends the run: both events, then the trap.
#guard trapAfter [.sideeffect, .sideeffect]
  (runF twoStores ⟨fun _ => 0, fun n => if n = 0 then 0 else 3⟩)
-- The first answer ends the run: one event, the second store never runs.
#guard trapAfter [.sideeffect] (runF twoStores ⟨fun _ => 0, fun n => if n = 0 then 3 else 0⟩)
-- The answers that decode to `abort` (`3` modulo `6`) end the run; the others continue: the
-- decoder falls back to `ret` for the actions a volatile access cannot take (`volatileAllowed`).
#guard trapAfter [.sideeffect] (runF twoStores (orc 9))
#guard retAfter [.sideeffect, .sideeffect] (runF twoStores (orc 1))
#guard retAfter [.sideeffect, .sideeffect] (runF twoStores (orc 2))
#guard retAfter [.sideeffect, .sideeffect] (runF twoStores (orc 4))
#guard retAfter [.sideeffect, .sideeffect] (runF twoStores (orc 5))
#guard (List.range 12).all fun k => volatileTraps k == (k % 6 == 3)

/-! ## `cmpxchg`, `atomicrmw` and a zero-length `memset` -/

#guard trapAfter [.sideeffect] (runF (wrap "  %o = cmpxchg volatile ptr %p, i32 0, i32 1 seq_cst \
  seq_cst, align 4\n  ret void") (orc 3))
#guard trapAfter [.sideeffect] (runF (wrap "  %o = atomicrmw volatile add ptr %p, i32 1 seq_cst, \
  align 4\n  ret void") (orc 3))
#guard trapAfter [.sideeffect] (runF (wrap "  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 0, \
  i1 true)\n  ret void") (orc 3))
-- Under the zero answer they return.
#guard retAfter [.sideeffect] (runF (wrap "  %o = atomicrmw volatile add ptr %p, i32 1 seq_cst, \
  align 4\n  ret void") (orc 0))

/-! ## The decided UB and the refusals come before the answer -/

-- A volatile store to null is `unsupported` (an address outside the module's memory), whatever
-- the answer: the refusal is before the event and the answer.
#guard match runF (wrap "  store volatile i32 1, ptr null, align 4\n  ret void") (orc 3) with
  | some ([], .error (.unsupported _)) => true
  | _ => false
-- A volatile `llvm.memcpy` whose ranges overlap from different addresses is UB, whatever the
-- answer: the plain operation's decided UB comes before the answer (`volatileAfter`).
def overlapCopy : String := wrap "  %q = getelementptr i8, ptr %p, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 2, i1 true)
  ret void"
#guard ub? (runF overlapCopy (orc 0))
#guard ub? (runF overlapCopy (orc 3))
-- A volatile `llvm.memmove` of the same ranges runs: the zero answer returns, `3` traps.
def overlapMove : String := wrap "  %q = getelementptr i8, ptr %p, i64 1
  call void @llvm.memmove.p0.p0.i64(ptr %q, ptr %p, i64 2, i1 true)
  ret void"
#guard retAfter [.sideeffect] (runF overlapMove (orc 0))
#guard trapAfter [.sideeffect] (runF overlapMove (orc 3))
-- A misaligned volatile store is UB, whatever the answer.
#guard ub? (runF (wrap "  %q = getelementptr i8, ptr %p, i64 1
  store volatile i16 1, ptr %q, align 2\n  ret void") (orc 3))

end LLVM2Lean.Tests.IR.Sem.VolatileTrap
