import LLVM2Lean.Tests.IR.Progress.ThreadLib

/-!
# Built-ins that may synchronise, and `mustprogress`

(docs: readings of LangRef, "Allocation calls and progress"; readings of LangRef, "Progress through
atomics and built-ins")

A built-in that may synchronise with another thread (`Libc.Fn.maySync`: the allocation functions,
C17 7.22.3p2; the output functions) emits no event when it writes nothing. Its call counts as
progress under the reading with less UB only (`Decl.countsAs`, `progAt .transitive`), so a silent
cycle whose only such steps are its calls is a run the readings do not decide (`MPUndecided`): no
UB claim. Under `allockind` the call counts under neither reading: LangRef lets every such call be
served from a side-effect-free allocator (`LangRef c46feed:2155-2160`), and that choice leaves the
cycle silent, UB under both. LLVM's InferFunctionAttrs gives `allockind` to `malloc`, `calloc`,
`realloc` and `free` by name (`Decl.allocKindLib`), so their declarations carry it unless they are
`nobuiltin` or `optnone` (`FnAttrs.noInfer`), a reading that follows LLVM 23.1.6 (docs: readings of
LangRef, "Allocation calls and progress"). The C++ allocation functions and the output functions get
no `allockind` from it and still count under the reading with less UB. A built-in that cannot
synchronise (`strlen`) never counts.

The step-level split is pinned on the frame that runs the built-in (`progAt` at each reading); the
interpreter's verdicts on the allocating spins are unchanged (`timeout`: each `malloc` makes a new
block, so no configuration recurs). A spin on `free(null)` recurs: the detector answers
`ub` when the declaration carries `allockind`, written or given by name, and `unsupported` under
`nobuiltin`.
-/

namespace LLVM2Lean.Tests.IR.Progress.SyncBuiltins

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Progress.Detect (verdict)

/-- A `mustprogress` `main` that allocates and frees a block at every round, the declarations
carrying `malloc`'s attributes `mallocAttrs` and `free`'s parameters and attributes `freeSig`. -/
def allocSpin (mallocAttrs : String := "") (freeSig : String := "(ptr)") : String := s!"
declare ptr @malloc(i64){mallocAttrs}
declare void @free{freeSig}
define i32 @main() mustprogress \{
entry:
  br label %h
h:
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  br label %h
}"

/-- The same with both declarations `nobuiltin`: LLVM gives them no `allockind`. -/
def allocSpinNB : String := allocSpin " nobuiltin" "(ptr) nobuiltin"

/-- The same under `allockind`: both calls are subject to allocation elision. -/
def allocSpinKind : String :=
  allocSpin " allockind(\"alloc,uninitialized\")" "(ptr allocptr) allockind(\"free\")"

/-- Whether the step of an environment frame of the declaration `name` of `src` (not in exit
processing) counts as progress under reading `rd` (`progAt`). -/
def progAtDecl (src name : String) (rd : Excuse) : Option Bool :=
  match elaborateText src with
  | .error _ => none
  | .ok m => (m.decls.findIdx? (·.name == name)).map fun i =>
    progAt rd m (.exec (.env { decl := i, args := [] }) [], ({ mem := Mem.empty } : St))

/-- `Module.hasProgSteps` of `src`. -/
def progSteps (src : String) : Option Bool :=
  match elaborateText src with
  | .error _ => none
  | .ok m => some m.hasProgSteps

-- Without a written `allockind`, the library names carry LLVM's: the calls count under neither
-- reading, and the module's violations are those that count only events: UB under both.
#guard progAtDecl (allocSpin) "malloc" .transitive == some false
#guard progAtDecl (allocSpin) "free" .transitive == some false
#guard progSteps (allocSpin) == some false
-- Under `nobuiltin` LLVM gives them nothing: they count under the reading with less UB only.
#guard progAtDecl allocSpinNB "malloc" .transitive == some true
#guard progAtDecl allocSpinNB "malloc" .direct == some false
#guard progAtDecl allocSpinNB "free" .transitive == some true
#guard progAtDecl allocSpinNB "free" .direct == some false
#guard progSteps allocSpinNB == some true
-- So under `optnone`, `"no-builtins"` and `"no-builtin-malloc"`.
#guard progAtDecl (allocSpin " optnone noinline") "malloc" .transitive == some true
#guard progAtDecl (allocSpin " \"no-builtins\"") "malloc" .transitive == some true
#guard progAtDecl (allocSpin " \"no-builtin-malloc\"") "malloc" .transitive == some true
-- At another prototype the name is no built-in (TargetLibraryInfo's check): nothing counts.
#guard progAtDecl (allocSpin "" "(ptr, i64)") "free" .transitive == some false
/-- The C++ allocation functions: InferFunctionAttrs gives them no `allockind`, so they count under
the reading with less UB, as before. -/
def newSpin : String := "
declare ptr @_Znwm(i64)
declare void @_ZdlPv(ptr)
define i32 @main() mustprogress {
entry:
  br label %h
h:
  %p = call ptr @_Znwm(i64 4)
  call void @_ZdlPv(ptr %p)
  br label %h
}"
#guard progAtDecl newSpin "_Znwm" .transitive == some true
#guard progAtDecl newSpin "_ZdlPv" .transitive == some true
#guard progAtDecl newSpin "_Znwm" .direct == some false
#guard progSteps newSpin == some true
-- With `allockind`: under neither, so the module has no such step and its violations are those
-- that count only events (`MPViol.of_mpViolFA`): UB under both readings.
#guard progAtDecl allocSpinKind "malloc" .transitive == some false
#guard progAtDecl allocSpinKind "free" .transitive == some false
#guard progSteps allocSpinKind == some false
-- A built-in that cannot synchronise never counts; its silent spin stays UB.
#guard progAtDecl LLVM2Lean.Tests.IR.Progress.ThreadLib.strlenSpin "strlen" .transitive == some false
#guard verdict LLVM2Lean.Tests.IR.Progress.ThreadLib.strlenSpin 1000 1000 == "ub"
-- The interpreter's verdicts are unchanged: no configuration recurs.
#guard verdict (allocSpin) 1000 1000 == "timeout"
#guard verdict allocSpinNB 1000 1000 == "timeout"
#guard verdict allocSpinKind 1000 1000 == "timeout"

/-- A `mustprogress` `main` that spins on `free(null)`, `free`'s declaration being `sig`: the
configuration recurs, so the detector judges it. `free` of null does nothing (C17 7.22.3.3p2), but
the reading is per function: its call counts as `free`'s does. -/
def freeNullSpin (sig : String := "(ptr)") : String := s!"
declare void @free{sig}
define i32 @main() mustprogress \{
entry:
  br label %h
h:
  call void @free(ptr null)
  br label %h
}"

-- `free` carries LLVM's `allockind("free")`: UB under both readings.
#guard verdict (freeNullSpin) 1000 1000 == "ub"
-- Under `nobuiltin`, none: a violation the reading with more UB alone finds, `unsupported`.
#guard verdict (freeNullSpin "(ptr) nobuiltin") 1000 1000 == "unsupported"
-- With `allockind`: UB under both readings.
#guard verdict (freeNullSpin "(ptr allocptr) allockind(\"free\")") 1000 1000 == "ub"

end LLVM2Lean.Tests.IR.Progress.SyncBuiltins
