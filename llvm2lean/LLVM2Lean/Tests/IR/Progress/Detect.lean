import LLVM2Lean.IR.Progress.Detect
import LLVM2Lean.IR.Progress.Rule2
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf

/-!
# Tests for `LLVM2Lean.IR.Progress.Detect`

The detector on toy step functions is tested in `LLVM2Lean/Tests/IR/Progress/Generic.lean`.

* On the LLVM machine, the interpreter's pipeline (parse, elaborate, `Module.wf`, the fuelled
  driver `Exec.run` on `main` at the zero oracle) followed by `Exec.mpAfter` when the fuel runs
  out, on the corpus files `corpus/stage0/fidelity/{infloop,mustprogress}.ll`: the same silent
  loop is `ub` in a `mustprogress` function and stays `timeout` in a plain one. Further cases
  show where the detector is sound but incomplete, and the call-site `mustprogress` case.
* Loops flagged `llvm.loop.mustprogress` in plain functions: a flagged spin is `ub`; a stale flag,
  a flagged loop that ends beside an unflagged spin, and an unflagged spin around a flagged loop
  that ends stay `timeout`; one flagged latch of two makes the loop owe.
* Atomic accesses and fences in a silent cycle (`progAt`): one that may synchronise (an ordering
  stronger than `monotonic`, at the system scope) is progress, `timeout`; a `monotonic` or
  `unordered` access, a fence, a single-thread scope, or a `cmpxchg` with one weak ordering only
  under the reading that counts every atomic operation, `unsupported`; in a loop that owes progress
  the same.
* `outcome`: how a run ends, for a program that reaches `unsupported` (`randUB`), which
  `SafeCallAt` rejects.
-/

namespace LLVM2Lean.Tests.IR.Progress.Detect

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The LLVM machine -/

/-- What the interpreter would report for `main` of `src`: `ret` when the run finishes, `ub` when
the run ran out of `fuel` and the detector (at most `cfuel` steps) found a silent cycle in a
`mustprogress` activation, `unsupported` when the cycle's only steps that may count as progress
are atomic accesses or fences that not every reading counts (`Exec.mpAfterU`), `timeout`
otherwise. -/
def verdict (src : String) (fuel cfuel : Nat) : String :=
  match elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.wf with
    | .error e => s!"wf: {e}"
    | .ok () =>
      match m.funcs.findIdx? (·.name == "main") with
      | none => "no main"
      | some f =>
        let h := (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun (_ : Unit) _ _ => ()) fuel ()).1
        match h with
        | .done .. => "ret"
        | .stuck .. => "stuck"
        | .outOfFuel .. =>
          if (Exec.mpAfter {} m Orc.zero cfuel h).isSome then "ub"
          else if (Exec.mpAfterU {} m Orc.zero cfuel h).isSome then "unsupported"
          else "timeout"

/-- `corpus/stage0/fidelity/infloop.ll`. -/
def infloop : String := "define i32 @main() {
entry:
  br label %h
h:
  br label %h
}
"

/-- `corpus/stage0/fidelity/mustprogress.ll`. -/
def mustprogress : String := "define i32 @main() mustprogress {
entry:
  br label %h
h:
  br label %h
}
"

#guard verdict infloop 1000 1000 == "timeout"
#guard verdict mustprogress 1000 1000 == "ub"

-- The corpus files themselves, read when this file is elaborated (from the package root).
#eval show IO Unit from do
  for (file, expected) in [("corpus/stage0/fidelity/infloop.ll", "timeout"),
                           ("corpus/stage0/fidelity/mustprogress.ll", "ub")] do
    let v := verdict (← IO.FS.readFile file) 1000 1000
    unless v == expected do throw (IO.userError s!"{file}: {v}, expected {expected}")

/-- A loop with an event per iteration is not a silent cycle: the detector stays silent. -/
def putsLoop : String := "
@s = private constant [2 x i8] c\"x\\00\"
declare i32 @puts(ptr)
define i32 @main() mustprogress {
entry:
  br label %h
h:
  %r = call i32 @puts(ptr @s)
  br label %h
}"

#guard verdict putsLoop 1000 1000 == "timeout"

/-- A counter on `i8` comes back to its start after 256 iterations: a cycle of 512 steps, found. -/
def counter (w : Nat) : String := s!"
define i32 @main() mustprogress \{
entry:
  br label %h
h:
  %i = phi i{w} [ 0, %entry ], [ %n, %h ]
  %n = add i{w} %i, 1
  br label %h
}"

#guard verdict (counter 8) 1000 4000 == "ub"
-- On `i64` it would take `2⁶⁴` iterations: `timeout` (incomplete, sound).
#guard verdict (counter 64) 1000 4000 == "timeout"

/-- The silent loop in a `mustprogress` callee of a plain `main`: the shallowest activation of
the cycle is the callee's, which owes progress. -/
def mpCallee : String := "
define void @f() mustprogress {
entry:
  br label %h
h:
  br label %h
}
define i32 @main() {
  call void @f()
  ret i32 0
}"

#guard verdict mpCallee 1000 1000 == "ub"

/-- A `mustprogress` caller waiting on a plain spinning callee: the carve-out, defined. -/
def carveout : String := "
define void @h() {
entry:
  br label %l
l:
  br label %l
}
define i32 @main() mustprogress {
  call void @h()
  ret i32 0
}"

#guard verdict carveout 1000 1000 == "timeout"

/-- `mp → mp → non-mp spin`: UB under the literal reading (`LLVM2Lean/Tests/IR/Progress/Chain.lean`), but
the activation to blame is suspended below the cycle, which the detector does not judge:
`timeout` (incomplete, sound). -/
def chain : String := "
define void @h() {
entry:
  br label %l
l:
  br label %l
}
define void @g() mustprogress {
  call void @h()
  ret void
}
define i32 @main() mustprogress {
  call void @g()
  ret i32 0
}"

#guard verdict chain 1000 1000 == "timeout"

/-- A call-site `mustprogress` on a call of a plain spinner: the spinning activation owes progress
through its call site, read off its caller's frame. -/
def csMP : String := "
define void @h() {
entry:
  br label %l
l:
  br label %l
}
define i32 @main() {
  call void @h() mustprogress
  ret i32 0
}"

#guard verdict csMP 1000 1000 == "ub"

/-- `opt -passes=function-attrs` output of a carve-out example (docs: readings of LangRef,
"willreturn inferred past the carve-out"): `@caller_mp` is `mustprogress willreturn` and waits on
the plain spinner `@spin_nomp`. The `mustprogress` violation is excused by the carve-out (`timeout`
here); the `willreturn` violation is a theorem, not detected
(`LLVM2Lean/Tests/IR/Progress/Modular.lean`, `wr_viol` on the same shape). -/
def willretCarve : String := "
declare void @ext()
define internal void @spin_nomp() noinline {
entry:
  br label %loop
loop:
  br label %loop
}
define internal i32 @caller_mp() mustprogress noinline willreturn {
  call void @spin_nomp()
  ret i32 3
}
define i32 @main() {
  call void @ext()
  %r = call i32 @caller_mp()
  call void @ext()
  ret i32 0
}"

#guard verdict willretCarve 1000 1000 == "timeout"

/-! ### Loops that owe progress (`llvm.loop.mustprogress`)

In functions that are not `mustprogress`: the loop owes progress, not the function. -/

/-- The loop metadata of the sources below. -/
def loopMd : String := "
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.mustprogress\"}"

/-- A C11 `while (n) {}` on a nonzero `n`: the flagged self-loop spins silently, `ub`. -/
def loopSpin : String := "
define i32 @main() {
entry:
  br label %h
h:
  br label %h, !llvm.loop !0
}" ++ loopMd

#guard verdict loopSpin 1000 1000 == "ub"

/-- The flag on the entry block's branch, which ends no back edge (the shape of a stale flag after
optimisation): nothing owes progress, `timeout`. -/
def staleFlag : String := "
define i32 @main() {
entry:
  br label %h, !llvm.loop !0
h:
  br label %h
}" ++ loopMd

#guard verdict staleFlag 1000 1000 == "timeout"

/-- A flagged C11 loop that ends, then `while (1);`, which carries no flag (a constant condition):
the spin owes nothing, `timeout`. -/
def c11Assume : String := "
define i32 @main() {
entry:
  br label %l
l:
  %i = phi i32 [0, %entry], [%j, %l]
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, 3
  br i1 %c, label %l, label %s, !llvm.loop !0
s:
  br label %s
}" ++ loopMd

#guard verdict c11Assume 1000 1000 == "timeout"

/-- An unflagged `while (1)` around a flagged inner loop that ends: the cycle leaves the inner loop
each time, `timeout`. -/
def outerSpin : String := "
define i32 @main() {
entry:
  br label %o
o:
  br label %l
l:
  %i = phi i32 [0, %o], [%j, %l]
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, 3
  br i1 %c, label %l, label %x, !llvm.loop !0
x:
  br label %o
}" ++ loopMd

#guard verdict outerSpin 1000 1000 == "timeout"

/-- The same loops sharing the inner loop's flagged latch, which also ends the outer loop's back
edge: the latch is the outer loop's too, so the outer loop owes progress (as for LLVM, which reads a
loop's identifier off its latches), `ub`. -/
def sharedLatch : String := "
define i32 @main() {
entry:
  br label %o
o:
  br label %l
l:
  %i = phi i32 [0, %o], [%j, %l]
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, 3
  br i1 %c, label %l, label %o, !llvm.loop !0
}" ++ loopMd

#guard verdict sharedLatch 1000 1000 == "ub"

/-- A flagged spin in a callee of a plain `main`: the loop's activation is the callee's, `ub`. -/
def loopCallee : String := "
define void @f(i32 %n) {
entry:
  br label %h
h:
  %c = icmp ne i32 %n, 0
  br i1 %c, label %h, label %e, !llvm.loop !0
e:
  ret void
}
define i32 @main() {
  call void @f(i32 1)
  ret i32 0
}" ++ loopMd

#guard verdict loopCallee 1000 1000 == "ub"

/-- A `mustprogress` caller waiting on a plain callee whose flagged loop ends and which then spins
outside it: the callee owes nothing where it spins, and it excuses its caller, `timeout`. -/
def loopCarveout : String := "
define void @f() {
entry:
  br label %l
l:
  %i = phi i32 [0, %entry], [%j, %l]
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, 3
  br i1 %c, label %l, label %s, !llvm.loop !0
s:
  br label %s
}
define i32 @main() mustprogress {
  call void @f()
  ret i32 0
}" ++ loopMd

#guard verdict loopCarveout 1000 1000 == "timeout"

/-- A loop with two latches, both carrying the flagged loop identifier, spinning through `%b`: the
loop owes progress, `ub`. With only `%a` flagged LLVM finds no loop identifier
(`Loop::getLoopID`): whether the loop owes progress is open (`Module.mpOpen`), so the spin is
`unsupported` at the run (`Exec.mpAfterU`), not at the front end (docs: readings of LangRef, "Loops
flagged llvm.loop.mustprogress"). -/
def twoLatch : String := "
define i32 @main() {
entry:
  br label %h
h:
  %x = phi i32 [1, %entry], [%x, %a], [%x, %b]
  %c = icmp eq i32 %x, 0
  br i1 %c, label %a, label %b
a:
  br label %h, !llvm.loop !0
b:
  br label %h, !llvm.loop !0
}" ++ loopMd

#guard verdict twoLatch 1000 1000 == "ub"
#guard verdict (twoLatch.replace "b:\n  br label %h, !llvm.loop !0" "b:\n  br label %h") 1000
  1000 == "unsupported"

/-! ### Atomic accesses and fences in a silent cycle

A spin on a global flag in a `mustprogress` `main` of a module that does not spawn. -/

/-- The spin, its body `body` (each line indented). -/
def atomicSpin (body : String) : String := s!"
@flag = global i32 0
define i32 @main() mustprogress \{
entry:
  br label %h
h:
{body}
  br label %h
}"

-- An access that may synchronise is progress under every reading: no violation.
#guard verdict (atomicSpin "  %v = load atomic i32, ptr @flag acquire, align 4") 1000 1000 ==
  "timeout"
#guard verdict (atomicSpin "  %v = load atomic i32, ptr @flag seq_cst, align 4") 1000 1000 ==
  "timeout"
#guard verdict (atomicSpin "  store atomic i32 0, ptr @flag release, align 4") 1000 1000 ==
  "timeout"
#guard verdict (atomicSpin "  %v = atomicrmw add ptr @flag, i32 0 acq_rel, align 4") 1000 1000 ==
  "timeout"
#guard verdict (atomicSpin "  %v = cmpxchg ptr @flag, i32 1, i32 1 seq_cst seq_cst, align 4")
  1000 1000 == "timeout"
-- Only C++'s reading counts these: the readings disagree, `unsupported`.
#guard verdict (atomicSpin "  %v = load atomic i32, ptr @flag monotonic, align 4") 1000 1000 ==
  "unsupported"
#guard verdict (atomicSpin "  %v = load atomic i32, ptr @flag unordered, align 4") 1000 1000 ==
  "unsupported"
#guard verdict (atomicSpin "  fence seq_cst") 1000 1000 == "unsupported"
#guard verdict (atomicSpin "  %v = load atomic i32, ptr @flag syncscope(\"singlethread\") seq_cst, align 4")
  1000 1000 == "unsupported"
#guard verdict (atomicSpin "  %v = cmpxchg ptr @flag, i32 1, i32 1 seq_cst monotonic, align 4")
  1000 1000 == "unsupported"
-- A plain access is no progress under any reading: `ub`.
#guard verdict (atomicSpin "  %v = load i32, ptr @flag, align 4") 1000 1000 == "ub"
-- One access that may synchronise in the cycle is enough, beside a weak one.
#guard verdict (atomicSpin "  %v = load atomic i32, ptr @flag monotonic, align 4
  %w = load atomic i32, ptr @flag acquire, align 4") 1000 1000 == "timeout"

/-- The same spin as a loop that owes progress, in a plain function. -/
def atomicLoopSpin (body : String) : String := s!"
@flag = global i32 0
define i32 @main() \{
entry:
  br label %h
h:
{body}
  br label %h, !llvm.loop !0
}" ++ loopMd

#guard verdict (atomicLoopSpin "  %v = load atomic i32, ptr @flag acquire, align 4") 1000 1000 ==
  "timeout"
#guard verdict (atomicLoopSpin "  %v = load atomic i32, ptr @flag monotonic, align 4") 1000 1000 ==
  "unsupported"
#guard verdict (atomicLoopSpin "  %v = load i32, ptr @flag, align 4") 1000 1000 == "ub"

/-- How the run of `main` ends at the zero oracle: the outcome's kind, `ret`, or `timeout`. -/
def outcome (src : String) (fuel : Nat) : String :=
  match elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.wf with
    | .error e => s!"wf: {e}"
    | .ok () =>
      match m.funcs.findIdx? (·.name == "main") with
      | none => "no main"
      | some f =>
        match (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun (_ : Unit) _ _ => ()) fuel ()).1 with
        | .done _ (.error (.unsupported _), _) => "unsupported"
        | .done _ (.error (.ub _), _) => "ub"
        | .done _ (.error _, _) => "other outcome"
        | .done _ (.ok _, _) => "ret"
        | .stuck .. => "stuck"
        | .outOfFuel .. => "timeout"

/-- A program whose out-of-bounds store is UB for almost every value of `rand()`, but the run
stops at the call of `@rand` (a standard-library function without built-in semantics) with
`unsupported`. `SafeCallAt` is `False` on it, not vacuously true. -/
def randUB : String := "
declare i32 @rand()
define i32 @main() {
  %a = alloca [4 x i32]
  %i = call i32 @rand()
  %p = getelementptr inbounds [4 x i32], ptr %a, i32 0, i32 %i
  store i32 0, ptr %p
  ret i32 0
}"

#guard outcome randUB 1000 == "unsupported"

-- A module with a loop whose latches disagree is no longer refused: a run's decided UB before the
-- open loop is UB (a store to null).
#guard outcome ((twoLatch.replace "b:\n  br label %h, !llvm.loop !0" "b:\n  br label %h").replace
  "entry:\n  br label %h" "entry:\n  store i32 0, ptr null\n  br label %h") 1000 == "ub"

/-- **Soundness of the interpreter's `ub`**: whenever the driver runs out of fuel and the detector
hits, the reference semantics has a `mustprogress` violation, a function's or a loop's, from the
configuration the setup produced, under both readings. -/
example (m : Module) (setup : M CallTarget) (o : Orc) (fuel cfuel : Nat) (h : Exec.Halt Event MCfg MEnd)
    (w : Nat × Nat) (hrun : Exec.run {} m setup o (fun (_ : Unit) _ _ => ()) fuel () = (h, ()))
    (hd : Exec.mpAfter {} m o cfuel h = some w) :
    ∃ l c s, (setup.run o St.init : T Event _) = .ret l (.ok c, s) ∧
      (MPViol {} m o .direct (.call c rootStack, s) ∨
        LoopMPViol {} m o .direct (.call c rootStack, s)) :=
  Exec.mpAfter_sound hrun hd

/-- **What the interpreter's `unsupported` on a cycle claims**: a violation under the reading with
more UB, which `SafeCallAt` excludes. -/
example (m : Module) (setup : M CallTarget) (o : Orc) (fuel cfuel : Nat) (h : Exec.Halt Event MCfg MEnd)
    (w : Nat × Nat) (hrun : Exec.run {} m setup o (fun (_ : Unit) _ _ => ()) fuel () = (h, ()))
    (hd : Exec.mpAfterU {} m o cfuel h = some w) :
    ∃ l c s, (setup.run o St.init : T Event _) = .ret l (.ok c, s) ∧
      (MPViol {} m o .direct (.call c rootStack, s) ∨
        LoopMPViol {} m o .direct (.call c rootStack, s)) :=
  Exec.mpAfterU_sound hrun hd

end LLVM2Lean.Tests.IR.Progress.Detect
