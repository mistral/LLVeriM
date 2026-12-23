import SvComp.Canonical

/-!
# Termination: programs the checker refutes

FVM's `TStep.check` on `SemM.machineStep` for small modules under the termination configuration.
A run that halts in a bad outcome for termination (`Outcome.termBad`) refutes the canonical target
(`Terminates.not_of_check_bad`: `¬ Terminates m`), as does a lasso (`Terminates.not_of_check_lasso`):
address-space exhaustion in a loop and in a recursion (`oom`), signed overflow whose poison reaches
a branch (`ub`), and a loop without exit whose configuration repeats (`lasso`). A counting loop
halts well. The checks are `#guard`s, evaluated by the compiler: the kernel does not reduce
`TStep.check` through an `alloca`.
-/

namespace SvComp.Tests.Termination.Negative

open LLVM2Lean FVM LLVM2Lean.IR

/-- Run `TStep.check` after admission and setup. A `termBad` outcome during setup is reported as
a bad halt (`Terminates.not_of_setup_bad`). -/
def runTermCheck (m : Module) (o : Orc) (fuel : Nat) : Option (TStep.Verdict MEnd) :=
  match admitModule termConfig m with
  | .error _ => none
  | .ok main =>
    match (setup m main).run o St.init with
    | .ret _ (.ok c, s) =>
      some ((SemM.machineStep (sem termConfig m) o).check fuel (.call c rootStack, s))
    | .ret _ (.error e, s) =>
      if Outcome.termBad e then some (.halts (.error e, s)) else none
    | _ => none

/-- Is the verdict a bad outcome of the given kind? -/
def isBad (r : Option (TStep.Verdict MEnd)) (p : Outcome → Bool) : Bool :=
  match r with
  | some (.halts (.error e, _)) => Outcome.termBad e && p e
  | _ => false

def isOom : Outcome → Bool
  | .oom => true
  | _ => false

def isUb : Outcome → Bool
  | .ub _ => true
  | _ => false

def isLasso : Option (TStep.Verdict MEnd) → Bool
  | some (.lasso _ _) => true
  | _ => false

def isTerminated : Option (TStep.Verdict MEnd) → Bool
  | some (.halts (.ok _, _)) => true
  | some (.halts (.error e, _)) => !Outcome.termBad e
  | _ => false

-- A loop whose every iteration allocates a terabyte on the stack: the address space runs out
-- after a few iterations, an `oom` that ends the run. Under a semantics where address-space
-- exhaustion is a defined end, this loop would count as terminating.
svcomp_def allocaLoop "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %loop
loop:
  %p = alloca i8, i64 1099511627776, align 16
  br label %loop
}"

-- Unbounded recursion, each level allocating a terabyte: it ends in `oom`, never by a return.
svcomp_def allocaRec "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(i64 %n) {
entry:
  %p = alloca i8, i64 1099511627776, align 16
  %r = call i32 @f(i64 %n)
  ret i32 %r
}
define i32 @main() {
entry:
  %r = call i32 @f(i64 0)
  ret i32 %r
}"

-- A loop that reaches undefined behaviour: `x + 1` with `nsw` overflows at `INT_MAX`, and the
-- poison reaches the branch.
svcomp_def overflowLoop "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %loop
loop:
  %x = phi i32 [ 2147483646, %entry ], [ %y, %loop ]
  %y = add nsw i32 %x, 1
  %c = icmp sgt i32 %y, 0
  br i1 %c, label %loop, label %done
done:
  ret i32 0
}"

-- A loop without exit: no bad outcome, the run only exhausts its fuel.
svcomp_def spin "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %loop
loop:
  br label %loop
}"

-- A counting loop: the run terminates.
svcomp_def count "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %j, %loop ]
  %j = add nsw i32 %i, 1
  %c = icmp slt i32 %j, 10
  br i1 %c, label %loop, label %done
done:
  ret i32 0
}"

-- A module whose global exceeds the x86-64 address space (`2 ^ 47` bytes): initialisation ends in
-- `oom`, which refutes `Terminates` rather than satisfying it vacuously.
svcomp_def oomGlobal "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@big = global [140737488355328 x i8] zeroinitializer, align 16
define i32 @main() {
entry:
  ret i32 0
}"

-- Admission for termination needs no call target.
#guard match admitModule termConfig allocaLoop with | .ok _ => true | _ => false
#guard match admitModule termConfig allocaRec with | .ok _ => true | _ => false
#guard match admitModule termConfig oomGlobal with | .ok _ => true | _ => false

#guard isBad (runTermCheck allocaLoop Orc.zero 1000) isOom
#guard isBad (runTermCheck allocaRec Orc.zero 1000) isOom
#guard isBad (runTermCheck oomGlobal Orc.zero 1000) isOom
#guard isBad (runTermCheck overflowLoop Orc.zero 1000) isUb
#guard isLasso (runTermCheck spin Orc.zero 1000)
#guard isTerminated (runTermCheck count Orc.zero 1000)

/-- Kernel proof that a module whose globals never fit does not satisfy `Terminates`. -/
theorem oomGlobal_not_terminates : ¬ Terminates oomGlobal := by
  have ha : admitModule termConfig oomGlobal = .ok 0 := by decide +kernel
  have hoom : (match (setup oomGlobal 0).run Orc.zero St.init with
      | .ret _ (.error e, _) => Outcome.termBad e
      | _ => false) = true := by decide +kernel
  cases hr : (setup oomGlobal 0).run Orc.zero St.init with
  | div _ => rw [hr] at hoom; cases hoom
  | ret es p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok _ => rw [hr] at hoom; cases hoom
    | error e =>
      rw [hr] at hoom
      exact Terminates.not_of_setup_bad ha hr hoom

end SvComp.Tests.Termination.Negative
