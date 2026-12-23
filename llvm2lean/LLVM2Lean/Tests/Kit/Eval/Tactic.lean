import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-!
# Tests of `llvm_eval`

A small module: `div` (`sdiv`), `spin` (an infinite loop), `hello` (`puts` of a string in memory),
`roundtrip` (a store into a stack slot and a load back), `spinmp` (an infinite loop in a
`mustprogress` function, in a module whose memory holds a string); another, without globals: the
same `spinmp`. Each goal form `llvm_eval` knows, runs that read memory contents (a load, a C string
read, the progress detector comparing two memories), and its messages: a false claim (with how the
run ended), a run out of fuel, and a claim stuck on an opaque constant.
-/

namespace LLVMKitTests.Eval

open LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Eval

ll_def evalMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [3 x i8] c\"hi\\00\", align 1

define i32 @div(i32 noundef %a, i32 noundef %b) {
entry:
  %q = sdiv i32 %a, %b
  ret i32 %q
}

define void @spin() {
entry:
  br label %loop
loop:
  br label %loop
}

define i32 @hello() {
entry:
  %r = call i32 @puts(ptr noundef @.str)
  ret i32 0
}

define i32 @roundtrip(i32 noundef %x) {
entry:
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define void @spinmp() mustprogress {
entry:
  br label %loop
loop:
  br label %loop
}

declare i32 @puts(ptr noundef)
"

ll_def mpMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define void @spinmp() mustprogress {
entry:
  br label %loop
loop:
  br label %loop
}
"

/-- `div(a, b)`. -/
abbrev divCall (a b : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩

/-- `spin()`. -/
abbrev spinCall : CallTarget := ⟨.fn 1, [], [], {}⟩

/-- `hello()`. -/
abbrev helloCall : CallTarget := ⟨.fn 2, [], [], {}⟩

/-- `roundtrip(x)`. -/
abbrev roundtripCall (x : BitVec 32) : CallTarget := ⟨.fn 3, [.int 32 (.val x)], [], {}⟩

/-- `spinmp()` of `evalMod`, whose memory holds the string `hi`. -/
abbrev spinMpMemCall : CallTarget := ⟨.fn 4, [], [], {}⟩

/-- `spinmp()` of `mpMod`, a silent loop in a `mustprogress` function. -/
abbrev spinMpCall : CallTarget := ⟨.fn 0, [], [], {}⟩

-- a `mustprogress` violation: the run ran out of fuel in a silent cycle that owes progress
example (rd : Excuse) : haveI : Who := Who.main;
    MPViol {} mpMod Orc.zero rd (.call spinMpCall [], initState mpMod) := by
  llvm_eval (fuel := 20)
example : haveI : Who := Who.main; ¬ SafeCallAt {} mpMod spinMpCall (initState mpMod) := by
  llvm_eval (fuel := 20)
-- the same for the safety claim, with the module's alias table
example : haveI : Who := Who.main; ¬ SafeCall mpMod mpMod.aa spinMpCall (initState mpMod) := by
  llvm_eval (fuel := 20)

-- a conjunction, part by part
example : haveI : Who := Who.main;
    HasUB {} evalMod Orc.zero .direct (.call (divCall 7 0) [], initState evalMod) ∧
      ¬ SafeCall mpMod mpMod.aa spinMpCall (initState mpMod) := by
  llvm_eval (fuel := 20)

-- the facade refuted from the start state, with witnesses
example : ∃ a b : BitVec 32, ¬ ∀ s₀ : St, s₀.active = [] →
    haveI : Who := Who.main; SafeCall evalMod evalMod.aa (divCall a b) s₀ := by
  llvm_eval using BitVec.intMin 32, -1

-- `¬ SafeCall` from a given state; `HasUB` at a given oracle (division by zero)
example : haveI : Who := Who.main;
    ¬ SafeCall evalMod evalMod.aa (divCall 7 0) (initState evalMod) := by
  llvm_eval
example : haveI : Who := Who.main;
    HasUB {} evalMod Orc.zero .direct (.call (divCall 7 0) [], initState evalMod) := by
  llvm_eval

-- a returned value: 7 / -2 = -3 (rounding toward zero)
example : ∃ t s', (haveI : Who := Who.main; SemM.machineStep (sem {} evalMod) Orc.zero).Halts
    (.call (divCall 7 (-2)) [], initState evalMod) t (.ok (.ret (.int 32 (.val (-3)))), s') := by
  llvm_eval

-- a plain decidable claim
example : (initState evalMod).active = [] := by llvm_eval

-- a false claim: the message says so, and how the run ended
/--
error: llvm_eval: the claim is false: the kernel reduces the claim to `false`
The run returned, without UB.
-/
#guard_msgs in
example : haveI : Who := Who.main;
    ¬ SafeCall evalMod evalMod.aa (divCall 7 2) (initState evalMod) := by
  llvm_eval

-- out of fuel in a loop that owes no progress: the progress detector compares configurations
-- (memories holding the global string included) and finds no violation, so the claim is false
/--
error: llvm_eval: the claim is false: the kernel reduces the claim to `false`
The run ran out of fuel after 50 steps: raise it (`llvm_eval (fuel := n)`), or the run diverges.
-/
#guard_msgs in
example : haveI : Who := Who.main;
    ¬ SafeCall evalMod evalMod.aa spinCall (initState evalMod) := by
  llvm_eval (fuel := 50)

/-- An opaque function: the kernel cannot unfold it. -/
opaque blackBox : Nat → Nat

-- a claim the kernel is stuck on: the message names the constant, the innermost stuck term and the
-- eliminators waiting on it
/--
error: llvm_eval: the kernel is stuck on the claim: `blackBox` is an opaque constant (`opaque`, `@[extern]`, or a `partial def`): the kernel never unfolds it.
Innermost stuck term:
  blackBox 1
Waiting on it (last 2 eliminators, innermost last): `Nat.rec` ← `blackBox`
-/
#guard_msgs in
example : blackBox 1 = 2 := by llvm_eval

/-! Runs that read memory contents: `Mem.contents` is a tree map, whose lookups the kernel
evaluates. -/

-- a C string read: `puts` reads `hi` from the global, then `hello` returns 0
example : ∃ t s', (haveI : Who := Who.main; SemM.machineStep (sem {} evalMod) Orc.zero).Halts
    (.call helloCall [], initState evalMod) t (.ok (.ret (.int 32 (.val 0))), s') := by
  llvm_eval

-- a store into a stack slot and the load back
example : ∃ t s', (haveI : Who := Who.main; SemM.machineStep (sem {} evalMod) Orc.zero).Halts
    (.call (roundtripCall 41) [], initState evalMod) t (.ok (.ret (.int 32 (.val 41))), s') := by
  llvm_eval

-- the progress detector on configurations whose memories hold the string: a `mustprogress`
-- violation, and the call not safe
example (rd : Excuse) : haveI : Who := Who.main;
    MPViol {} evalMod Orc.zero rd (.call spinMpMemCall [], initState evalMod) := by
  llvm_eval (fuel := 20)
example : haveI : Who := Who.main;
    ¬ SafeCall evalMod evalMod.aa spinMpMemCall (initState evalMod) := by
  llvm_eval (fuel := 20)

end LLVMKitTests.Eval
