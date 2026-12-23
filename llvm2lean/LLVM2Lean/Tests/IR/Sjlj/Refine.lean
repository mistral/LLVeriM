import LLVM2Lean.IR.Sjlj.Refine
import LLVM2Lean.Frontend.LLDef

/-!
# Refinement for modules that jump

The call-graph predicate on a module whose `main` calls `_setjmp` and `longjmp`: the set of its
helpers that call only each other is closed (`callClosedB`), and the calls into it refine the plain
semantics of `forJumps` both ways with no other hypothesis; a set holding `main`, or a function that
calls a declaration, is not. Then the main theorems of `IR/Sjlj/Refine.lean`, pinned to Lean's
three standard axioms: a `sorry` or a new axiom on the way fails here.
-/

namespace LLVM2Lean.Tests.IR.Sjlj.Refine

open LLVM2Lean FVM FVM.SemM LLVM2Lean.IR LLVM2Lean.IR.Sjlj FrameWrap

ll_def refineLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn
declare i32 @puts(ptr)
define i32 @sq(i32 %x) {
  %y = call i32 @twice(i32 %x)
  %z = call i32 @llvm.smax.i32(i32 %y, i32 0)
  ret i32 %z
}
define i32 @twice(i32 %x) {
  %y = add i32 %x, %x
  ret i32 %y
}
define i32 @say(ptr %s) {
  %r = call i32 @puts(ptr %s)
  ret i32 %r
}
define i32 @main() {
  %buf = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %buf) returns_twice
  %c = icmp eq i32 %r, 0
  br i1 %c, label %a, label %b
a:
  %v = call i32 @sq(i32 %r)
  call void @longjmp(ptr %buf, i32 1)
  unreachable
b:
  ret i32 %r
}
declare i32 @llvm.smax.i32(i32, i32)
"

-- The module jumps.
#guard refineLL.usesJumps
-- `sq` and `twice` (functions 0 and 1) call only each other and an intrinsic: closed.
#guard callClosedB refineLL [0, 1]
-- `sq` alone is not: it calls `twice`.
#guard !callClosedB refineLL [0]
-- `say` (2) calls a declaration; `main` (3) calls the primitives.
#guard !callClosedB refineLL [0, 1, 2]
#guard !callClosedB refineLL [0, 1, 3]

/-- The helpers' set is closed under the call graph. -/
theorem helpers_closed : CallClosed refineLL (· ∈ [0, 1]) :=
  callClosed_of_callClosedB (by decide)

/-- A call of `sq` under `semJL` refines the plain call of `forJumps`, and the converse: no
hypothesis beyond the decided predicate. -/
example [Who] (cfg : SemCfg) (args : List Val) :
    RefinedBy (fun _ => False) JumpRet (· = ·)
      (Module.call (H := Mem) cfg refineLL.forJumps { code := .fn 0, args })
      (callBig (semJL cfg refineLL) { code := .fn 0, args }) :=
  semJL_refines_callsIn cfg helpers_closed _ ⟨0, rfl, by simp⟩

example [Who] (cfg : SemCfg) (args : List Val) :
    RefinedBy (fun _ => False) (fun r' r => JumpRet r r') (· = ·)
      (callBig (semJL (H := Mem) cfg refineLL) { code := .fn 0, args })
      (Module.call cfg refineLL.forJumps { code := .fn 0, args }) :=
  call_refines_semJL_callsIn cfg helpers_closed _ ⟨0, rfl, by simp⟩

/-- The same, from `refineLL` itself: on the helpers' calls, the module the wrapper runs agrees
with the original (the bridge), so a triple proved of the plain call of `sq` carries to `semJL`. -/
example [Who] (cfg : SemCfg) (args : List Val) :
    RefinedBy (fun _ => False) JumpRet (· = ·)
      (Module.call (H := Mem) cfg refineLL { code := .fn 0, args })
      (callBig (semJL cfg refineLL) { code := .fn 0, args }) :=
  semJL_refines_call_of_callClosed cfg helpers_closed _ ⟨0, rfl, by simp⟩

example [Who] (cfg : SemCfg) (args : List Val) :
    RefinedBy (fun _ => False) (fun r' r => JumpRet r r') (· = ·)
      (callBig (semJL (H := Mem) cfg refineLL) { code := .fn 0, args })
      (Module.call cfg refineLL { code := .fn 0, args }) :=
  call_refines_semJL_of_callClosed cfg helpers_closed _ ⟨0, rfl, by simp⟩

-- The bridge alone, both ways.
example [Who] (cfg : SemCfg) (args : List Val) :
    RefinedBy (fun _ => False) (· = ·) (· = ·)
      (Module.call (H := Mem) cfg refineLL { code := .fn 1, args })
      (Module.call cfg refineLL.forJumps { code := .fn 1, args }) :=
  forJumps_refines_call_on cfg helpers_closed _ ⟨1, rfl, by simp⟩

example [Who] (cfg : SemCfg) (args : List Val) :
    RefinedBy (fun _ => False) (· = ·) (· = ·)
      (Module.call (H := Mem) cfg refineLL.forJumps { code := .fn 1, args })
      (Module.call cfg refineLL { code := .fn 1, args }) :=
  call_refines_forJumps_on cfg helpers_closed _ ⟨1, rfl, by simp⟩

/-! ## Axioms -/

/-- info: 'LLVM2Lean.IR.Module.reloc_callJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Module.reloc_callJ
/-- info: 'LLVM2Lean.IR.Sjlj.bodies_reloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bodies_reloc
/--
info: 'LLVM2Lean.IR.Sjlj.semJL_refines_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms semJL_refines_call
/--
info: 'LLVM2Lean.IR.Sjlj.call_refines_semJL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms call_refines_semJL
/--
info: 'LLVM2Lean.IR.Sjlj.jumpFreeOn_of_callClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms jumpFreeOn_of_callClosed
/--
info: 'LLVM2Lean.IR.Sjlj.semJL_refines_callsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms semJL_refines_callsIn
/--
info: 'LLVM2Lean.IR.Sjlj.call_refines_semJL_callsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms call_refines_semJL_callsIn
/--
info: 'LLVM2Lean.IR.Sjlj.forJumps_refines_call_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms forJumps_refines_call_on
/--
info: 'LLVM2Lean.IR.Sjlj.call_refines_forJumps_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms call_refines_forJumps_on
/--
info: 'LLVM2Lean.IR.Sjlj.semJL_refines_call_of_callClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms semJL_refines_call_of_callClosed
/--
info: 'LLVM2Lean.IR.Sjlj.call_refines_semJL_of_callClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms call_refines_semJL_of_callClosed
/--
info: 'LLVM2Lean.Tests.IR.Sjlj.Refine.helpers_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms helpers_closed

end LLVM2Lean.Tests.IR.Sjlj.Refine
