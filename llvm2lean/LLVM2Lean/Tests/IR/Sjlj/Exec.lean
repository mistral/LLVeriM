import LLVM2Lean.IR.Sjlj.Exec
import LLVM2Lean.Frontend.LLDef

/-!
# Non-local jumps: the executable driver

`ExecJ.run` and `runPJ` (`IR/Sjlj/Exec.lean`) on hand-written modules: the round trip of a jump
through a callee, a value of 0 read as 1, a jump through a buffer whose recording activation has
returned (UB, the start frame stops it), a run cut by its fuel, and a module without a jump
primitive, whose run on the jump machine is the plain machine's (`Exec.run`), output and end alike.
-/

namespace LLVM2Lean.Tests.IR.Sjlj.ExecT

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sjlj

ll_def jmpLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn nounwind
define void @jumper(ptr %b, i32 %v) {
  call void @longjmp(ptr %b, i32 %v)
  unreachable
}
define i32 @main() {
entry:
  %b = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  %p = call i32 @puts(ptr @s)
  call void @jumper(ptr %b, i32 7)
  unreachable
second:
  ret i32 %r
}
define i32 @zero() {
entry:
  %b = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b, i32 0)
  unreachable
second:
  ret i32 %r
}
define ptr @record(ptr %b) {
  %r = call i32 @_setjmp(ptr %b) returns_twice
  ret ptr %b
}
define i32 @stale() {
  %b = alloca [200 x i8]
  %q = call ptr @record(ptr %b)
  call void @longjmp(ptr %q, i32 1)
  unreachable
}
"

ll_def plainLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@s = private constant [3 x i8] c\"ok\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %p = call i32 @puts(ptr @s)
  ret i32 5
}
"

/-- The function of `m` named `name`. -/
def fnOf (m : Module) (name : String) : FnId := (m.funcs.findIdx? (·.name == name)).getD 0

/-- How a run of `name` on the jump machine ended, read as the plain machine's (`haltOf`), with
its output: `ret N` for an `i32` result, `ub`, `unsupported`, `fuel` for a run cut by its fuel,
`other`. -/
def runJT (m : Module) (name : String) (fuel : Nat := 100000) : String × String :=
  let (h, _) := ExecJ.run {} m (Exec.callSetup m (fnOf m name) []) Orc.zero
    (fun (_ : Unit) _ _ => ()) fuel ()
  match haltOf h with
  | .done evs (r, _) =>
    let out := String.fromUTF8! (Exec.stdout evs)
    match r with
    | .ok (.ret (.int 32 (.val x))) => (s!"ret {x.toInt}", out)
    | .error (.ub _) => ("ub", out)
    | .error (.unsupported _) => ("unsupported", out)
    | _ => ("other", out)
  | .outOfFuel evs _ => ("fuel", String.fromUTF8! (Exec.stdout evs))
  | .stuck _ => ("other", "")

-- The round trip: `puts` runs once, the jump lands with its value.
#guard runJT jmpLL "main" == ("ret 7", "hi\n")
-- A value of 0 lands as 1 (C17 7.13.2.1p4).
#guard runJT jmpLL "zero" == ("ret 1", "")
-- The recording activation has returned: the jump reaches the start frame, UB (C17 7.13.2.1p2).
#guard (runJT jmpLL "stale").1 == "ub"
-- Cut by its fuel: the halt keeps the output so far.
#guard (runJT jmpLL "main" 2).1 == "fuel"

-- `runPJ` with a summary is `ExecJ.run` with an observer that reads it (`runJ_eq_runPJ`): the
-- step count of the round trip, read either way.
#guard
  let setup := Exec.callSetup jmpLL (fnOf jmpLL "main") []
  (runPJ {} jmpLL setup Orc.zero (fun _ => 1) (fun (n : Nat) k _ => n + k) 100000 0).2 ==
    (ExecJ.run {} jmpLL setup Orc.zero (fun (n : Nat) _ _ => n + 1) 100000 0).2

-- A module without a jump primitive: the jump machine's run is the plain machine's, its output
-- and its end.
#guard plainLL.usesJumps == false
#guard
  let setup := Exec.callSetup plainLL (fnOf plainLL "main") []
  let (hj, _) := ExecJ.run {} plainLL setup Orc.zero (fun (_ : Unit) _ _ => ()) 1000 ()
  let (hp, _) := Exec.run {} plainLL setup Orc.zero (fun (_ : Unit) _ _ => ()) 1000 ()
  match haltOf hj, hp with
  | .done e (.ok (.ret (.int 32 (.val x))), _), .done e' (.ok (.ret (.int 32 (.val x'))), _) =>
    e.size == e'.size && Exec.stdout e == Exec.stdout e' && x == x' && x.toNat == 5
  | _, _ => false

-- A jump that leaves the outer call is UB.
#guard match endOf (.ok (.inr { buf := (0, 0), bytes := [], val := none }), St.init) with
  | (.error (.ub _), _) => true
  | _ => false

end LLVM2Lean.Tests.IR.Sjlj.ExecT
