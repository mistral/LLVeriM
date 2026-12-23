import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# End to end: `.ll` text → parse → elaborate → `Module.wf` → run

(docs: fidelity, "llubi as the reference oracle")

Small programs, inlined, run at the zero oracle. Each expected result
was checked against llubi 23.1.3 (`scripts/difftest/oracle.py`; `recurse` needs llubi's
`--max-stack-depth` above its default 256).
-/

namespace LLVM2Lean.Tests.IR.Sem.EndToEnd

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- Parse, elaborate, check and run function `fname` of the module `src` with `args`. -/
def runText (src fname : String) (args : List Val := []) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt {} m f args with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The `i32` result of a run, or a description of how it ended. -/
def result (r : Except String (Except Outcome Ret)) : String :=
  match r with
  | .ok (.ok (.ret (.int 32 (.val x)))) => toString x.toInt
  | .ok (.ok _) => "other value"
  | .ok (.error (.ub _)) => "ub"
  | .ok (.error e) => s!"outcome {repr e}"
  | .error e => s!"error: {e}"

def gcd : String := "
define i32 @gcd(i32 noundef %0, i32 noundef %1) {
  br label %3
3:
  %.01 = phi i32 [ %1, %2 ], [ %6, %5 ]
  %.0 = phi i32 [ %0, %2 ], [ %.01, %5 ]
  %4 = icmp ne i32 %.01, 0
  br i1 %4, label %5, label %7
5:
  %6 = urem i32 %.0, %.01
  br label %3
7:
  ret i32 %.0
}"

#guard result (runText gcd "gcd" [.int 32 (.val 48), .int 32 (.val 18)]) == "6"

def recurse : String := "
define i32 @f(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = call i32 @f(i32 %m)
  %r1 = add i32 %r, 1
  ret i32 %r1
}
define i32 @main() {
  %r = call i32 @f(i32 1000)
  %t = and i32 %r, 255
  ret i32 %t
}"

#guard result (runText recurse "main") == "232"

def divzero : String := "
define i32 @main() {
  %z = add i32 0, 0
  %d = sdiv i32 10, %z
  ret i32 %d
}"

#guard result (runText divzero "main") == "ub"

def unreach : String := "
define i32 @main() {
  unreachable
}"

#guard result (runText unreach "main") == "ub"

/-- A loop over an alloca'd array: memory, `getelementptr`, `phi`. -/
def arraySum : String := "
define i32 @main() {
entry:
  %a = alloca [4 x i32], align 16
  %p0 = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 0
  store i32 1, ptr %p0, align 4
  %p1 = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 1
  store i32 2, ptr %p1, align 4
  %p2 = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 2
  store i32 3, ptr %p2, align 4
  %p3 = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 3
  store i32 4, ptr %p3, align 4
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %p = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 %i
  %v = load i32, ptr %p, align 4
  %s1 = add nsw i32 %s, %v
  %i1 = add nuw nsw i64 %i, 1
  %c = icmp ult i64 %i1, 4
  br i1 %c, label %loop, label %done
done:
  ret i32 %s1
}"

#guard result (runText arraySum "main") == "10"

/-- Reading one past the end of the array is UB. -/
def oob : String := "
define i32 @main() {
  %a = alloca [4 x i32], align 16
  %p = getelementptr [4 x i32], ptr %a, i64 0, i64 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}"

#guard result (runText oob "main") == "ub"

/-- Loading through a pointer to a returned function's alloca: the callee's frame ended its block
(dead, not freed), so the load reads poison (`LangRef c46feed:3830-3832`), which `main` returns. -/
def danglingRet : String := "
define ptr @g() {
  %x = alloca i32, align 4
  store i32 7, ptr %x, align 4
  ret ptr %x
}
define i32 @main() {
  %p = call ptr @g()
  %v = load i32, ptr %p, align 4
  ret i32 %v
}"

#guard (match runText danglingRet "main" with
  | .ok (.ok (.ret (.int 32 .poison))) => true
  | _ => false)

/-- Storing through it is UB: a store to a stack object outside its lifetime. -/
def danglingStore : String := "
define ptr @g() {
  %x = alloca i32, align 4
  ret ptr %x
}
define i32 @main() {
  %p = call ptr @g()
  store i32 1, ptr %p, align 4
  ret i32 0
}"

#guard result (runText danglingStore "main") == "ub"

end LLVM2Lean.Tests.IR.Sem.EndToEnd
