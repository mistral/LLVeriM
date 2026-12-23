; Unreachable blocks that use constructs the semantics does not support (`fcmp`, `fadd`, inline
; assembly, `va_arg`, `callbr`), values that read themselves or each other in a cycle, and an
; `invoke` result that a phi of its unwind destination reads. LLVM checks every block but no
; dominance in unreachable code, so llvm-as accepts the module; Clang -O0 emits such blocks for a
; label after a `return` ("No predecessors!"). The front end checks what it can of these blocks and
; skips the statements it cannot elaborate, and those that read their results: the code never
; runs.
; main returns 42.

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare i32 @ext()
declare i32 @__gxx_personality_v0(...)

define i32 @h(double %x, ptr %ap) personality ptr @__gxx_personality_v0 {
entry:
  %retval = alloca i32, align 4
  store i32 42, ptr %retval, align 4
  br label %return

lbl:                                              ; No predecessors!
  %c = fcmp olt double %x, 1.000000e+00
  %conv = zext i1 %c to i32
  %s = fadd double %x, 2.000000e+00
  %a = call i32 asm "movl $1, $0", "=r,r"(i32 %conv)
  %v = va_arg ptr %ap, i32
  %sum = add i32 %a, %v
  store i32 %sum, ptr %retval, align 4
  callbr void asm "", "!i"() to label %return [label %return]

loop:                                             ; No predecessors!
  %self = add i32 %self, 1
  %p = add i32 %q, 1
  %q = add i32 %p, 1
  br label %loop

dead:                                             ; No predecessors!
  %r = invoke i32 @ext() to label %ok unwind label %lp

ok:
  ret i32 %r

lp:
  %pr = phi i32 [ %r, %dead ]
  %l = landingpad { ptr, i32 } cleanup
  ret i32 %pr

return:
  %0 = load i32, ptr %retval, align 4
  ret i32 %0
}

define i32 @main() {
entry:
  %call = call i32 @h(double 5.000000e-01, ptr null)
  ret i32 %call
}
