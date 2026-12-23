; Message passing through a flag of another extent, whose write waits for main's go-ahead: the
; thread main creates stores @x, spins on the relaxed @go, then stores 1 to the i32 flag @f with
; `release`; main loads the flag's low byte with `acquire`, branches on it, then sets @go and joins.
; The i8 load does not access the exact same bytes as the i32 store, so the two race
; (c46feed:4138-4146), whatever the load reads: the load reads poison, and the branch on it is UB.
; The write to @f comes only after main's @go store, which follows the branch: in a run where main
; stops at its UB (silent continuation, `silStep`), the thread spins and never writes @f, so main's
; load races with no write of that run. The runs under the rule alternate between poisoning the
; load (the write never comes, so it does not race) and not (the write comes and races): no
; fixpoint, `unsupported`. Accepting the UB needs the race seen in the run where the load was not
; poisoned (UB from an earlier run's evidence), an open alternative to the race rule's executable
; form. Under every schedule; run with a small fuel (the poisoned runs spin until it runs out).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = global i32 0, align 4
@f = global i32 0, align 4
@go = global i32 0, align 4

define ptr @t(ptr %a) {
entry:
  store i32 1, ptr @x, align 4
  br label %spin
spin:
  %g = load atomic i32, ptr @go monotonic, align 4
  %z = icmp eq i32 %g, 0
  br i1 %z, label %spin, label %rel
rel:
  store atomic i32 1, ptr @f release, align 4
  ret ptr null
}

define i32 @main() {
entry:
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  %v = load atomic i8, ptr @f acquire, align 1
  %c = icmp eq i8 %v, 1
  br i1 %c, label %rd, label %end
rd:
  %y = load i32, ptr @x, align 4
  br label %end
end:
  store atomic i32 1, ptr @go monotonic, align 4
  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
