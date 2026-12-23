; Casts and exposures the passes move, one entry function each (`main` returns 0); llubi judges
; each cast where it runs and exits 2 from every entry, and reports nullary provenance on each output
; below that moved a cast or deleted an exposure. `eqprop`: GVN's equality propagation gives
; the cast made after the exposure the older equal integer `%z`, whose cast was made before it, and
; merges the two (`GVN.cpp:3100-3200`; `.gvn.ll`, `.inline,gvn.ll`). `licmsink`: LICM sinks the
; exposing `ptrtoint`, unused in the loop, to its exit and hoists the cast to the preheader
; (`LICM.cpp:606-610`, `:927-932`; `.licm.ll`, `.instcombine,gvn.ll`, `.O2.ll`). `deadexp`:
; InstCombine deletes the exposing `ptrtoint` whose result is unused (`.instcombine,gvn.ll`,
; `.O2.ll`). `xfn_callee_assume`: an internal callee's `llvm.assume` of the equality, once inlined,
; lets GVN merge the casts (`.inline,gvn.ll`). `xfn_caller_eq2`: the caller's equality reaches the
; inlined callee's cast (`.inline,gvn.ll`, `.O2.ll`). `xfn_optnone`: the cast and the store in an
; `optnone` function, the unused exposing `ptrtoint` in an internal function that InstCombine
; cleans, so the caller's reload is forwarded across the call (`.instcombine,gvn.ll`, `.O2.ll`,
; which returns 1): one `optnone` function does not keep the passes away from the exposure.
; ENTRIES: eqprop licmsink deadexp xfn_callee_assume xfn_caller_eq2 xfn_optnone
; CLANG: no
; LangRef c46feed ("Pointer Aliasing Rules"). Ours: `unsupported` from every entry, at the use that
; exposure resolves into the `alloca`, the module having definitions that are not `optnone` (R36).
; PASSES: gvn licm instcombine,gvn inline,gvn
@sink = global i64 0
@sinkp = global ptr null
declare void @llvm.assume(i1)
define i64 @id(i64 %x) noinline optnone {
  ret i64 %x
}
define i32 @eqprop() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %p1 = inttoptr i64 %z to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  %c = icmp eq i64 %x, %z
  br i1 %c, label %yes, label %no
yes:
  %p2 = inttoptr i64 %x to ptr
  store i32 2, ptr %p2, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
no:
  ret i32 7
}
define i32 @licmsink() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ 1, %latch ]
  %e = ptrtoint ptr %a to i64
  %k = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %k to ptr
  %second = icmp eq i32 %i, 1
  br i1 %second, label %use, label %latch
use:
  store i32 2, ptr %q, align 4
  br label %latch
latch:
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %head
exit:
  %e.lcssa = phi i64 [ %e, %latch ]
  store i64 %e.lcssa, ptr @sink, align 8
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @deadexp() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %e = ptrtoint ptr %a to i64
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define internal void @check(i64 %x, i64 %z) {
  %c = icmp eq i64 %x, %z
  call void @llvm.assume(i1 %c)
  ret void
}
define i32 @xfn_callee_assume() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %p1 = inttoptr i64 %z to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  call void @check(i64 %x, i64 %z)
  %p2 = inttoptr i64 %x to ptr
  store i32 2, ptr %p2, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define internal i32 @callee(ptr %a) {
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  %y = add i64 %x, 4
  %p2 = inttoptr i64 %y to ptr
  store i32 2, ptr %p2, align 4
  %g = getelementptr i8, ptr %a, i64 4
  %v = load i32, ptr %g, align 4
  ret i32 %v
}
define i32 @xfn_caller_eq2() {
entry:
  %a = alloca [2 x i32], align 4
  %g = getelementptr i8, ptr %a, i64 4
  store i32 1, ptr %g, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %w = add i64 %z, 4
  %p1 = inttoptr i64 %w to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x0 = ptrtoint ptr %a to i64
  %c = icmp eq i64 %x0, %z
  br i1 %c, label %yes, label %no
yes:
  %r = call i32 @callee(ptr %a)
  ret i32 %r
no:
  store volatile i64 7, ptr @sink, align 8
  ret i32 7
}
define internal i64 @expose(ptr %a) {
  %x = ptrtoint ptr %a to i64
  %t = ptrtoaddr ptr %a to i64
  ret i64 %t
}
define internal void @store2(i64 %r) noinline optnone {
  %p = inttoptr i64 %r to ptr
  store i32 2, ptr %p, align 4
  ret void
}
define i32 @xfn_optnone() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %r = call i64 @expose(ptr %a)
  call void @store2(i64 %r)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @main() {
  ret i32 0
}
