; A `captures(none)` callee that only compares its pointer with null, in a caller where both folds
; act: InstCombine's `foldAllocaCmp` folds `main`'s comparison of `%a` (also passed to the callee)
; with a loaded pointer to false (`c68-capnone-nullchk.instcombine.ll`), and MemCpyOpt's stack move
; merges `%dst` into `%src` (`c68-capnone-nullchk.memcpyopt.ll`). The null checks reveal whether the
; address is null only; neither transformation changes what the run observes.
; CLANG: no
; LangRef c46feed:3956-3957, :1551, :1569: a check against null captures `address_is_null`, which
; `captures(none)` excludes; no consequence is stated for a breach. Ours (0.2.0): `unsupported`
; (`StG.cmpCaptureBarred`); the reading this case supports: defined (llubi), exit 40.
; PASSES: instcombine memcpyopt
@g = global i64 0
@h = global i32 0
@gp = global ptr null
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @publish(ptr captures(address) %p) noinline memory(readwrite, argmem: read) {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g
  %v = load i32, ptr %p
  store i32 %v, ptr @h
  ret void
}
define i32 @isnull(ptr captures(none) %p) noinline memory(none) {
  %c = icmp eq ptr %p, null
  %r = zext i1 %c to i32
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32, align 4
  %src = alloca [3 x i32], align 4
  %dst = alloca [3 x i32], align 4
  %n0 = call i32 @isnull(ptr %a)
  %q = load ptr, ptr @gp
  %c = icmp eq ptr %a, %q
  %c1 = zext i1 %c to i32
  store [3 x i32] [i32 10, i32 20, i32 30], ptr %src, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr align 4 %src, i64 12, i1 false)
  call void @publish(ptr %dst)
  %n1 = call i32 @isnull(ptr %src)
  %v = load i32, ptr @h
  %b1 = shl i32 %c1, 1
  %b2 = shl i32 %n1, 2
  %t0 = or i32 %n0, %b1
  %t1 = or i32 %t0, %b2
  %t2 = add i32 %t1, %v
  %r = add i32 %t2, 30
  ret i32 %r
}
