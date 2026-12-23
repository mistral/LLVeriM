; As `c64`, `main` reading `%src`'s address with `ptrtoaddr` (stored to a global) before the call:
; both addresses are now captured and MemCpyOpt's stack move gives up
; (`c82-capnone-caller-ptrtoaddr.memcpyopt.ll`); the comparison stays false.
; CLANG: no
; LangRef c46feed:3956-3957. Ours (0.2.0): `unsupported` (`StG.cmpCaptureBarred`).
; PASSES: memcpyopt
@g = global i64 0
@h = global i32 0
@g2 = global i64 0
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @publish(ptr captures(address) %p) noinline memory(readwrite, argmem: read) {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g
  %v = load i32, ptr %p
  store i32 %v, ptr @h
  ret void
}
define i32 @probe(ptr captures(none) %p) noinline memory(readwrite, argmem: read) {
  %i = load i64, ptr @g
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  %v = load i32, ptr %p
  %s = add i32 %r, %v
  ret i32 %s
}
define i32 @main() {
  %src = alloca [3 x i32], align 4
  %dst = alloca [3 x i32], align 4
  store [3 x i32] [i32 10, i32 20, i32 30], ptr %src, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr align 4 %src, i64 12, i1 false)
  call void @publish(ptr %dst)
  %sa = ptrtoaddr ptr %src to i64
  store i64 %sa, ptr @g2
  %r = call i32 @probe(ptr %src)
  %v = load i32, ptr @h
  %s = sub i32 %r, %v
  ret i32 %s
}
