; As `c64`, `@probe` also receiving `%src` through a second, unrestricted parameter: the call
; captures `%src` (`captures` applies to its own copy only), and MemCpyOpt alone gives up
; (`c81-capnone-also-unrestricted.memcpyopt.ll`, exit 0). The second parameter is unused, so `-O2`
; infers `captures(none)` for it too and its stack move merges the two `alloca`s
; (`c81-capnone-also-unrestricted.O2.ll`, exit 1), as in `c64`.
; CLANG: no
; LangRef c46feed:1544-1545: `captures` "applies only to the particular copy of the pointer passed
; in this argument". Ours (0.2.0): `unsupported` (`StG.cmpCaptureBarred`).
; PASSES: memcpyopt
@g = global i64 0
@h = global i32 0
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @publish(ptr captures(address) %p) noinline memory(readwrite, argmem: read) {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g
  %v = load i32, ptr %p
  store i32 %v, ptr @h
  ret void
}
define i32 @probe(ptr captures(none) %p, ptr %p2) noinline memory(readwrite, argmem: read) {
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
  %r = call i32 @probe(ptr %src, ptr %src)
  %v = load i32, ptr @h
  %s = sub i32 %r, %v
  ret i32 %s
}
