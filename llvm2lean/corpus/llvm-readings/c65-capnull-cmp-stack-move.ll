; As `c64`, the comparing callee's parameter `captures(address_is_null)`: MemCpyOpt counts any
; address component, `address_is_null` included, as an address capture (`capturesAddress`) and
; keeps both `alloca`s (`c65-capnull-cmp-stack-move.memcpyopt.ll`); no pass reads
; `address_is_null` apart from `address`.
; CLANG: no
; LangRef c46feed:1551, :1569: `address_is_null` captures only whether the address is null; no
; consequence is stated for a breach. Ours (0.2.0): `unsupported` (`StG.cmpCaptureBarred`); the
; reading this case supports: defined (llubi), exit 0.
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
define i32 @probe(ptr captures(address_is_null) %p) noinline memory(readwrite, argmem: read) {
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
  %r = call i32 @probe(ptr %src)
  %v = load i32, ptr @h
  %s = sub i32 %r, %v
  ret i32 %s
}
