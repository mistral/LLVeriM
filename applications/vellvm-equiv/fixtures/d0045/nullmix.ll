; D-0045-b control: two null pointers (one from inttoptr) mixed by llvm.memcpy; LLVM2Lean unsupported (mixed fragments), no claim.
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %z = inttoptr i64 0 to ptr
  %s = alloca ptr, align 8
  %d = alloca ptr, align 8
  store ptr %z, ptr %s, align 8
  store ptr null, ptr %d, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)
  %q = load ptr, ptr %d, align 8
  %c = icmp eq ptr %q, null
  %r = zext i1 %c to i32
  ret i32 %r
}
