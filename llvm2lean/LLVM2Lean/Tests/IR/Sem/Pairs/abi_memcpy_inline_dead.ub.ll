; llvm.memcpy.inline from a dead alloca into a live one placed at its address (dead blocks occupy
; nothing; docs: pointers, "Admissible layouts and address reuse"): two blocks, one address range,
; so the ranges overlap (LangRef 23.1.3:16065). UB only at a layout where %b reuses %a's addresses
; (an oracle answering 4096 for every placement); the zero oracle places %b past %a.
define i32 @main() {
  %a = alloca [8 x i8], align 8
  call void @llvm.lifetime.end.p0(ptr %a)
  %b = alloca [8 x i8], align 8
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 false)
  ret i32 0
}
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
