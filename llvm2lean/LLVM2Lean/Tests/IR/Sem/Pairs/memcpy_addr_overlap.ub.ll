; memcpy from a dead alloca into a live one placed over its addresses, two bytes apart: the ranges
; overlap in the address space (Mem.memcpy). UB only at a layout where %b reuses %a's addresses
; (an oracle answering 4096 for every placement); the zero oracle places %b past %a.
define i32 @main() {
  %a = alloca [8 x i8], align 8
  call void @llvm.lifetime.end.p0(ptr %a)
  %b = alloca [8 x i8], align 8
  %src = getelementptr i8, ptr %a, i64 2
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %src, i64 4, i1 false)
  ret i32 0
}
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
