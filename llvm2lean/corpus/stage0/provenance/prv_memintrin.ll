; Provenance through integers: memset and memcpy intrinsics through round-tripped pointers. Ours:
; ret 7. llubi: ret 7.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %ra = inttoptr i64 %xa to ptr
  %xb = ptrtoint ptr %b to i64
  %rb = inttoptr i64 %xb to ptr
  call void @llvm.memset.p0.i64(ptr %ra, i8 7, i64 8, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr %rb, ptr %ra, i64 8, i1 false)
  %b5 = getelementptr inbounds i8, ptr %b, i64 5
  %v = load i8, ptr %b5, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
