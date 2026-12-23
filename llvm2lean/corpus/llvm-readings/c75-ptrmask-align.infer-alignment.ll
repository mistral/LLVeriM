; ModuleID = 'c75-ptrmask-align.ll'
source_filename = "c75-ptrmask-align.ll"

@keep = global ptr null

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #0

; Function Attrs: noinline
define void @sink(ptr %x) #1 {
  store ptr %x, ptr @keep, align 8
  ret void
}

define i32 @main() {
  %a = alloca [64 x i8], align 4
  %p = getelementptr i8, ptr %a, i64 20
  %q = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 -16)
  call void @sink(ptr %a)
  store i32 7, ptr %q, align 16
  call void @sink(ptr %a)
  %v = load i32, ptr %q, align 16
  ret i32 %v
}

attributes #0 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #1 = { noinline }
