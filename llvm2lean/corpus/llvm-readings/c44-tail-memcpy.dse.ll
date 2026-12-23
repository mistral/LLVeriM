; ModuleID = 'c44-tail-memcpy.ll'
source_filename = "c44-tail-memcpy.ll"

@g = global i32 0

define i32 @main() {
  %a = alloca i32, align 4
  tail call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr %a, i64 4, i1 false)
  %v = load i32, ptr @g, align 4
  ret i32 %v
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #0

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
