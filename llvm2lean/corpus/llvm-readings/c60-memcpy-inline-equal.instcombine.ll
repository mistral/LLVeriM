; ModuleID = 'c60-memcpy-inline-equal.ll'
source_filename = "c60-memcpy-inline-equal.ll"

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.inline.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #0

define i32 @main() {
  ret i32 6
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
