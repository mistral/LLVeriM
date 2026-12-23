; ModuleID = 'c119-zero-length-mem-builtin.ll'
source_filename = "c119-zero-length-mem-builtin.ll"

@g = global [4 x i8] zeroinitializer

; Function Attrs: memory(argmem: read)
declare ptr @memcpy(ptr, ptr, i64) #0

; Function Attrs: memory(none)
declare ptr @memmove(ptr, ptr, i64) #1

; Function Attrs: memory(argmem: read)
declare ptr @memset(ptr, i32, i64) #0

define i32 @cp() {
  ret i32 0
}

define i32 @mv() {
  ret i32 0
}

define i32 @st() {
  ret i32 0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memmove.p0.p0.i64(ptr writeonly captures(none), ptr readonly captures(none), i64, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #3

attributes #0 = { memory(argmem: read) }
attributes #1 = { memory(none) }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
