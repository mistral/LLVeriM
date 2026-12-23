; ModuleID = 'c32-noalias-ended-alloca.ll'
source_filename = "c32-noalias-ended-alloca.ll"

@gp = global ptr null

; Function Attrs: noinline
define noalias ptr @f() #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

define i32 @main() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  %p = call ptr @f()
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 1, ptr %a, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

attributes #0 = { noinline }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
