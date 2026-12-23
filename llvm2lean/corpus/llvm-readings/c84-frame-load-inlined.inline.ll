; ModuleID = 'c84-frame-load-inlined.ll'
source_filename = "c84-frame-load-inlined.ll"

define i32 @main() {
  %a.i = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a.i)
  store i32 7, ptr %a.i, align 4
  call void @llvm.lifetime.end.p0(ptr %a.i)
  %v = load i32, ptr %a.i, align 4
  %f = freeze i32 %v
  %c = icmp eq i32 %f, 7
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #0

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #0

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
