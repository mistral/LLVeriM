declare void @llvm.lifetime.start.p0(ptr captures(none))
declare void @llvm.lifetime.end.p0(ptr captures(none))

define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32
  call void @llvm.lifetime.start.p0(ptr %p)
  store i32 5, ptr %p
  call void @llvm.lifetime.end.p0(ptr %p)
  store i32 6, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
