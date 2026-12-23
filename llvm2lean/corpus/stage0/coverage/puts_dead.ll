; UB: puts of an alloca after lifetime.end, Libc.readCStr (the object's lifetime has ended); llubi reads its poison bytes (UB).
define i32 @main() {
  %a = alloca [4 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %a)
  store [4 x i8] c"abc\00", ptr %a, align 1
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = call i32 @puts(ptr %a)
  ret i32 0
}
declare i32 @puts(ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
