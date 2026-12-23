; The same intrinsic call without an ABI attribute.
declare i32 @llvm.smax.i32(i32, i32)
define i32 @main() {
  %r = call i32 @llvm.smax.i32(i32 3, i32 7)
  ret i32 %r
}
