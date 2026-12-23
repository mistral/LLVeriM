; UB: llvm.load.relative loads past the end of its table.
@tab = private constant [2 x i32] [i32 8, i32 -4]
define i32 @main() {
  %p = call ptr @llvm.load.relative.i64(ptr @tab, i64 8)
  ret i32 0
}
declare ptr @llvm.load.relative.i64(ptr, i64)
