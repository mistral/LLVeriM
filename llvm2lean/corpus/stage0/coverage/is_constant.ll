; Defined: llvm.is.constant folds to true or false; the result is not used.
@g = global i32 0
define i32 @main() {
  %a = call i1 @llvm.is.constant.i32(i32 7)
  %b = call i1 @llvm.is.constant.p0(ptr @g)
  ret i32 0
}
declare i1 @llvm.is.constant.i32(i32)
declare i1 @llvm.is.constant.p0(ptr)
