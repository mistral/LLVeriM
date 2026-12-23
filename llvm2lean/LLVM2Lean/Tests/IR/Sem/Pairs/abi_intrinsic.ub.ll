; signext on an intrinsic's argument: LLVM's intrinsic table gives no intrinsic an ABI attribute, so
; the call site's is on one side only (LangRef c46feed:1323-1325).
declare i32 @llvm.smax.i32(i32, i32)
define i32 @main() {
  %r = call i32 @llvm.smax.i32(i32 signext 3, i32 7)
  ret i32 %r
}
