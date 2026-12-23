; A global without `align` whose definition another module's may replace (`linkonce_odr`): only
; its type's ABI alignment is known (LLVM `Value::getPointerAlignment`: "we have to assume that it
; may only have the minimum ABI alignment"), 1 for `[32 x i8]`, so the `align 16` load is
; misaligned under some layout.
@g = linkonce_odr global [32 x i8] zeroinitializer
define i32 @main() {
  %v = load i32, ptr getelementptr inbounds (i8, ptr @g, i64 16), align 16
  ret i32 %v
}
