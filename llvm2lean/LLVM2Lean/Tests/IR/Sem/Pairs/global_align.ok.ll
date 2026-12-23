; A definition without `align` that no other module's may replace gets the target's preferred
; alignment, 16 for a global over 128 bits (`DataLayout::getPreferredAlign`; GCC torture
; `20071120-1`): the `align 16` load is aligned. 0.
@g = internal global [32 x i8] zeroinitializer
define i32 @main() {
  %v = load i32, ptr getelementptr inbounds (i8, ptr @g, i64 16), align 16
  ret i32 %v
}
