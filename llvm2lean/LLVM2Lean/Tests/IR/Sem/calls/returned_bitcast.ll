target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; LangRef returned: "The parameter and the function return type must be valid operands for the
; bitcast instruction."
define <2 x i32> @f(<4 x i16> returned %x) {
  %y = bitcast <4 x i16> %x to <2 x i32>
  ret <2 x i32> %y
}

define i32 @main() {
  %r = call <2 x i32> @f(<4 x i16> <i16 1, i16 0, i16 2, i16 0>)
  %e = extractelement <2 x i32> %r, i32 0
  ret i32 %e
}
