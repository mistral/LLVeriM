; D-0011-b: the sign of a NaN result reaches control flow.
; fadd -0.0, qNaN gives a NaN of non-deterministic sign (LangRef c46feed:4373-4393). Its bits,
; through bitcast, decide `icmp samesign`: a positive NaN (0x7FC00000) and the negative constant
; differ in sign, so the icmp is poison and the br is UB; a negative NaN (0xFFC00000) gives true.
;

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

define i32 @main() {
entry:
  %x = fadd float 0x8000000000000000, 0x7FF8000000000000
  %b = bitcast float %x to i32
  %c = icmp samesign uge i32 %b, -1983144863
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
}
