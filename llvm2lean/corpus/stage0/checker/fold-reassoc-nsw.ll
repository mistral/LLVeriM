; LLParser reassociates `add nsw (add nsw (X, 5), 3)` to `add (X, 8)` (`ConstantFoldBinaryInstruction`,
; `ConstantFold.cpp:951-957` at llvmorg-23.1.3), both `nsw` dropped: with X = 127 (the low byte of
; @g + 127, @g aligned 256) LLVM's module computes 127 + 8 = -121 and main returns 2.
@g = global [256 x i8] zeroinitializer, align 256

define i32 @main() {
entry:
  %c = icmp eq i8 add nsw (i8 add nsw (i8 ptrtoint (ptr getelementptr (i8, ptr @g, i64 127) to i8), i8 5), i8 3), -121
  br i1 %c, label %a, label %b
a:
  ret i32 2
b:
  ret i32 1
}
