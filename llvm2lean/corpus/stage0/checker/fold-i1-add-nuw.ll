; On i1, LLParser turns an `add` or `sub` constant expression that does not otherwise fold into `xor`
; without flags (`ConstantFold.cpp:965-971` at llvmorg-23.1.3): `add nuw (X, true)` with X = 1 is
; `xor (X, true)` = 0, so main returns 2.
@g = global [8 x i8] zeroinitializer, align 16

define i32 @main() {
entry:
  br i1 add nuw (i1 ptrtoint (ptr getelementptr (i8, ptr @g, i64 1) to i1), i1 true), label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
