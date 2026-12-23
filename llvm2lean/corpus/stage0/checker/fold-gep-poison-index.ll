; LLParser folds a constant `getelementptr` without `inrange` whose indices are all zero, `undef` or
; `poison` to its base (`ConstantFoldGetElementPtr`, `ConstantFold.cpp:1349-1380` at
; llvmorg-23.1.3), so the load reads @g and main returns 7.
@g = global i32 7

define i32 @main() {
entry:
  %v = load i32, ptr getelementptr inbounds (i32, ptr @g, i64 poison)
  ret i32 %v
}
