; Hand-written negative case (scripts/neg): a NUL byte in a quoted global name (`LLLexer::LexVar`).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: NUL character is not allowed in names

@"g\00h" = global i32 0

define i32 @main() {
  %v = load i32, ptr @"g\00h"
  ret i32 %v
}
