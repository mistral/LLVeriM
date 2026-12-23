target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@__llvm2lean.errno = internal global i32 7
define i32 @main() memory(readwrite, errnomem: none) {
  %v = load i32, ptr @__llvm2lean.errno, align 4
  ret i32 %v
}
