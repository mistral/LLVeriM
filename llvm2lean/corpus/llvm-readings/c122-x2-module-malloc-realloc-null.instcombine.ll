; ModuleID = 'c122-x2-module-malloc-realloc-null.ll'
source_filename = "c122-x2-module-malloc-realloc-null.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@buf = global [8 x i8] zeroinitializer
@sink = global ptr null

declare ptr @realloc(ptr, i64)

; Function Attrs: nofree noinline nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
define noalias noundef ptr @malloc(i64 noundef %n) #0 {
  store i32 1, ptr @flag, align 4
  ret ptr @buf
}

define i32 @main() {
  %malloc = call dereferenceable_or_null(8) ptr @malloc(i64 8)
  store ptr %malloc, ptr @sink, align 8
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

attributes #0 = { nofree noinline nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
