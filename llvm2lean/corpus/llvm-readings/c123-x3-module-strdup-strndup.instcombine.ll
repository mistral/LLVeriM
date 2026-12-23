; ModuleID = 'c123-x3-module-strdup-strndup.ll'
source_filename = "c123-x3-module-strdup-strndup.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@buf = global [8 x i8] zeroinitializer
@sink = global ptr null
@str = private constant [4 x i8] c"abc\00"

declare ptr @strndup(ptr, i64)

; Function Attrs: nofree noinline nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: write)
define noalias ptr @strdup(ptr readonly captures(none) %s) #0 {
  store i32 1, ptr @flag, align 4
  ret ptr @buf
}

define i32 @main() {
  %strdup = call dereferenceable_or_null(4) ptr @strdup(ptr nonnull @str)
  store ptr %strdup, ptr @sink, align 8
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

attributes #0 = { nofree noinline nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
