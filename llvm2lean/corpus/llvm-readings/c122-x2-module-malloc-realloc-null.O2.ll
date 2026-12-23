; ModuleID = 'c122-x2-module-malloc-realloc-null.ll'
source_filename = "c122-x2-module-malloc-realloc-null.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = local_unnamed_addr global i32 0
@buf = global [8 x i8] zeroinitializer
@sink = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(errnomem: write)
define noalias noundef nonnull ptr @malloc(i64 %n) local_unnamed_addr #0 {
  store i32 1, ptr @flag, align 4
  ret ptr @buf
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #1 {
  %malloc = tail call dereferenceable(8) dereferenceable_or_null(8) ptr @malloc(i64 poison)
  store ptr %malloc, ptr @sink, align 8
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) }
