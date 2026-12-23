; ModuleID = 'c123-x3-module-strdup-strndup.ll'
source_filename = "c123-x3-module-strdup-strndup.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = local_unnamed_addr global i32 0
@buf = global [8 x i8] zeroinitializer
@sink = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(errnomem: write)
define noalias noundef nonnull ptr @strdup(ptr readonly captures(none) %s) local_unnamed_addr #0 {
  store i32 1, ptr @flag, align 4
  ret ptr @buf
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #1 {
  %strdup = tail call dereferenceable(4) dereferenceable_or_null(4) ptr @strdup(ptr nonnull poison)
  store ptr %strdup, ptr @sink, align 8
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) }
