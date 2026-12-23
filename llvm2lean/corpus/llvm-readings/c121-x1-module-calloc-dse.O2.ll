; ModuleID = 'c121-x1-module-calloc-dse.ll'
source_filename = "c121-x1-module-calloc-dse.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = local_unnamed_addr global i32 0
@buf = global [64 x i8] zeroinitializer
@sink = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(errnomem: write)
define noalias noundef nonnull ptr @calloc(i64 %n, i64 %s) local_unnamed_addr #0 {
  store i32 1, ptr @flag, align 4
  ret ptr @buf
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #1 {
  %calloc = tail call dereferenceable(64) ptr @calloc(i64 poison, i64 poison)
  store ptr %calloc, ptr @sink, align 8
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) }
