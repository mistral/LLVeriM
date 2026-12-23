; ModuleID = 'c110-free-null-test-minsize.ll'
source_filename = "c110-free-null-test-minsize.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #1

; Function Attrs: minsize mustprogress noinline nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @release(ptr captures(none) %p) local_unnamed_addr #2 {
entry:
  tail call void @free(ptr %p)
  ret void
}

; Function Attrs: mustprogress nounwind willreturn memory(readwrite, argmem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #3 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  %a = ptrtoint ptr %m to i64
  %neg = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %neg
  tail call void @release(ptr %z)
  tail call void @free(ptr %m)
  ret i32 0
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" }
attributes #2 = { minsize mustprogress noinline nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite) }
attributes #3 = { mustprogress nounwind willreturn memory(readwrite, argmem: none, target_mem: none) }
