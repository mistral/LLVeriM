; ModuleID = 'c110-free-null-test-minsize.ll'
source_filename = "c110-free-null-test-minsize.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) #0

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) #1

; Function Attrs: minsize noinline
define void @release(ptr %p) #2 {
entry:
  %isnull = icmp eq ptr %p, null
  call void @free(ptr %p)
  br i1 %isnull, label %done, label %do

do:                                               ; preds = %entry
  br label %done

done:                                             ; preds = %do, %entry
  ret void
}

define i32 @main() {
  %m = call dereferenceable_or_null(4) ptr @malloc(i64 4)
  %a = ptrtoint ptr %m to i64
  %neg = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %neg
  call void @release(ptr %z)
  call void @free(ptr %m)
  ret i32 0
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" }
attributes #2 = { minsize noinline }
