; ModuleID = 'c73-align-down-gep.ll'
source_filename = "c73-align-down-gep.ll"

@keep = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #0 {
  %a = alloca [64 x i8], align 4
  %p = getelementptr inbounds nuw i8, ptr %a, i64 20
  %intptr = ptrtoint ptr %p to i64
  %1 = and i64 %intptr, 12
  %diff = sub nsw i64 0, %1
  %q = getelementptr i8, ptr %p, i64 %diff
  call void @sink(ptr nonnull %a)
  store i32 7, ptr %q, align 4
  call void @sink(ptr nonnull %a)
  %v = load i32, ptr %q, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @sink(ptr %x) local_unnamed_addr #1 {
  store ptr %x, ptr @keep, align 8
  ret void
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
