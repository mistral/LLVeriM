; ModuleID = 'c04a-mp-transitive-noinline.ll'
source_filename = "c04a-mp-transitive-noinline.ll"

@zero = local_unnamed_addr global i32 0

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none)
define void @h(i32 %x) local_unnamed_addr #0 {
entry:
  %c = icmp eq i32 %x, 1
  br i1 %c, label %e, label %l

l:                                                ; preds = %entry, %l
  br label %l

e:                                                ; preds = %entry
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define void @g() local_unnamed_addr #1 {
  %x = load i32, ptr @zero, align 4
  tail call void @h(i32 %x)
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @f() local_unnamed_addr #2 {
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #3 {
  ret i32 0
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
