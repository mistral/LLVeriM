; ModuleID = 'c04b-mp-transitive-inlined.ll'
source_filename = "c04b-mp-transitive-inlined.ll"

@zero = local_unnamed_addr global i32 0

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define void @g() local_unnamed_addr #0 {
  %x = load i32, ptr @zero, align 4
  %c.i = icmp eq i32 %x, 1
  br i1 %c.i, label %h.exit, label %l.i

l.i:                                              ; preds = %0, %l.i
  br label %l.i

h.exit:                                           ; preds = %0
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define void @f() local_unnamed_addr #1 {
  tail call void @g()
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #2 {
  ret i32 0
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
