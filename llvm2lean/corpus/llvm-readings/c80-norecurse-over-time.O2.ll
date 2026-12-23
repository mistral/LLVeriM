; ModuleID = 'c80-norecurse-over-time.ll'
source_filename = "c80-norecurse-over-time.ll"

@out = local_unnamed_addr global i32 0

; Function Attrs: nofree noinline norecurse nosync nounwind memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define internal fastcc void @f(i32 range(i32 0, 2) %k) unnamed_addr #0 {
entry:
  %t.not = icmp eq i32 %k, 0
  br i1 %t.not, label %done, label %call

call:                                             ; preds = %entry
  tail call void @g(i32 0)
  br label %done

done:                                             ; preds = %call, %entry
  ret void
}

; Function Attrs: nofree noinline nosync nounwind memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @g(i32 %k) local_unnamed_addr #1 {
entry:
  %t.not = icmp eq i32 %k, 0
  br i1 %t.not, label %done, label %call

call:                                             ; preds = %entry
  tail call fastcc void @f(i32 0)
  store i32 5, ptr @out, align 4
  br label %done

done:                                             ; preds = %call, %entry
  ret void
}

; Function Attrs: nofree nosync nounwind memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  tail call fastcc void @f(i32 1)
  tail call void @g(i32 1)
  %b = load i32, ptr @out, align 4
  %s = add i32 %b, 1
  ret i32 %s
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { nofree noinline nosync nounwind memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { nofree nosync nounwind memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none) }
