; ModuleID = 'c85-frame-load-speculated.ll'
source_filename = "c85-frame-load-speculated.ll"

@flag = local_unnamed_addr global i32 0
@cnt = local_unnamed_addr global i32 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none)
define noalias noundef nonnull ptr @leak() local_unnamed_addr #0 {
  %a = alloca i32, align 4
  %k = load i32, ptr @cnt, align 4
  %k1 = add i32 %k, 1
  store i32 %k1, ptr @cnt, align 4
  ret ptr %a
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #1 {
entry:
  %p = tail call ptr @leak()
  %c0 = load i32, ptr @flag, align 4
  %c.not = icmp eq i32 %c0, 0
  br i1 %c.not, label %join, label %then

then:                                             ; preds = %entry
  %v = load i32, ptr %p, align 4
  br label %join

join:                                             ; preds = %then, %entry
  %x = phi i32 [ %v, %then ], [ 5, %entry ]
  %n = load i32, ptr @cnt, align 4
  %s = add i32 %n, %x
  ret i32 %s
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }
