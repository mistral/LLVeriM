; ModuleID = 'src/cmp3way.c'
source_filename = "src/cmp3way.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef range(i32 -1, 2) i32 @cmp3(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %sub = tail call i32 @llvm.scmp.i32.i32(i32 %a, i32 %b)
  ret i32 %sub
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef range(i32 -1, 2) i32 @ucmp3(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %sub = tail call i32 @llvm.ucmp.i32.i32(i32 %a, i32 %b)
  ret i32 %sub
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 -26, 27) i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @cmp3(i32 noundef -2147483648, i32 noundef 2147483647)
  %call1 = tail call i32 @cmp3(i32 noundef 5, i32 noundef 5)
  %mul = mul nsw i32 %call1, 3
  %add = add nsw i32 %mul, %call
  %call2 = tail call i32 @cmp3(i32 noundef 2147483647, i32 noundef -2147483648)
  %mul3 = mul nsw i32 %call2, 9
  %add4 = add nsw i32 %add, %mul3
  %call5 = tail call i32 @ucmp3(i32 noundef -2147483648, i32 noundef 2147483647)
  %call6 = tail call i32 @ucmp3(i32 noundef 0, i32 noundef 1)
  %mul7 = mul nsw i32 %call6, 3
  %add8 = add nsw i32 %mul7, %call5
  %call9 = tail call i32 @ucmp3(i32 noundef 7, i32 noundef 7)
  %mul10 = mul nsw i32 %call9, 9
  %add11 = add nsw i32 %add8, %mul10
  %call12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add4, i32 noundef %add11)
  %sub = sub nsw i32 %add4, %add11
  ret i32 %sub
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare range(i32 -1, 2) i32 @llvm.scmp.i32.i32(i32, i32) #3

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare range(i32 -1, 2) i32 @llvm.ucmp.i32.i32(i32, i32) #3

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
