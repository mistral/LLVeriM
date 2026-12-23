; ModuleID = 'src/bitfield_race.c'
source_filename = "src/bitfield_race.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.S = type { i8, [3 x i8] }

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@s = dso_local local_unnamed_addr global %struct.S zeroinitializer, align 4

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
entry:
  %x = alloca i64, align 8
  %y = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %x) #6
  call void @llvm.lifetime.start.p0(ptr nonnull %y) #6
  %call.i = call i32 @pthread_create(ptr noundef nonnull %x, ptr noundef null, ptr noundef nonnull @ta, ptr noundef null) #6
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #7
  unreachable

create_thread.exit:                               ; preds = %entry
  %call.i5 = call i32 @pthread_create(ptr noundef nonnull %y, ptr noundef null, ptr noundef nonnull @tb, ptr noundef null) #6
  %cmp.not.i6 = icmp eq i32 %call.i5, 0
  br i1 %cmp.not.i6, label %create_thread.exit8, label %if.then.i7

if.then.i7:                                       ; preds = %create_thread.exit
  call void @abort() #7
  unreachable

create_thread.exit8:                              ; preds = %create_thread.exit
  %0 = load i64, ptr %x, align 8, !tbaa !9
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #6
  %1 = load i64, ptr %y, align 8, !tbaa !9
  %call1 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #6
  %bf.load = load i8, ptr @s, align 4
  %bf.clear = and i8 %bf.load, 15
  %bf.cast = zext nneg i8 %bf.clear to i32
  %bf.lshr = lshr i8 %bf.load, 4
  %bf.cast3 = zext nneg i8 %bf.lshr to i32
  %call4 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %bf.cast, i32 noundef %bf.cast3)
  call void @llvm.lifetime.end.p0(ptr nonnull %y) #6
  call void @llvm.lifetime.end.p0(ptr nonnull %x) #6
  ret i32 0
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable
define internal noalias noundef ptr @ta(ptr nofree readnone captures(none) %p) #2 {
entry:
  %bf.load = load i8, ptr @s, align 4
  %bf.clear = and i8 %bf.load, -16
  %bf.set = or disjoint i8 %bf.clear, 1
  store i8 %bf.set, ptr @s, align 4
  ret ptr null
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable
define internal noalias noundef ptr @tb(ptr nofree readnone captures(none) %p) #2 {
entry:
  %bf.load = load i8, ptr @s, align 4
  %bf.clear = and i8 %bf.load, 15
  %bf.set = or disjoint i8 %bf.clear, 32
  store i8 %bf.set, ptr @s, align 4
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #5

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind }
attributes #7 = { noreturn nounwind }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"long", !7, i64 0}
