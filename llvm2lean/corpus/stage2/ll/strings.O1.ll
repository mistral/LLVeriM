; ModuleID = 'src/strings.c'
source_filename = "src/strings.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.buf = private unnamed_addr constant [32 x i8] c"differential\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00", align 16
@.str = private unnamed_addr constant [13 x i8] c"%s %u %d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [4 x i8] c"abc\00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"abd\00", align 1
@.str.3 = private unnamed_addr constant [5 x i8] c"same\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %buf = alloca [32 x i8], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %buf) #4
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(32) %buf, ptr noundef nonnull align 16 dereferenceable(32) @__const.main.buf, i64 32, i1 false)
  %0 = getelementptr inbounds nuw i8, ptr %buf, i64 12
  br label %for.body.i

for.body.i:                                       ; preds = %for.body.i, %entry
  %i.020.i = phi i64 [ 0, %entry ], [ %inc.i, %for.body.i ]
  %arrayidx.i = getelementptr inbounds nuw i8, ptr %buf, i64 %i.020.i
  %1 = load i8, ptr %arrayidx.i, align 1, !tbaa !9
  %2 = xor i64 %i.020.i, -1
  %arrayidx2.i = getelementptr i8, ptr %0, i64 %2
  %3 = load i8, ptr %arrayidx2.i, align 1, !tbaa !9
  store i8 %3, ptr %arrayidx.i, align 1, !tbaa !9
  store i8 %1, ptr %arrayidx2.i, align 1, !tbaa !9
  %inc.i = add nuw nsw i64 %i.020.i, 1
  %exitcond.not.i = icmp eq i64 %inc.i, 6
  br i1 %exitcond.not.i, label %my_reverse.exit, label %for.body.i, !llvm.loop !10

my_reverse.exit:                                  ; preds = %for.body.i
  %strlen.i = call i64 @strlen(ptr noundef nonnull readonly dereferenceable(1) %buf)
  br label %land.rhs.i

land.rhs.i:                                       ; preds = %while.body.i, %my_reverse.exit
  %4 = phi i8 [ %6, %while.body.i ], [ 97, %my_reverse.exit ]
  %b.addr.014.i.idx = phi i64 [ %b.addr.014.i.add, %while.body.i ], [ 0, %my_reverse.exit ]
  %a.addr.013.i = phi ptr [ %incdec.ptr.i, %while.body.i ], [ @.str.1, %my_reverse.exit ]
  %b.addr.014.i.ptr = getelementptr inbounds nuw i8, ptr @.str.2, i64 %b.addr.014.i.idx
  %5 = load i8, ptr %b.addr.014.i.ptr, align 1, !tbaa !9
  %cmp.i = icmp eq i8 %4, %5
  br i1 %cmp.i, label %while.body.i, label %my_strcmp.exit.split.loop.exit

while.body.i:                                     ; preds = %land.rhs.i
  %incdec.ptr.i = getelementptr inbounds nuw i8, ptr %a.addr.013.i, i64 1
  %b.addr.014.i.add = add nuw nsw i64 %b.addr.014.i.idx, 1
  %6 = load i8, ptr %incdec.ptr.i, align 1, !tbaa !9
  %exitcond = icmp eq i64 %b.addr.014.i.idx, 2
  br i1 %exitcond, label %my_strcmp.exit, label %land.rhs.i, !llvm.loop !13

my_strcmp.exit.split.loop.exit:                   ; preds = %land.rhs.i
  %b.addr.014.i.ptr.le = getelementptr inbounds nuw i8, ptr @.str.2, i64 %b.addr.014.i.idx
  br label %my_strcmp.exit

my_strcmp.exit:                                   ; preds = %while.body.i, %my_strcmp.exit.split.loop.exit
  %b.addr.0.lcssa.ph.i = phi ptr [ %b.addr.014.i.ptr.le, %my_strcmp.exit.split.loop.exit ], [ getelementptr inbounds nuw (i8, ptr @.str.2, i64 3), %while.body.i ]
  %.lcssa.ph.i = phi i8 [ %4, %my_strcmp.exit.split.loop.exit ], [ 0, %while.body.i ]
  %7 = load i8, ptr %b.addr.0.lcssa.ph.i, align 1, !tbaa !9
  br label %land.rhs.i10

land.rhs.i10:                                     ; preds = %while.body.i18, %my_strcmp.exit
  %8 = phi i8 [ %10, %while.body.i18 ], [ 115, %my_strcmp.exit ]
  %b.addr.014.i11 = phi ptr [ %incdec.ptr4.i20, %while.body.i18 ], [ @.str.3, %my_strcmp.exit ]
  %9 = load i8, ptr %b.addr.014.i11, align 1, !tbaa !9
  %cmp.i13 = icmp eq i8 %8, %9
  br i1 %cmp.i13, label %while.body.i18, label %my_strcmp.exit22

while.body.i18:                                   ; preds = %land.rhs.i10
  %incdec.ptr4.i20 = getelementptr i8, ptr %b.addr.014.i11, i64 1
  %10 = load i8, ptr %incdec.ptr4.i20, align 1, !tbaa !9
  %exitcond24 = icmp eq ptr %incdec.ptr4.i20, getelementptr inbounds nuw (i8, ptr @.str.3, i64 4)
  br i1 %exitcond24, label %my_strcmp.exit22, label %land.rhs.i10, !llvm.loop !13

my_strcmp.exit22:                                 ; preds = %land.rhs.i10, %while.body.i18
  %b.addr.0.lcssa.ph.i14 = phi ptr [ %b.addr.014.i11, %land.rhs.i10 ], [ getelementptr inbounds nuw (i8, ptr @.str.3, i64 4), %while.body.i18 ]
  %.lcssa.ph.i15 = phi i8 [ %8, %land.rhs.i10 ], [ 0, %while.body.i18 ]
  %11 = icmp ult i8 %.lcssa.ph.i, %7
  %call3.lobit = zext i1 %11 to i32
  %conv = trunc i64 %strlen.i to i32
  %12 = zext i8 %.lcssa.ph.i15 to i32
  %13 = load i8, ptr %b.addr.0.lcssa.ph.i14, align 1, !tbaa !9
  %conv6.i16 = zext i8 %13 to i32
  %sub.i17 = sub nsw i32 %12, %conv6.i16
  %call6 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, ptr noundef nonnull %buf, i32 noundef %conv, i32 noundef %call3.lobit, i32 noundef %sub.i17)
  %strlen.i23 = call i64 @strlen(ptr noundef nonnull readonly dereferenceable(1) %buf)
  %conv9 = trunc i64 %strlen.i23 to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %buf) #4
  ret i32 %conv9
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: read)
declare i64 @strlen(ptr captures(none)) local_unnamed_addr #3

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nofree nosync nounwind willreturn memory(argmem: read) }
attributes #4 = { nounwind }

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
!9 = !{!7, !7, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = distinct !{!13, !11, !12}
