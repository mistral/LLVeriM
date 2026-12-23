; ModuleID = 'llvm-link'
source_filename = "llvm-link"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [6 x i32] [i32 5, i32 -3, i32 9, i32 0, i32 9, i32 -7], align 16

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local range(i32 -1, 2) i32 @cmp_int(ptr nofree noundef readonly captures(none) %a, ptr nofree noundef readonly captures(none) %b) #0 {
entry:
  %0 = load i32, ptr %a, align 4, !tbaa !10
  %1 = load i32, ptr %b, align 4, !tbaa !10
  %sub = tail call i32 @llvm.scmp.i32.i32(i32 %0, i32 %1)
  ret i32 %sub
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare range(i32 -1, 2) i32 @llvm.scmp.i32.i32(i32, i32) #1

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %a = alloca [6 x i32], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #5
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(24) %a, ptr noundef nonnull align 16 dereferenceable(24) @__const.main.a, i64 24, i1 false)
  call void @qsort(ptr noundef nonnull %a, i64 noundef 6, i64 noundef 4, ptr noundef nonnull @cmp_int) #5
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body
  %mul = mul nuw nsw i32 %and, 40
  %0 = load i32, ptr %a, align 16, !tbaa !10
  %arrayidx6 = getelementptr inbounds nuw i8, ptr %a, i64 20
  %1 = load i32, ptr %arrayidx6, align 4, !tbaa !10
  %add = or disjoint i32 %mul, 7
  %add5 = add i32 %add, %0
  %add7 = add nsw i32 %add5, %1
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #5
  ret i32 %add7

for.body:                                         ; preds = %for.body, %entry
  %indvars.iv = phi i64 [ 1, %entry ], [ %indvars.iv.next, %for.body ]
  %ok.012 = phi i32 [ 1, %entry ], [ %and, %for.body ]
  %2 = getelementptr [4 x i8], ptr %a, i64 %indvars.iv
  %arrayidx = getelementptr i8, ptr %2, i64 -4
  %3 = load i32, ptr %arrayidx, align 4, !tbaa !10
  %4 = load i32, ptr %2, align 4, !tbaa !10
  %cmp3.not = icmp sgt i32 %3, %4
  %and = select i1 %cmp3.not, i32 0, i32 %ok.012
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 6
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !11
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #3

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #3

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #3

; Function Attrs: noinline nounwind uwtable
define dso_local void @qsort(ptr noundef %base, i64 noundef %n, i64 noundef %sz, ptr noundef %cmp) nobuiltin #4 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc25, %entry
  %i.0 = phi i64 [ 1, %entry ], [ %inc26, %for.inc25 ]
  %cmp1 = icmp ult i64 %i.0, %n
  br i1 %cmp1, label %for.body, label %for.end27

for.body:                                         ; preds = %for.cond
  br label %for.cond2

for.cond2:                                        ; preds = %for.inc23, %for.body
  %j.0 = phi i64 [ %i.0, %for.body ], [ %dec, %for.inc23 ]
  %cmp3 = icmp ugt i64 %j.0, 0
  br i1 %cmp3, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %for.cond2
  %sub = sub i64 %j.0, 1
  %mul = mul i64 %sub, %sz
  %add.ptr = getelementptr inbounds nuw i8, ptr %base, i64 %mul
  %mul4 = mul i64 %j.0, %sz
  %add.ptr5 = getelementptr inbounds nuw i8, ptr %base, i64 %mul4
  %call = call i32 %cmp(ptr noundef %add.ptr, ptr noundef %add.ptr5) #6
  %cmp6 = icmp sgt i32 %call, 0
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond2
  %0 = phi i1 [ false, %for.cond2 ], [ %cmp6, %land.rhs ]
  br i1 %0, label %for.body7, label %for.end24

for.body7:                                        ; preds = %land.end
  br label %for.cond8

for.cond8:                                        ; preds = %for.inc, %for.body7
  %k.0 = phi i64 [ 0, %for.body7 ], [ %inc, %for.inc ]
  %cmp9 = icmp ult i64 %k.0, %sz
  br i1 %cmp9, label %for.body10, label %for.end

for.body10:                                       ; preds = %for.cond8
  %sub11 = sub i64 %j.0, 1
  %mul12 = mul i64 %sub11, %sz
  %add = add i64 %mul12, %k.0
  %arrayidx = getelementptr inbounds nuw i8, ptr %base, i64 %add
  %1 = load i8, ptr %arrayidx, align 1
  %mul13 = mul i64 %j.0, %sz
  %add14 = add i64 %mul13, %k.0
  %arrayidx15 = getelementptr inbounds nuw i8, ptr %base, i64 %add14
  %2 = load i8, ptr %arrayidx15, align 1
  %sub16 = sub i64 %j.0, 1
  %mul17 = mul i64 %sub16, %sz
  %add18 = add i64 %mul17, %k.0
  %arrayidx19 = getelementptr inbounds nuw i8, ptr %base, i64 %add18
  store i8 %2, ptr %arrayidx19, align 1
  %mul20 = mul i64 %j.0, %sz
  %add21 = add i64 %mul20, %k.0
  %arrayidx22 = getelementptr inbounds nuw i8, ptr %base, i64 %add21
  store i8 %1, ptr %arrayidx22, align 1
  br label %for.inc

for.inc:                                          ; preds = %for.body10
  %inc = add i64 %k.0, 1
  br label %for.cond8, !llvm.loop !14

for.end:                                          ; preds = %for.cond8
  br label %for.inc23

for.inc23:                                        ; preds = %for.end
  %dec = add i64 %j.0, -1
  br label %for.cond2, !llvm.loop !15

for.end24:                                        ; preds = %land.end
  br label %for.inc25

for.inc25:                                        ; preds = %for.end24
  %inc26 = add i64 %i.0, 1
  br label %for.cond, !llvm.loop !16

for.end27:                                        ; preds = %for.cond
  ret void
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #2 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #4 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtin-abs" "no-builtin-bcmp" "no-builtin-bcopy" "no-builtin-bzero" "no-builtin-isalnum" "no-builtin-isalpha" "no-builtin-iscntrl" "no-builtin-isdigit" "no-builtin-isgraph" "no-builtin-islower" "no-builtin-isprint" "no-builtin-ispunct" "no-builtin-isspace" "no-builtin-isupper" "no-builtin-isxdigit" "no-builtin-labs" "no-builtin-llabs" "no-builtin-memchr" "no-builtin-memcmp" "no-builtin-memcpy" "no-builtin-memmove" "no-builtin-mempcpy" "no-builtin-memset" "no-builtin-stpcpy" "no-builtin-strcat" "no-builtin-strchr" "no-builtin-strcmp" "no-builtin-strcpy" "no-builtin-strcspn" "no-builtin-strdup" "no-builtin-strlen" "no-builtin-strncat" "no-builtin-strncmp" "no-builtin-strncpy" "no-builtin-strpbrk" "no-builtin-strrchr" "no-builtin-strspn" "no-builtin-strstr" "no-builtin-tolower" "no-builtin-toupper" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }
attributes #6 = { "no-builtin-abs" "no-builtin-bcmp" "no-builtin-bcopy" "no-builtin-bzero" "no-builtin-isalnum" "no-builtin-isalpha" "no-builtin-iscntrl" "no-builtin-isdigit" "no-builtin-isgraph" "no-builtin-islower" "no-builtin-isprint" "no-builtin-ispunct" "no-builtin-isspace" "no-builtin-isupper" "no-builtin-isxdigit" "no-builtin-labs" "no-builtin-llabs" "no-builtin-memchr" "no-builtin-memcmp" "no-builtin-memcpy" "no-builtin-memmove" "no-builtin-mempcpy" "no-builtin-memset" "no-builtin-stpcpy" "no-builtin-strcat" "no-builtin-strchr" "no-builtin-strcmp" "no-builtin-strcpy" "no-builtin-strcspn" "no-builtin-strdup" "no-builtin-strlen" "no-builtin-strncat" "no-builtin-strncmp" "no-builtin-strncpy" "no-builtin-strpbrk" "no-builtin-strrchr" "no-builtin-strspn" "no-builtin-strstr" "no-builtin-tolower" "no-builtin-toupper" }

!llvm.ident = !{!0}
!llvm.errno.tbaa = !{!1}
!llvm.module.flags = !{!6, !7, !8, !9}

!0 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!1 = !{!2, !3, i64 0}
!2 = !{!"__libc_errno", !3, i64 0}
!3 = !{!"int", !4, i64 0}
!4 = !{!"omnipotent char", !5, i64 0}
!5 = !{!"Simple C/C++ TBAA"}
!6 = !{i32 8, !"PIC Level", i32 2}
!7 = !{i32 7, !"PIE Level", i32 2}
!8 = !{i32 7, !"uwtable", i32 2}
!9 = !{i32 7, !"frame-pointer", i32 2}
!10 = !{!3, !3, i64 0}
!11 = distinct !{!11, !12, !13}
!12 = !{!"llvm.loop.mustprogress"}
!13 = !{!"llvm.loop.unroll.disable"}
!14 = distinct !{!14, !12}
!15 = distinct !{!15, !12}
!16 = distinct !{!16, !12}
