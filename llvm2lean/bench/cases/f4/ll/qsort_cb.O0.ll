; ModuleID = 'llvm-link'
source_filename = "llvm-link"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [6 x i32] [i32 5, i32 -3, i32 9, i32 0, i32 9, i32 -7], align 16

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @cmp_int(ptr noundef %a, ptr noundef %b) #0 {
entry:
  %0 = load i32, ptr %a, align 4
  %1 = load i32, ptr %b, align 4
  %cmp = icmp sgt i32 %0, %1
  %conv = zext i1 %cmp to i32
  %cmp1 = icmp slt i32 %0, %1
  %conv2 = zext i1 %cmp1 to i32
  %sub = sub nsw i32 %conv, %conv2
  ret i32 %sub
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [6 x i32], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %a, ptr align 16 @__const.main.a, i64 24, i1 false)
  %arraydecay = getelementptr inbounds [6 x i32], ptr %a, i64 0, i64 0
  call void @qsort(ptr noundef %arraydecay, i64 noundef 6, i64 noundef 4, ptr noundef @cmp_int)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %ok.0 = phi i32 [ 1, %entry ], [ %and, %for.inc ]
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 6
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %sub = sub nsw i32 %i.0, 1
  %idxprom = sext i32 %sub to i64
  %arrayidx = getelementptr inbounds [6 x i32], ptr %a, i64 0, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds [6 x i32], ptr %a, i64 0, i64 %idxprom1
  %1 = load i32, ptr %arrayidx2, align 4
  %cmp3 = icmp sle i32 %0, %1
  %conv = zext i1 %cmp3 to i32
  %and = and i32 %ok.0, %conv
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %mul = mul nsw i32 %ok.0, 40
  %arrayidx4 = getelementptr inbounds [6 x i32], ptr %a, i64 0, i64 0
  %2 = load i32, ptr %arrayidx4, align 16
  %add = add nsw i32 %2, 7
  %add5 = add nsw i32 %mul, %add
  %arrayidx6 = getelementptr inbounds [6 x i32], ptr %a, i64 0, i64 5
  %3 = load i32, ptr %arrayidx6, align 4
  %add7 = add nsw i32 %add5, %3
  ret i32 %add7
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define dso_local void @qsort(ptr noundef %base, i64 noundef %n, i64 noundef %sz, ptr noundef %cmp) nobuiltin #2 {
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
  %call = call i32 %cmp(ptr noundef %add.ptr, ptr noundef %add.ptr5) #3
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
  br label %for.cond8, !llvm.loop !7

for.end:                                          ; preds = %for.cond8
  br label %for.inc23

for.inc23:                                        ; preds = %for.end
  %dec = add i64 %j.0, -1
  br label %for.cond2, !llvm.loop !8

for.end24:                                        ; preds = %land.end
  br label %for.inc25

for.inc25:                                        ; preds = %for.end24
  %inc26 = add i64 %i.0, 1
  br label %for.cond, !llvm.loop !9

for.end27:                                        ; preds = %for.cond
  ret void
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtin-abs" "no-builtin-bcmp" "no-builtin-bcopy" "no-builtin-bzero" "no-builtin-isalnum" "no-builtin-isalpha" "no-builtin-iscntrl" "no-builtin-isdigit" "no-builtin-isgraph" "no-builtin-islower" "no-builtin-isprint" "no-builtin-ispunct" "no-builtin-isspace" "no-builtin-isupper" "no-builtin-isxdigit" "no-builtin-labs" "no-builtin-llabs" "no-builtin-memchr" "no-builtin-memcmp" "no-builtin-memcpy" "no-builtin-memmove" "no-builtin-mempcpy" "no-builtin-memset" "no-builtin-stpcpy" "no-builtin-strcat" "no-builtin-strchr" "no-builtin-strcmp" "no-builtin-strcpy" "no-builtin-strcspn" "no-builtin-strdup" "no-builtin-strlen" "no-builtin-strncat" "no-builtin-strncmp" "no-builtin-strncpy" "no-builtin-strpbrk" "no-builtin-strrchr" "no-builtin-strspn" "no-builtin-strstr" "no-builtin-tolower" "no-builtin-toupper" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "no-builtin-abs" "no-builtin-bcmp" "no-builtin-bcopy" "no-builtin-bzero" "no-builtin-isalnum" "no-builtin-isalpha" "no-builtin-iscntrl" "no-builtin-isdigit" "no-builtin-isgraph" "no-builtin-islower" "no-builtin-isprint" "no-builtin-ispunct" "no-builtin-isspace" "no-builtin-isupper" "no-builtin-isxdigit" "no-builtin-labs" "no-builtin-llabs" "no-builtin-memchr" "no-builtin-memcmp" "no-builtin-memcpy" "no-builtin-memmove" "no-builtin-mempcpy" "no-builtin-memset" "no-builtin-stpcpy" "no-builtin-strcat" "no-builtin-strchr" "no-builtin-strcmp" "no-builtin-strcpy" "no-builtin-strcspn" "no-builtin-strdup" "no-builtin-strlen" "no-builtin-strncat" "no-builtin-strncmp" "no-builtin-strncpy" "no-builtin-strpbrk" "no-builtin-strrchr" "no-builtin-strspn" "no-builtin-strstr" "no-builtin-tolower" "no-builtin-toupper" }

!llvm.ident = !{!0}
!llvm.module.flags = !{!1, !2, !3, !4}

!0 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
