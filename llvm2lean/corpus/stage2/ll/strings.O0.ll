; ModuleID = 'll/strings.O0raw.ll'
source_filename = "src/strings.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.buf = private unnamed_addr constant [32 x i8] c"differential\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00", align 16
@.str = private unnamed_addr constant [13 x i8] c"%s %u %d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [4 x i8] c"abc\00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"abd\00", align 1
@.str.3 = private unnamed_addr constant [5 x i8] c"same\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %buf = alloca [32 x i8], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %buf, ptr align 16 @__const.main.buf, i64 32, i1 false)
  %arraydecay = getelementptr inbounds [32 x i8], ptr %buf, i64 0, i64 0
  call void @my_reverse(ptr noundef %arraydecay)
  %arraydecay1 = getelementptr inbounds [32 x i8], ptr %buf, i64 0, i64 0
  %arraydecay2 = getelementptr inbounds [32 x i8], ptr %buf, i64 0, i64 0
  %call = call i64 @my_strlen(ptr noundef %arraydecay2)
  %conv = trunc i64 %call to i32
  %call3 = call i32 @my_strcmp(ptr noundef @.str.1, ptr noundef @.str.2)
  %cmp = icmp slt i32 %call3, 0
  %conv4 = zext i1 %cmp to i32
  %call5 = call i32 @my_strcmp(ptr noundef @.str.3, ptr noundef @.str.3)
  %call6 = call i32 (ptr, ...) @printf(ptr noundef @.str, ptr noundef %arraydecay1, i32 noundef %conv, i32 noundef %conv4, i32 noundef %call5)
  %arraydecay7 = getelementptr inbounds [32 x i8], ptr %buf, i64 0, i64 0
  %call8 = call i64 @my_strlen(ptr noundef %arraydecay7)
  %conv9 = trunc i64 %call8 to i32
  ret i32 %conv9
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define internal void @my_reverse(ptr noundef %s) #0 {
entry:
  %call = call i64 @my_strlen(ptr noundef %s)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i64 [ 0, %entry ], [ %inc, %for.inc ]
  %div = udiv i64 %call, 2
  %cmp = icmp ult i64 %i.0, %div
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %arrayidx = getelementptr inbounds nuw i8, ptr %s, i64 %i.0
  %0 = load i8, ptr %arrayidx, align 1
  %sub = sub i64 %call, 1
  %sub1 = sub i64 %sub, %i.0
  %arrayidx2 = getelementptr inbounds nuw i8, ptr %s, i64 %sub1
  %1 = load i8, ptr %arrayidx2, align 1
  %arrayidx3 = getelementptr inbounds nuw i8, ptr %s, i64 %i.0
  store i8 %1, ptr %arrayidx3, align 1
  %sub4 = sub i64 %call, 1
  %sub5 = sub i64 %sub4, %i.0
  %arrayidx6 = getelementptr inbounds nuw i8, ptr %s, i64 %sub5
  store i8 %0, ptr %arrayidx6, align 1
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add i64 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret void
}

declare i32 @printf(ptr noundef, ...) #2

; Function Attrs: noinline nounwind uwtable
define internal i64 @my_strlen(ptr noundef %s) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %n.0 = phi i64 [ 0, %entry ], [ %inc, %while.body ]
  %arrayidx = getelementptr inbounds nuw i8, ptr %s, i64 %n.0
  %0 = load i8, ptr %arrayidx, align 1
  %tobool = icmp ne i8 %0, 0
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %inc = add i64 %n.0, 1
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %while.cond
  ret i64 %n.0
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @my_strcmp(ptr noundef %a, ptr noundef %b) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %b.addr.0 = phi ptr [ %b, %entry ], [ %incdec.ptr4, %while.body ]
  %a.addr.0 = phi ptr [ %a, %entry ], [ %incdec.ptr, %while.body ]
  %0 = load i8, ptr %a.addr.0, align 1
  %conv = sext i8 %0 to i32
  %tobool = icmp ne i32 %conv, 0
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %1 = load i8, ptr %a.addr.0, align 1
  %conv1 = sext i8 %1 to i32
  %2 = load i8, ptr %b.addr.0, align 1
  %conv2 = sext i8 %2 to i32
  %cmp = icmp eq i32 %conv1, %conv2
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %3 = phi i1 [ false, %while.cond ], [ %cmp, %land.rhs ]
  br i1 %3, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %a.addr.0, i32 1
  %incdec.ptr4 = getelementptr inbounds nuw i8, ptr %b.addr.0, i32 1
  br label %while.cond, !llvm.loop !8

while.end:                                        ; preds = %land.end
  %4 = load i8, ptr %a.addr.0, align 1
  %conv5 = zext i8 %4 to i32
  %5 = load i8, ptr %b.addr.0, align 1
  %conv6 = zext i8 %5 to i32
  %sub = sub nsw i32 %conv5, %conv6
  ret i32 %sub
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
