; ModuleID = 'll/bst.O0raw.ll'
source_filename = "src/bst.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.T = type { i32, ptr, ptr }

@keys = internal constant [9 x i32] [i32 50, i32 30, i32 70, i32 20, i32 40, i32 60, i32 80, i32 30, i32 65], align 16
@.str = private unnamed_addr constant [34 x i8] c"n=%d sorted=%d found=%d depth=%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @insert(ptr noundef %t, i32 noundef %k) #0 {
entry:
  %tobool = icmp ne ptr %t, null
  br i1 %tobool, label %if.end3, label %if.then

if.then:                                          ; preds = %entry
  %call = call ptr @malloc(i64 noundef 24) #4
  %tobool1 = icmp ne ptr %call, null
  br i1 %tobool1, label %if.end, label %if.then2

if.then2:                                         ; preds = %if.then
  call void @abort() #5
  unreachable

if.end:                                           ; preds = %if.then
  %key = getelementptr inbounds nuw %struct.T, ptr %call, i32 0, i32 0
  store i32 %k, ptr %key, align 8
  %l = getelementptr inbounds nuw %struct.T, ptr %call, i32 0, i32 1
  store ptr null, ptr %l, align 8
  %r = getelementptr inbounds nuw %struct.T, ptr %call, i32 0, i32 2
  store ptr null, ptr %r, align 8
  br label %return

if.end3:                                          ; preds = %entry
  %key4 = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 0
  %0 = load i32, ptr %key4, align 8
  %cmp = icmp slt i32 %k, %0
  br i1 %cmp, label %if.then5, label %if.else

if.then5:                                         ; preds = %if.end3
  %l6 = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 1
  %1 = load ptr, ptr %l6, align 8
  %call7 = call ptr @insert(ptr noundef %1, i32 noundef %k)
  %l8 = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 1
  store ptr %call7, ptr %l8, align 8
  br label %if.end16

if.else:                                          ; preds = %if.end3
  %key9 = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 0
  %2 = load i32, ptr %key9, align 8
  %cmp10 = icmp sgt i32 %k, %2
  br i1 %cmp10, label %if.then11, label %if.end15

if.then11:                                        ; preds = %if.else
  %r12 = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 2
  %3 = load ptr, ptr %r12, align 8
  %call13 = call ptr @insert(ptr noundef %3, i32 noundef %k)
  %r14 = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 2
  store ptr %call13, ptr %r14, align 8
  br label %if.end15

if.end15:                                         ; preds = %if.then11, %if.else
  br label %if.end16

if.end16:                                         ; preds = %if.end15, %if.then5
  br label %return

return:                                           ; preds = %if.end16, %if.end
  %retval.0 = phi ptr [ %t, %if.end16 ], [ %call, %if.end ]
  ret ptr %retval.0
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @contains(ptr noundef %t, i32 noundef %k) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %cond.end, %entry
  %t.addr.0 = phi ptr [ %t, %entry ], [ %cond, %cond.end ]
  %tobool = icmp ne ptr %t.addr.0, null
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %key = getelementptr inbounds nuw %struct.T, ptr %t.addr.0, i32 0, i32 0
  %0 = load i32, ptr %key, align 8
  %cmp = icmp eq i32 %k, %0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %while.body
  br label %return

if.end:                                           ; preds = %while.body
  %key1 = getelementptr inbounds nuw %struct.T, ptr %t.addr.0, i32 0, i32 0
  %1 = load i32, ptr %key1, align 8
  %cmp2 = icmp slt i32 %k, %1
  br i1 %cmp2, label %cond.true, label %cond.false

cond.true:                                        ; preds = %if.end
  %l = getelementptr inbounds nuw %struct.T, ptr %t.addr.0, i32 0, i32 1
  %2 = load ptr, ptr %l, align 8
  br label %cond.end

cond.false:                                       ; preds = %if.end
  %r = getelementptr inbounds nuw %struct.T, ptr %t.addr.0, i32 0, i32 2
  %3 = load ptr, ptr %r, align 8
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi ptr [ %2, %cond.true ], [ %3, %cond.false ]
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  br label %return

return:                                           ; preds = %while.end, %if.then
  %retval.0 = phi i32 [ 1, %if.then ], [ 0, %while.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @inorder(ptr noundef %t, ptr noundef %out, i32 noundef %i) #0 {
entry:
  %tobool = icmp ne ptr %t, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %l = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 1
  %0 = load ptr, ptr %l, align 8
  %call = call i32 @inorder(ptr noundef %0, ptr noundef %out, i32 noundef %i)
  %key = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 0
  %1 = load i32, ptr %key, align 8
  %inc = add nsw i32 %call, 1
  %idxprom = sext i32 %call to i64
  %arrayidx = getelementptr inbounds i32, ptr %out, i64 %idxprom
  store i32 %1, ptr %arrayidx, align 4
  %r = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 2
  %2 = load ptr, ptr %r, align 8
  %call1 = call i32 @inorder(ptr noundef %2, ptr noundef %out, i32 noundef %inc)
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ %call1, %if.end ], [ %i, %if.then ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @depth(ptr noundef %t) #0 {
entry:
  %tobool = icmp ne ptr %t, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %l = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 1
  %0 = load ptr, ptr %l, align 8
  %call = call i32 @depth(ptr noundef %0)
  %r = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 2
  %1 = load ptr, ptr %r, align 8
  %call1 = call i32 @depth(ptr noundef %1)
  %cmp = icmp sgt i32 %call, %call1
  br i1 %cmp, label %cond.true, label %cond.false

cond.true:                                        ; preds = %if.end
  br label %cond.end

cond.false:                                       ; preds = %if.end
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %call, %cond.true ], [ %call1, %cond.false ]
  %add = add nsw i32 1, %cond
  br label %return

return:                                           ; preds = %cond.end, %if.then
  %retval.0 = phi i32 [ %add, %cond.end ], [ 0, %if.then ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @destroy(ptr noundef %t) #0 {
entry:
  %tobool = icmp ne ptr %t, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %l = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 1
  %0 = load ptr, ptr %l, align 8
  call void @destroy(ptr noundef %0)
  %r = getelementptr inbounds nuw %struct.T, ptr %t, i32 0, i32 2
  %1 = load ptr, ptr %r, align 8
  call void @destroy(ptr noundef %1)
  call void @free(ptr noundef %t)
  br label %return

return:                                           ; preds = %if.end, %if.then
  ret void
}

declare void @free(ptr noundef) #3

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %out = alloca [16 x i32], align 16
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %t.0 = phi ptr [ null, %entry ], [ %call, %for.inc ]
  %cmp = icmp slt i32 %i.0, 9
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [9 x i32], ptr @keys, i64 0, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %call = call ptr @insert(ptr noundef %t.0, i32 noundef %0)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  %arraydecay = getelementptr inbounds [16 x i32], ptr %out, i64 0, i64 0
  %call1 = call i32 @inorder(ptr noundef %t.0, ptr noundef %arraydecay, i32 noundef 0)
  br label %for.cond3

for.cond3:                                        ; preds = %for.inc11, %for.end
  %ok.0 = phi i32 [ 1, %for.end ], [ %ok.1, %for.inc11 ]
  %i2.0 = phi i32 [ 1, %for.end ], [ %inc12, %for.inc11 ]
  %cmp4 = icmp slt i32 %i2.0, %call1
  br i1 %cmp4, label %for.body5, label %for.end13

for.body5:                                        ; preds = %for.cond3
  %sub = sub nsw i32 %i2.0, 1
  %idxprom6 = sext i32 %sub to i64
  %arrayidx7 = getelementptr inbounds [16 x i32], ptr %out, i64 0, i64 %idxprom6
  %1 = load i32, ptr %arrayidx7, align 4
  %idxprom8 = sext i32 %i2.0 to i64
  %arrayidx9 = getelementptr inbounds [16 x i32], ptr %out, i64 0, i64 %idxprom8
  %2 = load i32, ptr %arrayidx9, align 4
  %cmp10 = icmp sge i32 %1, %2
  br i1 %cmp10, label %if.then, label %if.end

if.then:                                          ; preds = %for.body5
  br label %if.end

if.end:                                           ; preds = %if.then, %for.body5
  %ok.1 = phi i32 [ 0, %if.then ], [ %ok.0, %for.body5 ]
  br label %for.inc11

for.inc11:                                        ; preds = %if.end
  %inc12 = add nsw i32 %i2.0, 1
  br label %for.cond3, !llvm.loop !8

for.end13:                                        ; preds = %for.cond3
  %call14 = call i32 @contains(ptr noundef %t.0, i32 noundef 65)
  %call15 = call i32 @contains(ptr noundef %t.0, i32 noundef 20)
  %add = add nsw i32 %call14, %call15
  %call16 = call i32 @contains(ptr noundef %t.0, i32 noundef 55)
  %add17 = add nsw i32 %add, %call16
  %call18 = call i32 @depth(ptr noundef %t.0)
  call void @destroy(ptr noundef %t.0)
  %call19 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call1, i32 noundef %ok.0, i32 noundef %add17, i32 noundef %call18)
  %tobool = icmp ne i32 %ok.0, 0
  %3 = zext i1 %tobool to i64
  %cond = select i1 %tobool, i32 100, i32 0
  %mul = mul nsw i32 10, %call18
  %add20 = add nsw i32 %cond, %mul
  %add21 = add nsw i32 %add20, %add17
  ret i32 %add21
}

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { allocsize(0) }
attributes #5 = { noreturn nounwind }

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
