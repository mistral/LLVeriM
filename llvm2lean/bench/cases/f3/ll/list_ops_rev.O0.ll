; ModuleID = 'll/list_ops_rev.O0raw.ll'
source_filename = "src/list_ops_rev.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Node = type { i32, ptr }

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @push(ptr noundef %h, i32 noundef %v) #0 {
entry:
  %call = call ptr @malloc(i64 noundef 16) #5
  %tobool = icmp ne ptr %call, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  call void @abort() #6
  unreachable

if.end:                                           ; preds = %entry
  %v1 = getelementptr inbounds nuw %struct.Node, ptr %call, i32 0, i32 0
  store i32 %v, ptr %v1, align 8
  %next = getelementptr inbounds nuw %struct.Node, ptr %call, i32 0, i32 1
  store ptr %h, ptr %next, align 8
  ret ptr %call
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @build(i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %h.0 = phi ptr [ null, %entry ], [ %call, %for.inc ]
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp sle i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %i.0, 3
  %call = call ptr @push(ptr noundef %h.0, i32 noundef %mul)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret ptr %h.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @reverse(ptr noundef %h) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %r.0 = phi ptr [ null, %entry ], [ %h.addr.0, %while.body ]
  %h.addr.0 = phi ptr [ %h, %entry ], [ %2, %while.body ]
  %tobool = icmp ne ptr %h.addr.0, null
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %next = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  %0 = load ptr, ptr %next, align 8
  %tobool1 = icmp ne ptr %0, null
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %1 = phi i1 [ false, %while.cond ], [ %tobool1, %land.rhs ]
  br i1 %1, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  %next2 = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  %2 = load ptr, ptr %next2, align 8
  %next3 = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  store ptr %r.0, ptr %next3, align 8
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %land.end
  ret ptr %r.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @length(ptr noundef %h) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %k.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %h.addr.0 = phi ptr [ %h, %entry ], [ %0, %for.inc ]
  %tobool = icmp ne ptr %h.addr.0, null
  br i1 %tobool, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %inc = add nsw i32 %k.0, 1
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %next = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  %0 = load ptr, ptr %next, align 8
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  ret i32 %k.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @sum(ptr noundef %h) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %h.addr.0 = phi ptr [ %h, %entry ], [ %1, %for.inc ]
  %tobool = icmp ne ptr %h.addr.0, null
  br i1 %tobool, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %v = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 0
  %0 = load i32, ptr %v, align 8
  %add = add nsw i32 %s.0, %0
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %next = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  %1 = load ptr, ptr %next, align 8
  br label %for.cond, !llvm.loop !9

for.end:                                          ; preds = %for.cond
  ret i32 %s.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @free_all(ptr noundef %h) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %h.addr.0 = phi ptr [ %h, %entry ], [ %0, %while.body ]
  %tobool = icmp ne ptr %h.addr.0, null
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %next = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  %0 = load ptr, ptr %next, align 8
  call void @free(ptr noundef %h.addr.0)
  br label %while.cond, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  ret void
}

declare void @free(ptr noundef) #3

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @calloc_sum(i32 noundef %n) #0 {
entry:
  %conv = sext i32 %n to i64
  %call = call ptr @calloc(i64 noundef %conv, i64 noundef 4) #7
  %tobool = icmp ne ptr %call, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  call void @abort() #6
  unreachable

if.end:                                           ; preds = %entry
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %if.end
  %i.0 = phi i32 [ 0, %if.end ], [ %add, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %call, i64 %idxprom
  store i32 %i.0, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %add = add nsw i32 %i.0, 3
  br label %for.cond, !llvm.loop !11

for.end:                                          ; preds = %for.cond
  br label %for.cond3

for.cond3:                                        ; preds = %for.inc10, %for.end
  %s.0 = phi i32 [ 0, %for.end ], [ %add9, %for.inc10 ]
  %i2.0 = phi i32 [ 0, %for.end ], [ %inc, %for.inc10 ]
  %cmp4 = icmp slt i32 %i2.0, %n
  br i1 %cmp4, label %for.body6, label %for.end11

for.body6:                                        ; preds = %for.cond3
  %idxprom7 = sext i32 %i2.0 to i64
  %arrayidx8 = getelementptr inbounds i32, ptr %call, i64 %idxprom7
  %0 = load i32, ptr %arrayidx8, align 4
  %add9 = add nsw i32 %s.0, %0
  br label %for.inc10

for.inc10:                                        ; preds = %for.body6
  %inc = add nsw i32 %i2.0, 1
  br label %for.cond3, !llvm.loop !12

for.end11:                                        ; preds = %for.cond3
  call void @free(ptr noundef %call)
  ret i32 %s.0
}

; Function Attrs: allocsize(0,1)
declare ptr @calloc(i64 noundef, i64 noundef) #4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call ptr @build(i32 noundef 20)
  %call1 = call ptr @reverse(ptr noundef %call)
  %v = getelementptr inbounds nuw %struct.Node, ptr %call1, i32 0, i32 0
  %0 = load i32, ptr %v, align 8
  %call2 = call i32 @length(ptr noundef %call1)
  %call3 = call i32 @sum(ptr noundef %call1)
  call void @free_all(ptr noundef %call1)
  %call4 = call i32 @calloc_sum(i32 noundef 16)
  %call5 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4)
  %and = and i32 %call3, 127
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { allocsize(0,1) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { allocsize(0) }
attributes #6 = { noreturn nounwind }
attributes #7 = { allocsize(0,1) }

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
!9 = distinct !{!9, !6}
!10 = distinct !{!10, !6}
!11 = distinct !{!11, !6}
!12 = distinct !{!12, !6}
