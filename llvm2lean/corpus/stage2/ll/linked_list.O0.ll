; ModuleID = 'll/linked_list.O0raw.ll'
source_filename = "src/linked_list.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Node = type { i32, ptr }

@.str = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %h.0 = phi ptr [ null, %entry ], [ %call, %for.inc ]
  %cmp = icmp sle i32 %i.0, 20
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %i.0, 3
  %call = call ptr @push(ptr noundef %h.0, i32 noundef %mul)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %call1 = call ptr @reverse(ptr noundef %h.0)
  %v = getelementptr inbounds nuw %struct.Node, ptr %call1, i32 0, i32 0
  %0 = load i32, ptr %v, align 8
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.end
  %sum.0 = phi i32 [ 0, %for.end ], [ %add, %while.body ]
  %h.1 = phi ptr [ %call1, %for.end ], [ %1, %while.body ]
  %tobool = icmp ne ptr %h.1, null
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %next = getelementptr inbounds nuw %struct.Node, ptr %h.1, i32 0, i32 1
  %1 = load ptr, ptr %next, align 8
  %v2 = getelementptr inbounds nuw %struct.Node, ptr %h.1, i32 0, i32 0
  %2 = load i32, ptr %v2, align 8
  %add = add nsw i32 %sum.0, %2
  call void @free(ptr noundef %h.1)
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %while.cond
  %call3 = call ptr @calloc(i64 noundef 16, i64 noundef 4) #5
  %tobool4 = icmp ne ptr %call3, null
  br i1 %tobool4, label %if.end, label %if.then

if.then:                                          ; preds = %while.end
  call void @abort() #6
  unreachable

if.end:                                           ; preds = %while.end
  br label %for.cond6

for.cond6:                                        ; preds = %for.inc9, %if.end
  %i5.0 = phi i32 [ 0, %if.end ], [ %add10, %for.inc9 ]
  %cmp7 = icmp slt i32 %i5.0, 16
  br i1 %cmp7, label %for.body8, label %for.end11

for.body8:                                        ; preds = %for.cond6
  %idxprom = sext i32 %i5.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %call3, i64 %idxprom
  store i32 %i5.0, ptr %arrayidx, align 4
  br label %for.inc9

for.inc9:                                         ; preds = %for.body8
  %add10 = add nsw i32 %i5.0, 3
  br label %for.cond6, !llvm.loop !8

for.end11:                                        ; preds = %for.cond6
  br label %for.cond13

for.cond13:                                       ; preds = %for.inc19, %for.end11
  %s2.0 = phi i32 [ 0, %for.end11 ], [ %add18, %for.inc19 ]
  %i12.0 = phi i32 [ 0, %for.end11 ], [ %inc20, %for.inc19 ]
  %cmp14 = icmp slt i32 %i12.0, 16
  br i1 %cmp14, label %for.body15, label %for.end21

for.body15:                                       ; preds = %for.cond13
  %idxprom16 = sext i32 %i12.0 to i64
  %arrayidx17 = getelementptr inbounds i32, ptr %call3, i64 %idxprom16
  %3 = load i32, ptr %arrayidx17, align 4
  %add18 = add nsw i32 %s2.0, %3
  br label %for.inc19

for.inc19:                                        ; preds = %for.body15
  %inc20 = add nsw i32 %i12.0, 1
  br label %for.cond13, !llvm.loop !9

for.end21:                                        ; preds = %for.cond13
  call void @free(ptr noundef %call3)
  %call22 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %0, i32 noundef %sum.0, i32 noundef %s2.0)
  %and = and i32 %sum.0, 127
  ret i32 %and
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @push(ptr noundef %h, i32 noundef %v) #0 {
entry:
  %call = call ptr @malloc(i64 noundef 16) #7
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

; Function Attrs: noinline nounwind uwtable
define internal ptr @reverse(ptr noundef %h) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %r.0 = phi ptr [ null, %entry ], [ %h.addr.0, %while.body ]
  %h.addr.0 = phi ptr [ %h, %entry ], [ %0, %while.body ]
  %tobool = icmp ne ptr %h.addr.0, null
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %next = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  %0 = load ptr, ptr %next, align 8
  %next1 = getelementptr inbounds nuw %struct.Node, ptr %h.addr.0, i32 0, i32 1
  store ptr %r.0, ptr %next1, align 8
  br label %while.cond, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  ret ptr %r.0
}

declare void @free(ptr noundef) #1

; Function Attrs: allocsize(0,1)
declare ptr @calloc(i64 noundef, i64 noundef) #2

; Function Attrs: noreturn nounwind
declare void @abort() #3

declare i32 @printf(ptr noundef, ...) #1

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #4

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { allocsize(0,1) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { allocsize(0,1) }
attributes #6 = { noreturn nounwind }
attributes #7 = { allocsize(0) }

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
