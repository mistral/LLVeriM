; ModuleID = 'll/hash_chain_del_uaf.O0raw.ll'
source_filename = "src/hash_chain_del_uaf.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Map = type { [4 x ptr], i32 }
%struct.E = type { i32, i32, ptr }

@.str = private unnamed_addr constant [28 x i8] c"%d %d %d %d %d %d %d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @map_put(ptr noundef %m, i32 noundef %k, i32 noundef %v) #0 {
entry:
  %b = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 0
  %call = call i32 @slot(i32 noundef %k)
  %idxprom = zext i32 %call to i64
  %arrayidx = getelementptr inbounds nuw [4 x ptr], ptr %b, i64 0, i64 %idxprom
  %0 = load ptr, ptr %arrayidx, align 8
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %e.0 = phi ptr [ %0, %entry ], [ %2, %for.inc ]
  %tobool = icmp ne ptr %e.0, null
  br i1 %tobool, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %key = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 0
  %1 = load i32, ptr %key, align 8
  %cmp = icmp eq i32 %1, %k
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %for.body
  %val = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 1
  store i32 %v, ptr %val, align 4
  br label %return

if.end:                                           ; preds = %for.body
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %next = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 2
  %2 = load ptr, ptr %next, align 8
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %call2 = call ptr @malloc(i64 noundef 16) #5
  %tobool3 = icmp ne ptr %call2, null
  br i1 %tobool3, label %if.end5, label %if.then4

if.then4:                                         ; preds = %for.end
  call void @abort() #6
  unreachable

if.end5:                                          ; preds = %for.end
  %key6 = getelementptr inbounds nuw %struct.E, ptr %call2, i32 0, i32 0
  store i32 %k, ptr %key6, align 8
  %val7 = getelementptr inbounds nuw %struct.E, ptr %call2, i32 0, i32 1
  store i32 %v, ptr %val7, align 4
  %3 = load ptr, ptr %arrayidx, align 8
  %next8 = getelementptr inbounds nuw %struct.E, ptr %call2, i32 0, i32 2
  store ptr %3, ptr %next8, align 8
  store ptr %call2, ptr %arrayidx, align 8
  %size = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 1
  %4 = load i32, ptr %size, align 8
  %inc = add nsw i32 %4, 1
  store i32 %inc, ptr %size, align 8
  br label %return

return:                                           ; preds = %if.end5, %if.then
  %retval.0 = phi i32 [ 0, %if.then ], [ 1, %if.end5 ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @slot(i32 noundef %k) #0 {
entry:
  %rem = urem i32 %k, 4
  ret i32 %rem
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @map_get(ptr noundef %m, i32 noundef %k, i32 noundef %dflt) #0 {
entry:
  %b = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 0
  %call = call i32 @slot(i32 noundef %k)
  %idxprom = zext i32 %call to i64
  %arrayidx = getelementptr inbounds nuw [4 x ptr], ptr %b, i64 0, i64 %idxprom
  %0 = load ptr, ptr %arrayidx, align 8
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %e.0 = phi ptr [ %0, %entry ], [ %3, %for.inc ]
  %tobool = icmp ne ptr %e.0, null
  br i1 %tobool, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %key = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 0
  %1 = load i32, ptr %key, align 8
  %cmp = icmp eq i32 %1, %k
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %for.body
  %val = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 1
  %2 = load i32, ptr %val, align 4
  br label %return

if.end:                                           ; preds = %for.body
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %next = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 2
  %3 = load ptr, ptr %next, align 8
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  br label %return

return:                                           ; preds = %for.end, %if.then
  %retval.0 = phi i32 [ %2, %if.then ], [ %dflt, %for.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @map_del(ptr noundef %m, i32 noundef %k) #0 {
entry:
  %b = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 0
  %call = call i32 @slot(i32 noundef %k)
  %idxprom = zext i32 %call to i64
  %arrayidx = getelementptr inbounds nuw [4 x ptr], ptr %b, i64 0, i64 %idxprom
  %0 = load ptr, ptr %arrayidx, align 8
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %pp.0 = phi ptr [ %arrayidx, %entry ], [ %next1, %for.inc ]
  %e.0 = phi ptr [ %0, %entry ], [ %4, %for.inc ]
  %tobool = icmp ne ptr %e.0, null
  br i1 %tobool, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %key = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 0
  %1 = load i32, ptr %key, align 8
  %cmp = icmp eq i32 %1, %k
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %for.body
  call void @free(ptr noundef %e.0)
  %next = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 2
  %2 = load ptr, ptr %next, align 8
  store ptr %2, ptr %pp.0, align 8
  %size = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 1
  %3 = load i32, ptr %size, align 8
  %dec = add nsw i32 %3, -1
  store i32 %dec, ptr %size, align 8
  br label %return

if.end:                                           ; preds = %for.body
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %next1 = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 2
  %next2 = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 2
  %4 = load ptr, ptr %next2, align 8
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  br label %return

return:                                           ; preds = %for.end, %if.then
  %retval.0 = phi i32 [ 1, %if.then ], [ 0, %for.end ]
  ret i32 %retval.0
}

declare void @free(ptr noundef) #3

; Function Attrs: noinline nounwind uwtable
define dso_local void @map_clear(ptr noundef %m) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 4
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %b = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [4 x ptr], ptr %b, i64 0, i64 %idxprom
  %0 = load ptr, ptr %arrayidx, align 8
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %e.0 = phi ptr [ %0, %for.body ], [ %1, %while.body ]
  %tobool = icmp ne ptr %e.0, null
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %next = getelementptr inbounds nuw %struct.E, ptr %e.0, i32 0, i32 2
  %1 = load ptr, ptr %next, align 8
  call void @free(ptr noundef %e.0)
  br label %while.cond, !llvm.loop !9

while.end:                                        ; preds = %while.cond
  %b1 = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 0
  %idxprom2 = sext i32 %i.0 to i64
  %arrayidx3 = getelementptr inbounds [4 x ptr], ptr %b1, i64 0, i64 %idxprom2
  store ptr null, ptr %arrayidx3, align 8
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !10

for.end:                                          ; preds = %for.cond
  %size = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 1
  store i32 0, ptr %size, align 8
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %m = alloca %struct.Map, align 8
  call void @llvm.memset.p0.i64(ptr align 8 %m, i8 0, i64 40, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %k.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %k.0, 12
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %k.0, 10
  %call = call i32 @map_put(ptr noundef %m, i32 noundef %k.0, i32 noundef %mul)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %k.0, 1
  br label %for.cond, !llvm.loop !11

for.end:                                          ; preds = %for.cond
  %call1 = call i32 @map_put(ptr noundef %m, i32 noundef 5, i32 noundef 555)
  %call2 = call i32 @map_del(ptr noundef %m, i32 noundef 4)
  %call3 = call i32 @map_del(ptr noundef %m, i32 noundef 4)
  %call4 = call i32 @map_del(ptr noundef %m, i32 noundef 8)
  %call5 = call i32 @map_get(ptr noundef %m, i32 noundef 5, i32 noundef -1)
  %call6 = call i32 @map_get(ptr noundef %m, i32 noundef 4, i32 noundef -1)
  %call7 = call i32 @map_get(ptr noundef %m, i32 noundef 0, i32 noundef -1)
  %call8 = call i32 @map_get(ptr noundef %m, i32 noundef 11, i32 noundef -1)
  %size9 = getelementptr inbounds nuw %struct.Map, ptr %m, i32 0, i32 1
  %0 = load i32, ptr %size9, align 8
  call void @map_clear(ptr noundef %m)
  %call10 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4, i32 noundef %call5, i32 noundef %call6, i32 noundef %call7, i32 noundef %call8, i32 noundef %0)
  %add = add nsw i32 %0, %call2
  %add11 = add nsw i32 %add, %call4
  ret i32 %add11
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #4

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #5 = { allocsize(0) }
attributes #6 = { noreturn nounwind }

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
