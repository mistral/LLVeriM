; ModuleID = 'll/cxx_templates.O0raw.ll'
source_filename = "src/cxx_templates.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Vec = type { [8 x i32], i32 }
%struct.Vec.2 = type { [4 x %struct.P], i32 }
%struct.P = type { i32, i32 }
%class.anon.5 = type { ptr }
%class.anon = type { i8 }
%class.anon.0 = type { i8 }
%class.anon.3 = type { i8 }

$_ZN3VecIiLi8EEC2Ev = comdat any

$_ZN3VecIiLi8EE4pushEi = comdat any

$_ZN3VecI1PLi4EEC2Ev = comdat any

$_ZN3VecI1PLi4EE4pushES0_ = comdat any

$_Z4maxvIiET_S0_S0_ = comdat any

$_ZNK1PplERKS_ = comdat any

@.str = private unnamed_addr constant [16 x i8] c"%d %d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #0 {
entry:
  %v = alloca %struct.Vec, align 4
  %ps = alloca %struct.Vec.2, align 4
  %agg.tmp3 = alloca %struct.P, align 4
  %agg.tmp4 = alloca %struct.P, align 4
  %agg.tmp7 = alloca %struct.P, align 4
  %t = alloca %struct.P, align 4
  %agg.tmp10 = alloca %struct.P, align 4
  %k = alloca i32, align 4
  %addk = alloca %class.anon.5, align 8
  call void @_ZN3VecIiLi8EEC2Ev(ptr noundef nonnull align 4 dereferenceable(36) %v) #5
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp sle i32 %i.0, 10
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %i.0, 7
  %rem = srem i32 %mul, 11
  call void @_ZN3VecIiLi8EE4pushEi(ptr noundef nonnull align 4 dereferenceable(36) %v, i32 noundef %rem)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %call = call noundef i32 @"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_"(ptr noundef nonnull align 4 dereferenceable(36) %v, i32 noundef 0)
  %call2 = call noundef i32 @"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_"(ptr noundef nonnull align 4 dereferenceable(36) %v, i32 noundef 0)
  call void @_ZN3VecI1PLi4EEC2Ev(ptr noundef nonnull align 4 dereferenceable(36) %ps) #5
  %x = getelementptr inbounds nuw %struct.P, ptr %agg.tmp3, i32 0, i32 0
  store i32 1, ptr %x, align 4
  %y = getelementptr inbounds nuw %struct.P, ptr %agg.tmp3, i32 0, i32 1
  store i32 2, ptr %y, align 4
  %0 = load i64, ptr %agg.tmp3, align 4
  call void @_ZN3VecI1PLi4EE4pushES0_(ptr noundef nonnull align 4 dereferenceable(36) %ps, i64 %0)
  %x5 = getelementptr inbounds nuw %struct.P, ptr %agg.tmp4, i32 0, i32 0
  store i32 3, ptr %x5, align 4
  %y6 = getelementptr inbounds nuw %struct.P, ptr %agg.tmp4, i32 0, i32 1
  store i32 4, ptr %y6, align 4
  %1 = load i64, ptr %agg.tmp4, align 4
  call void @_ZN3VecI1PLi4EE4pushES0_(ptr noundef nonnull align 4 dereferenceable(36) %ps, i64 %1)
  %x8 = getelementptr inbounds nuw %struct.P, ptr %agg.tmp7, i32 0, i32 0
  store i32 5, ptr %x8, align 4
  %y9 = getelementptr inbounds nuw %struct.P, ptr %agg.tmp7, i32 0, i32 1
  store i32 6, ptr %y9, align 4
  %2 = load i64, ptr %agg.tmp7, align 4
  call void @_ZN3VecI1PLi4EE4pushES0_(ptr noundef nonnull align 4 dereferenceable(36) %ps, i64 %2)
  %x11 = getelementptr inbounds nuw %struct.P, ptr %agg.tmp10, i32 0, i32 0
  store i32 0, ptr %x11, align 4
  %y12 = getelementptr inbounds nuw %struct.P, ptr %agg.tmp10, i32 0, i32 1
  store i32 0, ptr %y12, align 4
  %3 = load i64, ptr %agg.tmp10, align 4
  %call14 = call i64 @"_ZNK3VecI1PLi4EE4foldIZ4mainE3$_2EES0_S0_T_"(ptr noundef nonnull align 4 dereferenceable(36) %ps, i64 %3)
  store i64 %call14, ptr %t, align 4
  store i32 3, ptr %k, align 4
  %4 = getelementptr inbounds nuw %class.anon.5, ptr %addk, i32 0, i32 0
  store ptr %k, ptr %4, align 8
  store i32 10, ptr %k, align 4
  %x15 = getelementptr inbounds nuw %struct.P, ptr %t, i32 0, i32 0
  %5 = load i32, ptr %x15, align 4
  %y16 = getelementptr inbounds nuw %struct.P, ptr %t, i32 0, i32 1
  %6 = load i32, ptr %y16, align 4
  %call17 = call noundef i32 @"_ZZ4mainENK3$_3clEi"(ptr noundef nonnull align 8 dereferenceable(8) %addk, i32 noundef 5)
  %call18 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %call2, i32 noundef %5, i32 noundef %6, i32 noundef %call17)
  ret i32 %call
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3VecIiLi8EEC2Ev(ptr noundef nonnull align 4 dereferenceable(36) %this) unnamed_addr #1 comdat align 2 {
entry:
  %size = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 1
  store i32 0, ptr %size, align 4
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3VecIiLi8EE4pushEi(ptr noundef nonnull align 4 dereferenceable(36) %this, i32 noundef %v) #1 comdat align 2 {
entry:
  %size = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 1
  %0 = load i32, ptr %size, align 4
  %cmp = icmp slt i32 %0, 8
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %data = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 0
  %size2 = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 1
  %1 = load i32, ptr %size2, align 4
  %inc = add nsw i32 %1, 1
  store i32 %inc, ptr %size2, align 4
  %idxprom = sext i32 %1 to i64
  %arrayidx = getelementptr inbounds [8 x i32], ptr %data, i64 0, i64 %idxprom
  store i32 %v, ptr %arrayidx, align 4
  br label %if.end

if.end:                                           ; preds = %if.then, %entry
  ret void
}

; Function Attrs: mustprogress noinline uwtable
define internal noundef i32 @"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_"(ptr noundef nonnull align 4 dereferenceable(36) %this, i32 noundef %init) #2 align 2 {
entry:
  %f = alloca %class.anon, align 1
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %init.addr.0 = phi i32 [ %init, %entry ], [ %call, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %size = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 1
  %0 = load i32, ptr %size, align 4
  %cmp = icmp slt i32 %i.0, %0
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %data = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [8 x i32], ptr %data, i64 0, i64 %idxprom
  %1 = load i32, ptr %arrayidx, align 4
  %call = call noundef i32 @"_ZZ4mainENK3$_0clEii"(ptr noundef nonnull align 1 dereferenceable(1) %f, i32 noundef %init.addr.0, i32 noundef %1)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret i32 %init.addr.0
}

; Function Attrs: mustprogress noinline uwtable
define internal noundef i32 @"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_"(ptr noundef nonnull align 4 dereferenceable(36) %this, i32 noundef %init) #2 align 2 {
entry:
  %f = alloca %class.anon.0, align 1
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %init.addr.0 = phi i32 [ %init, %entry ], [ %call, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %size = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 1
  %0 = load i32, ptr %size, align 4
  %cmp = icmp slt i32 %i.0, %0
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %data = getelementptr inbounds nuw %struct.Vec, ptr %this, i32 0, i32 0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [8 x i32], ptr %data, i64 0, i64 %idxprom
  %1 = load i32, ptr %arrayidx, align 4
  %call = call noundef i32 @"_ZZ4mainENK3$_1clEii"(ptr noundef nonnull align 1 dereferenceable(1) %f, i32 noundef %init.addr.0, i32 noundef %1)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  ret i32 %init.addr.0
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3VecI1PLi4EEC2Ev(ptr noundef nonnull align 4 dereferenceable(36) %this) unnamed_addr #1 comdat align 2 {
entry:
  %data = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 0
  %size = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 1
  store i32 0, ptr %size, align 4
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3VecI1PLi4EE4pushES0_(ptr noundef nonnull align 4 dereferenceable(36) %this, i64 %v.coerce) #1 comdat align 2 {
entry:
  %v = alloca %struct.P, align 4
  store i64 %v.coerce, ptr %v, align 4
  %size = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 1
  %0 = load i32, ptr %size, align 4
  %cmp = icmp slt i32 %0, 4
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %data = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 0
  %size2 = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 1
  %1 = load i32, ptr %size2, align 4
  %inc = add nsw i32 %1, 1
  store i32 %inc, ptr %size2, align 4
  %idxprom = sext i32 %1 to i64
  %arrayidx = getelementptr inbounds [4 x %struct.P], ptr %data, i64 0, i64 %idxprom
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %arrayidx, ptr align 4 %v, i64 8, i1 false)
  br label %if.end

if.end:                                           ; preds = %if.then, %entry
  ret void
}

; Function Attrs: mustprogress noinline uwtable
define internal i64 @"_ZNK3VecI1PLi4EE4foldIZ4mainE3$_2EES0_S0_T_"(ptr noundef nonnull align 4 dereferenceable(36) %this, i64 %init.coerce) #2 align 2 {
entry:
  %retval = alloca %struct.P, align 4
  %init = alloca %struct.P, align 4
  %f = alloca %class.anon.3, align 1
  %ref.tmp = alloca %struct.P, align 4
  %agg.tmp = alloca %struct.P, align 4
  %agg.tmp2 = alloca %struct.P, align 4
  store i64 %init.coerce, ptr %init, align 4
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %size = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 1
  %0 = load i32, ptr %size, align 4
  %cmp = icmp slt i32 %i.0, %0
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %agg.tmp, ptr align 4 %init, i64 8, i1 false)
  %data = getelementptr inbounds nuw %struct.Vec.2, ptr %this, i32 0, i32 0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [4 x %struct.P], ptr %data, i64 0, i64 %idxprom
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %agg.tmp2, ptr align 4 %arrayidx, i64 8, i1 false)
  %1 = load i64, ptr %agg.tmp, align 4
  %2 = load i64, ptr %agg.tmp2, align 4
  %call = call i64 @"_ZZ4mainENK3$_2clE1PS0_"(ptr noundef nonnull align 1 dereferenceable(1) %f, i64 %1, i64 %2)
  store i64 %call, ptr %ref.tmp, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %init, ptr align 4 %ref.tmp, i64 8, i1 false)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !9

for.end:                                          ; preds = %for.cond
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %retval, ptr align 4 %init, i64 8, i1 false)
  %3 = load i64, ptr %retval, align 4
  ret i64 %3
}

declare i32 @printf(ptr noundef, ...) #3

; Function Attrs: mustprogress noinline nounwind uwtable
define internal noundef i32 @"_ZZ4mainENK3$_3clEi"(ptr noundef nonnull align 8 dereferenceable(8) %this, i32 noundef %x) #1 align 2 {
entry:
  %0 = getelementptr inbounds nuw %class.anon.5, ptr %this, i32 0, i32 0
  %1 = load ptr, ptr %0, align 8, !nonnull !10, !align !11
  %2 = load i32, ptr %1, align 4
  %add = add nsw i32 %x, %2
  ret i32 %add
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal noundef i32 @"_ZZ4mainENK3$_0clEii"(ptr noundef nonnull align 1 dereferenceable(1) %this, i32 noundef %a, i32 noundef %b) #1 align 2 {
entry:
  %add = add nsw i32 %a, %b
  ret i32 %add
}

; Function Attrs: mustprogress noinline uwtable
define internal noundef i32 @"_ZZ4mainENK3$_1clEii"(ptr noundef nonnull align 1 dereferenceable(1) %this, i32 noundef %a, i32 noundef %b) #2 align 2 {
entry:
  %call = call noundef i32 @_Z4maxvIiET_S0_S0_(i32 noundef %a, i32 noundef %b)
  ret i32 %call
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef i32 @_Z4maxvIiET_S0_S0_(i32 noundef %a, i32 noundef %b) #1 comdat {
entry:
  %cmp = icmp slt i32 %a, %b
  br i1 %cmp, label %cond.true, label %cond.false

cond.true:                                        ; preds = %entry
  br label %cond.end

cond.false:                                       ; preds = %entry
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %b, %cond.true ], [ %a, %cond.false ]
  ret i32 %cond
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #4

; Function Attrs: mustprogress noinline uwtable
define internal i64 @"_ZZ4mainENK3$_2clE1PS0_"(ptr noundef nonnull align 1 dereferenceable(1) %this, i64 %a.coerce, i64 %b.coerce) #2 align 2 {
entry:
  %a = alloca %struct.P, align 4
  %b = alloca %struct.P, align 4
  store i64 %a.coerce, ptr %a, align 4
  store i64 %b.coerce, ptr %b, align 4
  %call = call i64 @_ZNK1PplERKS_(ptr noundef nonnull align 4 dereferenceable(8) %a, ptr noundef nonnull align 4 dereferenceable(8) %b)
  ret i64 %call
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local i64 @_ZNK1PplERKS_(ptr noundef nonnull align 4 dereferenceable(8) %this, ptr noundef nonnull align 4 dereferenceable(8) %o) #1 comdat align 2 {
entry:
  %retval = alloca %struct.P, align 4
  %x = getelementptr inbounds nuw %struct.P, ptr %retval, i32 0, i32 0
  %x2 = getelementptr inbounds nuw %struct.P, ptr %this, i32 0, i32 0
  %0 = load i32, ptr %x2, align 4
  %x3 = getelementptr inbounds nuw %struct.P, ptr %o, i32 0, i32 0
  %1 = load i32, ptr %x3, align 4
  %add = add nsw i32 %0, %1
  store i32 %add, ptr %x, align 4
  %y = getelementptr inbounds nuw %struct.P, ptr %retval, i32 0, i32 1
  %y4 = getelementptr inbounds nuw %struct.P, ptr %this, i32 0, i32 1
  %2 = load i32, ptr %y4, align 4
  %y5 = getelementptr inbounds nuw %struct.P, ptr %o, i32 0, i32 1
  %3 = load i32, ptr %y5, align 4
  %add6 = add nsw i32 %2, %3
  store i32 %add6, ptr %y, align 4
  %4 = load i64, ptr %retval, align 4
  ret i64 %4
}

attributes #0 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress noinline uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nounwind }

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
!10 = !{}
!11 = !{i64 4}
