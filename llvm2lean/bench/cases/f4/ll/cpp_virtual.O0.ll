; ModuleID = 'll/cpp_virtual.O0raw.ll'
source_filename = "src/cpp_virtual.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Tracked = type { i32 }
%struct.Rect = type { %struct.Shape, i32, i32 }
%struct.Shape = type { ptr }

$_ZN4RectC2Eii = comdat any

$_ZN6SquareC2Ei = comdat any

$_ZN7TrackedC2Ei = comdat any

$_ZN7TrackedD2Ev = comdat any

$_ZN5ShapeC2Ev = comdat any

$_ZN4RectD2Ev = comdat any

$_ZN4RectD0Ev = comdat any

$_ZNK4Rect4areaEv = comdat any

$_ZNK4Rect4nameEv = comdat any

$_ZN5ShapeD2Ev = comdat any

$_ZN5ShapeD0Ev = comdat any

$_ZNK5Shape4nameEv = comdat any

$_ZN6SquareD2Ev = comdat any

$_ZN6SquareD0Ev = comdat any

$_ZNK6Square4nameEv = comdat any

$_ZTV4Rect = comdat any

$_ZTV5Shape = comdat any

$_ZTV6Square = comdat any

@.str = private unnamed_addr constant [7 x i8] c"%s %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [9 x i8] c"live %d\0A\00", align 1
@_ZL4live = internal global i32 0, align 4
@.str.2 = private unnamed_addr constant [18 x i8] c"live %d total %d\0A\00", align 1
@_ZTV4Rect = linkonce_odr dso_local unnamed_addr constant { [6 x ptr] } { [6 x ptr] [ptr null, ptr null, ptr @_ZN4RectD2Ev, ptr @_ZN4RectD0Ev, ptr @_ZNK4Rect4areaEv, ptr @_ZNK4Rect4nameEv] }, comdat, align 8
@_ZTV5Shape = linkonce_odr dso_local unnamed_addr constant { [6 x ptr] } { [6 x ptr] [ptr null, ptr null, ptr @_ZN5ShapeD2Ev, ptr @_ZN5ShapeD0Ev, ptr @__cxa_pure_virtual, ptr @_ZNK5Shape4nameEv] }, comdat, align 8
@.str.3 = private unnamed_addr constant [6 x i8] c"shape\00", align 1
@.str.4 = private unnamed_addr constant [5 x i8] c"rect\00", align 1
@_ZTV6Square = linkonce_odr dso_local unnamed_addr constant { [6 x ptr] } { [6 x ptr] [ptr null, ptr null, ptr @_ZN6SquareD2Ev, ptr @_ZN6SquareD0Ev, ptr @_ZNK4Rect4areaEv, ptr @_ZNK6Square4nameEv] }, comdat, align 8
@.str.5 = private unnamed_addr constant [7 x i8] c"square\00", align 1

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #0 {
entry:
  %shapes = alloca [3 x ptr], align 16
  %a = alloca %struct.Tracked, align 4
  %b = alloca %struct.Tracked, align 4
  %call = call noalias noundef nonnull ptr @_Znwm(i64 noundef 16) #6
  call void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %call, i32 noundef 2, i32 noundef 3)
  store ptr %call, ptr %shapes, align 8
  %arrayinit.element = getelementptr inbounds ptr, ptr %shapes, i64 1
  %call1 = call noalias noundef nonnull ptr @_Znwm(i64 noundef 16) #6
  call void @_ZN6SquareC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %call1, i32 noundef 4)
  store ptr %call1, ptr %arrayinit.element, align 8
  %arrayinit.element2 = getelementptr inbounds ptr, ptr %shapes, i64 2
  %call3 = call noalias noundef nonnull ptr @_Znwm(i64 noundef 16) #6
  call void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %call3, i32 noundef 5, i32 noundef 1)
  store ptr %call3, ptr %arrayinit.element2, align 8
  %arraydecay = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %arraydecay4 = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %add.ptr = getelementptr inbounds ptr, ptr %arraydecay4, i64 3
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %__begin1.0 = phi ptr [ %arraydecay, %entry ], [ %incdec.ptr, %for.inc ]
  %total.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %cmp = icmp ne ptr %__begin1.0, %add.ptr
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %0 = load ptr, ptr %__begin1.0, align 8
  %vtable = load ptr, ptr %0, align 8
  %vfn = getelementptr inbounds ptr, ptr %vtable, i64 2
  %1 = load ptr, ptr %vfn, align 8
  %call5 = call noundef i32 %1(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %add = add nsw i32 %total.0, %call5
  %vtable6 = load ptr, ptr %0, align 8
  %vfn7 = getelementptr inbounds ptr, ptr %vtable6, i64 3
  %2 = load ptr, ptr %vfn7, align 8
  %call8 = call noundef ptr %2(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %vtable9 = load ptr, ptr %0, align 8
  %vfn10 = getelementptr inbounds ptr, ptr %vtable9, i64 2
  %3 = load ptr, ptr %vfn10, align 8
  %call11 = call noundef i32 %3(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %call12 = call i32 (ptr, ...) @printf(ptr noundef @.str, ptr noundef %call8, i32 noundef %call11)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %incdec.ptr = getelementptr inbounds nuw ptr, ptr %__begin1.0, i32 1
  br label %for.cond

for.end:                                          ; preds = %for.cond
  %arraydecay15 = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %arraydecay17 = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %add.ptr18 = getelementptr inbounds ptr, ptr %arraydecay17, i64 3
  br label %for.cond19

for.cond19:                                       ; preds = %for.inc25, %for.end
  %__begin114.0 = phi ptr [ %arraydecay15, %for.end ], [ %incdec.ptr26, %for.inc25 ]
  %cmp20 = icmp ne ptr %__begin114.0, %add.ptr18
  br i1 %cmp20, label %for.body21, label %for.end27

for.body21:                                       ; preds = %for.cond19
  %4 = load ptr, ptr %__begin114.0, align 8
  %isnull = icmp eq ptr %4, null
  br i1 %isnull, label %delete.end, label %delete.notnull

delete.notnull:                                   ; preds = %for.body21
  %vtable23 = load ptr, ptr %4, align 8
  %vfn24 = getelementptr inbounds ptr, ptr %vtable23, i64 1
  %5 = load ptr, ptr %vfn24, align 8
  call void %5(ptr noundef nonnull align 8 dereferenceable(8) %4) #7
  br label %delete.end

delete.end:                                       ; preds = %delete.notnull, %for.body21
  br label %for.inc25

for.inc25:                                        ; preds = %delete.end
  %incdec.ptr26 = getelementptr inbounds nuw ptr, ptr %__begin114.0, i32 1
  br label %for.cond19

for.end27:                                        ; preds = %for.cond19
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %a, i32 noundef 1)
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %b, i32 noundef 2)
  %call28 = call noalias noundef nonnull ptr @_Znwm(i64 noundef 4) #6
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %call28, i32 noundef 3)
  %6 = load i32, ptr @_ZL4live, align 4
  %call29 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %6)
  %isnull30 = icmp eq ptr %call28, null
  br i1 %isnull30, label %delete.end32, label %delete.notnull31

delete.notnull31:                                 ; preds = %for.end27
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %call28) #7
  call void @_ZdlPv(ptr noundef %call28) #8
  br label %delete.end32

delete.end32:                                     ; preds = %delete.notnull31, %for.end27
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %b) #7
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %a) #7
  %7 = load i32, ptr @_ZL4live, align 4
  %call33 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %7, i32 noundef %total.0)
  ret i32 %total.0
}

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znwm(i64 noundef) #1

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %w, i32 noundef %h) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN5ShapeC2Ev(ptr noundef nonnull align 8 dereferenceable(8) %this) #7
  store ptr getelementptr inbounds inrange(-16, 32) ({ [6 x ptr] }, ptr @_ZTV4Rect, i32 0, i32 0, i32 2), ptr %this, align 8
  %w2 = getelementptr inbounds nuw %struct.Rect, ptr %this, i32 0, i32 1
  store i32 %w, ptr %w2, align 8
  %h3 = getelementptr inbounds nuw %struct.Rect, ptr %this, i32 0, i32 2
  store i32 %h, ptr %h3, align 4
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN6SquareC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %s) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %s, i32 noundef %s)
  store ptr getelementptr inbounds inrange(-16, 32) ({ [6 x ptr] }, ptr @_ZTV6Square, i32 0, i32 0, i32 2), ptr %this, align 8
  ret void
}

declare i32 @printf(ptr noundef, ...) #3

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %this, i32 noundef %v) unnamed_addr #2 comdat align 2 {
entry:
  %v2 = getelementptr inbounds nuw %struct.Tracked, ptr %this, i32 0, i32 0
  store i32 %v, ptr %v2, align 4
  %0 = load i32, ptr @_ZL4live, align 4
  %inc = add nsw i32 %0, 1
  store i32 %inc, ptr @_ZL4live, align 4
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %this) unnamed_addr #2 comdat align 2 {
entry:
  %0 = load i32, ptr @_ZL4live, align 4
  %dec = add nsw i32 %0, -1
  store i32 %dec, ptr @_ZL4live, align 4
  ret void
}

; Function Attrs: nobuiltin nounwind
declare void @_ZdlPv(ptr noundef) #4

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5ShapeC2Ev(ptr noundef nonnull align 8 dereferenceable(8) %this) unnamed_addr #2 comdat align 2 {
entry:
  store ptr getelementptr inbounds inrange(-16, 32) ({ [6 x ptr] }, ptr @_ZTV5Shape, i32 0, i32 0, i32 2), ptr %this, align 8
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN5ShapeD2Ev(ptr noundef nonnull align 8 dead_on_return(8) dereferenceable(8) %this) #7
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectD0Ev(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN4RectD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) #7
  call void @_ZdlPv(ptr noundef %this) #8
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef i32 @_ZNK4Rect4areaEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  %w = getelementptr inbounds nuw %struct.Rect, ptr %this, i32 0, i32 1
  %0 = load i32, ptr %w, align 8
  %h = getelementptr inbounds nuw %struct.Rect, ptr %this, i32 0, i32 2
  %1 = load i32, ptr %h, align 4
  %mul = mul nsw i32 %0, %1
  ret i32 %mul
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef ptr @_ZNK4Rect4nameEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  ret ptr @.str.4
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5ShapeD2Ev(ptr noundef nonnull align 8 dead_on_return(8) dereferenceable(8) %this) unnamed_addr #2 comdat align 2 {
entry:
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5ShapeD0Ev(ptr noundef nonnull align 8 dereferenceable(8) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @llvm.trap() #9
  unreachable
}

declare void @__cxa_pure_virtual() unnamed_addr

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef ptr @_ZNK5Shape4nameEv(ptr noundef nonnull align 8 dereferenceable(8) %this) unnamed_addr #2 comdat align 2 {
entry:
  ret ptr @.str.3
}

; Function Attrs: cold noreturn nounwind memory(inaccessiblemem: write)
declare void @llvm.trap() #5

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN6SquareD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN4RectD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) #7
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN6SquareD0Ev(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN6SquareD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) #7
  call void @_ZdlPv(ptr noundef %this) #8
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef ptr @_ZNK6Square4nameEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  ret ptr @.str.5
}

attributes #0 = { mustprogress noinline norecurse nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nobuiltin allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nobuiltin nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { cold noreturn nounwind memory(inaccessiblemem: write) }
attributes #6 = { builtin allocsize(0) }
attributes #7 = { nounwind }
attributes #8 = { builtin nounwind }
attributes #9 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
