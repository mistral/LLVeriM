; ModuleID = 'll/cxx_classes.O0raw.ll'
source_filename = "src/cxx_classes.cpp"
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

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
entry:
  %shapes = alloca [3 x ptr], align 16
  %a = alloca %struct.Tracked, align 4
  %b = alloca %struct.Tracked, align 4
  %call = call noalias noundef nonnull ptr @_Znwm(i64 noundef 16) #6
  invoke void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %call, i32 noundef 2, i32 noundef 3)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %entry
  store ptr %call, ptr %shapes, align 8
  %arrayinit.element = getelementptr inbounds ptr, ptr %shapes, i64 1
  %call1 = call noalias noundef nonnull ptr @_Znwm(i64 noundef 16) #6
  invoke void @_ZN6SquareC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %call1, i32 noundef 4)
          to label %invoke.cont3 unwind label %lpad2

invoke.cont3:                                     ; preds = %invoke.cont
  store ptr %call1, ptr %arrayinit.element, align 8
  %arrayinit.element4 = getelementptr inbounds ptr, ptr %shapes, i64 2
  %call5 = call noalias noundef nonnull ptr @_Znwm(i64 noundef 16) #6
  invoke void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %call5, i32 noundef 5, i32 noundef 1)
          to label %invoke.cont7 unwind label %lpad6

invoke.cont7:                                     ; preds = %invoke.cont3
  store ptr %call5, ptr %arrayinit.element4, align 8
  %arraydecay = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %arraydecay8 = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %add.ptr = getelementptr inbounds ptr, ptr %arraydecay8, i64 3
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %invoke.cont7
  %__begin1.0 = phi ptr [ %arraydecay, %invoke.cont7 ], [ %incdec.ptr, %for.inc ]
  %total.0 = phi i32 [ 0, %invoke.cont7 ], [ %add, %for.inc ]
  %cmp = icmp ne ptr %__begin1.0, %add.ptr
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %0 = load ptr, ptr %__begin1.0, align 8
  %vtable = load ptr, ptr %0, align 8
  %vfn = getelementptr inbounds ptr, ptr %vtable, i64 2
  %1 = load ptr, ptr %vfn, align 8
  %call9 = call noundef i32 %1(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %add = add nsw i32 %total.0, %call9
  %vtable10 = load ptr, ptr %0, align 8
  %vfn11 = getelementptr inbounds ptr, ptr %vtable10, i64 3
  %2 = load ptr, ptr %vfn11, align 8
  %call12 = call noundef ptr %2(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %vtable13 = load ptr, ptr %0, align 8
  %vfn14 = getelementptr inbounds ptr, ptr %vtable13, i64 2
  %3 = load ptr, ptr %vfn14, align 8
  %call15 = call noundef i32 %3(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %call16 = call i32 (ptr, ...) @printf(ptr noundef @.str, ptr noundef %call12, i32 noundef %call15)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %incdec.ptr = getelementptr inbounds nuw ptr, ptr %__begin1.0, i32 1
  br label %for.cond

lpad:                                             ; preds = %entry
  %4 = landingpad { ptr, i32 }
          cleanup
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  call void @_ZdlPv(ptr noundef %call) #7
  br label %eh.resume

lpad2:                                            ; preds = %invoke.cont
  %7 = landingpad { ptr, i32 }
          cleanup
  %8 = extractvalue { ptr, i32 } %7, 0
  %9 = extractvalue { ptr, i32 } %7, 1
  call void @_ZdlPv(ptr noundef %call1) #7
  br label %eh.resume

lpad6:                                            ; preds = %invoke.cont3
  %10 = landingpad { ptr, i32 }
          cleanup
  %11 = extractvalue { ptr, i32 } %10, 0
  %12 = extractvalue { ptr, i32 } %10, 1
  call void @_ZdlPv(ptr noundef %call5) #7
  br label %eh.resume

for.end:                                          ; preds = %for.cond
  %arraydecay19 = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %arraydecay21 = getelementptr inbounds [3 x ptr], ptr %shapes, i64 0, i64 0
  %add.ptr22 = getelementptr inbounds ptr, ptr %arraydecay21, i64 3
  br label %for.cond23

for.cond23:                                       ; preds = %for.inc29, %for.end
  %__begin118.0 = phi ptr [ %arraydecay19, %for.end ], [ %incdec.ptr30, %for.inc29 ]
  %cmp24 = icmp ne ptr %__begin118.0, %add.ptr22
  br i1 %cmp24, label %for.body25, label %for.end31

for.body25:                                       ; preds = %for.cond23
  %13 = load ptr, ptr %__begin118.0, align 8
  %isnull = icmp eq ptr %13, null
  br i1 %isnull, label %delete.end, label %delete.notnull

delete.notnull:                                   ; preds = %for.body25
  %vtable27 = load ptr, ptr %13, align 8
  %vfn28 = getelementptr inbounds ptr, ptr %vtable27, i64 1
  %14 = load ptr, ptr %vfn28, align 8
  call void %14(ptr noundef nonnull align 8 dereferenceable(8) %13) #8
  br label %delete.end

delete.end:                                       ; preds = %delete.notnull, %for.body25
  br label %for.inc29

for.inc29:                                        ; preds = %delete.end
  %incdec.ptr30 = getelementptr inbounds nuw ptr, ptr %__begin118.0, i32 1
  br label %for.cond23

for.end31:                                        ; preds = %for.cond23
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %a, i32 noundef 1)
  invoke void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %b, i32 noundef 2)
          to label %invoke.cont33 unwind label %lpad32

invoke.cont33:                                    ; preds = %for.end31
  %call36 = invoke noalias noundef nonnull ptr @_Znwm(i64 noundef 4) #6
          to label %invoke.cont35 unwind label %lpad34

invoke.cont35:                                    ; preds = %invoke.cont33
  invoke void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %call36, i32 noundef 3)
          to label %invoke.cont38 unwind label %lpad37

invoke.cont38:                                    ; preds = %invoke.cont35
  %15 = load i32, ptr @_ZL4live, align 4
  %call40 = invoke i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %15)
          to label %invoke.cont39 unwind label %lpad34

invoke.cont39:                                    ; preds = %invoke.cont38
  %isnull41 = icmp eq ptr %call36, null
  br i1 %isnull41, label %delete.end43, label %delete.notnull42

delete.notnull42:                                 ; preds = %invoke.cont39
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %call36) #8
  call void @_ZdlPv(ptr noundef %call36) #7
  br label %delete.end43

delete.end43:                                     ; preds = %delete.notnull42, %invoke.cont39
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %b) #8
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %a) #8
  %16 = load i32, ptr @_ZL4live, align 4
  %call45 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %16, i32 noundef %total.0)
  ret i32 %total.0

lpad32:                                           ; preds = %for.end31
  %17 = landingpad { ptr, i32 }
          cleanup
  %18 = extractvalue { ptr, i32 } %17, 0
  %19 = extractvalue { ptr, i32 } %17, 1
  br label %ehcleanup44

lpad34:                                           ; preds = %invoke.cont38, %invoke.cont33
  %20 = landingpad { ptr, i32 }
          cleanup
  %21 = extractvalue { ptr, i32 } %20, 0
  %22 = extractvalue { ptr, i32 } %20, 1
  br label %ehcleanup

lpad37:                                           ; preds = %invoke.cont35
  %23 = landingpad { ptr, i32 }
          cleanup
  %24 = extractvalue { ptr, i32 } %23, 0
  %25 = extractvalue { ptr, i32 } %23, 1
  call void @_ZdlPv(ptr noundef %call36) #7
  br label %ehcleanup

ehcleanup:                                        ; preds = %lpad37, %lpad34
  %ehselector.slot.2 = phi i32 [ %22, %lpad34 ], [ %25, %lpad37 ]
  %exn.slot.2 = phi ptr [ %21, %lpad34 ], [ %24, %lpad37 ]
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %b) #8
  br label %ehcleanup44

ehcleanup44:                                      ; preds = %ehcleanup, %lpad32
  %ehselector.slot.1 = phi i32 [ %ehselector.slot.2, %ehcleanup ], [ %19, %lpad32 ]
  %exn.slot.1 = phi ptr [ %exn.slot.2, %ehcleanup ], [ %18, %lpad32 ]
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %a) #8
  br label %eh.resume

eh.resume:                                        ; preds = %ehcleanup44, %lpad6, %lpad2, %lpad
  %ehselector.slot.0 = phi i32 [ %ehselector.slot.1, %ehcleanup44 ], [ %12, %lpad6 ], [ %9, %lpad2 ], [ %6, %lpad ]
  %exn.slot.0 = phi ptr [ %exn.slot.1, %ehcleanup44 ], [ %11, %lpad6 ], [ %8, %lpad2 ], [ %5, %lpad ]
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val46 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val46
}

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znwm(i64 noundef) #1

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %w, i32 noundef %h) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN5ShapeC2Ev(ptr noundef nonnull align 8 dereferenceable(8) %this) #8
  store ptr getelementptr inbounds inrange(-16, 32) ({ [6 x ptr] }, ptr @_ZTV4Rect, i32 0, i32 0, i32 2), ptr %this, align 8
  %w2 = getelementptr inbounds nuw %struct.Rect, ptr %this, i32 0, i32 1
  store i32 %w, ptr %w2, align 8
  %h3 = getelementptr inbounds nuw %struct.Rect, ptr %this, i32 0, i32 2
  store i32 %h, ptr %h3, align 4
  ret void
}

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nobuiltin nounwind
declare void @_ZdlPv(ptr noundef) #3

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN6SquareC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %s) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN4RectC2Eii(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %s, i32 noundef %s)
  store ptr getelementptr inbounds inrange(-16, 32) ({ [6 x ptr] }, ptr @_ZTV6Square, i32 0, i32 0, i32 2), ptr %this, align 8
  ret void
}

declare i32 @printf(ptr noundef, ...) #4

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

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5ShapeC2Ev(ptr noundef nonnull align 8 dereferenceable(8) %this) unnamed_addr #2 comdat align 2 {
entry:
  store ptr getelementptr inbounds inrange(-16, 32) ({ [6 x ptr] }, ptr @_ZTV5Shape, i32 0, i32 0, i32 2), ptr %this, align 8
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN5ShapeD2Ev(ptr noundef nonnull align 8 dead_on_return(8) dereferenceable(8) %this) #8
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectD0Ev(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN4RectD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) #8
  call void @_ZdlPv(ptr noundef %this) #7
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
  call void @_ZN4RectD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) #8
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN6SquareD0Ev(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  call void @_ZN6SquareD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) #8
  call void @_ZdlPv(ptr noundef %this) #7
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef ptr @_ZNK6Square4nameEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  ret ptr @.str.5
}

attributes #0 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nobuiltin allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nobuiltin nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { cold noreturn nounwind memory(inaccessiblemem: write) }
attributes #6 = { builtin allocsize(0) }
attributes #7 = { builtin nounwind }
attributes #8 = { nounwind }
attributes #9 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
