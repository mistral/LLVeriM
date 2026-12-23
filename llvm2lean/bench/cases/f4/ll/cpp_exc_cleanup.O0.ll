; ModuleID = 'll/cpp_exc_cleanup.O0raw.ll'
source_filename = "src/cpp_exc_cleanup.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Guard = type { i32 }
%struct.Err = type { i32 }

$_ZN5GuardC2Ei = comdat any

$_ZN5GuardD2Ev = comdat any

$_ZTI3Err = comdat any

$_ZTS3Err = comdat any

@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c"3Err\00", comdat, align 1
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@_ZL4log_ = internal global i32 0, align 4

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef i32 @_Z5inneri(i32 noundef %x) #0 personality ptr @__gxx_personality_v0 {
entry:
  %g = alloca %struct.Guard, align 4
  call void @_ZN5GuardC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %g, i32 noundef 1)
  %cmp = icmp sgt i32 %x, 2
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %exception = call ptr @__cxa_allocate_exception(i64 4) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %exception, i32 0, i32 0
  store i32 %x, ptr %code, align 16
  invoke void @__cxa_throw(ptr %exception, ptr @_ZTI3Err, ptr null) #6
          to label %unreachable unwind label %lpad

lpad:                                             ; preds = %if.then
  %0 = landingpad { ptr, i32 }
          cleanup
  %1 = extractvalue { ptr, i32 } %0, 0
  %2 = extractvalue { ptr, i32 } %0, 1
  call void @_ZN5GuardD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %g) #5
  br label %eh.resume

if.end:                                           ; preds = %entry
  call void @_ZN5GuardD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %g) #5
  ret i32 %x

eh.resume:                                        ; preds = %lpad
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %1, 0
  %lpad.val1 = insertvalue { ptr, i32 } %lpad.val, i32 %2, 1
  resume { ptr, i32 } %lpad.val1

unreachable:                                      ; preds = %if.then
  unreachable
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5GuardC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %this, i32 noundef %i) unnamed_addr #1 comdat align 2 {
entry:
  %id = getelementptr inbounds nuw %struct.Guard, ptr %this, i32 0, i32 0
  store i32 %i, ptr %id, align 4
  ret void
}

declare ptr @__cxa_allocate_exception(i64)

declare void @__cxa_throw(ptr, ptr, ptr)

declare i32 @__gxx_personality_v0(...)

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN5GuardD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %this) unnamed_addr #1 comdat align 2 {
entry:
  %0 = load i32, ptr @_ZL4log_, align 4
  %mul = mul nsw i32 %0, 10
  %id = getelementptr inbounds nuw %struct.Guard, ptr %this, i32 0, i32 0
  %1 = load i32, ptr %id, align 4
  %add = add nsw i32 %mul, %1
  store i32 %add, ptr @_ZL4log_, align 4
  ret void
}

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef i32 @_Z6middlei(i32 noundef %x) #0 personality ptr @__gxx_personality_v0 {
entry:
  %g = alloca %struct.Guard, align 4
  call void @_ZN5GuardC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %g, i32 noundef 2)
  %call = invoke noundef i32 @_Z5inneri(i32 noundef %x)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %entry
  %add = add nsw i32 %call, 1
  call void @_ZN5GuardD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %g) #5
  ret i32 %add

lpad:                                             ; preds = %entry
  %0 = landingpad { ptr, i32 }
          cleanup
  %1 = extractvalue { ptr, i32 } %0, 0
  %2 = extractvalue { ptr, i32 } %0, 1
  call void @_ZN5GuardD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %g) #5
  br label %eh.resume

eh.resume:                                        ; preds = %lpad
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %1, 0
  %lpad.val1 = insertvalue { ptr, i32 } %lpad.val, i32 %2, 1
  resume { ptr, i32 } %lpad.val1
}

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #2 personality ptr @__gxx_personality_v0 {
entry:
  %call = invoke noundef i32 @_Z6middlei(i32 noundef 1)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %entry
  %add = add nsw i32 0, %call
  br label %try.cont

lpad:                                             ; preds = %entry
  %0 = landingpad { ptr, i32 }
          catch ptr @_ZTI3Err
  %1 = extractvalue { ptr, i32 } %0, 0
  %2 = extractvalue { ptr, i32 } %0, 1
  br label %catch.dispatch

catch.dispatch:                                   ; preds = %lpad
  %3 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #5
  %matches = icmp eq i32 %2, %3
  br i1 %matches, label %catch, label %eh.resume

catch:                                            ; preds = %catch.dispatch
  %4 = call ptr @__cxa_begin_catch(ptr %1) #5
  %add1 = add nsw i32 0, 100
  call void @__cxa_end_catch()
  br label %try.cont

try.cont:                                         ; preds = %catch, %invoke.cont
  %r.0 = phi i32 [ %add, %invoke.cont ], [ %add1, %catch ]
  %call4 = invoke noundef i32 @_Z6middlei(i32 noundef 5)
          to label %invoke.cont3 unwind label %lpad2

invoke.cont3:                                     ; preds = %try.cont
  %add5 = add nsw i32 %r.0, %call4
  br label %try.cont13

lpad2:                                            ; preds = %try.cont
  %5 = landingpad { ptr, i32 }
          catch ptr @_ZTI3Err
  %6 = extractvalue { ptr, i32 } %5, 0
  %7 = extractvalue { ptr, i32 } %5, 1
  br label %catch.dispatch6

catch.dispatch6:                                  ; preds = %lpad2
  %8 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #5
  %matches8 = icmp eq i32 %7, %8
  br i1 %matches8, label %catch9, label %eh.resume

catch9:                                           ; preds = %catch.dispatch6
  %9 = call ptr @__cxa_begin_catch(ptr %6) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %9, i32 0, i32 0
  %10 = load i32, ptr %code, align 4
  %mul = mul nsw i32 %10, 10
  %add12 = add nsw i32 %r.0, %mul
  call void @__cxa_end_catch()
  br label %try.cont13

try.cont13:                                       ; preds = %catch9, %invoke.cont3
  %r.1 = phi i32 [ %add5, %invoke.cont3 ], [ %add12, %catch9 ]
  %exception = call ptr @__cxa_allocate_exception(i64 4) #5
  %code14 = getelementptr inbounds nuw %struct.Err, ptr %exception, i32 0, i32 0
  store i32 3, ptr %code14, align 16
  invoke void @__cxa_throw(ptr %exception, ptr @_ZTI3Err, ptr null) #6
          to label %unreachable unwind label %lpad15

lpad15:                                           ; preds = %try.cont13
  %11 = landingpad { ptr, i32 }
          catch ptr null
  %12 = extractvalue { ptr, i32 } %11, 0
  %13 = extractvalue { ptr, i32 } %11, 1
  br label %catch16

catch16:                                          ; preds = %lpad15
  %14 = call ptr @__cxa_begin_catch(ptr %12) #5
  %add18 = add nsw i32 %r.1, 1
  call void @__cxa_end_catch()
  br label %try.cont19

try.cont19:                                       ; preds = %catch16
  %15 = load i32, ptr @_ZL4log_, align 4
  %call20 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add18, i32 noundef %15)
  ret i32 %add18

eh.resume:                                        ; preds = %catch.dispatch6, %catch.dispatch
  %exn.slot.0 = phi ptr [ %6, %catch.dispatch6 ], [ %1, %catch.dispatch ]
  %ehselector.slot.0 = phi i32 [ %7, %catch.dispatch6 ], [ %2, %catch.dispatch ]
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val23 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val23

unreachable:                                      ; preds = %try.cont13
  unreachable
}

; Function Attrs: nounwind memory(none)
declare i32 @llvm.eh.typeid.for.p0(ptr) #3

declare ptr @__cxa_begin_catch(ptr)

declare void @__cxa_end_catch()

declare i32 @printf(ptr noundef, ...) #4

attributes #0 = { mustprogress noinline uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind memory(none) }
attributes #4 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }
attributes #6 = { noreturn }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
