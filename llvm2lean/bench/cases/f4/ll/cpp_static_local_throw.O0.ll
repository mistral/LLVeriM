; ModuleID = 'll/cpp_static_local_throw.O0raw.ll'
source_filename = "src/cpp_static_local_throw.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Err = type { i32 }

$_ZTI3Err = comdat any

$_ZTS3Err = comdat any

@_ZL8attempts = internal global i32 0, align 4
@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c"3Err\00", comdat, align 1
@_ZZ3getiE1v = internal global i32 0, align 4
@_ZGVZ3getiE1v = internal global i64 0, align 8
@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef i32 @_Z7computei(i32 noundef %x) #0 {
entry:
  %0 = load i32, ptr @_ZL8attempts, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @_ZL8attempts, align 4
  %1 = load i32, ptr @_ZL8attempts, align 4
  %cmp = icmp eq i32 %1, 1
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %exception = call ptr @__cxa_allocate_exception(i64 4) #1
  %code = getelementptr inbounds nuw %struct.Err, ptr %exception, i32 0, i32 0
  store i32 %x, ptr %code, align 16
  call void @__cxa_throw(ptr %exception, ptr @_ZTI3Err, ptr null) #5
  unreachable

if.end:                                           ; preds = %entry
  %mul = mul nsw i32 %x, 7
  ret i32 %mul
}

declare ptr @__cxa_allocate_exception(i64)

declare void @__cxa_throw(ptr, ptr, ptr)

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef i32 @_Z3geti(i32 noundef %x) #0 personality ptr @__gxx_personality_v0 {
entry:
  %0 = load atomic i8, ptr @_ZGVZ3getiE1v acquire, align 8
  %guard.uninitialized = icmp eq i8 %0, 0
  br i1 %guard.uninitialized, label %init.check, label %init.end, !prof !5

init.check:                                       ; preds = %entry
  %1 = call i32 @__cxa_guard_acquire(ptr @_ZGVZ3getiE1v) #1
  %tobool = icmp ne i32 %1, 0
  br i1 %tobool, label %init, label %init.end

init:                                             ; preds = %init.check
  %call = invoke noundef i32 @_Z7computei(i32 noundef %x)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %init
  store i32 %call, ptr @_ZZ3getiE1v, align 4
  call void @__cxa_guard_release(ptr @_ZGVZ3getiE1v) #1
  br label %init.end

init.end:                                         ; preds = %invoke.cont, %init.check, %entry
  %2 = load i32, ptr @_ZZ3getiE1v, align 4
  ret i32 %2

lpad:                                             ; preds = %init
  %3 = landingpad { ptr, i32 }
          cleanup
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  call void @__cxa_guard_abort(ptr @_ZGVZ3getiE1v) #1
  br label %eh.resume

eh.resume:                                        ; preds = %lpad
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %4, 0
  %lpad.val1 = insertvalue { ptr, i32 } %lpad.val, i32 %5, 1
  resume { ptr, i32 } %lpad.val1
}

; Function Attrs: nounwind
declare i32 @__cxa_guard_acquire(ptr) #1

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nounwind
declare void @__cxa_guard_abort(ptr) #1

; Function Attrs: nounwind
declare void @__cxa_guard_release(ptr) #1

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #2 personality ptr @__gxx_personality_v0 {
entry:
  %call = invoke noundef i32 @_Z3geti(i32 noundef 1)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %entry
  br label %try.cont

lpad:                                             ; preds = %entry
  %0 = landingpad { ptr, i32 }
          catch ptr @_ZTI3Err
  %1 = extractvalue { ptr, i32 } %0, 0
  %2 = extractvalue { ptr, i32 } %0, 1
  br label %catch.dispatch

catch.dispatch:                                   ; preds = %lpad
  %3 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #1
  %matches = icmp eq i32 %2, %3
  br i1 %matches, label %catch, label %eh.resume

catch:                                            ; preds = %catch.dispatch
  %4 = call ptr @__cxa_begin_catch(ptr %1) #1
  %code = getelementptr inbounds nuw %struct.Err, ptr %4, i32 0, i32 0
  %5 = load i32, ptr %code, align 4
  %add = add nsw i32 100, %5
  call void @__cxa_end_catch()
  br label %try.cont

try.cont:                                         ; preds = %catch, %invoke.cont
  %r.0 = phi i32 [ %call, %invoke.cont ], [ %add, %catch ]
  %call1 = call noundef i32 @_Z3geti(i32 noundef 2)
  %call2 = call noundef i32 @_Z3geti(i32 noundef 3)
  %6 = load i32, ptr @_ZL8attempts, align 4
  %call3 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %r.0, i32 noundef %call1, i32 noundef %call2, i32 noundef %6)
  %add4 = add nsw i32 %call1, %call2
  %7 = load i32, ptr @_ZL8attempts, align 4
  %add5 = add nsw i32 %add4, %7
  ret i32 %add5

eh.resume:                                        ; preds = %catch.dispatch
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %1, 0
  %lpad.val8 = insertvalue { ptr, i32 } %lpad.val, i32 %2, 1
  resume { ptr, i32 } %lpad.val8
}

; Function Attrs: nounwind memory(none)
declare i32 @llvm.eh.typeid.for.p0(ptr) #3

declare ptr @__cxa_begin_catch(ptr)

declare void @__cxa_end_catch()

declare i32 @printf(ptr noundef, ...) #4

attributes #0 = { mustprogress noinline uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind }
attributes #2 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind memory(none) }
attributes #4 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { noreturn }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = !{!"branch_weights", i32 1, i32 1048575}
