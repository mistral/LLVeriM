; ModuleID = 'll/cpp_exc_rethrow.O0raw.ll'
source_filename = "src/cpp_exc_rethrow.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Err = type { i32 }

$__clang_call_terminate = comdat any

$_ZTI3Err = comdat any

$_ZTS3Err = comdat any

@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c"3Err\00", comdat, align 1
@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: mustprogress noinline uwtable
define dso_local void @_Z7throweri(i32 noundef %x) #0 {
entry:
  %exception = call ptr @__cxa_allocate_exception(i64 4) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %exception, i32 0, i32 0
  store i32 %x, ptr %code, align 16
  call void @__cxa_throw(ptr %exception, ptr @_ZTI3Err, ptr null) #6
  unreachable
}

declare ptr @__cxa_allocate_exception(i64)

declare void @__cxa_throw(ptr, ptr, ptr)

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef i32 @_Z5relayi(i32 noundef %x) #0 personality ptr @__gxx_personality_v0 {
entry:
  invoke void @_Z7throweri(i32 noundef %x)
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
  %3 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #5
  %matches = icmp eq i32 %2, %3
  br i1 %matches, label %catch, label %eh.resume

catch:                                            ; preds = %catch.dispatch
  %4 = call ptr @__cxa_begin_catch(ptr %1) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %4, i32 0, i32 0
  %5 = load i32, ptr %code, align 4
  %add = add nsw i32 %5, 1
  store i32 %add, ptr %code, align 4
  invoke void @__cxa_rethrow() #6
          to label %unreachable unwind label %lpad1

lpad1:                                            ; preds = %catch
  %6 = landingpad { ptr, i32 }
          cleanup
  %7 = extractvalue { ptr, i32 } %6, 0
  %8 = extractvalue { ptr, i32 } %6, 1
  invoke void @__cxa_end_catch()
          to label %invoke.cont2 unwind label %terminate.lpad

invoke.cont2:                                     ; preds = %lpad1
  br label %eh.resume

try.cont:                                         ; preds = %invoke.cont
  ret i32 0

eh.resume:                                        ; preds = %invoke.cont2, %catch.dispatch
  %exn.slot.0 = phi ptr [ %7, %invoke.cont2 ], [ %1, %catch.dispatch ]
  %ehselector.slot.0 = phi i32 [ %8, %invoke.cont2 ], [ %2, %catch.dispatch ]
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val5 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val5

terminate.lpad:                                   ; preds = %lpad1
  %9 = landingpad { ptr, i32 }
          catch ptr null
  %10 = extractvalue { ptr, i32 } %9, 0
  call void @__clang_call_terminate(ptr %10) #7
  unreachable

unreachable:                                      ; preds = %catch
  unreachable
}

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nounwind memory(none)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1

declare ptr @__cxa_begin_catch(ptr)

declare void @__cxa_rethrow()

declare void @__cxa_end_catch()

; Function Attrs: noinline noreturn nounwind uwtable
define linkonce_odr hidden void @__clang_call_terminate(ptr noundef %0) #2 comdat {
  %2 = call ptr @__cxa_begin_catch(ptr %0) #5
  call void @_ZSt9terminatev() #7
  unreachable
}

declare void @_ZSt9terminatev()

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #3 personality ptr @__gxx_personality_v0 {
entry:
  %call = invoke noundef i32 @_Z5relayi(i32 noundef 4)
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
  %3 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #5
  %matches = icmp eq i32 %2, %3
  br i1 %matches, label %catch, label %eh.resume

catch:                                            ; preds = %catch.dispatch
  %4 = call ptr @__cxa_begin_catch(ptr %1) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %4, i32 0, i32 0
  %5 = load i32, ptr %code, align 4
  %call3 = invoke i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %5)
          to label %invoke.cont2 unwind label %lpad1

invoke.cont2:                                     ; preds = %catch
  %code4 = getelementptr inbounds nuw %struct.Err, ptr %4, i32 0, i32 0
  %6 = load i32, ptr %code4, align 4
  %mul = mul nsw i32 %6, 2
  call void @__cxa_end_catch()
  br label %return

lpad1:                                            ; preds = %catch
  %7 = landingpad { ptr, i32 }
          cleanup
  %8 = extractvalue { ptr, i32 } %7, 0
  %9 = extractvalue { ptr, i32 } %7, 1
  invoke void @__cxa_end_catch()
          to label %invoke.cont5 unwind label %terminate.lpad

invoke.cont5:                                     ; preds = %lpad1
  br label %eh.resume

try.cont:                                         ; preds = %invoke.cont
  br label %return

return:                                           ; preds = %try.cont, %invoke.cont2
  %retval.0 = phi i32 [ 1, %try.cont ], [ %mul, %invoke.cont2 ]
  ret i32 %retval.0

eh.resume:                                        ; preds = %invoke.cont5, %catch.dispatch
  %ehselector.slot.0 = phi i32 [ %9, %invoke.cont5 ], [ %2, %catch.dispatch ]
  %exn.slot.0 = phi ptr [ %8, %invoke.cont5 ], [ %1, %catch.dispatch ]
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val8 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val8

terminate.lpad:                                   ; preds = %lpad1
  %10 = landingpad { ptr, i32 }
          catch ptr null
  %11 = extractvalue { ptr, i32 } %10, 0
  call void @__clang_call_terminate(ptr %11) #7
  unreachable
}

declare i32 @printf(ptr noundef, ...) #4

attributes #0 = { mustprogress noinline uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind memory(none) }
attributes #2 = { noinline noreturn nounwind uwtable "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }
attributes #6 = { noreturn }
attributes #7 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
