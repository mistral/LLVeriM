; ModuleID = 'll/cpp_exceptions.O0raw.ll'
source_filename = "src/cpp_exceptions.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Err = type { i32 }

$__clang_call_terminate = comdat any

$_ZTI3Err = comdat any

$_ZTS3Err = comdat any

@.str = private unnamed_addr constant [5 x i8] c"12x4\00", align 1
@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c"3Err\00", comdat, align 1
@.str.1 = private unnamed_addr constant [8 x i8] c"bad %d\0A\00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %acc.0 = phi i32 [ 0, %entry ], [ %acc.1, %for.inc ]
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i8, ptr @.str, i64 %idxprom
  %0 = load i8, ptr %arrayidx, align 1
  %tobool = icmp ne i8 %0, 0
  br i1 %tobool, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %acc.0, 10
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds i8, ptr @.str, i64 %idxprom1
  %1 = load i8, ptr %arrayidx2, align 1
  %call = invoke noundef i32 @_ZL11parse_digitc(i8 noundef signext %1)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %for.body
  %add = add nsw i32 %mul, %call
  br label %try.cont

lpad:                                             ; preds = %for.body
  %2 = landingpad { ptr, i32 }
          catch ptr @_ZTI3Err
  %3 = extractvalue { ptr, i32 } %2, 0
  %4 = extractvalue { ptr, i32 } %2, 1
  br label %catch.dispatch

catch.dispatch:                                   ; preds = %lpad
  %5 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #5
  %matches = icmp eq i32 %4, %5
  br i1 %matches, label %catch, label %eh.resume

catch:                                            ; preds = %catch.dispatch
  %6 = call ptr @__cxa_begin_catch(ptr %3) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %6, i32 0, i32 0
  %7 = load i32, ptr %code, align 4
  %call5 = invoke i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %7)
          to label %invoke.cont4 unwind label %lpad3

invoke.cont4:                                     ; preds = %catch
  %add6 = add nsw i32 %acc.0, 1000
  call void @__cxa_end_catch()
  br label %try.cont

try.cont:                                         ; preds = %invoke.cont4, %invoke.cont
  %acc.1 = phi i32 [ %add, %invoke.cont ], [ %add6, %invoke.cont4 ]
  br label %for.inc

for.inc:                                          ; preds = %try.cont
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

lpad3:                                            ; preds = %catch
  %8 = landingpad { ptr, i32 }
          cleanup
  %9 = extractvalue { ptr, i32 } %8, 0
  %10 = extractvalue { ptr, i32 } %8, 1
  invoke void @__cxa_end_catch()
          to label %invoke.cont7 unwind label %terminate.lpad

invoke.cont7:                                     ; preds = %lpad3
  br label %eh.resume

for.end:                                          ; preds = %for.cond
  %call8 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %acc.0)
  %and = and i32 %acc.0, 127
  ret i32 %and

eh.resume:                                        ; preds = %invoke.cont7, %catch.dispatch
  %exn.slot.0 = phi ptr [ %9, %invoke.cont7 ], [ %3, %catch.dispatch ]
  %ehselector.slot.0 = phi i32 [ %10, %invoke.cont7 ], [ %4, %catch.dispatch ]
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val11 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val11

terminate.lpad:                                   ; preds = %lpad3
  %11 = landingpad { ptr, i32 }
          catch ptr null
  %12 = extractvalue { ptr, i32 } %11, 0
  call void @__clang_call_terminate(ptr %12) #6
  unreachable
}

; Function Attrs: mustprogress noinline uwtable
define internal noundef i32 @_ZL11parse_digitc(i8 noundef signext %c) #1 {
entry:
  %conv = sext i8 %c to i32
  %cmp = icmp slt i32 %conv, 48
  br i1 %cmp, label %if.then, label %lor.lhs.false

lor.lhs.false:                                    ; preds = %entry
  %conv1 = sext i8 %c to i32
  %cmp2 = icmp sgt i32 %conv1, 57
  br i1 %cmp2, label %if.then, label %if.end

if.then:                                          ; preds = %lor.lhs.false, %entry
  %exception = call ptr @__cxa_allocate_exception(i64 4) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %exception, i32 0, i32 0
  %conv3 = sext i8 %c to i32
  store i32 %conv3, ptr %code, align 16
  call void @__cxa_throw(ptr %exception, ptr @_ZTI3Err, ptr null) #7
  unreachable

if.end:                                           ; preds = %lor.lhs.false
  %conv4 = sext i8 %c to i32
  %sub = sub nsw i32 %conv4, 48
  ret i32 %sub
}

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nounwind memory(none)
declare i32 @llvm.eh.typeid.for.p0(ptr) #2

declare ptr @__cxa_begin_catch(ptr)

declare i32 @printf(ptr noundef, ...) #3

declare void @__cxa_end_catch()

; Function Attrs: noinline noreturn nounwind uwtable
define linkonce_odr hidden void @__clang_call_terminate(ptr noundef %0) #4 comdat {
  %2 = call ptr @__cxa_begin_catch(ptr %0) #5
  call void @_ZSt9terminatev() #6
  unreachable
}

declare void @_ZSt9terminatev()

declare ptr @__cxa_allocate_exception(i64)

declare void @__cxa_throw(ptr, ptr, ptr)

attributes #0 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress noinline uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind memory(none) }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { noinline noreturn nounwind uwtable "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }
attributes #6 = { noreturn nounwind }
attributes #7 = { noreturn }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
