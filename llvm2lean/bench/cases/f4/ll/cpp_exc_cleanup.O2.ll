; ModuleID = 'src/cpp_exc_cleanup.cpp'
source_filename = "src/cpp_exc_cleanup.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

$_ZTI3Err = comdat any

$_ZTS3Err = comdat any

@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c"3Err\00", comdat, align 1
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@_ZL4log_ = internal unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef range(i32 -2147483648, 3) i32 @_Z5inneri(i32 noundef returned %x) local_unnamed_addr #0 personality ptr @__gxx_personality_v0 {
entry:
  %cmp = icmp sgt i32 %x, 2
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %exception = tail call ptr @__cxa_allocate_exception(i64 4) #5
  store i32 %x, ptr %exception, align 16, !tbaa !9
  invoke void @__cxa_throw(ptr nonnull %exception, ptr nonnull @_ZTI3Err, ptr null) #6
          to label %unreachable unwind label %lpad

lpad:                                             ; preds = %if.then
  %0 = landingpad { ptr, i32 }
          cleanup
  %1 = load i32, ptr @_ZL4log_, align 4, !tbaa !11
  %mul.i = mul nsw i32 %1, 10
  %add.i = or disjoint i32 %mul.i, 1
  store i32 %add.i, ptr @_ZL4log_, align 4, !tbaa !11
  resume { ptr, i32 } %0

if.end:                                           ; preds = %entry
  %2 = load i32, ptr @_ZL4log_, align 4, !tbaa !11
  %mul.i4 = mul nsw i32 %2, 10
  %add.i5 = or disjoint i32 %mul.i4, 1
  store i32 %add.i5, ptr @_ZL4log_, align 4, !tbaa !11
  ret i32 %x

unreachable:                                      ; preds = %if.then
  unreachable
}

declare ptr @__cxa_allocate_exception(i64) local_unnamed_addr

; Function Attrs: cold noreturn
declare void @__cxa_throw(ptr, ptr, ptr) local_unnamed_addr #1

declare i32 @__gxx_personality_v0(...)

; Function Attrs: mustprogress noinline uwtable
define dso_local noundef range(i32 -2147483647, 4) i32 @_Z6middlei(i32 noundef %x) local_unnamed_addr #0 personality ptr @__gxx_personality_v0 {
entry:
  %call = invoke noundef i32 @_Z5inneri(i32 noundef %x)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %entry
  %add = add nsw i32 %x, 1
  %0 = load i32, ptr @_ZL4log_, align 4, !tbaa !11
  %mul.i = mul nsw i32 %0, 10
  %add.i = add nsw i32 %mul.i, 2
  store i32 %add.i, ptr @_ZL4log_, align 4, !tbaa !11
  ret i32 %add

lpad:                                             ; preds = %entry
  %1 = landingpad { ptr, i32 }
          cleanup
  %2 = load i32, ptr @_ZL4log_, align 4, !tbaa !11
  %mul.i2 = mul nsw i32 %2, 10
  %add.i3 = add nsw i32 %mul.i2, 2
  store i32 %add.i3, ptr @_ZL4log_, align 4, !tbaa !11
  resume { ptr, i32 } %1
}

; Function Attrs: mustprogress norecurse uwtable
define dso_local noundef range(i32 -2147483647, -2147483648) i32 @main() local_unnamed_addr #2 personality ptr @__gxx_personality_v0 {
entry:
  %call = invoke noundef i32 @_Z6middlei(i32 noundef 1)
          to label %try.cont unwind label %lpad

lpad:                                             ; preds = %entry
  %0 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTI3Err
  %1 = extractvalue { ptr, i32 } %0, 1
  %2 = tail call i32 @llvm.eh.typeid.for.p0(ptr nonnull @_ZTI3Err) #5
  %matches = icmp eq i32 %1, %2
  br i1 %matches, label %catch, label %ehcleanup

catch:                                            ; preds = %lpad
  %3 = extractvalue { ptr, i32 } %0, 0
  %4 = tail call ptr @__cxa_begin_catch(ptr %3) #5
  tail call void @__cxa_end_catch()
  br label %try.cont

try.cont:                                         ; preds = %entry, %catch
  %r.0 = phi i32 [ 100, %catch ], [ %call, %entry ]
  %call4 = invoke noundef i32 @_Z6middlei(i32 noundef 5)
          to label %try.cont13 unwind label %lpad2

lpad2:                                            ; preds = %try.cont
  %5 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTI3Err
  %6 = extractvalue { ptr, i32 } %5, 1
  %7 = tail call i32 @llvm.eh.typeid.for.p0(ptr nonnull @_ZTI3Err) #5
  %matches8 = icmp eq i32 %6, %7
  br i1 %matches8, label %catch9, label %ehcleanup

catch9:                                           ; preds = %lpad2
  %8 = extractvalue { ptr, i32 } %5, 0
  %9 = tail call ptr @__cxa_begin_catch(ptr %8) #5
  %10 = load i32, ptr %9, align 4, !tbaa !9
  %mul = mul nsw i32 %10, 10
  tail call void @__cxa_end_catch()
  br label %try.cont13

try.cont13:                                       ; preds = %try.cont, %catch9
  %call4.pn = phi i32 [ %mul, %catch9 ], [ %call4, %try.cont ]
  %exception = tail call ptr @__cxa_allocate_exception(i64 4) #5
  store i32 3, ptr %exception, align 16, !tbaa !9
  invoke void @__cxa_throw(ptr nonnull %exception, ptr nonnull @_ZTI3Err, ptr null) #6
          to label %unreachable unwind label %lpad15

lpad15:                                           ; preds = %try.cont13
  %11 = landingpad { ptr, i32 }
          catch ptr null
  %12 = extractvalue { ptr, i32 } %11, 0
  %13 = tail call ptr @__cxa_begin_catch(ptr %12) #5
  %r.1 = add nsw i32 %r.0, 1
  %add18 = add i32 %r.1, %call4.pn
  tail call void @__cxa_end_catch()
  %14 = load i32, ptr @_ZL4log_, align 4, !tbaa !11
  %call20 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add18, i32 noundef %14)
  ret i32 %add18

ehcleanup:                                        ; preds = %lpad2, %lpad
  %lpad.val23.merged = phi { ptr, i32 } [ %5, %lpad2 ], [ %0, %lpad ]
  resume { ptr, i32 } %lpad.val23.merged

unreachable:                                      ; preds = %try.cont13
  unreachable
}

; Function Attrs: nofree nosync nounwind memory(none)
declare i32 @llvm.eh.typeid.for.p0(ptr) #3

declare ptr @__cxa_begin_catch(ptr) local_unnamed_addr

declare void @__cxa_end_catch() local_unnamed_addr

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

attributes #0 = { mustprogress noinline uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { cold noreturn }
attributes #2 = { mustprogress norecurse uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nosync nounwind memory(none) }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }
attributes #6 = { noreturn }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C++ TBAA"}
!9 = !{!10, !6, i64 0}
!10 = !{!"_ZTS3Err", !6, i64 0}
!11 = !{!6, !6, i64 0}
