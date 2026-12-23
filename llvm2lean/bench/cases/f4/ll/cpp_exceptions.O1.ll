; ModuleID = 'src/cpp_exceptions.cpp'
source_filename = "src/cpp_exceptions.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

$_ZTI3Err = comdat any

$_ZTS3Err = comdat any

@.str = private unnamed_addr constant [5 x i8] c"12x4\00", align 1
@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c"3Err\00", comdat, align 1
@.str.1 = private unnamed_addr constant [8 x i8] c"bad %d\0A\00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: mustprogress norecurse uwtable
define dso_local noundef range(i32 0, 128) i32 @main() local_unnamed_addr #0 personality ptr @__gxx_personality_v0 {
entry:
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.inc
  %call8 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %acc.1)
  %and = and i32 %acc.1, 127
  ret i32 %and

for.body:                                         ; preds = %entry, %for.inc
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.inc ]
  %acc.024 = phi i32 [ 0, %entry ], [ %acc.1, %for.inc ]
  %arrayidx = getelementptr inbounds nuw i8, ptr @.str, i64 %indvars.iv
  %0 = load i8, ptr %arrayidx, align 1, !tbaa !9
  %conv.i = sext i8 %0 to i32
  %1 = add i8 %0, -58
  %or.cond.i = icmp ult i8 %1, -10
  br i1 %or.cond.i, label %if.then.i, label %_ZL11parse_digitc.exit

if.then.i:                                        ; preds = %for.body
  %exception.i = tail call ptr @__cxa_allocate_exception(i64 4) #4
  store i32 %conv.i, ptr %exception.i, align 16, !tbaa !10
  invoke void @__cxa_throw(ptr nonnull %exception.i, ptr nonnull @_ZTI3Err, ptr null) #5
          to label %.noexc unwind label %lpad

.noexc:                                           ; preds = %if.then.i
  unreachable

_ZL11parse_digitc.exit:                           ; preds = %for.body
  %mul = mul nsw i32 %acc.024, 10
  %sub.i = add i32 %mul, -48
  %add = add i32 %sub.i, %conv.i
  br label %for.inc

lpad:                                             ; preds = %if.then.i
  %2 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTI3Err
  %3 = extractvalue { ptr, i32 } %2, 1
  %4 = tail call i32 @llvm.eh.typeid.for.p0(ptr nonnull @_ZTI3Err) #4
  %matches = icmp eq i32 %3, %4
  br i1 %matches, label %catch, label %ehcleanup

catch:                                            ; preds = %lpad
  %5 = extractvalue { ptr, i32 } %2, 0
  %6 = tail call ptr @__cxa_begin_catch(ptr %5) #4
  %7 = load i32, ptr %6, align 4, !tbaa !10
  %call5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %7)
  %add6 = add nsw i32 %acc.024, 1000
  tail call void @__cxa_end_catch()
  br label %for.inc

for.inc:                                          ; preds = %_ZL11parse_digitc.exit, %catch
  %acc.1 = phi i32 [ %add, %_ZL11parse_digitc.exit ], [ %add6, %catch ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %tobool.not = icmp eq i64 %indvars.iv.next, 4
  br i1 %tobool.not, label %for.cond.cleanup, label %for.body, !llvm.loop !12

ehcleanup:                                        ; preds = %lpad
  resume { ptr, i32 } %2
}

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nofree nosync nounwind memory(none)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1

declare ptr @__cxa_begin_catch(ptr) local_unnamed_addr

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

declare void @__cxa_end_catch() local_unnamed_addr

declare ptr @__cxa_allocate_exception(i64) local_unnamed_addr

; Function Attrs: cold noreturn
declare void @__cxa_throw(ptr, ptr, ptr) local_unnamed_addr #3

attributes #0 = { mustprogress norecurse uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nosync nounwind memory(none) }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { cold noreturn }
attributes #4 = { nounwind }
attributes #5 = { noreturn }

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
!9 = !{!7, !7, i64 0}
!10 = !{!11, !6, i64 0}
!11 = !{!"_ZTS3Err", !6, i64 0}
!12 = distinct !{!12, !13, !14}
!13 = !{!"llvm.loop.mustprogress"}
!14 = !{!"llvm.loop.unroll.disable"}
