; ModuleID = 'src/cxx_classes.cpp'
source_filename = "src/cxx_classes.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

$_ZN4RectD0Ev = comdat any

$_ZNK4Rect4areaEv = comdat any

$_ZNK4Rect4nameEv = comdat any

$_ZN5ShapeD2Ev = comdat any

$_ZN6SquareD0Ev = comdat any

$_ZNK6Square4nameEv = comdat any

$_ZTV4Rect = comdat any

$_ZTV6Square = comdat any

@.str = private unnamed_addr constant [7 x i8] c"%s %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [9 x i8] c"live %d\0A\00", align 1
@_ZL4live = internal unnamed_addr global i32 0, align 4
@.str.2 = private unnamed_addr constant [18 x i8] c"live %d total %d\0A\00", align 1
@_ZTV4Rect = linkonce_odr dso_local unnamed_addr constant { [6 x ptr] } { [6 x ptr] [ptr null, ptr null, ptr @_ZN5ShapeD2Ev, ptr @_ZN4RectD0Ev, ptr @_ZNK4Rect4areaEv, ptr @_ZNK4Rect4nameEv] }, comdat, align 8
@.str.4 = private unnamed_addr constant [5 x i8] c"rect\00", align 1
@_ZTV6Square = linkonce_odr dso_local unnamed_addr constant { [6 x ptr] } { [6 x ptr] [ptr null, ptr null, ptr @_ZN5ShapeD2Ev, ptr @_ZN6SquareD0Ev, ptr @_ZNK4Rect4areaEv, ptr @_ZNK6Square4nameEv] }, comdat, align 8
@.str.5 = private unnamed_addr constant [7 x i8] c"square\00", align 1

; Function Attrs: mustprogress norecurse uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 personality ptr @__gxx_personality_v0 {
entry:
  %shapes = alloca [3 x ptr], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %shapes) #7
  %call = tail call noalias noundef nonnull dereferenceable(16) ptr @_Znwm(i64 noundef 16) #8
  store ptr getelementptr inbounds nuw inrange(-16, 32) (i8, ptr @_ZTV4Rect, i64 16), ptr %call, align 8, !tbaa !9
  %w2.i = getelementptr inbounds nuw i8, ptr %call, i64 8
  store i32 2, ptr %w2.i, align 8, !tbaa !11
  %h3.i = getelementptr inbounds nuw i8, ptr %call, i64 12
  store i32 3, ptr %h3.i, align 4, !tbaa !14
  store ptr %call, ptr %shapes, align 16, !tbaa !15
  %arrayinit.element = getelementptr inbounds nuw i8, ptr %shapes, i64 8
  %call1 = tail call noalias noundef nonnull dereferenceable(16) ptr @_Znwm(i64 noundef 16) #8
  store ptr getelementptr inbounds nuw inrange(-16, 32) (i8, ptr @_ZTV4Rect, i64 16), ptr %call1, align 8, !tbaa !9
  %w2.i.i = getelementptr inbounds nuw i8, ptr %call1, i64 8
  store i32 4, ptr %w2.i.i, align 8, !tbaa !11
  %h3.i.i = getelementptr inbounds nuw i8, ptr %call1, i64 12
  store i32 4, ptr %h3.i.i, align 4, !tbaa !14
  store ptr getelementptr inbounds nuw inrange(-16, 32) (i8, ptr @_ZTV6Square, i64 16), ptr %call1, align 8, !tbaa !9
  store ptr %call1, ptr %arrayinit.element, align 8, !tbaa !15
  %arrayinit.element4 = getelementptr inbounds nuw i8, ptr %shapes, i64 16
  %call5 = tail call noalias noundef nonnull dereferenceable(16) ptr @_Znwm(i64 noundef 16) #8
  store ptr getelementptr inbounds nuw inrange(-16, 32) (i8, ptr @_ZTV4Rect, i64 16), ptr %call5, align 8, !tbaa !9
  %w2.i63 = getelementptr inbounds nuw i8, ptr %call5, i64 8
  store i32 5, ptr %w2.i63, align 8, !tbaa !11
  %h3.i64 = getelementptr inbounds nuw i8, ptr %call5, i64 12
  store i32 1, ptr %h3.i64, align 4, !tbaa !14
  store ptr %call5, ptr %arrayinit.element4, align 16, !tbaa !15
  br label %for.body

for.body:                                         ; preds = %entry, %for.body
  %total.072 = phi i32 [ 0, %entry ], [ %add, %for.body ]
  %__begin1.0.idx71 = phi i64 [ 0, %entry ], [ %__begin1.0.add, %for.body ]
  %__begin1.0.ptr = getelementptr inbounds nuw i8, ptr %shapes, i64 %__begin1.0.idx71
  %0 = load ptr, ptr %__begin1.0.ptr, align 8, !tbaa !15
  %vtable = load ptr, ptr %0, align 8, !tbaa !9
  %vfn = getelementptr inbounds nuw i8, ptr %vtable, i64 16
  %1 = load ptr, ptr %vfn, align 8
  %call9 = tail call noundef i32 %1(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %add = add nsw i32 %call9, %total.072
  %vtable10 = load ptr, ptr %0, align 8, !tbaa !9
  %vfn11 = getelementptr inbounds nuw i8, ptr %vtable10, i64 24
  %2 = load ptr, ptr %vfn11, align 8
  %call12 = tail call noundef ptr %2(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %vtable13 = load ptr, ptr %0, align 8, !tbaa !9
  %vfn14 = getelementptr inbounds nuw i8, ptr %vtable13, i64 16
  %3 = load ptr, ptr %vfn14, align 8
  %call15 = tail call noundef i32 %3(ptr noundef nonnull align 8 dereferenceable(8) %0)
  %call16 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, ptr noundef %call12, i32 noundef %call15)
  %__begin1.0.add = add nuw nsw i64 %__begin1.0.idx71, 8
  %cmp.not = icmp eq i64 %__begin1.0.add, 24
  br i1 %cmp.not, label %for.body26, label %for.body, !llvm.loop !18

for.cond.cleanup25:                               ; preds = %delete.end
  %4 = load i32, ptr @_ZL4live, align 4, !tbaa !20
  %inc.i66 = add nsw i32 %4, 3
  store i32 %inc.i66, ptr @_ZL4live, align 4, !tbaa !20
  %call41 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %inc.i66)
  %5 = load i32, ptr @_ZL4live, align 4, !tbaa !20
  %dec.i68 = add nsw i32 %5, -3
  store i32 %dec.i68, ptr @_ZL4live, align 4, !tbaa !20
  %call49 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %dec.i68, i32 noundef %add)
  call void @llvm.lifetime.end.p0(ptr nonnull %shapes) #7
  ret i32 %add

for.body26:                                       ; preds = %for.body, %delete.end
  %__begin118.0.idx73 = phi i64 [ %__begin118.0.add, %delete.end ], [ 0, %for.body ]
  %__begin118.0.ptr = getelementptr inbounds nuw i8, ptr %shapes, i64 %__begin118.0.idx73
  %6 = load ptr, ptr %__begin118.0.ptr, align 8, !tbaa !15
  %isnull = icmp eq ptr %6, null
  br i1 %isnull, label %delete.end, label %delete.notnull

delete.notnull:                                   ; preds = %for.body26
  %vtable28 = load ptr, ptr %6, align 8, !tbaa !9
  %vfn29 = getelementptr inbounds nuw i8, ptr %vtable28, i64 8
  %7 = load ptr, ptr %vfn29, align 8
  tail call void %7(ptr noundef nonnull align 8 dereferenceable(8) %6) #7
  br label %delete.end

delete.end:                                       ; preds = %delete.notnull, %for.body26
  %__begin118.0.add = add nuw nsw i64 %__begin118.0.idx73, 8
  %cmp24.not = icmp eq i64 %__begin118.0.add, 24
  br i1 %cmp24.not, label %for.cond.cleanup25, label %for.body26, !llvm.loop !21
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znwm(i64 noundef) local_unnamed_addr #2

declare i32 @__gxx_personality_v0(...)

; Function Attrs: nobuiltin nounwind
declare void @_ZdlPv(ptr noundef) local_unnamed_addr #3

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: inlinehint mustprogress nounwind uwtable
define linkonce_odr dso_local void @_ZN4RectD0Ev(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #5 comdat align 2 {
entry:
  tail call void @_ZdlPv(ptr noundef %this) #9
  ret void
}

; Function Attrs: mustprogress nounwind uwtable
define linkonce_odr dso_local noundef i32 @_ZNK4Rect4areaEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #6 comdat align 2 {
entry:
  %w = getelementptr inbounds nuw i8, ptr %this, i64 8
  %0 = load i32, ptr %w, align 8, !tbaa !11
  %h = getelementptr inbounds nuw i8, ptr %this, i64 12
  %1 = load i32, ptr %h, align 4, !tbaa !14
  %mul = mul nsw i32 %1, %0
  ret i32 %mul
}

; Function Attrs: mustprogress nounwind uwtable
define linkonce_odr dso_local noundef ptr @_ZNK4Rect4nameEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #6 comdat align 2 {
entry:
  ret ptr @.str.4
}

; Function Attrs: mustprogress nounwind uwtable
define linkonce_odr dso_local void @_ZN5ShapeD2Ev(ptr noundef nonnull align 8 dead_on_return(8) dereferenceable(8) %this) unnamed_addr #6 comdat align 2 {
entry:
  ret void
}

; Function Attrs: inlinehint mustprogress nounwind uwtable
define linkonce_odr dso_local void @_ZN6SquareD0Ev(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #5 comdat align 2 {
entry:
  tail call void @_ZdlPv(ptr noundef %this) #9
  ret void
}

; Function Attrs: mustprogress nounwind uwtable
define linkonce_odr dso_local noundef ptr @_ZNK6Square4nameEv(ptr noundef nonnull align 8 dereferenceable(16) %this) unnamed_addr #6 comdat align 2 {
entry:
  ret ptr @.str.5
}

attributes #0 = { mustprogress norecurse uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nobuiltin allocsize(0) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nobuiltin nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { inlinehint mustprogress nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { mustprogress nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nounwind }
attributes #8 = { builtin allocsize(0) }
attributes #9 = { builtin nounwind }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"vtable pointer", !8, i64 0}
!11 = !{!12, !6, i64 8}
!12 = !{!"_ZTS4Rect", !13, i64 0, !6, i64 8, !6, i64 12}
!13 = !{!"_ZTS5Shape"}
!14 = !{!12, !6, i64 12}
!15 = !{!16, !16, i64 0}
!16 = !{!"p1 _ZTS5Shape", !17, i64 0}
!17 = !{!"any pointer", !7, i64 0}
!18 = distinct !{!18, !19}
!19 = !{!"llvm.loop.unroll.disable"}
!20 = !{!6, !6, i64 0}
!21 = distinct !{!21, !19}
