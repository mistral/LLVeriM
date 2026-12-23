import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Value.Float.Basic

/-!
# F6 `nan_compare`: the module and the definitions of its card's statements (`-O1`)

```c
__attribute__((noinline)) void isort(double *v, int n) {
  for (int i = 1; i < n; ++i) {
    double x = v[i];
    int j = i - 1;
    while (j >= 0 && x < v[j]) { v[j + 1] = v[j]; --j; }
    v[j + 1] = x;
  }
}
```

`bench/cases/f6/ll/nan_compare.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f6/nan_compare.yaml`. Functions: 0 `@make_nan`, 1 `@preds`, 2 `@isort`, 3 `@main`.
`isortL` is the `-O1` loop on a list: `%land.rhs` compares `x` with `v[k-1]` by `fcmp olt`,
`%while.body` shifts, `%while.end` stores `x`. The card's statements are
`LLVM2Lean/Tests/CaseStudies/F6/NanCompare.lean`; the proof of `isort`, over owned memory, is
`LLVM2Lean/Tests/CaseStudies/Ported/F6/NanCompare.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F6.NanCompare

ll_def ncMod "; ModuleID = 'src/nan_compare.c'
source_filename = \"src/nan_compare.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [13 x i8] c\"%d %d %d %d\\0A\\00\", align 1
@.str.1 = private unnamed_addr constant [5 x i8] c\"NaN \\00\", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c\"%g \\00\", align 1
@str = private unnamed_addr constant [4 x i8] c\"end\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef double @make_nan(double noundef %z) local_unnamed_addr #0 {
entry:
  %div = fdiv double %z, %z
  ret double %div
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local range(i32 0, 256) i32 @preds(double noundef %a, double noundef %b) local_unnamed_addr #0 {
entry:
  %cmp = fcmp olt double %a, %b
  %conv = zext i1 %cmp to i32
  %cmp1 = fcmp ole double %a, %b
  %shl3 = select i1 %cmp1, i32 2, i32 0
  %cmp5 = fcmp oeq double %a, %b
  %shl7 = select i1 %cmp5, i32 4, i32 0
  %cmp9 = fcmp une double %a, %b
  %shl11 = select i1 %cmp9, i32 8, i32 0
  %cmp13 = fcmp ogt double %a, %b
  %shl15 = select i1 %cmp13, i32 16, i32 0
  %cmp17 = fcmp oge double %a, %b
  %shl19 = select i1 %cmp17, i32 32, i32 0
  %shl23 = select i1 %cmp, i32 0, i32 64
  %cmp25 = fcmp uno double %a, 0.000000e+00
  %shl27 = select i1 %cmp25, i32 128, i32 0
  %or4 = or disjoint i32 %shl27, %conv
  %or8 = or disjoint i32 %or4, %shl3
  %or12 = or disjoint i32 %or8, %shl7
  %or16 = or disjoint i32 %or12, %shl11
  %or20 = or disjoint i32 %or16, %shl15
  %or24 = or i32 %or20, %shl19
  %or28 = or i32 %or24, %shl23
  ret i32 %or28
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @isort(ptr nofree noundef captures(none) %v, i32 noundef %n) local_unnamed_addr #2 {
entry:
  %cmp28 = icmp sgt i32 %n, 1
  br i1 %cmp28, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %while.end, %entry
  ret void

for.body:                                         ; preds = %for.body.preheader, %while.end
  %indvars.iv = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next, %while.end ]
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %0 = load double, ptr %arrayidx, align 8, !tbaa !9
  br label %land.rhs

land.rhs:                                         ; preds = %for.body, %while.body
  %indvars.iv30 = phi i64 [ %indvars.iv, %for.body ], [ %indvars.iv.next31, %while.body ]
  %indvars.iv.next31 = add nsw i64 %indvars.iv30, -1
  %arrayidx3 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv.next31
  %1 = load double, ptr %arrayidx3, align 8, !tbaa !9
  %cmp4 = fcmp olt double %0, %1
  br i1 %cmp4, label %while.body, label %while.end

while.body:                                       ; preds = %land.rhs
  %arrayidx8 = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv30
  store double %1, ptr %arrayidx8, align 8, !tbaa !9
  %cmp1 = icmp sgt i64 %indvars.iv30, 1
  br i1 %cmp1, label %land.rhs, label %while.end, !llvm.loop !11

while.end:                                        ; preds = %while.body, %land.rhs
  %j.0.in.lcssa = phi i64 [ 0, %while.body ], [ %indvars.iv30, %land.rhs ]
  %arrayidx11 = getelementptr inbounds [8 x i8], ptr %v, i64 %j.0.in.lcssa
  store double %0, ptr %arrayidx11, align 8, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !14
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 256) i32 @main() local_unnamed_addr #3 {
entry:
  %v = alloca [6 x double], align 16
  %call = tail call double @make_nan(double noundef 0.000000e+00)
  %call1 = tail call i32 @preds(double noundef %call, double noundef 1.000000e+00)
  %call2 = tail call i32 @preds(double noundef 1.000000e+00, double noundef %call)
  %call3 = tail call i32 @preds(double noundef %call, double noundef %call)
  %call4 = tail call i32 @preds(double noundef 1.000000e+00, double noundef 2.000000e+00)
  %call5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4)
  call void @llvm.lifetime.start.p0(ptr nonnull %v) #6
  store double 3.000000e+00, ptr %v, align 16, !tbaa !9
  %arrayinit.element = getelementptr inbounds nuw i8, ptr %v, i64 8
  store double 1.000000e+00, ptr %arrayinit.element, align 8, !tbaa !9
  %arrayinit.element6 = getelementptr inbounds nuw i8, ptr %v, i64 16
  store double %call, ptr %arrayinit.element6, align 16, !tbaa !9
  %arrayinit.element7 = getelementptr inbounds nuw i8, ptr %v, i64 24
  store double 2.000000e+00, ptr %arrayinit.element7, align 8, !tbaa !9
  %arrayinit.element8 = getelementptr inbounds nuw i8, ptr %v, i64 32
  store double 5.000000e-01, ptr %arrayinit.element8, align 16, !tbaa !9
  %arrayinit.element9 = getelementptr inbounds nuw i8, ptr %v, i64 40
  store double %call, ptr %arrayinit.element9, align 8, !tbaa !9
  call void @isort(ptr noundef nonnull %v, i32 noundef 6)
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.inc
  %puts = tail call i32 @puts(ptr nonnull dereferenceable(1) @str)
  %add = add nuw nsw i32 %call2, %call1
  %add18 = add nuw nsw i32 %add, %call3
  %add19 = add nuw nsw i32 %add18, %call4
  %and = and i32 %add19, 255
  call void @llvm.lifetime.end.p0(ptr nonnull %v) #6
  ret i32 %and

for.body:                                         ; preds = %entry, %for.inc
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.inc ]
  %arrayidx = getelementptr inbounds nuw [8 x i8], ptr %v, i64 %indvars.iv
  %0 = load double, ptr %arrayidx, align 8, !tbaa !9
  %cmp12 = fcmp uno double %0, 0.000000e+00
  br i1 %cmp12, label %if.then, label %if.else

if.then:                                          ; preds = %for.body
  %call13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1)
  br label %for.inc

if.else:                                          ; preds = %for.body
  %call16 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, double noundef %0)
  br label %for.inc

for.inc:                                          ; preds = %if.then, %if.else
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 6
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !15
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: nofree nounwind
declare noundef i32 @puts(ptr noundef readonly captures(none)) local_unnamed_addr #5

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #4 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #5 = { nofree nounwind }
attributes #6 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!10, !10, i64 0}
!10 = !{!\"double\", !7, i64 0}
!11 = distinct !{!11, !12, !13}
!12 = !{!\"llvm.loop.mustprogress\"}
!13 = !{!\"llvm.loop.unroll.disable\"}
!14 = distinct !{!14, !12, !13}
!15 = distinct !{!15, !12, !13}
"

/-- `fcmp olt` at `double`. -/
abbrev olt (x y : BitVec 64) : Bool := FCmpPred.olt.bits .double x y

/-- The inner loop at `k` (`%land.rhs`'s `%indvars.iv30`): compare `x` with `v[k-1]`; while
smaller, shift it to `k` and go on; the final array and `x`'s slot. -/
def inner (x : BitVec 64) : List (BitVec 64) → Nat → List (BitVec 64) × Nat
  | v, 0 => (v, 0)
  | v, k + 1 => if olt x (v.getD k 0) then inner x (v.set (k + 1) (v.getD k 0)) k else (v, k + 1)

/-- The outer loop from `i`, with fuel. -/
def outer : Nat → List (BitVec 64) → Nat → List (BitVec 64)
  | 0, v, _ => v
  | f + 1, v, i =>
    if i < v.length then
      let x := v.getD i 0
      let r := inner x v i
      outer f (r.1.set r.2 x) (i + 1)
    else v

/-- `isort` on a list, as the `-O1` loop runs it (`fcmp olt`). -/
def isortL (v : List (BitVec 64)) : List (BitVec 64) := outer v.length v 1

/-- `3.0, 1.0, 2.0, 0.5`. -/
abbrev d3 : BitVec 64 := 0x4008000000000000#64
abbrev d1 : BitVec 64 := 0x3FF0000000000000#64
abbrev d2 : BitVec 64 := 0x4000000000000000#64
abbrev dh : BitVec 64 := 0x3FE0000000000000#64

end CaseStudies.F6.NanCompare
