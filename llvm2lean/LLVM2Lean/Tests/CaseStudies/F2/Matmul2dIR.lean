import LLVM2Lean.Tests.Bench.B2.Common

/-!
# F2 `matmul_2d`: the module and the definitions of its card's statements (`-O2nv`)

```c
__attribute__((noinline)) int at(int (*a)[3], int i, int j) { return a[i][j]; }
/* main: ... + 10 * at(a, 0, 3): a[0][3] is a[1][0] in the IR, UB in C (row bound) */
```

`bench/cases/f2/ll/matmul_2d.O2nv.ll` (clang 23.1.5, `-O2` without
vectorisation), card `bench/cases/f2/matmul_2d.yaml`. `at` is `matMod.f1`, one block: `sext` both
indices, `getelementptr inbounds [12 x i8]` by `i`, then `getelementptr inbounds [4 x i8]` by `j`, a
`load i32`. The card's statements are `LLVM2Lean/Tests/CaseStudies/F2/Matmul2d.lean`; the proof of `at`, over owned
memory, is `LLVM2Lean/Tests/CaseStudies/Ported/F2/Matmul2d.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F2.Matmul2d

ll_def matMod "; ModuleID = 'src/matmul_2d.c'
source_filename = \"src/matmul_2d.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@__const.main.a = private unnamed_addr constant [2 x [3 x i32]] [[3 x i32] [i32 1, i32 2, i32 3], [3 x i32] [i32 4, i32 5, i32 6]], align 16
@__const.main.b = private unnamed_addr constant [3 x [2 x i32]] [[2 x i32] [i32 1, i32 0], [2 x i32] [i32 0, i32 1], [2 x i32] [i32 1, i32 1]], align 16

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @matmul(ptr nofree noundef writeonly captures(none) %c, ptr nofree noundef readonly captures(none) %a, ptr nofree noundef readonly captures(none) %b) local_unnamed_addr #0 {
entry:
  br label %for.cond1.preheader

for.cond1.preheader:                              ; preds = %entry, %for.cond.cleanup3
  %cmp = phi i1 [ true, %entry ], [ false, %for.cond.cleanup3 ]
  %indvars.iv43 = phi i64 [ 0, %entry ], [ 1, %for.cond.cleanup3 ]
  %arrayidx = getelementptr inbounds nuw [12 x i8], ptr %a, i64 %indvars.iv43
  %arrayidx16 = getelementptr inbounds nuw [8 x i8], ptr %c, i64 %indvars.iv43
  br label %for.cond5.preheader

for.cond.cleanup:                                 ; preds = %for.cond.cleanup3
  ret void

for.cond5.preheader:                              ; preds = %for.cond1.preheader, %for.cond.cleanup7
  %cmp2 = phi i1 [ true, %for.cond1.preheader ], [ false, %for.cond.cleanup7 ]
  %indvars.iv40 = phi i64 [ 0, %for.cond1.preheader ], [ 1, %for.cond.cleanup7 ]
  %invariant.gep = getelementptr inbounds nuw [4 x i8], ptr %b, i64 %indvars.iv40
  br label %for.body8

for.cond.cleanup3:                                ; preds = %for.cond.cleanup7
  br i1 %cmp, label %for.cond1.preheader, label %for.cond.cleanup, !llvm.loop !9

for.cond.cleanup7:                                ; preds = %for.body8
  %arrayidx18 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx16, i64 %indvars.iv40
  store i32 %add, ptr %arrayidx18, align 4, !tbaa !12
  br i1 %cmp2, label %for.cond5.preheader, label %for.cond.cleanup3, !llvm.loop !13

for.body8:                                        ; preds = %for.cond5.preheader, %for.body8
  %indvars.iv = phi i64 [ 0, %for.cond5.preheader ], [ %indvars.iv.next, %for.body8 ]
  %s.035 = phi i32 [ 0, %for.cond5.preheader ], [ %add, %for.body8 ]
  %arrayidx10 = getelementptr inbounds nuw [4 x i8], ptr %arrayidx, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx10, align 4, !tbaa !12
  %gep = getelementptr inbounds nuw [8 x i8], ptr %invariant.gep, i64 %indvars.iv
  %1 = load i32, ptr %gep, align 4, !tbaa !12
  %mul = mul nsw i32 %1, %0
  %add = add nsw i32 %mul, %s.035
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 3
  br i1 %exitcond.not, label %for.cond.cleanup7, label %for.body8, !llvm.loop !14
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i32 @at(ptr nofree noundef readonly captures(none) %a, i32 noundef %i, i32 noundef %j) local_unnamed_addr #2 {
entry:
  %idxprom = sext i32 %i to i64
  %arrayidx = getelementptr inbounds [12 x i8], ptr %a, i64 %idxprom
  %idxprom1 = sext i32 %j to i64
  %arrayidx2 = getelementptr inbounds [4 x i8], ptr %arrayidx, i64 %idxprom1
  %0 = load i32, ptr %arrayidx2, align 4, !tbaa !12
  ret i32 %0
}

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #3 {
entry:
  %c = alloca [2 x [2 x i32]], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %c) #4
  call void @matmul(ptr noundef nonnull %c, ptr noundef nonnull @__const.main.a, ptr noundef nonnull @__const.main.b)
  %0 = load i32, ptr %c, align 16, !tbaa !12
  %arrayidx5 = getelementptr inbounds nuw i8, ptr %c, i64 4
  %1 = load i32, ptr %arrayidx5, align 4, !tbaa !12
  %mul = shl nsw i32 %1, 1
  %add = add nsw i32 %mul, %0
  %arrayidx6 = getelementptr inbounds nuw i8, ptr %c, i64 8
  %2 = load i32, ptr %arrayidx6, align 8, !tbaa !12
  %mul8 = mul nsw i32 %2, 3
  %add9 = add nsw i32 %add, %mul8
  %arrayidx11 = getelementptr inbounds nuw i8, ptr %c, i64 12
  %3 = load i32, ptr %arrayidx11, align 4, !tbaa !12
  %mul12 = shl nsw i32 %3, 2
  %add13 = add nsw i32 %add9, %mul12
  %call = tail call i32 @at(ptr noundef nonnull @__const.main.a, i32 noundef 0, i32 noundef 3)
  %mul15 = mul nsw i32 %call, 10
  %add16 = add nsw i32 %add13, %mul15
  call void @llvm.lifetime.end.p0(ptr nonnull %c) #4
  ret i32 %add16
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { nofree norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #4 = { nounwind }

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
!9 = distinct !{!9, !10, !11}
!10 = !{!\"llvm.loop.mustprogress\"}
!11 = !{!\"llvm.loop.unroll.disable\"}
!12 = !{!6, !6, i64 0}
!13 = distinct !{!13, !10, !11}
!14 = distinct !{!14, !10, !11}
"

section
variable [Who]

/-- The arguments of a call of `at`. -/
abbrev args (a : Ptr) (i j : BitVec 32) : List Val :=
  [.ptr (.val a), .int 32 (.val i), .int 32 (.val j)]

end

end CaseStudies.F2.Matmul2d
