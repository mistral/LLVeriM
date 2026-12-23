import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Progress.Violation
import FVM.Core.Memory.ProgBare
import Std.Tactic.Do
import FVM.Core.Trace.Step

/-!
# F2 `memmove_overlap`: `shift(d, s, n)` moves `n` bytes, ranges may overlap (`-O1`)

```c
__attribute__((noinline)) void shift(char *d, const char *s, size_t n) { __builtin_memmove(d, s, n); }
/* main: shift(buf + 1, buf, 6) on char buf[8] */
```

`bench/cases/f2/ll/memmove_overlap.O1.ll`, card `bench/cases/f2/memmove_overlap.yaml`, target
`shift_safe`. `shift` (`mvMod.f0`) is one block: `tail call void @llvm.memmove.p0.p0.i64(ptr align 1
%d, ptr align 1 %s, i64 %n, i1 false)` and `ret void`; `%d` is `nofree noundef writeonly
captures(none)`, `%s` `nofree noundef readonly captures(none)`, the function `mustprogress nofree
noinline norecurse nosync nounwind willreturn memory(argmem: readwrite)`.

`shift_safe` is proved in `LLVM2Lean/Tests/CaseStudies/F2/Memmove.lean`, over owned memory through
the specification of `llvm.memmove` between two pointers into one array (`lspec_memmove_policed`,
`IR/Own/MemIntrinsic.lean`). This module gives the module `mvMod` and the memory step under that
specification: `Mem.memmove` on two accessible ranges succeeds whatever their overlap
(`memmove_ok`), where `Mem.memcpy` on two overlapping ranges of one block is UB
(`memcpy_overlap_error`, the mutant `memcpy_overlap`), and `main`'s ranges (`buf + 1`, `buf`, 6
bytes) do overlap (`main_ranges_overlap`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B2
set_option experimental.vcgen true

namespace CaseStudies.F2.MemmoveOverlap

ll_def mvMod "; ModuleID = 'src/memmove_overlap.c'
source_filename = \"src/memmove_overlap.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @shift(ptr nofree noundef writeonly captures(none) %d, ptr nofree noundef readonly captures(none) %s, i64 noundef %n) local_unnamed_addr #0 {
entry:
  tail call void @llvm.memmove.p0.p0.i64(ptr align 1 %d, ptr align 1 %s, i64 %n, i1 false)
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memmove.p0.p0.i64(ptr writeonly captures(none), ptr readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %buf = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %buf) #3
  store i64 578437695752307201, ptr %buf, align 8
  %add.ptr = getelementptr inbounds nuw i8, ptr %buf, i64 1
  call void @shift(ptr noundef nonnull %add.ptr, ptr noundef nonnull %buf, i64 noundef 6)
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body
  call void @llvm.lifetime.end.p0(ptr nonnull %buf) #3
  ret i32 %add2

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.body ]
  %r.07 = phi i32 [ 0, %entry ], [ %add2, %for.body ]
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %arrayidx = getelementptr inbounds nuw i8, ptr %buf, i64 %indvars.iv
  %0 = load i8, ptr %arrayidx, align 1, !tbaa !9
  %conv = sext i8 %0 to i32
  %1 = trunc nuw nsw i64 %indvars.iv.next to i32
  %mul = mul nsw i32 %1, %conv
  %add2 = add nsw i32 %mul, %r.07
  %exitcond.not = icmp eq i64 %indvars.iv.next, 8
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { nounwind }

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
!9 = !{!7, !7, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
"

section
variable [Who]

/-- The arguments of a call of `shift`. -/
abbrev args (d s : Ptr) (n : BitVec 64) : List Val :=
  [.ptr (.val d), .ptr (.val s), .int 64 (.val n)]

end

/-- **`llvm.memmove` on two accessible ranges succeeds, whatever their overlap** (`Mem.memmove`,
LangRef c46feed:16783-16786): a readable source and a writable destination of `n` bytes. -/
theorem memmove_ok {m : Mem} {d s : Ptr} {n : Nat} {ks kd : _}
    (hs : m.check s n 1 .read = .ok ks) (hd : m.check d n 1 .write = .ok kd) :
    ∃ m', m.memmove (.val d) (.val s) n = .ok m' := by
  unfold Mem.memmove
  by_cases h0 : n = 0
  · exact ⟨m, by simp [h0]⟩
  · exact ⟨m.writeBytes d.blk d.off.toNat (m.bytesOf ks s n), by
      simp only [h0, ↓reduceIte, Mem.deref_val, bind, Except.bind, hs, hd, pure, Except.pure]⟩

/-- **`llvm.memcpy` on overlapping ranges of one block is UB** (`Mem.memcpy`, LangRef
c46feed:16699-16701: equal or disjoint ranges only): the step the mutant `memcpy_overlap` takes. -/
theorem memcpy_overlap_error {m : Mem} {d s : Ptr} {n : Nat} {ks kd : _}
    (hs : m.check s n 1 .read = .ok ks) (hd : m.check d n 1 .write = .ok kd) (hn : n ≠ 0)
    (hb : d.blk = s.blk) (ho : d.off ≠ s.off) (h1 : d.off.toNat < s.off.toNat + n)
    (h2 : s.off.toNat < d.off.toNat + n) :
    ∃ e, m.memcpy (.val d) (.val s) n = .error e := by
  unfold Mem.memcpy
  simp only [hn, ↓reduceIte, Mem.deref_val, bind, Except.bind, Mem.copySrc_of_ok hs, hd]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb, ho, h1, h2⟩)]
  exact ⟨_, rfl⟩

/-- **`main`'s call `shift(buf + 1, buf, 6)` moves between overlapping ranges** of one block. -/
theorem main_ranges_overlap (buf : Ptr) (h : buf.off.toNat + 7 < 2 ^ 63) :
    (buf.add 1).blk = buf.blk ∧ (buf.add 1).off ≠ buf.off ∧
      (buf.add 1).off.toNat < buf.off.toNat + 6 ∧ buf.off.toNat < (buf.add 1).off.toNat + 6 := by
  have hoff : (buf.add 1).off.toNat = buf.off.toNat + 1 := Ptr.add_off_toNat buf (by omega)
  refine ⟨rfl, fun he => ?_, by omega, by omega⟩
  have := congrArg BitVec.toNat he
  omega

end CaseStudies.F2.MemmoveOverlap
