import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Litmus
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Atomics

/-!
# F8 `sb_sc`: store buffering with SC accesses; `(0, 0)` is forbidden (`sb_sc_no_00`)

```c
int x, y; int r0, r1;
void *t0(void *a) { __atomic_store_n(&x, 1, SC); r0 = __atomic_load_n(&y, SC); return 0; }
void *t1(void *a) { __atomic_store_n(&y, 1, SC); r1 = __atomic_load_n(&x, SC); return 0; }
int main(void) { /* create t0, t1; join both */ return r0 + 2 * r1; }   /* 1, 2 or 3; never 0 */
```

`bench/cases/f8/ll/sb_sc.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f8/sb_sc.yaml`. Functions: 0 `@t0`, 1 `@t1`, 2 `@main`.

**The claim, on graphs** (`sb_sc_no_00`): in every well-formed graph that coherence-only over
`rs20` accepts (the base model of LLVM's default, `llvmDefault`), with `wx →po ry` and `wy →po rx`
all SC and each store coherence-last at its location, one of the loads reads the other thread's
store: the outcome `(0, 0)` is a `psc` cycle. RC11 (the default's RC11 variant) forbids it too
(`sb_sc_no_00_rc11`). The accesses are atomic and of one extent, so no read races and the race
rule's model is the base model there (`llvmPoison_wcons_iff`, `IR/Concurrency/Bind/Poison.lean`)
[inferred].

No judgement of a parsed threaded module states an outcome: `Module.SafeThreads` is safety only
(the pilot's missing `Module.ReturnsThreads`), and the logs it judges are those of the guessing
heap. So the claim is stated on graphs, over the library's models, with the shape of the litmus
test as hypotheses; the module's part is decided: its orderings (`#guard`) and the modes the
binding gives them. What links the two is a link no Lean declaration states (none in
`LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean` either): every judged log of the module consistent as
a whole whose `main` returns `v` has a graph with the litmus events (byte `0` of each access, per
byte as the byte binding logs them), their program order, the read values `v` encodes, and each
store coherence-last at its location. It is the graph half of the simulation (`CjSim`) together
with an outcome judgement, and waits on both.

**The mutant** `sb_rlx` (all four relaxed): the hypotheses `hwx … hrx` (each event SC) fail for
its modes (`sb_rlx_not_sc`), and LangRef and RC11 allow `(0, 0)` (card `sb_rlx`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races Graph RE
open CaseStudies.Kit.Atomics (frAll_of_last atomicOrds)

namespace CaseStudies.F8.Sb

ll_def sbMod "; ModuleID = 'src/sb_sc.c'
source_filename = \"src/sb_sc.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@x = dso_local local_unnamed_addr global i32 0, align 4
@y = dso_local local_unnamed_addr global i32 0, align 4
@r0 = dso_local local_unnamed_addr global i32 0, align 4
@r1 = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @t0(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @x seq_cst, align 4
  %0 = load atomic i32, ptr @y seq_cst, align 4
  store i32 %0, ptr @r0, align 4, !tbaa !9
  ret ptr null
}

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @t1(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @y seq_cst, align 4
  %0 = load atomic i32, ptr @x seq_cst, align 4
  store i32 %0, ptr @r1, align 4, !tbaa !9
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  %call = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @t0, ptr noundef null) #4
  %call1 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @t1, ptr noundef null) #4
  %0 = load i64, ptr %a, align 8, !tbaa !10
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %b, align 8, !tbaa !10
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %2 = load i32, ptr @r0, align 4, !tbaa !9
  %3 = load i32, ptr @r1, align 4, !tbaa !9
  %mul = shl nsw i32 %3, 1
  %add = add nsw i32 %mul, %2
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %add
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { mustprogress norecurse nounwind willreturn uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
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
!9 = !{!6, !6, i64 0}
!10 = !{!11, !11, i64 0}
!11 = !{!\"long\", !7, i64 0}
"

/-! ## The module, decided -/

#guard sbMod.funcs[2]!.name == "main"
#guard sbMod.spawns
-- At `-O1` the threads' parameter is `nofree readnone captures(none)`. Its `nofree` and `captures`
-- are judged across threads on the graph (`NoXViol`) and its `readnone` on the thread's own step,
-- each through the pointer's roots, which no thread's step drops while another thread may use
-- them (`HeapReg.unseenActs`): the first conjunct of `Module.SafeThreads` holds. The outcome claims below do not go through it.
#guard sbMod.noForeignLimits
-- The four shared accesses, all `seq_cst`: `@t0`'s store and load, `@t1`'s.
#guard atomicOrds sbMod == [.seqCst, .seqCst, .seqCst, .seqCst]

/-! ## The modes the binding gives these orderings (`AccMode.ofAtomic`, at the system scope) -/

/-- **A `seq_cst` access is SC** for the models. -/
theorem sb_sc_sc : ModeClass.sc (AccMode.ofAtomic (some ⟨.seqCst, .system⟩)) = true := by decide

/-- **A `monotonic` access is not** (the mutant `sb_rlx`'s). -/
theorem sb_rlx_not_sc : ModeClass.sc (AccMode.ofAtomic (some ⟨.monotonic, .system⟩)) = false := by
  decide

/-! ## The graph-level claim -/

section Graph

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-- **Store buffering with four SC accesses, under coherence-only**: `wx` before `ry` and `wy`
before `rx` in program order; the outcome in which `ry` reads before `wy` and `rx` before `wx`
(each reading the initialiser, `(0, 0)`) is a `psc` cycle `wx → ry → wy → rx → wx`. -/
theorem sb_not_both_fr {src : Sourceless}
    (hc : (Coh.cat RC11.rs20 : Cat Md X V O).cons src G) {wx ry wy rx : Eid}
    (hwx : G.has (Lab.md ModeClass.sc) wx) (hry : G.has (Lab.md ModeClass.sc) ry)
    (hwy : G.has (Lab.md ModeClass.sc) wy) (hrx : G.has (Lab.md ModeClass.sc) rx)
    (hpo₀ : G.po wx ry) (hpo₁ : G.po wy rx)
    (hfr₀ : G.fr ry wy ∨ G.frNone ry wy) (hfr₁ : G.fr rx wx ∨ G.frNone rx wx) : False := by
  have hac : Acyclic ((RC11.psc RC11.rs20 : RE Md X V O).den G) :=
    hc.2.2 (.acyclic _) (by simp [Coh.cat, RC11.cohAxs])
  have e₁ := psc_of_scb (rs := RC11.rs20) hwx hry (.inl (den_po ▸ hpo₀))
  have e₂ := psc_of_scb (rs := RC11.rs20) hry hwy (.inr (.inr (.inr (.inr hfr₀))))
  have e₃ := psc_of_scb (rs := RC11.rs20) hwy hrx (.inl (den_po ▸ hpo₁))
  have e₄ := psc_of_scb (rs := RC11.rs20) hrx hwx (.inr (.inr (.inr (.inr hfr₁))))
  exact hac wx (.tail (.tail (.tail (.single e₁) e₂) e₃) e₄)

/-- **The outcome `(0, 0)` of store buffering is forbidden under coherence-only**: with each store
coherence-last at its location, one of the reads reads the other thread's store. -/
theorem sb_sc_no_00 {src : Sourceless}
    (hG : G.Wf) (hc : (Coh.cat RC11.rs20 : Cat Md X V O).cons src G) {wx ry wy rx : Eid}
    (hwx : G.has (Lab.md ModeClass.sc) wx) (hry : G.has (Lab.md ModeClass.sc) ry)
    (hwy : G.has (Lab.md ModeClass.sc) wy) (hrx : G.has (Lab.md ModeClass.sc) rx)
    (hpo₀ : G.po wx ry) (hpo₁ : G.po wy rx)
    (hRy : G.isR ry) (hWy : G.isW wy) (hly : G.sameLoc ry wy) (hney : ry ≠ wy)
    (hRx : G.isR rx) (hWx : G.isW wx) (hlx : G.sameLoc rx wx) (hnex : rx ≠ wx)
    (hlasty : ∀ w', G.isW w' → G.sameLoc w' wy → w' = wy ∨ G.co w' wy)
    (hlastx : ∀ w', G.isW w' → G.sameLoc w' wx → w' = wx ∨ G.co w' wx) :
    G.rf ry = some wy ∨ G.rf rx = some wx := by
  refine Classical.byContradiction fun h => ?_
  rw [not_or] at h
  exact sb_not_both_fr hc hwx hry hwy hrx hpo₀ hpo₁
    (frAll_of_last hG hRy hWy hly hney hlasty h.1) (frAll_of_last hG hRx hWx hlx hnex hlastx h.2)

/-- **And under RC11.** -/
theorem sb_sc_no_00_rc11 {src : Sourceless}
    (hG : G.Wf) (hc : (RC11.cat RC11.rs20 : Cat Md X V O).cons src G) {wx ry wy rx : Eid}
    (hwx : G.has (Lab.md ModeClass.sc) wx) (hry : G.has (Lab.md ModeClass.sc) ry)
    (hwy : G.has (Lab.md ModeClass.sc) wy) (hrx : G.has (Lab.md ModeClass.sc) rx)
    (hpo₀ : G.po wx ry) (hpo₁ : G.po wy rx)
    (hRy : G.isR ry) (hWy : G.isW wy) (hly : G.sameLoc ry wy) (hney : ry ≠ wy)
    (hRx : G.isR rx) (hWx : G.isW wx) (hlx : G.sameLoc rx wx) (hnex : rx ≠ wx)
    (hlasty : ∀ w', G.isW w' → G.sameLoc w' wy → w' = wy ∨ G.co w' wy)
    (hlastx : ∀ w', G.isW w' → G.sameLoc w' wx → w' = wx ∨ G.co w' wx) :
    G.rf ry = some wy ∨ G.rf rx = some wx :=
  sb_sc_no_00 hG (Coh.of_rc11 hc) hwx hry hwy hrx hpo₀ hpo₁ hRy hWy hly hney hRx hWx hlx hnex
    hlasty hlastx

end Graph

end CaseStudies.F8.Sb
