import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Litmus
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Atomics
import FVM.Libraries.Concurrency.Model.Check

/-!
# F8 `lb_rlx`: load buffering, relaxed (`lb_rlx_11_allowed_default`, `lb_rlx_11_forbidden_rc11`)

```c
int x, y; int r0, r1;
void *t0(void *a) { r0 = __atomic_load_n(&x, RLX); __atomic_store_n(&y, 1, RLX); return 0; }
void *t1(void *a) { r1 = __atomic_load_n(&y, RLX); __atomic_store_n(&x, 1, RLX); return 0; }
int main(void) { /* create t0, t1; join both */ return r0 + 2 * r1; }   /* 3 allowed by LangRef */
```

`bench/cases/f8/ll/lb_rlx.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f8/lb_rlx.yaml`. Functions: 0 `@t0`, 1 `@t1`, 2 `@main`.

**What is proved.** RC11 (the default's RC11 variant) forbids the outcome `(1, 1)`: each load
reading the other thread's later store is a `po ∪ rf` cycle (`lb_rlx_11_forbidden_rc11`, P2). The
mutant `lb_sc` (SC accesses) breaks the probe's claim: coherence-only forbids its `(1, 1)` through a
happens-before cycle of release/acquire synchronisation (`lb_sc_11_forbidden_coh`).
Coherence-only, the default's model, *accepts* the relaxed outcome (`lb_rlx_11_allowed_default`): a
concrete graph with the litmus events, at the modes the binding gives `monotonic` accesses, is
consistent, decided by FVM's checker (`cons_of_check`, `FVM/Libraries/Concurrency/Model/Check.lean`,
as `FVM/Tests/Memory/WeakModels/Coh.lean`'s `GLB_coh` decides the litmus graph).

**What is not.** The allowed outcome is a claim on a graph, not on the module's runs: at the byte
binding a test decides the same shape on a hand-written `i8` log (`LLVM2Lean/Tests/IR/Concurrency/
Bind/CohDefault.lean`, `lb_default`), and on the module the claim also needs a run of the guessing
heap that reaches the log (as `CohDefault.lean`'s `ta_reportsTU` does, with its evaluation checked
by `#guard`) and an outcome judgement.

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
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races Graph RE
open CaseStudies.Kit.Atomics (frAll_of_last atomicOrds)

namespace CaseStudies.F8.Lb

ll_def lbMod "; ModuleID = 'src/lb_rlx.c'
source_filename = \"src/lb_rlx.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@x = dso_local local_unnamed_addr global i32 0, align 4
@r0 = dso_local local_unnamed_addr global i32 0, align 4
@y = dso_local local_unnamed_addr global i32 0, align 4
@r1 = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress norecurse nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable
define dso_local noalias noundef ptr @t0(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic i32, ptr @x monotonic, align 4
  store i32 %0, ptr @r0, align 4, !tbaa !9
  store atomic i32 1, ptr @y monotonic, align 4
  ret ptr null
}

; Function Attrs: mustprogress norecurse nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable
define dso_local noalias noundef ptr @t1(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic i32, ptr @y monotonic, align 4
  store i32 %0, ptr @r1, align 4, !tbaa !9
  store atomic i32 1, ptr @x monotonic, align 4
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

attributes #0 = { mustprogress norecurse nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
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

#guard lbMod.funcs[2]!.name == "main"
#guard lbMod.spawns
-- At `-O1` the threads' parameter is `nofree readnone captures(none)`. Its `nofree` and `captures`
-- are judged across threads on the graph (`NoXViol`) and its `readnone` on the thread's own step,
-- each through the pointer's roots, which no thread's step drops while another thread may use
-- them (`HeapReg.unseenActs`): the first conjunct of `Module.SafeThreads` holds. The outcome claims below do not go through it.
#guard lbMod.noForeignLimits
-- The four shared accesses, all `monotonic`.
#guard atomicOrds lbMod == [.monotonic, .monotonic, .monotonic, .monotonic]

/-! ## The modes the binding gives these orderings (`AccMode.ofAtomic`, at the system scope) -/

/-- **A `monotonic` access is atomic and does not synchronise.** -/
theorem lb_rlx_modes :
    ModeClass.atomic (AccMode.ofAtomic (some ⟨.monotonic, .system⟩)) = true ∧
      ModeClass.rel (AccMode.ofAtomic (some ⟨.monotonic, .system⟩)) = false ∧
      ModeClass.acq (AccMode.ofAtomic (some ⟨.monotonic, .system⟩)) = false := by decide

/-- **The mutant `lb_sc`'s accesses release (stores) and acquire (loads).** -/
theorem lb_sc_modes :
    ModeClass.rel (AccMode.ofAtomic (some ⟨.seqCst, .system⟩)) = true ∧
      ModeClass.acq (AccMode.ofAtomic (some ⟨.seqCst, .system⟩)) = true := by decide

/-! ## The graph-level claim -/

section Graph

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-! ## Load buffering -/

/-- **Load buffering's outcome `(1, 1)` is forbidden under RC11**: `rx` before `wy` and `ry` before
`wx` in program order, `ry` reading `wy` and `rx` reading `wx`, is a `po ∪ rf` cycle, which RC11's
no-thin-air axiom forbids (`Coh.rc11_iff`). Coherence-only has no such axiom. -/
theorem lb_rlx_11_forbidden_rc11 {src : Sourceless} {rx wy ry wx : Eid}
    (hpo₀ : G.po rx wy) (hpo₁ : G.po ry wx) (hrf₀ : G.rf ry = some wy) (hrf₁ : G.rf rx = some wx) :
    ¬ (RC11.cat RC11.rs20 : Cat Md X V O).cons src G := fun hc => by
  have hac := (Coh.rc11_iff.mp hc).2
  have e₁ : ((union po rf : RE Md X V O).den G) rx wy := .inl (den_po ▸ hpo₀)
  have e₂ : ((union po rf : RE Md X V O).den G) wy ry := .inr hrf₀
  have e₃ : ((union po rf : RE Md X V O).den G) ry wx := .inl (den_po ▸ hpo₁)
  have e₄ : ((union po rf : RE Md X V O).den G) wx rx := .inr hrf₁
  exact hac rx (.tail (.tail (.tail (.single e₁) e₂) e₃) e₄)

/-- **The mutant's outcome `(1, 1)` is forbidden under coherence-only** (`lb_sc`: SC accesses,
which release and acquire): each read reads a releasing write and synchronises with it, so
`rx →po wy →sw ry →po wx →sw rx` is a happens-before cycle, which coherence (`irrefl (hb ; eco?)`)
forbids. The relaxed program's outcome needs no synchronisation; this is where its mutant breaks
the claim that the default allows it. -/
theorem lb_sc_11_forbidden_coh {src : Sourceless} {rx wy ry wx : Eid}
    {lwy lry lwx lrx : Lab Md X V O}
    (hpo₀ : G.po rx wy) (hpo₁ : G.po ry wx)
    (hlwy : G.lab wy = some lwy) (hWy : (lwy.isW && lwy.md ModeClass.atomic) = true)
    (hrely : lwy.md ModeClass.rel = true)
    (hlry : G.lab ry = some lry) (hRy : (lry.isR && lry.md ModeClass.atomic) = true)
    (hacqy : lry.md ModeClass.acq = true) (hapy : lwy.apart lry = false) (hrfy : G.rf ry = some wy)
    (hlwx : G.lab wx = some lwx) (hWx : (lwx.isW && lwx.md ModeClass.atomic) = true)
    (hrelx : lwx.md ModeClass.rel = true)
    (hlrx : G.lab rx = some lrx) (hRx : (lrx.isR && lrx.md ModeClass.atomic) = true)
    (hacqx : lrx.md ModeClass.acq = true) (hapx : lwx.apart lrx = false) (hrfx : G.rf rx = some wx) :
    ¬ (Coh.cat RC11.rs20 : Cat Md X V O).cons src G := fun hc => by
  have hsy := RC11.sw_of_rf (RC11.rs20_refl hlwy hWy) hlwy hrely hlry hRy hacqy hrfy hapy
  have hsx := RC11.sw_of_rf (RC11.rs20_refl hlwx hWx) hlwx hrelx hlrx hRx hacqx hrfx hapx
  have hhb : (RC11.hb RC11.rs20 : RE Md X V O).den G rx rx :=
    .tail (.tail (.tail (.single (.inl (den_po ▸ hpo₀))) (.inr hsy)) (.inl (den_po ▸ hpo₁)))
      (.inr hsx)
  exact Coh.irrefl_hb_eco hc rx ⟨rx, hhb, .inl (den_id.mpr ⟨rfl, mem_of_lab hlrx⟩)⟩

end Graph

/-! ## The relaxed outcome, allowed -/

section Allowed

open FVM.Concurrency.Check (mkG wfB_iff cons_of_check)

/-- The mode the binding gives a `monotonic` access at the system scope (`lb_rlx_modes`). -/
abbrev rlxM : AccMode := AccMode.ofAtomic (some ⟨.monotonic, .system⟩)

/-- The litmus graph of `lb_rlx` with the outcome `(1, 1)`, locations `x = 0`, `y = 1`: thread `0`
(`main`) writes their initial `0`s and creates threads `1` (`@t0`) and `2` (`@t1`); each thread reads
the other's store. -/
def lbThr : List (List (Lab AccMode Nat Nat Empty)) :=
  [[.wr .na 0 0, .wr .na 1 0, .spawn 1, .spawn 2],
   [.rd rlxM 0 1, .wr rlxM 1 1],
   [.rd rlxM 1 1, .wr rlxM 0 1]]

/-- Each read reads the other thread's store. -/
def lbRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)]

/-- Each initial write is coherence-before the thread's store at its location. -/
def lbCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **Load buffering's outcome `(1, 1)` is allowed under coherence-only** (the default's model):
a well-formed graph with the litmus events at the modes the binding gives `monotonic` accesses,
each load before its thread's store in program order and reading the other thread's store, is
consistent, for either reading of a sourceless read. The converse of `lb_rlx_11_forbidden_rc11`'s
hypotheses: the outcome RC11 forbids, coherence-only accepts. Decided by FVM's checker
(`cons_of_check`, `FVM/Libraries/Concurrency/Model/Check.lean`). -/
theorem lb_rlx_11_allowed_default (src : Sourceless) :
    ∃ (G : Graph AccMode Nat Nat Empty) (rx wy ry wx : Eid),
      G.Wf ∧ G.lab rx = some (.rd rlxM 0 1) ∧ G.lab wy = some (.wr rlxM 1 1) ∧
      G.lab ry = some (.rd rlxM 1 1) ∧ G.lab wx = some (.wr rlxM 0 1) ∧
      G.po rx wy ∧ G.po ry wx ∧ G.rf ry = some wy ∧ G.rf rx = some wx ∧
      (Coh.cat RC11.rs20 : Cat AccMode Nat Nat Empty).cons src G := by
  refine ⟨mkG lbThr lbRf lbCo, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, wfB_iff.mp (by decide +kernel),
    rfl, rfl, rfl, rfl,
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)),
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)),
    by decide, by decide, ?_⟩
  cases src
  · exact cons_of_check (by decide +kernel) (by decide +kernel)
  · exact cons_of_check (by decide +kernel) (by decide +kernel)

end Allowed

end CaseStudies.F8.Lb
