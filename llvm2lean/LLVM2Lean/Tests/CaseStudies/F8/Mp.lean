import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Litmus
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Atomics

/-!
# F8 `mp_ra`: message passing with a release/acquire flag; `(1, 0)` is forbidden (`mp_ra_no_10`)

```c
int data, flag; int r0, r1;
void *t0(void *a) { __atomic_store_n(&data, 1, RLX); __atomic_store_n(&flag, 1, REL); return 0; }
void *t1(void *a) { r0 = __atomic_load_n(&flag, ACQ); r1 = __atomic_load_n(&data, RLX); return 0; }
int main(void) { /* create t0, t1; join both */ return r0 + 2 * r1; }   /* 0, 2 or 3; never 1 */
```

`bench/cases/f8/ll/mp_ra.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f8/mp_ra.yaml`. Functions: 0 `@t0`, 1 `@t1`, 2 `@main`.

**The claim, on graphs** (`mp_ra_no_10`): in every well-formed graph that coherence-only over
`rs20` accepts (the base model of LLVM's default), if the acquire load of the flag reads the release
store of the flag, the data load reads the data store (the data store coherence-last at its
location): the outcome `(1, 0)` is forbidden, through `RC11.hb_of_mp` and `Coh.sees_of_hb`. RC11
forbids it too (`mp_ra_no_10_rc11`). All accesses are atomic and of one extent, so the race rule's
model is the base model (`llvmPoison_wcons_iff`) [inferred].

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

**The mutant** `mp_rlx` (the flag relaxed): the hypotheses `hrel` and `hacq` fail for its modes
(`mp_rlx_flag_modes`), and `(1, 0)` becomes allowed (card `mp_rlx`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races Graph RE
open CaseStudies.Kit.Atomics (frAll_of_last atomicOrds)

namespace CaseStudies.F8.Mp

ll_def mpMod "; ModuleID = 'src/mp_ra.c'
source_filename = \"src/mp_ra.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@data = dso_local local_unnamed_addr global i32 0, align 4
@flag = dso_local local_unnamed_addr global i32 0, align 4
@r0 = dso_local local_unnamed_addr global i32 0, align 4
@r1 = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @t0(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @data monotonic, align 4
  store atomic i32 1, ptr @flag release, align 4
  ret ptr null
}

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @t1(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic i32, ptr @flag acquire, align 4
  store i32 %0, ptr @r0, align 4, !tbaa !9
  %1 = load atomic i32, ptr @data monotonic, align 4
  store i32 %1, ptr @r1, align 4, !tbaa !9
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

#guard mpMod.funcs[2]!.name == "main"
#guard mpMod.spawns
-- At `-O1` the threads' parameter is `nofree readnone captures(none)`. Its `nofree` and `captures`
-- are judged across threads on the graph (`NoXViol`) and its `readnone` on the thread's own step,
-- each through the pointer's roots, which no thread's step drops while another thread may use
-- them (`HeapReg.unseenActs`): the first conjunct of `Module.SafeThreads` holds. The outcome claims below do not go through it.
#guard mpMod.noForeignLimits
-- The data store (monotonic), the flag store (release), the flag load (acquire), the data load.
#guard atomicOrds mpMod == [.monotonic, .release, .acquire, .monotonic]

/-! ## The modes the binding gives these orderings (`AccMode.ofAtomic`, at the system scope) -/

/-- **The flag's modes**: the store is atomic and releases, the load atomic and acquires. -/
theorem mp_ra_flag_modes :
    ModeClass.atomic (AccMode.ofAtomic (some ⟨.release, .system⟩)) = true ∧
      ModeClass.rel (AccMode.ofAtomic (some ⟨.release, .system⟩)) = true ∧
      ModeClass.atomic (AccMode.ofAtomic (some ⟨.acquire, .system⟩)) = true ∧
      ModeClass.acq (AccMode.ofAtomic (some ⟨.acquire, .system⟩)) = true := by decide

/-- **The mutant `mp_rlx`'s flag** neither releases nor acquires. -/
theorem mp_rlx_flag_modes :
    ModeClass.rel (AccMode.ofAtomic (some ⟨.monotonic, .system⟩)) = false ∧
      ModeClass.acq (AccMode.ofAtomic (some ⟨.monotonic, .system⟩)) = false := by decide

/-! ## The graph-level claim -/

section Graph

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-! ## Message passing -/

/-- **Message passing, release/acquire, under coherence-only**: a write `wD` before a release
write `wF` in program order, `wF` read by an acquire atomic read `rF`, and a read `rD` after `rF`
at `wD`'s location: `rD` sees `wD` (reads it or a write coherence-after it). -/
theorem mp_sees {src : Sourceless} (hG : G.Wf) (hc : (Coh.cat RC11.rs20 : Cat Md X V O).cons src G)
    {wD wF rF rD : Eid} {lw lr : Lab Md X V O}
    (hpo₁ : G.po wD wF) (hpo₂ : G.po rF rD)
    (hlw : G.lab wF = some lw) (hW : (lw.isW && lw.md ModeClass.atomic) = true)
    (hrel : lw.md ModeClass.rel = true)
    (hlr : G.lab rF = some lr) (hR : (lr.isR && lr.md ModeClass.atomic) = true)
    (hacq : lr.md ModeClass.acq = true) (hap : lw.apart lr = false)
    (hrf : G.rf rF = some wF)
    (hrd : G.isR rD) (hwd : G.isW wD) (hl : G.sameLoc rD wD) : G.Sees rD wD :=
  Coh.sees_of_hb hG hc
    (RC11.hb_of_mp hpo₁ (RC11.sw_of_rf (RC11.rs20_refl hlw hW) hlw hrel hlr hR hacq hrf hap) hpo₂)
    hrd hwd hl

/-- **The outcome `(1, 0)` of message passing is forbidden under coherence-only**: when the data
write `wD` is coherence-last at its location (the only other write is the initialiser), a data
read after an acquire read of the release flag write reads `wD` itself. -/
theorem mp_ra_no_10 {src : Sourceless}
    (hG : G.Wf) (hc : (Coh.cat RC11.rs20 : Cat Md X V O).cons src G)
    {wD wF rF rD : Eid} {lw lr : Lab Md X V O}
    (hpo₁ : G.po wD wF) (hpo₂ : G.po rF rD)
    (hlw : G.lab wF = some lw) (hW : (lw.isW && lw.md ModeClass.atomic) = true)
    (hrel : lw.md ModeClass.rel = true)
    (hlr : G.lab rF = some lr) (hR : (lr.isR && lr.md ModeClass.atomic) = true)
    (hacq : lr.md ModeClass.acq = true) (hap : lw.apart lr = false)
    (hrf : G.rf rF = some wF)
    (hrd : G.isR rD) (hwd : G.isW wD) (hl : G.sameLoc rD wD)
    (hlast : ∀ w', G.isW w' → G.sameLoc w' wD → w' = wD ∨ G.co w' wD) :
    G.rf rD = some wD := by
  obtain ⟨w', hrf', hw'⟩ :=
    mp_sees hG hc hpo₁ hpo₂ hlw hW hrel hlr hR hacq hap hrf hrd hwd hl
  rcases hw' with rfl | hco
  · exact hrf'
  · obtain ⟨-, hW', hl'⟩ := hG.rf_dom rD w' hrf'
    rcases hlast w' hW' (sameLoc_trans (sameLoc_symm hl') hl) with rfl | hco'
    · exact absurd hco (hG.co_irrefl _)
    · exact absurd (hG.co_trans _ _ _ hco hco') (hG.co_irrefl _)

/-- **And under RC11**, which is coherence-only and more (`Coh.of_rc11`). -/
theorem mp_ra_no_10_rc11 {src : Sourceless}
    (hG : G.Wf) (hc : (RC11.cat RC11.rs20 : Cat Md X V O).cons src G)
    {wD wF rF rD : Eid} {lw lr : Lab Md X V O}
    (hpo₁ : G.po wD wF) (hpo₂ : G.po rF rD)
    (hlw : G.lab wF = some lw) (hW : (lw.isW && lw.md ModeClass.atomic) = true)
    (hrel : lw.md ModeClass.rel = true)
    (hlr : G.lab rF = some lr) (hR : (lr.isR && lr.md ModeClass.atomic) = true)
    (hacq : lr.md ModeClass.acq = true) (hap : lw.apart lr = false)
    (hrf : G.rf rF = some wF)
    (hrd : G.isR rD) (hwd : G.isW wD) (hl : G.sameLoc rD wD)
    (hlast : ∀ w', G.isW w' → G.sameLoc w' wD → w' = wD ∨ G.co w' wD) :
    G.rf rD = some wD :=
  mp_ra_no_10 hG (Coh.of_rc11 hc) hpo₁ hpo₂ hlw hW hrel hlr hR hacq hap hrf hrd hwd hl hlast

end Graph

end CaseStudies.F8.Mp
