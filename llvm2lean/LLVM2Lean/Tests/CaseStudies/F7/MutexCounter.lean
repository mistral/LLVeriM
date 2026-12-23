import LLVM2Lean.Tests.CaseStudies.Kit.Threads.Threads

/-!
# `mutex_counter` (family F7), targets `mc_count` and `mc_racefree`: stated, link-blocked

`bench/cases/f7/ll/mutex_counter.O0nfl.ll` (`-O0 -fno-finite-loops`), card
`bench/cases/f7/mutex_counter.yaml`: `main` initialises `m2`, spawns two threads running `work`,
runs `work` itself, joins both, prints `counter` and `tries + busy`, and returns `0` when both are
`120`. `work` loops 40 times: `counter += 1` under `m`; then `tries += 1` if
`pthread_mutex_trylock(&m2)` succeeds, else `busy += 1` under `pthread_mutex_lock(&m2)`. Functions:
0 `@main`, 1 `@work`. Both module conditions hold at O0nfl (`mc_noForeignLimits`,
`mc_noProgressDuties`; at O0 the loop's `llvm.loop.mustprogress` fails the second).

**The statements.**
* `mc_count` (`McCount`): over the SC pool (the interpreter's semantics), every exit of the
  process, in every schedule, is `exit 0`. No judgement of the library states a functional outcome
  of a parsed threaded module; `Module.SafeThreads` is safety only. Excused: no program logic
  applies to `tprog` of a parsed module (below).
* `mc_racefree` (`McRaceFree`): at every redrawable choice function (`Pick.Redraw`), the
  consistent runs of the guessing heap's program are race-free (`ConsRF`, the chain's race step).
  Proved with named links (`mc_racefree`, through `SeqProof`, `McRealizes`, `McDrfSc`), as EndToEnd's `cj_consRF`.
* `Module.SafeThreads` itself is refuted as `create_join`'s is (`McUnsupportedRun`,
  `mc_not_safe`): the run at the redrawable `pickSCO` (`pickSCO_redraw`; at the zero oracles it
  runs as `pickSC`) ends `unsupported` at `main`'s `pthread_mutex_init` after
  139 memory events (the guessing heap cannot tell whether a mutex is initialised), before its
  `printf`.

**What relates `LLVM2Lean/Tests/IR/Concurrency/MutexN.lean` to this module, and what is missing.**
1. *The program.* MutexN proves `main_result`, `no_fault` and `race_free_graph` for `prog N`, a
   step program written by hand over `heapL` (`K`: `m0`…`m5`, `w0`…`w5`), not for `tprog` or
   `tprogG` of a parsed module. No simulation relates a parsed module's machine steps (`tstep`) to a
   step program: that is EndToEnd's `SeqProof` (the per-machine-step local triples, not every
   machine step's memory sites lawful yet, `IR/Spec/MemModel/Coverage.lean`) with `CjSim` for
   the threaded side.
2. *The lock.* MutexN locks with `mutexLockH` (MutexSpec: `FVM.SyncObjects.Mutex.lock` without its
   environment frame) on an `i32` block, owner codes `k + 1` chosen by the test, so the holder's
   token is a cell (`tok`). `pthread_mutex_lock` in the module (`ThreadLib`) writes the owner word
   of the caller's id (`Tid.enc`), which the pool chooses; MutexSpec then needs the error
   assertion to allow `ownerErr` (`LLVM2Lean/Tests/IR/Concurrency/Rmw.lean`) or ghost state for the token.
   The lock word sits inside the 40-byte `pthread_mutex_t` the module initialises (`@m`,
   `@m2` zero-initialised); no lemma places it.
3. *`trylock`.* MutexSpec has triples for lock and unlock only; `work`'s `m2` branch needs one for
   `pthread_mutex_trylock` (success takes the lock; failure, `EBUSY`, leaves the resource).
4. *Counting.* MutexN counts one increment per worker with half-marks and no ghost state; here each
   of three threads increments 40 times, plus `tries + busy`: the invariant needs per-thread
   contributions (a fractional counter per thread, summed under the lock) or ghost state, which
   the pool logic has not.
5. *The shape.* MutexN's workers spawn each other in a chain and `main` reads under the lock;
   here `main` spawns two and works itself, and reads after both joins without the lock.
6. *Output and the mutex.* A mutex call is `unsupported` over the guessing heap (its thread part
   cannot tell whether another thread initialised the object), and so is `printf`, so
   `SafeThreads` cannot hold; the SC pool runs it (`McCount` is over the SC pool).

**Runs** (`#guard`): the SC pool exits `0` under every schedule tried.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races CaseStudies.Kit.Threads

ll_def CaseStudies.F7.MutexCounter.mcMod "; ModuleID = 'll/mutex_counter.O0nflraw.ll'
source_filename = \"src/mutex_counter.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

%union.pthread_mutex_t = type { i64, [32 x i8] }

@m2 = internal global %union.pthread_mutex_t zeroinitializer, align 8
@.str = private unnamed_addr constant [7 x i8] c\"%d %d\\0A\\00\", align 1
@counter = internal global i32 0, align 4
@tries = internal global i32 0, align 4
@busy = internal global i32 0, align 4
@m = internal global { [40 x i8] } zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_mutex_init(ptr noundef @m2, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @work, ptr noundef null)
  %call2 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @work, ptr noundef null)
  %call3 = call ptr @work(ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call4 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call5 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %call6 = call i32 @pthread_mutex_destroy(ptr noundef @m2)
  %2 = load i32, ptr @counter, align 4
  %3 = load i32, ptr @tries, align 4
  %4 = load i32, ptr @busy, align 4
  %add = add nsw i32 %3, %4
  %call7 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %2, i32 noundef %add)
  %5 = load i32, ptr @counter, align 4
  %cmp = icmp eq i32 %5, 120
  br i1 %cmp, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %entry
  %6 = load i32, ptr @tries, align 4
  %7 = load i32, ptr @busy, align 4
  %add8 = add nsw i32 %6, %7
  %cmp9 = icmp eq i32 %add8, 120
  br label %land.end

land.end:                                         ; preds = %land.rhs, %entry
  %8 = phi i1 [ false, %entry ], [ %cmp9, %land.rhs ]
  %9 = zext i1 %8 to i64
  %cond = select i1 %8, i32 0, i32 1
  ret i32 %cond
}

declare i32 @pthread_mutex_init(ptr noundef, ptr noundef) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @work(ptr noundef %p) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 40
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call = call i32 @pthread_mutex_lock(ptr noundef @m)
  %0 = load i32, ptr @counter, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @counter, align 4
  %call1 = call i32 @pthread_mutex_unlock(ptr noundef @m)
  %call2 = call i32 @pthread_mutex_trylock(ptr noundef @m2)
  %cmp3 = icmp eq i32 %call2, 0
  br i1 %cmp3, label %if.then, label %if.else

if.then:                                          ; preds = %for.body
  %1 = load i32, ptr @tries, align 4
  %add4 = add nsw i32 %1, 1
  store i32 %add4, ptr @tries, align 4
  %call5 = call i32 @pthread_mutex_unlock(ptr noundef @m2)
  br label %if.end

if.else:                                          ; preds = %for.body
  %call6 = call i32 @pthread_mutex_lock(ptr noundef @m2)
  %2 = load i32, ptr @busy, align 4
  %add7 = add nsw i32 %2, 1
  store i32 %add7, ptr @busy, align 4
  %call8 = call i32 @pthread_mutex_unlock(ptr noundef @m2)
  br label %if.end

if.end:                                           ; preds = %if.else, %if.then
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond

for.end:                                          ; preds = %for.cond
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @pthread_mutex_destroy(ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_mutex_lock(ptr noundef) #1

declare i32 @pthread_mutex_unlock(ptr noundef) #1

declare i32 @pthread_mutex_trylock(ptr noundef) #1

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

namespace CaseStudies.F7.MutexCounter

#guard mcMod.funcs[0]!.name == "main"
#guard mcMod.spawns
#guard mcMod.noForeignLimits
#guard mcMod.noProgressDuties

theorem mc_noForeignLimits : mcMod.noForeignLimits = true := by decide
theorem mc_noProgressDuties : mcMod.noProgressDuties = true := by decide

-- The runs: the SC pool exits 0; the guessing heap at `pickSCO` (redrawable; at the zero oracles
-- it runs as `pickSC`) ends `unsupported` at `main`'s
-- `pthread_mutex_init`, its first call on the mutex: the guessing heap's thread part cannot tell
-- whether another thread initialised it (`instHeapRegGThread`, the registry of initialised
-- objects).
#guard (List.range 12).all fun s => scEnd mcMod 0 (rnd s) 20000 == "exit 0 by 0"
#guard scEnd mcMod 0 (fun _ => 0) 20000 == "exit 0 by 0"
#guard gEnd pickSCO mcMod 0 (fun _ => 0) 20000 ==
  "unsupported in 0: pthread_mutex_init: whether the object is initialised is not known on one \
  thread's part of the heap, which does not see the other threads' calls, 140 memory events"

/-- **`mc_count`** (blocked: no program logic for `tprog` of a parsed module): every exit, in
every schedule of the SC pool, is `exit 0` (`counter = tries + busy = 120`). -/
abbrev McCount : Prop := ExitsWithSC {} mcMod 0 [] (· = 0)

section Chain

open FVM.Memory FVM.Memory.MemModel

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type} {Blk Cell Info Γ : Type}
  {Op : Type → Type} {Err' : Type} [MemModel μ' Blk ByteLoc Cell Info Γ Op Err']
  (p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode))
  (k₀' : Cfg σ' μ' E' C' R') (obs' : E' → Option O) (src : Sourceless)
  (RF : List (Ev Event BAcc) → Prop)

/-- **`mc_racefree`**: at every redrawable choice function (`Pick.Redraw`, the ones the threaded
judgement ranges over), every consistent run of the guessing heap's program satisfies `RF`
(race-free and SC, as `DrfSc` gives it). -/
abbrev McRaceFree : Prop :=
  ∀ pick : Pick, Pick.Redraw pick →
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} mcMod) (gThreadsInit pick (entrySetup mcMod 0 []) mcMod.spawns) RF

/-- EndToEnd's `CjRealizes`, over this module. -/
abbrev McRealizes (pick : Pick) : Prop := Realizes mcMod 0 [] sm race obs p k₀' obs' src pick
/-- EndToEnd's `CjDrfSc`, over this module. -/
abbrev McDrfSc (pick : Pick) : Prop := DrfSc mcMod 0 [] sm race obs src RF pick
/-- EndToEnd's `CjSimUnsupported`, over this module. -/
abbrev McSimUnsupported (pick : Pick) : Prop :=
  SimUnsupported mcMod 0 [] sm race obs p k₀' RF pick
/-- The run that refutes `SafeThreads` (named hypothesis, `#guard` above). -/
abbrev McUnsupportedRun (pick : Pick) : Prop := UnsupportedRun mcMod 0 [] sm race obs pick

variable {sm race obs p k₀' obs' src RF}

/-- **`mc_racefree` through the chain's race step**, the links named (`SeqProof`, `McRealizes`,
`McDrfSc`). -/
theorem mc_racefree (hp : SeqProof p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → McRealizes sm race obs p k₀' obs' src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → McDrfSc sm race obs src RF pick) :
    McRaceFree sm race obs RF :=
  fun pick hpk => consRF_of_links hp pick (hreal pick hpk) (hdrf pick hpk)

/-- **`SafeThreads` is refuted** by a run LLVM's whole-run judgement accepts that ends
`unsupported`, at a redrawable `pick` (`Pick.Redraw`, the ones the claim ranges over), such as
`pickSCO` (`#guard` above). -/
theorem mc_not_safe {pick : Pick} (hpk : Pick.Redraw pick) (h : McUnsupportedRun sm race obs pick)
    {T : AATable} : ¬ mcMod.SafeThreads T sm race obs {} 0 [] :=
  not_safeThreads_of_unsupportedRun hpk h

/-- **The chain's links are inconsistent with that run** (as `create_join`'s). -/
theorem mc_links_refuted (hp : SeqProof p k₀') {pick : Pick}
    (hreal : McRealizes sm race obs p k₀' obs' src pick) (hdrf : McDrfSc sm race obs src RF pick)
    (hsimU : McSimUnsupported sm race obs p k₀' RF pick)
    (hrun : McUnsupportedRun sm race obs pick) : False :=
  links_refuted hp hreal hdrf hsimU hrun

end Chain

end CaseStudies.F7.MutexCounter
