import LLVM2Lean.Tests.IR.Concurrency.Bind.XThread
import LLVM2Lean.Tests.IR.Sem.NorecurseThreads

/-!
# GlobalOpt's localization across threads on a run's graph

`c76` (`Tests/IR/Sem/NorecurseThreads.lean`): `main` and a thread it creates each run `@f`, which
stores its id to `@G` (`seq_cst`), waits for the other at a spin barrier, and loads `@G`. Over the
guessing heap the run's graph has `LocViol` (`IR/Concurrency/Bind/LocViol.lean`): each window of
`@f` is armed for `@G` by its store, and the other thread's store, in a window of `@f` too, happens
before the load (the barrier) and not before the window's own store. With the thread running a copy
`@g` of `@f` instead, no window of one function is on two threads, and the graph has none. On one
thread, an armed atomic load of mixed own stores is refused (`LocMixed`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.LocViolT

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
open LLVM2Lean.Tests.IR.Concurrency.Bind.Live (tsm tobs)
open LLVM2Lean.Tests.IR.Concurrency.Bind.XThread
open LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc)
open LLVM2Lean.Tests.IR.Sem.NorecurseThreads (twoThreads keptArg)

/-- How the run of `src` ends, and whether its graph has `LocViol` (decided with `hbWith`). -/
def locRun (src : String) : String × Bool :=
  let r := runSlim {} src
  let G := (llvmBinding tsm (llvmRaceRule RC11.rs20) tobs).graph r.2
  let rfs := rfPairs G
  (r.1, @decide (LocViol G fun a c => hbWith rfs a c = true) (decLocViol G fun _ _ => inferInstance))

/-- `c76` with the thread running `@g`, a copy of `@f`. -/
def twoFns : String :=
  (twoThreads.replace "call i32 @f(i32 2)" "call i32 @g(i32 2)") ++ "
define internal i32 @g(i32 %id) noinline norecurse {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}"

#guard (locRun twoThreads).2
#guard !(locRun twoFns).2

/-- Whether the run's graph has `LocViol`, `LocViolK`, and a kept mark (`keptOf`, `KeptBlk`). -/
def locRunK (src : String) : Bool × Bool × Bool :=
  let r := runSlim {} src
  let G := (llvmBinding tsm (llvmRaceRule RC11.rs20) tobs).graph r.2
  let rfs := rfPairs G
  let hb := fun a c => hbWith rfs a c = true
  (@decide (LocViol G hb) (decLocViol G fun _ _ => inferInstance),
    @decide (LocViolK G hb) (decLocViolK G fun _ _ => inferInstance),
    G.events.any fun e => (keptOf G e).isSome)

-- `@G` kept (`keptArg`, its address passed to `pthread_create`): the same pair of windows, but its
-- block has its kept mark, so the judgement's `LocViolK` does not hold. In `c76`, `@G` is not kept
-- (only `@arrive`, an `atomicrmw`'s address, is), and `LocViolK` holds.
#guard locRunK keptArg == (true, false, true)
#guard locRunK twoThreads == (true, true, true)

/-- One thread: `@f` stores `@G` whole, then its first byte, then loads it whole, all `seq_cst`. -/
def mixedOf (narrow : Bool) : String := s!"
@G = internal global i32 0
define internal i32 @f() noinline norecurse \{
entry:
  store atomic i32 258, ptr @G seq_cst, align 4
  {if narrow then "store atomic i8 3, ptr @G seq_cst, align 1" else "store atomic i32 3, ptr @G seq_cst, align 4"}
  %v = load atomic i32, ptr @G seq_cst, align 4
  ret i32 %v
}
define i32 @main() \{
  %r = call i32 @f()
  ret i32 %r
}"

/-- Whether the whole log of `src`'s run (every byte of every access, not `runSlim`'s first bytes)
has `LocViol`. -/
def locRunFull (src : String) : Bool :=
  match elaborateText src with
  | .error _ => false
  | .ok m =>
    let f := (m.funcs.findIdx? (·.name == "main")).getD 0
    match runExec (tprogG (H := GMem pickSC) {} m) (porc wsched) 4000
        (gThreadsInit pickSC (entrySetup m f []) m.spawns) with
    | .done evs _ =>
      let G := (llvmBinding tsm (llvmRaceRule RC11.rs20) tobs).graph evs.toList
      let rfs := rfPairs G
      @decide (LocViol G fun a c => hbWith rfs a c = true) (decLocViol G fun _ _ => inferInstance)
    | _ => false

-- An armed atomic load whose bytes come from two stores of its thread is refused (`LocMixed`); one
-- whose bytes come from one store is not.
#guard locRunFull (mixedOf true)
#guard !locRunFull (mixedOf false)

end LLVM2Lean.Tests.IR.Concurrency.Bind.LocViolT
