import LLVM2Lean.IR.Concurrency.Registry

/-!
# Tests of the registry of live rooted activations (`LLVM2Lean/IR/Concurrency/Registry.lean`)

Two threads, `A` and `B` (thread ids as `Nat`), and small activations of `A` published into the
registry, as the thread steps will (docs: threads and GPU launches, "Activations across threads"):

* a `noalias` parameter of `A`'s call, against `B`'s access through a pointer based on it and
  through one that is not, both orders (`B` first, then `A` takes back `B`'s bits, `Reg.pull`);
* a `nofreeobj` parameter, against `B`'s free during the call and after it; a `nofree` parameter
  and the function-level `nofree`, against which `B`'s free is kept for the call's exit to judge
  (`Reg.noteFree`, `RegEntry.exitWhy`);
* the clocks (`VClock`) and an entry judged by `B`'s free before it (`RegEntry.enter`);
* a `captures(none)` root of `A`'s live call, used by `B`: dead for today's per-thread test
  (`rootsForbid` on `B`'s activations), live for the registry;
* the main theorems, instantiated on these registries.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Registry.Ops

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-- Thread `A`, which runs the calls. -/
abbrev tA : Nat := 0

/-- Thread `B`, which accesses and frees during them. -/
abbrev tB : Nat := 1

/-- The block of a global `@g`. -/
abbrev g : BlockId := 3

/-- A pointer to byte `0` of `@g` carrying the roots `tags`. -/
def at0 (tags : List Root) : Ptr := ⟨g, 0, tags⟩

/-! ## `noalias` across threads -/

/-- `A`'s activation of `f(ptr noalias %p)` (id `2`), `%p` pointing into `@g`, with the exact
`noalias` shadow `na` (`SemCfg.noaliasExact`). -/
def actF (na : List (Nat × NoAliasBits)) : Act :=
  { id := 2, params := [{ idx := 0, blk := g, noalias := true, na }] }

/-- `f` after its store of 4 bytes through `%p` at offset 0: modified, through the parameter. -/
def actFStored : Act := actF ((List.range 4).map fun y => (y, ⟨true, false, true⟩))

/-- A pointer based on `f`'s `%p` (one `B` got through memory). -/
def based : List Root := [.arg 2 0 .all]

/-- A pointer based on no parameter (`@g` itself). -/
def unbased : List Root := []

/-- The registry once `A` published `f` after its store. -/
def regF : Reg Nat := (∅ : Reg Nat).publish tA [actFStored]

-- `B` stores to `@g` through `@g` while `f` runs, after `f` stored through `%p`: UB (LangRef
-- `noalias`, "also applies to accesses from other threads").
#guard !(regF.foreignAccess tB g 0 [unbased] 4 true).toBool
-- `B` reads it through `@g`: UB as well (the byte is modified).
#guard !(regF.foreignAccess tB g 0 [unbased] 4 false).toBool
-- `B` stores through a pointer based on `%p`: defined.
#guard (regF.foreignAccess tB g 0 [based] 4 true).toBool
-- `B` stores to other bytes of `@g`: defined.
#guard (regF.foreignAccess tB g 8 [unbased] 4 true).toBool
-- The environment of `B` holding both pointers (both root sets): UB.
#guard !(regF.foreignAccess tB g 0 [based, unbased] 4 false).toBool
-- `A`'s own access is not the registry's to judge: its own activations do (`accessCheck`).
example : regF.foreignAccess tA g 0 [unbased] 4 true = .ok regF :=
  Reg.foreignAccess_own (Reg.publish_empty_own _ _) ..

/-- The registry once `A` published `f` before any access. -/
def regF0 : Reg Nat := (∅ : Reg Nat).publish tA [actF []]

/-- The registry after `B` read 4 bytes of `@g` through `@g` while `f` runs (its `viaO` bits), or
`regF0` if that were UB. -/
def regAfterB : Reg Nat :=
  match regF0.foreignAccess tB g 0 [unbased] 4 false with
  | .ok r => r
  | .error _ => regF0

-- `B`'s read before `f`'s store: defined by itself.
#guard (regF0.foreignAccess tB g 0 [unbased] 4 false).toBool
-- `A` takes back `B`'s bits; its store through `%p` then makes the pair UB.
#guard !(Act.accessAll g [based] 0 4 true true (regAfterB.pull tA [actF []])).toBool
-- Without them, today's per-thread judgement: `f`'s store is defined (the loss the registry closes).
#guard (Act.accessAll g [based] 0 4 true true [actF []]).toBool
-- Taking back right after publishing changes nothing (`Reg.pull_publish`).
example : regF.pull tA [actFStored] = [actFStored] := Reg.pull_publish _ _ (by decide)

/-- `f` without the exact check (`SemCfg.noaliasExact` off: no shadow is `noalias`). -/
def actFDefault : Act := { id := 2, params := [{ idx := 0, blk := g }] }

-- With the default configuration, `B`'s access changes nothing: the registry is inert on accesses.
example : ((∅ : Reg Nat).publish tA [actFDefault]).foreignAccess tB g 0 [unbased] 4 true =
    .ok ((∅ : Reg Nat).publish tA [actFDefault]) :=
  Reg.foreignAccess_quiet (by decide) ..

/-! ## Frees across threads: `nofreeobj`, parameter `nofree`, function `nofree` -/

/-- `A`'s activation of `h(ptr nofreeobj %p)` (id `4`), `%p` pointing into `@g`. -/
def actObj : Act := { id := 4, params := [{ idx := 0, blk := g, nofree := true, nofreeobj := true }] }

/-- `A`'s activation of `k(ptr nofree %p)` (id `6`), `%p` pointing into `@g`. -/
def actNofree : Act := { id := 6, params := [{ idx := 0, blk := g, nofree := true }] }

/-- `A`'s activation of a `nofree` function (id `8`), entered when 10 blocks existed. -/
def actFnNofree : Act := { id := 8, nofree := true, mark := 10 }

/-- The registry while `h` runs. -/
def regObj : Reg Nat := (∅ : Reg Nat).publish tA [actObj]

-- `B` frees `@g`'s block through `@g` while `h` runs: UB (`nofreeobj`, any pointer).
#guard regObj.foreignFree tB g [some (at0 unbased)]
-- After `h` returned (`A` published its activations without it): defined.
#guard !(regObj.publish tA []).foreignFree tB g [some (at0 unbased)]
-- After `A` ended: defined.
#guard !(regObj.dropThread tA).foreignFree tB g [some (at0 unbased)]
-- Another block: defined.
#guard !regObj.foreignFree tB 5 [some ⟨5, 0, []⟩]

/-- The registry while `k` runs. -/
def regNofree : Reg Nat := (∅ : Reg Nat).publish tA [actNofree]

/-- The frees kept on the first entry of `r`. -/
def pendOf (r : Reg Nat) : List (HbPend Nat) := (r.entries.head?.map (·.pend)).getD []

/-- What the exit of the first entry of `r` finds, at clock `C`, `n` environment steps that may
synchronise taken. -/
def exitOf (r : Reg Nat) (C : VClock Nat) (n : Nat) : Option RegErr :=
  r.entries.head?.bind (·.exitWhy C n)

-- `B` frees through a pointer based on `k`'s `%p` while `k` runs: not UB at once (LangRef `nofree`:
-- "frees of the pointer on other threads if the free happens-before the function return"); kept on
-- `k`'s entry for its return.
#guard !regNofree.foreignFree tB g [some (at0 [.arg 6 0 .all])]
#guard (pendOf (regNofree.noteFree Mem.since tB 3 g [some (at0 [.arg 6 0 .all])])).length == 1
-- Through a pointer not based on it: nothing kept ("still possible to free the underlying object
-- through a pointer that is not based on the argument").
#guard (pendOf (regNofree.noteFree Mem.since tB 3 g [some (at0 unbased)])).isEmpty
-- Through a pointer not known (the environment's): kept, demonic.
#guard (pendOf (regNofree.noteFree Mem.since tB 3 g [none])).length == 1
-- The return judges it: UB when its clock has seen `B`'s stamp `3` (the free happens before it),
-- defined when not, `unsupported` when an environment step that may synchronise followed the free
-- (it may order the free before the return, an edge the clocks do not see).
#guard (exitOf (regNofree.noteFree Mem.since tB 3 g [none]) [(tB, 3)] 0) matches some (.ub _)
#guard (exitOf (regNofree.noteFree Mem.since tB 3 g [none]) [(tB, 2)] 0).isNone
#guard (exitOf (regNofree.noteFree Mem.since tB 3 g [none]) [(tB, 2)] 1) matches
  some (.unsupported _)

-- A `nofree` function forbids its own thread's free of an older block (`Act.forbidsFree`); another
-- thread's is not UB at once, but kept for its exit if the block is older than the call.
#guard actFnNofree.forbidsFree Mem.since g none
#guard !((∅ : Reg Nat).publish tA [actFnNofree]).foreignFree tB g [none]
#guard (pendOf (((∅ : Reg Nat).publish tA [actFnNofree]).noteFree Mem.since tB 1 g [none])).length == 1
-- Its exit, having seen the free: `unsupported`, since whether the block "existed before the call"
-- in happens-before (not only in the run's order) is not known.
#guard (exitOf (((∅ : Reg Nat).publish tA [actFnNofree]).noteFree Mem.since tB 1 g [none])
  [(tB, 1)] 0) matches some (.unsupported _)
#guard (pendOf (((∅ : Reg Nat).publish tA [actFnNofree]).noteFree Mem.since tB 1 12 [none])).isEmpty

/-! ## Clocks, and an entry judged by an earlier free -/

-- A clock sees a stamp up to its count; a join sees what either saw; a tick moves one count on.
#guard VClock.sees [(tB, 3)] tB 3 && !VClock.sees [(tB, 3)] tB 4 && !VClock.sees [] tB 1
#guard (VClock.join [(tA, 2)] [(tB, 3), (tA, 1)]).get tA == 2
#guard (VClock.join [(tA, 2)] [(tB, 3), (tA, 1)]).get tB == 3
#guard (VClock.tick [(tA, 2)] tA).get tA == 3

/-- `B` freed `@g` at its stamp `4`, kept for later entries. -/
def freedG : List (HbFree Nat) := [⟨tB, 4, g, 0⟩]

-- `h(ptr nofreeobj %p)` entered by `A` on `@g` at a clock that has not seen the free: UB.
#guard (RegEntry.enter { thread := tA, act := actObj } [(tA, 1)] 0 0 [] freedG).2 matches [.ub _]
-- … with an environment step that may synchronise after the free (`Reg.envSyncs` `1`, the free's
-- `0`): it may order the free before the entry, `unsupported`.
#guard (RegEntry.enter { thread := tA, act := actObj } [(tA, 1)] 1 0 [] freedG).2 matches
  [.unsupported _]
-- … at a clock that has (the free happens before the entry): entered, stamped `1`.
#guard (RegEntry.enter { thread := tA, act := actObj } [(tA, 1), (tB, 4)] 0 0 [] freedG).2.isEmpty
#guard (RegEntry.enter { thread := tA, act := actObj } [(tA, 1), (tB, 4)] 0 0 [] freedG).1.entered
  == 1
-- A `nofree` function entered after an older block's unordered free keeps it for its exit, not
-- exact (whether the block existed before the call in happens-before is not known) …
#guard (RegEntry.enter { thread := tA, act := actFnNofree } [(tA, 1)] 0 0 [] freedG).2.isEmpty
#guard (RegEntry.enter { thread := tA, act := actFnNofree } [(tA, 1)] 0 0 [] freedG).1.pend.all
  fun p => !p.exact
-- … nor for a block made before the clocks started: LangRef gives a function's `nofree` no
-- consequence, so the exit's verdict is `unsupported` whatever the block's age.
#guard (RegEntry.enter { thread := tA, act := actFnNofree } [(tA, 1)] 0 (g + 1) [] freedG).1.pend.all
  fun p => !p.exact

/-- `B`'s write to `@g`'s first four bytes through a pointer not based on `f`'s `%p`, at its stamp
`4`, kept for later entries, an environment step that may synchronise not yet taken (`env` `0`). -/
def wroteG : List (HbAcc Nat) := [⟨tB, 4, g, 0, 4, true, 0⟩]

-- `f(ptr noalias %p)` entered after it, unordered: the write is folded into the shadow (the
-- activation's own later access through `%p` completes the breach) …
#guard (RegEntry.enter { thread := tA, act := actF [] } [(tA, 1)] 0 0 wroteG []).2.isEmpty
#guard (RegEntry.enter { thread := tA, act := actF [] } [(tA, 1)] 0 0 wroteG []).1.act != actF []
-- … but with an environment step that may synchronise after it (`envN` `1`), which may order it
-- before the entry, `unsupported` at once.
#guard (RegEntry.enter { thread := tA, act := actF [] } [(tA, 1)] 1 0 wroteG []).2 matches
  [.unsupported _]

-- An exit that finds an exact pend and an inexact one, both seen by its clock, is UB: the step's
-- verdict is the first UB (`RegErr.pick`).
#guard ({ thread := tA, act := actFnNofree, pend := [⟨tB, 1, 0, "inexact", false⟩,
    ⟨tB, 1, 0, "exact", true⟩] } : RegEntry Nat).exitWhy [(tB, 1)] 0 == some (.ub "exact")
#guard RegErr.pick [.unsupported "a", .ub "b", .unsupported "c"] == some (.ub "b")

/-! ## `captures(none)` during the call -/

/-- `B`'s pointer carrying the `captures(none)` root of `f`'s `%p` (id `2`). -/
def capRoot : List Root := [.arg 2 0 .none]

-- Today's per-thread test: `B` has no live activation `2`, so its access is judged as after the
-- call: UB, where the source has none (the call is live).
#guard (rootsForbid [] capRoot 0 4 false).isSome
-- The registry sees `f` live for `B`.
#guard regF.live tB [] 2
-- After `f` returned: not live, the access is UB as LangRef says.
#guard !(regF.publish tA []).live tB [] 2
-- `A`'s own view is its own activations, not its stale entry.
#guard !regF.live tA [] 2
#guard regF.live tA [actFStored] 2

/-! ## The main theorems, on a run with one thread -/

-- One thread that published its activations: the registry is inert for its accesses, frees and
-- liveness tests.
example : regObj.foreignFree tA g [none] = false := Reg.foreignFree_own (Reg.publish_empty_own _ _) ..
example : regF.live tA [actFStored] 2 = [actFStored].any (·.id == 2) :=
  Reg.live_own (Reg.publish_empty_own _ _) ..
-- Publishing does not change what the other thread sees, and dropping after publishing is
-- dropping.
example : (regF.publish tB [actObj]).foreignFree tB g [none] = regF.foreignFree tB g [none] :=
  Reg.foreignFree_publish ..
example : (regF.publish tB [actObj]).live tB [] 2 = regF.live tB [] 2 := Reg.live_publish ..
example : (regF.publish tA [actObj]).dropThread tA = regF.dropThread tA := Reg.dropThread_publish ..

end LLVM2Lean.Tests.IR.Concurrency.Registry.Ops
