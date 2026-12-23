import FVM.Libraries.GpuKit.Geometry

/-!
# The host's launch skeleton

A launch of a GPU kernel is a pool program (`Prog`; docs: pool, "Programs and pool
configurations") whose first thread, the start's thread `Tid.root`, is the **host**: it sets up the
launch and then runs one skeleton, whatever the language of the kernel:

1. **the barriers**: one barrier per group, each expecting the group's size, with the strictness
   and the exit order the language chooses, created group after group (`hostCreate`), so that,
   when the host has created nothing before, group `g`'s barrier is the host's `g`-th child
   (`Tid.child`); or, over a launch's geometry (`Geometry`), the barriers of every level, several
   per unit if the level asks, each with its level's strictness and exit order (`hostCreateN`,
   `Geometry.barPlan`). The arrivals of a phase at a strict barrier must agree on their key, and a
   thread that ends leaves its barriers for good (`exitDrop`): without exit order it counts as
   arrived from then on; with exit order its end is a fault while a thread has arrived in the
   phase, as is any arrival after it. Then the **rendezvous** a launch declares, after every
   barrier (`hostCreateAll`, `Geometry.rdvPlan`), which a thread quits at its end (`exitQuit`);
2. **the spawns in linear order**, one per thread of the grid (`hostSpawn`): thread `i` starts
   in the state the language makes for it, at the control the language gives it (its place, its
   bookkeeping and its first step);
3. **the joins in the same order**, of the root's children after its barriers and rendezvous
   (`hostJoin`), and the launch's success status once every thread has ended.

The skeleton is generic in the host's controls: the language passes the control each step goes
on at. What the language supplies is its setup (the launch's configuration and its check, the
initial memory, the arguments), its barriers' strictness and exit order, each thread's initial
state and control, and the threads' own step (docs: GPU kernel launches, "The host's skeleton").
-/

namespace FVM.GpuKit

open FVM.Concurrency

variable {σ μ C R : Type}

/-- **The host's creation of the next group's barrier**, while `bars`, the barriers created so
far, number fewer than `groups`: expecting `size` members, strict when `strict`, keeping exit order
when `exitOrd`, the host going on at `creating` with the barrier recorded; after the last group's,
at `spawning`.

The strictness is the language's choice, by what its barrier does when the threads of a group
wait at different dynamic instances of it (docs: pool, "The barrier object"):

* `true` for a barrier whose arrivals in one phase must name one instance: arrivals with
  different keys are the fault `BarFail.diverge`, and a pool that cannot move while some thread
  waits at the barrier is the fault `BarFail.stuck`;
* `false` for a barrier that counts arrivals whatever their keys, a pool stuck at it being a
  deadlock rather than a fault.

The exit order is the language's choice too, by what its barrier asks of a thread that ends
(`exitDrop`; docs: pool, "The barrier object"):

* `false` for a barrier that waits only for the group's threads that have not ended: a thread's
  end counts as its arrival at the phase the others wait at, unless it arrived in it, and at every
  later one, so it releases them once the rest have arrived;
* `true` for a barrier that every thread of the group must reach at each phase while none has
  ended: a thread's end while the phase has arrivals, or an arrival once a thread has
  ended, is the fault `BarFail.exit`. -/
def hostCreate (groups size : Nat) (strict exitOrd : Bool) (bars : List Tid)
    (creating : List Tid → C) (spawning : C) : Next σ μ C R :=
  if bars.length < groups then
    .block (.bar (.new size strict (fun b => creating (bars ++ [b])) exitOrd))
  else .cont spawning

/-- **The host's creation of the next barrier of the plan `plan`**, while `bars`, the barriers
created so far, number fewer than the plan's: the plan's entry at that position (`BarNew`: the
members it expects, strict or not, keeping exit order or not), the host going on at `creating` with
the barrier recorded; after the plan's last, at `spawning`. Over a launch's geometry the plan is
`Geometry.barPlan`, every level's barriers, unit by unit, so that, when the host has created nothing
before, entry `k` is the host's `k`-th child (`Geometry.bar`). -/
def hostCreateN (plan : List BarNew) (bars : List Tid) (creating : List Tid → C) (spawning : C) :
    Next σ μ C R :=
  match plan[bars.length]? with
  | some b => .block (.bar (.new b.size b.strict (fun t => creating (bars ++ [t])) b.exitOrd))
  | none => .cont spawning

/-- **The host's creation of the next object of its plans**, `ids` the objects created so far:
the barriers of `plan` first, as `hostCreateN`, then the rendezvous of `rplan` (`RdvNew`: strict or
not, keeping exit order or not), the host going on at `creating` with the object recorded; after
the last, at `spawning`. Over a launch's geometry the plans are `Geometry.barPlan` and
`Geometry.rdvPlan`, so that, when the host has created nothing before, entry `k` of the two is the
host's `k`-th child (`Geometry.bar`, `Geometry.rdv`). -/
def hostCreateAll (plan : List BarNew) (rplan : List RdvNew) (ids : List Tid)
    (creating : List Tid → C) (spawning : C) : Next σ μ C R :=
  match plan[ids.length]? with
  | some b => .block (.bar (.new b.size b.strict (fun t => creating (ids ++ [t])) b.exitOrd))
  | none =>
    match rplan[ids.length - plan.length]? with
    | some r => .block (.bar (.rdv (.new r.strict (fun t => creating (ids ++ [t])) r.exitOrd)))
    | none => .cont spawning

/-- **No rendezvous, the barriers alone**: with no rendezvous to create, `hostCreateAll` is
`hostCreateN`. -/
theorem hostCreateAll_nil (plan : List BarNew) (ids : List Tid) (creating : List Tid → C)
    (spawning : C) :
    (hostCreateAll plan [] ids creating spawning : Next σ μ C R) =
      hostCreateN plan ids creating spawning := by
  unfold hostCreateAll hostCreateN
  cases plan[ids.length]? <;> simp

/-- **One barrier per group is a plan**: `hostCreate` is `hostCreateN` of `groups` barriers
expecting `size` members each, with the strictness `strict` and the exit order `exitOrd`. -/
theorem hostCreate_eq_hostCreateN (groups size : Nat) (strict exitOrd : Bool) (bars : List Tid)
    (creating : List Tid → C) (spawning : C) :
    (hostCreate groups size strict exitOrd bars creating spawning : Next σ μ C R) =
      hostCreateN (List.replicate groups { size, strict, exitOrd }) bars creating spawning := by
  unfold hostCreate hostCreateN
  by_cases h : bars.length < groups
  · simp [h]
  · simp [h]

/-- **The host's spawn of thread `i` of `threads`**, in state `st` at control `child`, the host
going on at `next`; after the last thread, the joins (`joining n i`: join the root's `i`-th child
of `n`), of the host's children after its `nobjs` objects, its barriers and rendezvous
(`Geometry.nobjs` over a geometry). -/
def hostSpawn (threads nobjs i : Nat) (child : C) (st : σ) (next : C) (joining : Nat → Nat → C) :
    Next σ μ C R :=
  if i < threads then .spawn child st fun _ => next
  else .cont (joining (nobjs + threads) nobjs)

/-- **The host's join of the root's child `i` of `n`**, going on at `joining (i + 1)`; after the
last, the launch's status `ok`. The joined thread's result is not read. -/
def hostJoin (n i : Nat) (joining : Nat → C) (ok : R) : Next σ μ C R :=
  if i < n then .block (.join (Tid.root.child i) fun _ => joining (i + 1)) else .done ok

end FVM.GpuKit
