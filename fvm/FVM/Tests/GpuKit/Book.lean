import FVM.Libraries.GpuKit.Book
import FVM.Libraries.GpuKit.Host

/-!
# Tests of `FVM.Libraries.GpuKit.Book` and `FVM.Libraries.GpuKit.Host`

The iteration counts under edges and entries, the key's unique reading, a thread's end (a drop
from each of its barriers), and the host's skeleton's requests: its barriers are strict and keep the
exit order the language gives, or follow a plan. Without exit order, a thread's end completes the
phase another thread of its group waits at; with it, the end is a fault. Likewise at the host's
rendezvous: without exit order, a thread's end quits it and completes the meeting another member
waits at; with it, the quit is a fault while that arrival pends.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.Book

open FVM.Concurrency

/-- A bookkeeping with two iterations of the loop of header `3` at depth `1`. -/
def g : BarBook := ((({} : BarBook).edge 1 3 false).edge 1 3 true).edge 1 3 true

#guard g.iter 1 3 == 2 && g.iter 2 3 == 0 && (g.enter 1).iter 1 3 == 0 && (g.enter 2).iter 1 3 == 2
#guard g.pass.passed && !g.pass.unpass.passed
#guard flatKey [[0, 1], [2]] == [2, 0, 1, 1, 2] && flatKey [[0], [1, 2]] != flatKey [[0, 1], [2]]

example (a b : List (List Nat)) (h : flatKey a = flatKey b) : a = b := flatKey_inj h

-- A thread's end: a drop of the kind given from its one barrier, then on; with no barrier, on at
-- once; with two, the first's drop, then the rest of the end without it.
#guard match (exitDrop { bars := [[5]] } .unsync (fun _ => 0) 7 : Next Unit Unit Nat Nat) with
  | .block (.bar (.drop [5] .unsync 7)) => true
  | _ => false
#guard match (exitDrop {} .sync (fun _ => 0) 7 : Next Unit Unit Nat Nat) with
  | .cont 7 => true
  | _ => false
#guard match (exitDrop { bars := [[5], [6]] } .sync (fun b => b.bars.length) 7 :
    Next Unit Unit Nat Nat) with
  | .block (.bar (.drop [5] .sync 1)) => true
  | _ => false
-- A thread's end at its rendezvous: a quit from each, then on to the rest of the end.
#guard match (exitQuit { rdvs := [[3]] } .unsync (fun _ => 0) 7 : Next Unit Unit Nat Nat) with
  | .block (.bar (.rdv (.quit [3] .unsync 7))) => true
  | _ => false
#guard match (exitQuit {} .sync (fun _ => 0) 7 : Next Unit Unit Nat Nat) with
  | .cont 7 => true
  | _ => false
#guard match (exitQuit { rdvs := [[3], [4]], bars := [[5]] } .sync (fun b => b.rdvs.length) 7 :
    Next Unit Unit Nat Nat) with
  | .block (.bar (.rdv (.quit [3] .sync 1))) => true
  | _ => false
-- Two barriers made, then the rendezvous of the plan, then the spawns.
#guard match (hostCreateAll
    [{ size := 8, strict := true, exitOrd := false },
      { size := 4, strict := true, exitOrd := false }]
    [{ strict := true, exitOrd := true }] [[0], [1]] (fun bs => bs.length) 7 :
    Next Unit Unit Nat Nat) with
  | .block (.bar (.rdv (.new true f true))) => f [2] == 3
  | _ => false
#guard match (hostCreateAll [{ size := 8, strict := true, exitOrd := false }]
    [{ strict := true, exitOrd := false }] [[0], [1]] (fun bs => bs.length) 7 :
    Next Unit Unit Nat Nat) with
  | .cont 7 => true
  | _ => false
-- A plan of two barriers, one made: the host makes the second as the plan says, then spawns.
#guard match (hostCreateN
    [{ size := 8, strict := false, exitOrd := false },
      { size := 4, strict := true, exitOrd := true }]
    [.root] (fun bs => bs.length) 7 : Next Unit Unit Nat Nat) with
  | .block (.bar (.new 4 true k true)) => k .root == 2
  | _ => false
#guard match (hostCreateN [{ size := 8, strict := true, exitOrd := false }] [.root]
    (fun bs => bs.length) 7 : Next Unit Unit Nat Nat) with
  | .cont 7 => true
  | _ => false
-- Two groups, one barrier made: the host makes the second, with the strictness and the exit order
-- it is given, then spawns.
#guard match
    (hostCreate 2 4 true false [.root] (fun bs => bs.length) 7 : Next Unit Unit Nat Nat) with
  | .block (.bar (.new 4 true k false)) => k .root == 2
  | _ => false
#guard match
    (hostCreate 2 4 true true [.root] (fun bs => bs.length) 7 : Next Unit Unit Nat Nat) with
  | .block (.bar (.new 4 true k true)) => k .root == 2
  | _ => false
#guard match
    (hostCreate 2 4 false false [.root] (fun bs => bs.length) 7 : Next Unit Unit Nat Nat) with
  | .block (.bar (.new 4 false k false)) => k .root == 2
  | _ => false
#guard match
    (hostCreate 2 4 true false [.root, .root] (fun bs => bs.length) 7 : Next Unit Unit Nat Nat) with
  | .cont 7 => true
  | _ => false

/-- The barrier the pool creates for a request of the host, with the id `[0]`, as `Cfg.create`
makes it from the request's count, strictness and exit order. -/
def barOf : Next Unit Unit Nat Nat → Option Bar
  | .block (.bar (.new n s _ eo)) => some (Bar.mk' [0] n s eo)
  | _ => none

/-- At the host's barrier for a group of two that keeps exit order when `eo`, thread `[1]` arrives,
then thread `[2]` drops, as a thread's end asks (`exitDrop`). -/
def arriveThenEnd (eo : Bool) : Option (Except BarFail Bar) :=
  (barOf (hostCreate 1 2 true eo [] (fun bs => bs.length) 7)).map fun o =>
    (o.arrive [1] { key := [7] }).bind (·.drop [2])

-- Without exit order, the end completes phase `0`, which lets thread `[1]` leave it; with it, the
-- end is a fault.
#guard match arriveThenEnd false with
  | some (.ok o) => o.phase == 1
  | _ => false
#guard match arriveThenEnd true with
  | some (.error .exit) => true
  | _ => false

/-- The rendezvous the pool creates for a request of the host, with the id `r`, as `Cfg.createRdv`
makes it from the request's strictness and exit order. -/
def rdvOf (r : Tid) : Next Unit Unit Nat Nat → Option Rdv
  | .block (.bar (.rdv (.new s _ eo))) => some (Rdv.mk' r s eo)
  | _ => none

/-- What a quit request of thread `i` does at rendezvous `o`, as the pool answers it
(`Cfg.rdvMove`): `Rdv.quit` of `i` when the request names `o`; nothing for another request. -/
def quitAt (o : Rdv) (i : Tid) : Next Unit Unit Nat Nat → Option (Except BarFail Rdv)
  | .block (.bar (.rdv (.quit r _ _))) => if r == o.id then some (o.quit i) else none
  | _ => none

/-- A group of two, threads `[2]` and `[3]`: the host has made its barrier `[0]` and requests its
rendezvous, strict, keeping exit order when `eo`, which the pool makes as `[1]`. Thread `[2]`
arrives at a meeting of both, then thread `[3]` ends, its end quitting the rendezvous its
bookkeeping names (`exitQuit`). -/
def meetThenEnd (eo : Bool) : Option (Except BarFail Rdv) := do
  let o ← rdvOf [1] (hostCreateAll [{ size := 2, strict := true, exitOrd := false }]
    [{ strict := true, exitOrd := eo }] [[0]] (fun bs => bs.length) 7)
  match o.meet [2] [7] [[2], [3]] [20] with
  | .ok (o', _) => quitAt o' [3] (exitQuit { rdvs := [[1]], bars := [[0]] } .unsync (fun _ => 0) 7)
  | .error f => some (.error f)

-- Without exit order, the end completes meeting `0` without the quitter's payload, which lets
-- thread `[2]` leave it; with it, the quit is a fault while thread `[2]`'s arrival pends.
#guard match meetThenEnd false with
  | some (.ok o) => o.result 0 == some [([2], [20])] && o.pending.isEmpty
  | _ => false
#guard match meetThenEnd true with
  | some (.error .exit) => true
  | _ => false
-- The joins, then the status.
#guard match (hostJoin 2 1 id 9 : Next Unit Unit Nat Nat) with
  | .block (.join t k) => t == Tid.root.child 1 && k 0 == 2
  | _ => false
#guard match (hostJoin 2 2 id 9 : Next Unit Unit Nat Nat) with
  | .done 9 => true
  | _ => false

end FVM.Tests.GpuKit.Book
