import FVM.Libraries.Concurrency.Pool.Barrier.Moves

/-!
# Tests of the pool's barrier moves that commute

On configurations with one barrier, `[9]`, and two threads, `[1]` and `[2]`, each waiting on a
barrier request, the moves are run in both orders (`events`):

* **Two arrivals of one phase** commute (`Cfg.barMove_commute`, applied with its hypotheses met by
  computation): both orders record phase `0`.
* **A drop, then an arrival that names a count the phase does not have yet, do not commute**:
  swapped, the arrival completes the phase alone and the drop records the next phase. The
  commutation's condition fails for them: the arrival, counted first, completes the phase.
* **A leave commutes** with another thread's arrival when the phase it leaves had completed before
  (`Cfg.barMove_commute_leave`, `Cfg.barMove_leave_commute`), and not with the arrival that
  completes it: before it, the thread cannot leave.
* **Configurations equal up to order** answer alike (`Cfg.barMove_perm`): a barrier whose phase's
  arrivals came in the other order.
* **One arrival that completes no phase** (`Cfg.barMove_arrive_open`, applied with its hypotheses
  met by computation): at a strict barrier expecting three, an arrival with the phase's key is
  recorded after the earlier one, at an open phase; one with another key faults; and the third
  arrival completes the phase, so the theorem's condition that the phase stays fails for it.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Moves

open FVM FVM.Concurrency

/-- The configurations of the tests: threads of unit state, control and result. -/
abbrev K := Cfg Unit Unit Unit Unit Unit

/-- Thread `[t]`, waiting on barrier request `r`. -/
def waiting (t : Nat) (r : BarReq Unit) : Thr Unit Unit Unit Unit Unit :=
  { id := [t], st := (), status := .blocked (.bar r) }

/-- An arrival at barrier `[9]` that waits, naming the count `nd`. -/
def arrR (nd : Option Nat := none) : BarReq Unit := .arrive [9] [] () { need := nd }

/-- A drop from barrier `[9]` that synchronises with nothing. -/
def dropR : BarReq Unit := .drop [9] .unsync ()

/-- A wait for phase `n` of barrier `[9]`. -/
def leaveR (n : Nat) : BarReq Unit := .phase [9] n ()

/-- Barrier `o`, and threads `[1]` and `[2]` waiting on requests `r₁` and `r₂`. -/
def cfg (o : Bar) (r₁ r₂ : BarReq Unit) : K :=
  { mem := (), thr := [waiting 1 r₁, waiting 2 r₂], bars := [o] }

/-- A barrier expecting `n` members, not strict, without exit order. -/
def loose (n : Nat) : Bar := Bar.mk' [9] n false false

/-- The events of the moves of threads `ts`, in order, each answering its thread's barrier request
in the configuration it moves from: `none` when a thread cannot move, and the events up to a fault
when one faults. -/
def events : K → List Nat → Option (List (Ev Unit Unit))
  | _, [] => some []
  | k, t :: ts =>
    match k.get [t] with
    | some th =>
      match th.status with
      | .blocked (.bar r) =>
        match k.barMove (ε := Unit) (M := Unit) [t] th r with
        | some (.ret l (.ok (), k')) => (l ++ ·) <$> events k' ts
        | some (.ret l (.error _, _)) => some l
        | _ => none
      | _ => none
    | none => none

/-! ## Two arrivals of one phase -/

#guard events (cfg (loose 3) (arrR) (arrR)) [1, 2] =
  some [([1], .arrive [9] 0 .sync), ([2], .arrive [9] 0 .sync)]
#guard events (cfg (loose 3) (arrR) (arrR)) [2, 1] =
  some [([2], .arrive [9] 0 .sync), ([1], .arrive [9] 0 .sync)]

/-- **`Cfg.barMove_commute` at a barrier expecting three**: `[1]`'s arrival, then `[2]`'s; every
hypothesis holds by computation. -/
example := Cfg.barMove_commute (ε := Unit) (M := Unit) (k := cfg (loose 3) (arrR) (arrR))
  (b := [9])
  (thi := waiting 1 (arrR)) (thj := waiting 2 (arrR)) (ri := arrR) (rj := arrR) (by decide) rfl
  rfl (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl)
  (by intro _ h; cases h; rfl)
  (by
    intro _ h; cases h
    refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> intro _ <;> first | rfl | intro h; cases h)

/-! ## A drop and an arrival that names a count -/

-- in this order both record phase `0`; swapped, the arrival completes the phase alone
#guard events (cfg (loose 3) dropR (arrR (some 1))) [1, 2] =
  some [([1], .drop [9] 0 .unsync), ([2], .arrive [9] 0 .sync { key := [], need := some 1 })]
#guard events (cfg (loose 3) dropR (arrR (some 1))) [2, 1] =
  some [([2], .arrive [9] 0 .sync { key := [], need := some 1 }), ([1], .drop [9] 1 .unsync)]

-- the commutation's condition fails for them: the arrival, counted first, completes the phase
#guard ((BarOp.arrive [2] { key := [], need := some 1 }).record (loose 3)).full

/-! ## Leaves -/

/-- A barrier expecting two members whose phase `0` has completed. -/
def past : Bar := { loose 2 with phase := 1 }

-- `[1]` leaves phase `0`, `[2]` arrives at phase `1`: both orders
#guard events (cfg past (leaveR 0) (arrR)) [1, 2] =
  some [([1], .leave [9] 0 (some 0)), ([2], .arrive [9] 1 .sync)]
#guard events (cfg past (leaveR 0) (arrR)) [2, 1] =
  some [([2], .arrive [9] 1 .sync), ([1], .leave [9] 0 (some 0))]

/-- **`Cfg.barMove_commute_leave`**: `[2]`'s arrival, then `[1]`'s leave of the phase completed
before it. -/
example := Cfg.barMove_commute_leave (ε := Unit) (M := Unit) (k := cfg past (leaveR 0) (arrR))
  (b := [9]) (b' := [9]) (n := 0) (c := ()) (thi := waiting 1 (leaveR 0)) (thj := waiting 2 (arrR))
  (rj := arrR) (by decide) rfl rfl (by exact rfl) (by exact rfl) (by exact rfl)
  (by intro o h; cases h; decide)

/-- **`Cfg.barMove_leave_commute`**: `[1]`'s leave, then `[2]`'s arrival. -/
example := Cfg.barMove_leave_commute (ε := Unit) (M := Unit) (k := cfg past (leaveR 0) (arrR))
  (b := [9]) (b' := [9]) (n := 0) (c := ()) (thi := waiting 1 (leaveR 0)) (thj := waiting 2 (arrR))
  (rj := arrR) (by decide) rfl rfl (by exact rfl) (by exact rfl) (by exact rfl)

-- the arrival that completes phase `0` comes before the leave of it, which cannot move first
#guard events (cfg (loose 1) (leaveR 0) (arrR)) [2, 1] =
  some [([2], .arrive [9] 0 .sync), ([1], .leave [9] 0 (some 0))]
#guard events (cfg (loose 1) (leaveR 0) (arrR)) [1, 2] = none

/-- **`Cfg.barMove_leaves_commute`**: both threads leave phase `0`, completed before. -/
example := Cfg.barMove_leaves_commute (ε := Unit) (M := Unit) (k := cfg past (leaveR 0) (leaveR 0))
  (b := [9]) (b' := [9]) (n := 0) (m := 0) (c := ()) (d := ()) (thi := waiting 1 (leaveR 0))
  (thj := waiting 2 (leaveR 0)) (by decide) rfl rfl (by exact rfl) (by exact rfl)

/-! ## Two drops -/

-- two threads drop from a barrier expecting three, without exit order: both orders at phase `0`
#guard events (cfg (loose 3) dropR dropR) [1, 2] =
  some [([1], .drop [9] 0 .unsync), ([2], .drop [9] 0 .unsync)]
#guard events (cfg (loose 3) dropR dropR) [2, 1] =
  some [([2], .drop [9] 0 .unsync), ([1], .drop [9] 0 .unsync)]

/-- **`Cfg.barMove_commute` for two drops**: every hypothesis holds by computation. -/
example := Cfg.barMove_commute (ε := Unit) (M := Unit) (k := cfg (loose 3) dropR dropR)
  (b := [9]) (thi := waiting 1 dropR) (thj := waiting 2 dropR) (ri := dropR) (rj := dropR)
  (by decide) rfl rfl (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl) (by exact rfl)
  (by intro _ h; cases h; rfl)

/-! ## Configurations equal up to order -/

/-- Barrier `[9]` expecting four, with `[3]`'s and `[4]`'s arrivals in phase `0`, in that order. -/
def o34 : Bar := { loose 4 with arrived := [([3], { key := [] }), ([4], { key := [] })] }

/-- The same barrier with the two arrivals in the other order. -/
def o43 : Bar := { loose 4 with arrived := [([4], { key := [] }), ([3], { key := [] })] }

-- an arrival records the same phase at both, and the barriers it ends in differ by order only
#guard events (cfg o34 (arrR) (arrR)) [1] = events (cfg o43 (arrR) (arrR)) [1]

/-- **`Cfg.barMove_perm`** at the two configurations. -/
example := Cfg.barMove_perm (ε := Unit) (M := Unit) (k := cfg o34 (arrR) (arrR))
  (k' := cfg o43 (arrR) (arrR))
  ⟨rfl, rfl, fun b => by
    by_cases hb : ([9] : Tid) = b
    · subst hb; exact .some ⟨_, _, rfl, .swap _ _ _, .nil⟩
    · simp [Cfg.bar?, cfg, o34, o43, loose, Bar.mk', hb], rfl⟩
  [1] (waiting 1 (arrR)) (arrR)

/-! ## One arrival that completes no phase -/

/-- A strict barrier `[9]` expecting three members, with `[3]`'s arrival of key `[5]` in phase
`0`. -/
def strict3 : Bar := { Bar.mk' [9] 3 true false with arrived := [([3], { key := [5] })] }

/-- An arrival at barrier `[9]` with key `key`, that waits. -/
def keyR (key : BKey) : BarReq Unit := .arrive [9] key ()

/-- `strict3` with `[1]`'s arrival of key `[5]` recorded after `[3]`'s. -/
def strict3₁ : Bar := { strict3 with arrived := strict3.arrived ++ [([1], { key := [5] })] }

-- `[1]`'s arrival is recorded after `[3]`'s, and phase `0` stays open
#guard events (cfg strict3 (keyR [5]) (keyR [5])) [1] =
  some [([1], .arrive [9] 0 .sync { key := [5] })]
#guard (match (cfg strict3 (keyR [5]) (keyR [5])).barMove (ε := Unit) (M := Unit) [1]
    (waiting 1 (keyR [5])) (keyR [5]) with
  | some (.ret _ (.ok (), k')) => k'.bar? [9] == some strict3₁
  | _ => false)

-- with another key, the strict barrier refuses the arrival, and the move faults
#guard (match strict3.arrive [1] { key := [6] } with
  | .error .diverge => true
  | _ => false)

-- the third arrival completes phase `0`: its barrier's answer moves the phase, so the theorem
-- below does not apply to it
#guard events (cfg strict3 (keyR [5]) (keyR [5])) [1, 2] =
  some [([1], .arrive [9] 0 .sync { key := [5] }), ([2], .arrive [9] 0 .sync { key := [5] })]
#guard (match strict3₁.arrive [2] { key := [5] } with
  | .ok o' => o'.phase == 1 && o'.arrived.isEmpty
  | _ => false)

/-- **`Cfg.barMove_arrive_open`**: `[1]`'s arrival at `strict3`; every hypothesis holds by
computation. -/
example := Cfg.barMove_arrive_open (ε := Unit) (M := Unit) (k := cfg strict3 (keyR [5]) (keyR [5]))
  (i := [1]) (b := [9]) (th := waiting 1 (keyR [5])) (key := [5]) (c := ()) (opt := {})
  (o := strict3) (o' := strict3₁) rfl rfl rfl rfl rfl

end FVM.Tests.Concurrency.Pool.Barrier.Moves
