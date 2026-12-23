import FVM.Libraries.Concurrency.Pool.Barrier.Uniform.Phase

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Barrier.Uniform`: a barrier in a loop

Keys that change with the phase: `arrUniform_of_phSteps` on a pool program whose arrivals are in a
loop of `trips` iterations. The main thread creates a strict barrier for two members and spawns two
workers; each worker arrives `trips` times, its `n`-th arrival with the key `[n]` (the iteration
count), then drops its slot. The keys differ from phase to phase, so no single key per barrier makes
the arrivals uniform (`arrUniform_of_good` does not apply); under `κ b n = [n]` they are uniform in
every reachable configuration (`lprog_arrUniform`), and no run faults with a key mismatch
(`no_diverge_of_phSteps`).
With one trip the key is the same at every arrival, and the steps alone keep it
(`lprog1_goodSteps`), so `no_diverge_of_good` applies. A run under two schedules checks that the
program does use its barrier, at three phases, with no fault.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Uniform

open FVM FVM.Concurrency

/-- The controls: the main thread before the creation, before each spawn, after them; a worker
about to make its arrival `n`; a worker that dropped its slot. -/
inductive LC where
  | start
  | spawn1 (b : Tid)
  | spawn2 (b : Tid)
  | host
  | work (b : Tid) (n : Nat)
  | fin

/-- How a step ends: the creation, the two spawns (each worker at arrival `0`), the main thread's
end; a worker's arrival `n` with key `[n]` while `n < trips`, then its drop. -/
def lnext (trips : Nat) : LC → Next Unit Unit LC Nat
  | .start => .block (.bar (.new 2 true (fun b => .spawn1 b) true))
  | .spawn1 b => .spawn (.work b 0) () fun _ => .spawn2 b
  | .spawn2 b => .spawn (.work b 0) () fun _ => .host
  | .host => .done 0
  | .work b n =>
    if n < trips then .block (.bar (.arrive b [n] (.work b (n + 1))))
    else .block (.bar (.drop b .unsync .fin))
  | .fin => .done 0

/-- One step: no event, the (trivial) state unchanged. -/
def lstepL (trips : Nat) (_ : Tid) (c : LC) : SemM Empty Unit Nat (Next Unit Unit LC Nat) :=
  fun _ => ExceptT.mk fun s => T.ret [] (.ok (lnext trips c), s)

/-- The program, over a trivial memory. -/
def lprog (trips : Nat) : Prog Unit Unit Empty Nat LC Nat Empty :=
  { L := FVM.Memory.Lens.self Unit, step := lstepL trips }

/-- **The slots each control holds**: the main thread both slots of the barrier after creating it,
one after the first spawn; a worker one slot, at the count of its arrivals so far. -/
def lslots : Slots → Unit → LC → Prop
  | v, _, .start => v = []
  | v, _, .spawn1 b => v = [(b, 0), (b, 0)]
  | v, _, .spawn2 b => v = [(b, 0)]
  | v, _, .host => v = []
  | v, _, .work b n => v = [(b, n)]
  | v, _, .fin => v = []

/-- **The program's steps keep the slots**, every arrival `n` carrying `[n]`. -/
theorem lprog_phSteps (trips : Nat) : PhSteps (lprog trips) lslots (fun _ n => [n]) := by
  intro i v c s m o l nx s' hc hrun
  have hr : T.ret [] (Except.ok (lnext trips c), (FVM.Memory.Lens.self Unit).set m s) =
      T.ret l (.ok nx, s') := hrun
  injection hr with h1 h2
  injection h2 with h3 h4
  injection h3 with h5
  subst h5
  cases c with
  | start => intro b; simp only [lslots] at hc ⊢; subst hc; rfl
  | spawn1 b => exact ⟨[(b, 0)], [(b, 0)], hc, rfl, fun _ => rfl⟩
  | spawn2 b => exact ⟨[], [(b, 0)], hc, rfl, fun _ => rfl⟩
  | host => trivial
  | work b n =>
    simp only [lnext]
    split
    · exact ⟨rfl, rfl, rfl, n, [], hc, rfl, rfl⟩
    · exact ⟨n, [], hc, rfl⟩
  | fin => trivial

/-- **Every configuration the program reaches has uniform arrivals** under `κ b n = [n]`. -/
theorem lprog_arrUniform (trips : Nat) (po : POrc) {l : List (Ev Nat Empty)}
    {k : Cfg Unit Unit Nat LC Nat}
    (hr : Reach (lprog trips) po (Cfg.init () () .start) l k) : ArrUniform (fun _ n => [n]) k :=
  arrUniform_of_phSteps (lprog_phSteps trips) (show lslots [] () .start from rfl) hr

/-- **`no_diverge_of_phSteps` applied**: no run of the program faults with a key mismatch, under any
schedule. -/
example (trips : Nat) (po : POrc) {l l' : List (Ev Nat Empty)} {k k' : Cfg Unit Unit Nat LC Nat}
    {i b : Tid} (hr : Reach (lprog trips) po (Cfg.init () () .start) l k) :
    ¬ MoveFault (lprog trips) po k i l' (.bar b .diverge) k' :=
  fun he => no_diverge_of_phSteps (lprog_phSteps trips) (show lslots [] () .start from rfl) hr he

/-- The events of a run of `lprog trips` under the scheduler `sched`: the arrivals and leaves
with their phases, and the faults. -/
def lrun (trips : Nat) (sched : Nat → Nat) : List (Nat × Nat) :=
  match run (lprog trips) ⟨fun _ => Orc.zero, sched⟩
      (Cfg.init () () LC.start : Cfg Unit Unit Nat LC Nat) with
  | .ret l _ => l.filterMap fun e => match e.2 with
    | .arrive _ n _ _ => some (0, n) | .leave _ n _ => some (1, n) | .badBar _ _ => some (2, 0)
    | _ => none
  | .div _ => []

-- The program does use its barrier at three phases: both workers arrive at phases `0`, `1`, `2`
-- and leave them, with no fault, under two schedules.
#guard lrun 3 (fun _ => 0) ==
  [(0, 0), (0, 0), (1, 0), (0, 1), (1, 0), (0, 1), (1, 1), (0, 2), (1, 1), (0, 2), (1, 2), (1, 2)]
#guard (lrun 3 fun n => n % 3).filter (·.1 == 2) == []

/-! ## One key per barrier

With one trip each worker arrives once, with the key `[0]`: one key per barrier makes the arrivals
uniform, and `no_diverge_of_good` applies from a property of the steps alone, with no slots. -/

/-- The barrier requests of one trip: every arrival carries the key `[0]`, and none is a
rendezvous request. -/
def oneKey : BarReq LC → Prop
  | .arrive _ key _ _ => key = [0]
  | .rdv _ => False
  | _ => True

/-- The pool's answers keep `oneKey`, at any control. -/
theorem oneKey_goodBar : GoodBar (fun _ : LC => True) oneKey := by
  intro q _
  cases q with
  | arrive b key c opt => dsimp only; split <;> intros <;> trivial
  | rdv q => contradiction
  | _ => first | trivial | exact fun _ => trivial

/-- **The steps of one trip keep `oneKey`**, from every control. -/
theorem lprog1_goodSteps : GoodSteps (lprog 1) (fun _ => True) oneKey := by
  intro i c o s l nx s' _ hrun
  have hr : T.ret [] (Except.ok (lnext 1 c), s) = T.ret l (.ok nx, s') := hrun
  injection hr with h1 h2
  injection h2 with h3 h4
  injection h3 with h5
  subst h5
  cases c with
  | spawn1 _ => exact ⟨trivial, fun _ => trivial⟩
  | spawn2 _ => exact ⟨trivial, fun _ => trivial⟩
  | work _ n =>
    simp only [lnext]
    split
    · show [n] = [0]
      rw [show n = 0 by omega]
    · trivial
  | _ => trivial

/-- **`no_diverge_of_good` applied**: with one trip, no run of the program faults with a key
mismatch, under any schedule. -/
example (po : POrc) {l l' : List (Ev Nat Empty)} {k k' : Cfg Unit Unit Nat LC Nat} {i b : Tid}
    (hr : Reach (lprog 1) po (Cfg.init () () .start) l k) :
    ¬ MoveFault (lprog 1) po k i l' (.bar b .diverge) k' :=
  fun he => no_diverge_of_good (K := fun _ => [0]) oneKey_goodBar lprog1_goodSteps
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (GoodCfg.init trivial) (KeysOk.of_nil rfl) hr he

/-- Thread `[1]`, about to meet alone at rendezvous `[9]`, with the empty key and payload. -/
def meeter : Thr Unit Unit Unit Unit Unit where
  id := [1]
  st := ()
  status := .blocked (.bar (.rdv (.meet [9] [] [[1]] [] .sync (fun _ => ()))))

/-- **The uniformity excludes rendezvous** (`ArrUniform`): a configuration in which a thread is
about to meet at a rendezvous has no uniform arrivals, under any keys, so none of the three levels
covers a program whose threads meet at one. -/
example (κ : Tid → Nat → BKey) :
    ¬ ArrUniform κ ({ mem := (), thr := [meeter] } : Cfg Unit Unit Unit Unit Unit) :=
  fun h => h.2 [1] meeter rfl [9] [] [[1]] [] .sync (fun _ => ()) rfl

end FVM.Tests.Concurrency.Pool.Barrier.Uniform
