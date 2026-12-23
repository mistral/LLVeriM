import FVM.Tests.Concurrency.PoolLogic.PhaseRule
import FVM.Libraries.Memory.Binding.LogicRace

/-!
# Race freedom from the logged accesses: the barrier's tree reduction

Tests of `FVM.Libraries.Memory.Binding.LogicRace` on the tree reduction of
`FVM.Tests.Concurrency.PoolLogic.PhaseRule`. Its **access-logging variant** (`Logged.prog'`): the
same lens and steps, and a hook (`Logged.extW`) that logs a plain write of each cell of block 0
whose value a step changed. Its specification is the old one, field by field. The ownership
condition (`PSpec.Owns`) comes from the step triples (`changed_full`), and `PSpec.race_free_reach`
gives race freedom at the configuration level. The hook is the one of
`FVM.Tests.Memory.Binding.LogicRace`, restated here.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.LogicRaceBarrier

open FVM.Tests.Concurrency.PoolLogic.PhaseRule

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency
  FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

namespace Logged

/-- The one access mode: a plain access. -/
inductive Pl where
  /-- a plain (non-atomic) access -/
  | plain
  deriving DecidableEq

/-- A plain access is not atomic, and neither releases, acquires nor is sequentially consistent. -/
instance : ModeClass Pl where
  atomic _ := false
  rel _ := false
  acq _ := false
  sc _ := false

/-- An access of the toy memory, in plain mode. -/
abbrev Acc := Access (Nat × Nat) Nat Pl

/-- The write of cell `y` from `m` to `m'`, when it exists in both and its value changed. -/
def chg (m m' : TM) (y : Nat × Nat) : List Acc :=
  match TM.cell m y, TM.cell m' y with
  | some u, some v => if v = u then [] else [.write y v .plain]
  | _, _ => []

/-- **The accesses a step logs**: a plain write of each cell of block 0 whose value it changed. -/
def extW (m m' : TM) : List Acc := [(0, 0), (0, 1), (0, 2), (0, 3)].flatMap (chg m m')

/-- A logged access is a write of a cell whose value changed. -/
theorem mem_extW {m m' : TM} {w : Acc} (h : w ∈ extW m m') :
    ∃ y u v, TM.cell m y = some u ∧ TM.cell m' y = some v ∧ v ≠ u ∧ w = .write y v .plain := by
  obtain ⟨y, -, hw⟩ := List.mem_flatMap.mp h
  unfold chg at hw
  split at hw
  · rename_i u v hu hv
    split at hw
    · simp at hw
    · rename_i hne
      simp only [List.mem_singleton] at hw
      exact ⟨y, u, v, hu, hv, hne, hw⟩
  · simp at hw

/-- **A logged access is allowed by a step's pre parts**: it writes a cell the step changed, which
the parts `r = as ⊎ a` hold in full (`changed_full`). -/
theorem logged_allowed {α : Type} {x : SemM TErr TM Nat α} {S : TM → MP} {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (ht : LTriple L x (withS L S P) Q QE D) {o : Orc} {s : TM} {h : List Nat}
    {as a r : Res Nat (Nat × Nat) Nat Nat} (hwf : Wf s) (hin : ViewPart r s)
    (hasr : Res.Join as a r) (hS : S s as) (hP : P o s h a) {l : List Nat} {res : Except TErr α}
    {s' : TM} (hrun : x.run o s = .ret l (res, s')) {w : Acc} (hw : w ∈ extW s s') :
    Allows r w := by
  obtain ⟨y, u, v, hu, hv, hne, rfl⟩ := mem_extW hw
  obtain ⟨F, hF⟩ := hin
  have hfull : Full (r.cells y) := changed_full ht hwf hasr hF hS hP hrun (y := y) (v := u) hu
    (by show TM.cell s' y ≠ some u; rw [hv]; exact fun e => hne (Option.some.inj e))
  intro y' hy'
  simp only [Access.cell?, Option.some.injEq] at hy'
  subst hy'
  obtain ⟨z, hz⟩ := hfull
  exact ⟨by rw [hz]; rfl, fun _ => ⟨z, hz⟩⟩

/-- **The tree reduction, logging its accesses**, for inputs `v`: the same lens and steps, the
writes of block 0 logged. -/
def prog' (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Acc :=
  { L := L, step := step v, ext := extW, kind := TErr.kind }

/-- **The tree reduction's specification for the logging program**: the old one, field by field
(the lens and steps are the same). -/
def spec' (v : Nat → Nat) : BarPSpec (prog' v) Role where
  S := (spec v).S
  Inv := (spec v).Inv
  Post := (spec v).Post
  Wt := (spec v).Wt
  QE := (spec v).QE
  D := (spec v).D
  G := (spec v).G
  triple := (spec v).triple
  guar := (spec v).guar
  stable := (spec v).stable
  join := (spec v).join
  wake := (spec v).wake
  ends := (spec v).ends
  ob := (spec v).ob

/-- The invariant at the start, main alone with the four cells, no barrier yet. -/
theorem start_inv' (v : Nat → Nat) (po : POrc) :
    BarPInv (spec' v) po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init (spec' v) po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨fun _ _ => rfl, h⟩) own_rest

/-- **The ownership condition**: with no shared resource, the thread's part holds in full every
cell its step changes. -/
theorem owns (v : Nat → Nat) : (spec' v).Owns := by
  intro i x vw c o s h as a r hwf hin hasr hS hI l res s' hrun w hw
  have has : as = Res.emp := hS
  subst has
  obtain rfl : r = a := Res.Join.emp_left_iff.1 hasr
  have hal := logged_allowed ((spec' v).triple i x vw c) (s := s) hwf hin hasr hS hI hrun hw
  exact ⟨hal, fun _ => hal⟩

/-- **The tree reduction is race-free, from its logged accesses**: no configuration a run of the
logging program reaches has two threads about to make conflicting accesses
(`PSpec.race_free_reach`, `RacyCfg`).

It complements `race_free` above. That theorem takes a hand-written footprint (`foot`: the cells
a step from a control reads or writes) and shows, by a case analysis of the assertions
(`hasV_of_inv`), that two running threads never both have a cell in theirs; nothing ties `foot`
to what the steps do. This one quantifies over the accesses the program's hook logs, read off the
memory before and after each step, and gets the ownership condition generically from the step
triples (`changed_full`), with no footprint to trust. It sees only the writes that change a
cell's value, not the reads, which `race_free` covers. -/
theorem race_free_logged (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Acc)}
    {k : Cfg TM TM Nat K Nat} (hr : Reach (prog' v) po k₀ l k) : ¬ RacyCfg (prog' v) po k :=
  (spec' v).race_free_reach (owns v) (start_inv' v po) hr

end Logged

end FVM.Tests.Memory.Binding.LogicRaceBarrier
