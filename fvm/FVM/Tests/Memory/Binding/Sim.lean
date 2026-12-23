import FVM.Tests.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.Sim

/-!
# Tests of `FVM.Libraries.Memory.Binding.Sim`: runs in SC order

* **The mutex's SC graphs are race-free** for every family of label functions its runs realize
  (`mutex_scRaceFree`): `PSpec.scRaceFree` applied to the guarded mutex of
  `FVM.Tests.Memory.Binding.LogicRace`, whose start invariant and `NoReuse` hold at every
  oracle, the realizability left as the hypothesis an instance discharges.
* **A run realizes a graph** (`repub_realizes`): the re-publication graph of the same file is
  SC-consistent (`Repub.G_sc`); its events, thread by thread, linearize its SC order (`repub_lin`,
  through the model checker's rows `ev_spec`), and the run that schedules `t`, `v`, then `u` makes
  its accesses in that order (`repub_accOrd`), so it realizes the graph (`Realizes`, at the run's
  oracle `po₀`), and its
  updates read the last write (`rfLast_of_lin`, `repub_rfLast`).
* **SC orders read the last write** (`repub_last`): in every linearization of the graph's SC
  order `u`'s update comes after `v`'s store, its source, with `t`'s store to the flag not in
  between (`lin_rf_last`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Sim

open FVM FVM.Concurrency Graph RE
open FVM.Concurrency.Check (isWB_iff sameLocB_iff ev evOk bget ev_spec coOf coOf_iff exists_evAt
  evAt_eq)
open FVM.Tests.Memory.Binding.LogicRace (Mutex.spec' Mutex.guarded Mutex.start_inv' Mutex.noReuse
  Mutex.Mode Mutex.prog')
open FVM.Tests.Memory.Binding.LogicRace.Repub (G G_wf G_sc Lf obs prog po₀ k₀ reach enc_lt)

/-! ## The mutex -/

/-- **The mutex's SC graphs are race-free** for the label functions `P` whose SC graphs its runs
realize. -/
theorem mutex_scRaceFree {O : Type} (obs : Nat → Option O)
    {P : (Eid → Option (Lab Mutex.Mode (Nat × Nat) Nat O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Mutex.Mode (Nat × Nat) Nat O, P H.lab → H.Wf →
      (SC.cat : Cat Mutex.Mode (Nat × Nat) Nat O).cons src H →
      Realizes Mutex.prog' FVM.Tests.Concurrency.PoolLogic.Mutex.k₀ obs H) :
    ∀ H : Graph Mutex.Mode (Nat × Nat) Nat O, P H.lab → H.Wf →
      (SC.cat : Cat Mutex.Mode (Nat × Nat) Nat O).cons src H → H.RaceFree RC11.rs11 :=
  Mutex.spec'.scRaceFree Mutex.guarded (fun po => ⟨_, Mutex.start_inv' po⟩) Mutex.noReuse obs
    rs11_chain hreal

/-! ## The re-publication graph, realized -/

/-- The graph's coherence, decided. -/
abbrev coR : Eid → Eid → Bool :=
  coOf [(⟨0, 3⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 3⟩, ⟨2, 0⟩), (⟨0, 2⟩, ⟨2, 1⟩)]

theorem ord_ok : evOk G G coR G.events (SC.ord : RE Mutex.Mode (Nat × Nat) Nat Empty) = true := by
  decide +kernel

/-- SC's order goes forward in the list of the graph's events. -/
theorem ord_fwd : ∀ i, i < G.events.length → ∀ j, j < G.events.length →
    bget (ev G G coR G.events (SC.ord : RE Mutex.Mode (Nat × Nat) Nat Empty)) i j = true →
      i < j := by
  decide +kernel

/-- **The graph's events, thread by thread, linearize its SC order.** -/
theorem repub_lin : G.IsLin ((SC.ord : RE Mutex.Mode (Nat × Nat) Nat Empty).den G) G.events where
  nodup := by decide +kernel
  mem_iff e := mem_events e
  ext a b h := by
    obtain ⟨ma, mb⟩ := ord_mem G_wf h
    obtain ⟨i, hi, rfl⟩ := exists_evAt ((mem_events _).mpr ma)
    obtain ⟨j, hj, rfl⟩ := exists_evAt ((mem_events _).mpr mb)
    have hb := (ev_spec rfl G_wf coOf_iff (fun e he => (mem_events e).mpr he) _ ord_ok i j hi
      hj).mpr h
    exact ⟨i, j, ord_fwd i hi j hj hb, by rw [evAt_eq hi]; exact List.getElem?_eq_getElem hi,
      by rw [evAt_eq hj]; exact List.getElem?_eq_getElem hj⟩

/-- `x` comes before `y` in `l`, decided. -/
def beforeB (l : List Eid) (x y : Eid) : Bool :=
  (List.range l.length).any fun i => (List.range l.length).any fun j =>
    decide (i < j) && decide (l[i]? = some x) && decide (l[j]? = some y)

theorem before_of_B {l : List Eid} {x y : Eid} (h : beforeB l x y = true) : Before l x y := by
  simp only [beforeB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, -, j, -, ⟨hij, hi⟩, hj⟩ := h
  exact ⟨i, j, hij, hi, hj⟩

/-- Position `a` of the run's log is an access, decided. -/
def isMemB (a : Nat) : Bool :=
  match Lf[a]? with
  | some (_, .mem _) => true
  | _ => false

theorem accOrd_check : ∀ a, a < Lf.length → ∀ b, b < Lf.length → a < b → isMemB a = true →
    isMemB b = true → beforeB G.events (eidAt obs Lf a) (eidAt obs Lf b) = true := by
  decide +kernel

/-- **The run's accesses come in the order of the graph's events.** -/
theorem repub_accOrd : AccOrd obs Lf G.events := by
  intro a b x y wa wb hab ha hb
  have hal : a < Lf.length := (List.getElem?_eq_some_iff.mp ha).1
  have hbl : b < Lf.length := (List.getElem?_eq_some_iff.mp hb).1
  exact before_of_B (accOrd_check a hal b hbl hab (by simp [isMemB, ha]) (by simp [isMemB, hb]))

/-- **The run realizes the re-publication graph in an SC order.** -/
theorem repub_realizes : Realizes prog k₀ obs G := by
  obtain ⟨kf, hr⟩ := reach
  exact ⟨po₀, _, repub_lin, Lf, kf, 3, hr, enc_lt, rfl, repub_accOrd⟩

/-- **The run's updates read the last write**, from the SC order (`rfLast_of_lin`). -/
theorem repub_rfLast : RfLast obs Lf G := rfLast_of_lin rfl enc_lt G_wf repub_lin repub_accOrd

/-- **In every SC order of the re-publication graph `u`'s update reads the last write**: `v`'s
store, its source, comes before it, and `t`'s store to the flag does not come between. -/
theorem repub_last : ∃ l, G.IsLin ((SC.ord : RE Mutex.Mode (Nat × Nat) Nat Empty).den G) l ∧
    Before l ⟨1, 0⟩ ⟨2, 0⟩ ∧ ¬ (Before l ⟨1, 0⟩ ⟨0, 3⟩ ∧ Before l ⟨0, 3⟩ ⟨2, 0⟩) := by
  obtain ⟨l, hl⟩ := exists_sc_lin G_wf G_sc
  have h := lin_rf_last G_wf hl (show G.rf ⟨2, 0⟩ = some ⟨1, 0⟩ by decide +kernel)
  exact ⟨l, hl, h.1, h.2 ⟨0, 3⟩ (isWB_iff.mp (by decide +kernel))
    (sameLocB_iff.mp (by decide +kernel)) (by decide)⟩

end FVM.Tests.Memory.Binding.Sim
