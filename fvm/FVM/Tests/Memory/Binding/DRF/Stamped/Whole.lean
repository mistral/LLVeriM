import FVM.Libraries.Memory.Binding.DRF.Stamped.Whole
import FVM.Tests.Memory.Binding.Pool

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Stamped.Whole`: the toy's racy program

The toy language (`FVM.Tests.Memory.Binding.ToyLang`) bound to SC under a rule that measures races
with the graph's own program order and gives a racing read any value (`rT`, the binding `Bs`). The
program is the pool tests' `race`: the main thread writes `x := 1`, spawns thread `[0]`, reads `x`,
joins thread `[0]` and reads `x` again; thread `[0]` writes `x := 2`.

**The execution** (`T`): the first read takes `1` from the main thread's write, though thread
`[0]`'s write comes between them in `tot`; the second read takes `2` after the join. It is valid,
its first read races, and it is not sequentially consistent at `x` (`T_not_sc`).

* Program order is built from the graph and grows with the sources, trivially (`rT_rfMono`); so do
  the rules of C11's shape, over the C++11 and the C++20 release sequences (`raceVal_rfMono'`).
* **The program runs the execution** (`runBy`): each read may name its source or none, the oracle
  choosing the key it names, so the logs with the second read sourced or not have the graphs with
  any set of the execution's non-racing reads sourced (`graph_sub`), the run's among them
  (`realizes`, from two computed runs).
* **Its run is a whole run the binding accepts** (`accepted'`), and since the execution is not
  sequentially consistent at `x`, **some accepted whole run races at `x`** (`exists_race`, from
  `RunBy.drf_sc_except`), and some accepted whole run races (`exists_race'`, from `RunBy.drf_sc`).
* **Under the rule that every read has a source** (`Bf`, `Sourceless.forbidden`), the same run is
  accepted (`acceptedF`): every read of the graph has a write to its location before it.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels FVM.Concurrency Graph

namespace FVM.Tests.Memory.Binding.DRF.Stamped.Whole

open FVM.Tests.Memory.Binding (B Lg graphL graph_eq race pick okLog reach_of_okLog)
open FVM.Tests.Memory.Binding.Toy (Mode)
open FVM.Tests.Memory.Binding.ToyLang (Req)

/-! ## The rule, the binding, the runs -/

/-- **The rule**: races measured with the graph's program order, no two accesses acting together,
a racing read given any value. -/
abbrev rT : RaceRule Mode Nat Nat Empty where
  hb G := G.po
  together _ _ _ _ := false
  read := .inst fun _ _ _ => True
  err _ _ := Option.none

theorem rT_rfMono : rT.RfMono := fun G G' hthr _ _ a b h => by
  have hl : G'.lab = G.lab := funext fun e => by unfold Graph.lab; rw [hthr]
  show G'.po a b
  rw [po_eq_of_lab hl]
  exact h

/-- **The rules of C11's shape grow with the sources**, over the C++11 release sequence and over
the C++20 one. -/
theorem raceVal_rfMono' :
    (RaceRule.raceVal RC11.rs11 (fun _ => True) : RaceRule Mode Nat Nat Empty).RfMono ∧
      (RaceRule.raceVal RC11.rs20 (fun _ => True) : RaceRule Mode Nat Nat Empty).RfMono :=
  ⟨RaceRule.raceVal_rfMono RE.rfOnly_rs11 _, RaceRule.raceVal_rfMono RE.rfOnly_rs20 _⟩

/-- **The toy bound to SC under `rT`.** -/
abbrev Bs : Binding (Req Mode) Empty Empty Mode Nat Nat Empty :=
  ToyLang.base ((SC.split .anyValue).underRule rT) rT Tid.enc

/-- The run's log, the second read naming the source `s`; the first names none. -/
def logS (s : Option Nat) : Lg :=
  [([], .mem (.write 0 1 (.plain, some 1))), ([], .spawn [0]),
    ([0], .mem (.write 0 2 (.plain, some 2))), ([], .mem (.read 0 1 (.plain, none))),
    ([], .join [0]), ([], .mem (.read 0 2 (.plain, s)))]

/-- The oracles: the main thread's write key `1`, its reads `1` from no write and `k2` (`20`: `2`
from none, `22`: `2` from key `2`); thread `[0]`'s write key `2`; thread `[0]` runs after the
spawn. -/
def poS (k2 : Nat) : POrc :=
  ⟨fun i => ⟨fun n => if i = .root then [1, 10, k2].getD n 0 else [2].getD n 0, fun _ => 0⟩,
    fun n => [0, 0, 1, 1].getD n 0⟩

theorem run_src : okLog (runN (Bs.prog race pick) (poS 22) 10 (0, Bs.initCfg .m0)) =
    some (logS (some 2)) := by decide +kernel

theorem run_none : okLog (runN (Bs.prog race pick) (poS 20) 10 (0, Bs.initCfg .m0)) =
    some (logS none) := by decide +kernel

/-- **The run's graph**: the main thread's events `⟨0, 0⟩` to `⟨0, 4⟩`, thread `[0]`'s write
`⟨1, 0⟩`. -/
abbrev G : Graph Mode Nat Nat Empty := graphL (logS (some 2))

/-! ## The execution -/

/-- `T`'s happens-before, on event numbers: the write `0` before everything, the write `1` before
the second read `3`, the first read `2` before it. -/
def hbL : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)]

/-- `T`'s reads-from: the first read from the main thread's write, the second from thread
`[0]`'s. -/
def rfL : List (Nat × Nat) := [(2, 0), (3, 1)]

/-- **The execution**: writes `0` (`x := 1`) and `1` (`x := 2`), reads `2` and `3`, of `x = 0`. -/
abbrev T : StampedExec (Fin 4) Nat where
  t e := e.val
  t_inj _ _ h := Fin.ext h
  hb a b := (a.val, b.val) ∈ hbL
  hb_trans := by decide
  hb_tot := by decide
  wr e x := x = 0 ∧ e.val < 2
  rd e x := x = 0 ∧ 2 ≤ e.val
  sync _ _ := False
  sync_symm _ _ h := h
  sync_trans _ _ _ h _ := h
  rf r x w := x = 0 ∧ (r.val, w.val) ∈ rfL

theorem acc_x {e : Fin 4} {x : Nat} (h : T.Acc e x) : x = 0 := h.elim (·.1) (·.1)

set_option synthInstance.maxSize 1024 in
theorem T_valid : T.Valid := by
  rintro r x w ⟨rfl, h⟩
  revert r w
  simp only [StampedExec.HbCons, StampedExec.ScLastVisible]
  decide

set_option synthInstance.maxSize 1024 in
theorem T_racy : T.Racy 0 2 :=
  ⟨2, 1, .inl rfl, .inr (by simp only [StampedExec.MaySee]; decide), by
    simp only [StampedExec.DataRace, StampedExec.Acc]; decide⟩

set_option synthInstance.maxSize 1024 in
theorem T_not_racy : ¬ T.Racy 0 3 := by
  simp only [StampedExec.Racy, StampedExec.MaySee, StampedExec.DataRace, StampedExec.Acc]
  decide

/-- **The execution is not sequentially consistent at `x`**: the first read does not take the
latest write. -/
theorem T_not_sc : ¬ T.ScAt 0 := fun h => by
  have := h 2 0 (by decide)
  revert this
  simp only [StampedExec.Latest]
  decide

/-! ## The execution on the run's graph -/

/-- the graph event of each access -/
def ev (e : Fin 4) (_ : Nat) : Eid := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩].getD e.val ⟨0, 0⟩

/-- **The rank**: the run's order, the main thread's write and spawn, thread `[0]`'s write, then the
main thread's first read, join and second read. -/
def τ (e : Eid) : Nat := if e.tid = 0 then [0, 1, 3, 4, 5].getD e.idx 0 else 2

/-- the program order of the graph, as pairs: every pair in the rank's order but thread `[0]`'s
write and the first read -/
def poL : List (Eid × Eid) :=
  ((G.events.flatMap fun a => G.events.map (a, ·)).filter fun p =>
    decide (τ p.1 < τ p.2) && !(p.1 == ⟨1, 0⟩ && p.2 == ⟨0, 2⟩))

theorem po_poL : ∀ a b, G.po a b → (a, b) ∈ poL := by
  have step : ∀ a ∈ G.events, ∀ b ∈ G.events,
      ((G.lab a).bind fun la => (G.lab b).map fun lb => RE.poStepB a la b lb) = some true →
        (a, b) ∈ poL := by decide +kernel
  have trans : ∀ p ∈ poL, ∀ q ∈ poL, p.2 = q.1 → (p.1, q.2) ∈ poL := by decide +kernel
  have hstep : ∀ a b, G.poStep a b → (a, b) ∈ poL := by
    rintro a b ⟨la, lb, ha, hb, he⟩
    refine step a ((G.mem_events a).2 (G.mem_of_lab ha)) b
      ((G.mem_events b).2 (G.mem_of_lab hb)) ?_
    simp [ha, hb, RE.poStepB_iff.mpr he]
  intro a b h
  induction h with
  | single h => exact hstep _ _ h
  | tail _ h ih => exact trans _ ih _ (hstep _ _ h) rfl

set_option synthInstance.maxSize 1024 in
theorem T_onGraph : T.OnGraph ev G rT where
  inj a b x ha := by
    obtain rfl := acc_x ha
    revert a b ha
    simp only [StampedExec.Acc]; decide
  onto g x hg := by
    have key : ∀ g ∈ G.events, ∀ x ∈ (G.loc? g).toList, ∃ e, T.Acc e x ∧ ev e x = g := by
      simp only [StampedExec.Acc]; decide +kernel
    exact key g ((G.mem_events g).2 (G.mem_of_loc? hg)) x (by simp [hg])
  loc e x he := by
    obtain rfl := acc_x he
    revert e he
    simp only [StampedExec.Acc]; decide +kernel
  wr e x he := by
    obtain rfl := acc_x he
    revert e he
    simp only [StampedExec.Acc]; decide +kernel
  rd e x he := by
    obtain rfl := acc_x he
    revert e he
    simp only [StampedExec.Acc]; decide +kernel
  sync _ _ _ _ _ _ _ _ _ := ⟨False.elim, fun h => Bool.noConfusion h⟩

set_option synthInstance.maxSize 1024 in
theorem T_rank : T.Rank ev G τ where
  inj := by
    have key : ∀ a ∈ G.events, ∀ b ∈ G.events, τ a = τ b → a = b := by decide +kernel
    exact fun a b ha hb => key a ((G.mem_events a).2 ha) b ((G.mem_events b).2 hb)
  tot a b x ha := by
    obtain rfl := acc_x ha
    revert a b ha
    simp only [StampedExec.Acc]; decide
  po a b h := by
    have key : ∀ p ∈ poL, τ p.1 < τ p.2 := by decide +kernel
    exact key _ (po_poL a b h)
  cau a b h := absurd h (G.not_cau_of_check (by decide +kernel) a b)

set_option synthInstance.maxSize 1024 in
theorem T_hbInside : T.HbInside ev G rT τ := by
  intro a b x ha hb h
  obtain rfl := acc_x ha
  have hl : (G.latestAt τ (T.NotRacyAt ev)).lab = G.lab := rfl
  have hpo : G.po (ev a 0) (ev b 0) := by rw [← po_eq_of_lab hl]; exact h
  have key : ∀ a b : Fin 4, T.Acc a 0 → T.Acc b 0 → (ev a 0, ev b 0) ∈ poL → T.hb a b := by
    simp only [StampedExec.Acc]; decide +kernel
  exact key a b ha hb (po_poL _ _ hpo)

/-! ## The program realises the execution's source choices -/

theorem graph_ext {H H' : Graph Mode Nat Nat Empty} (h1 : H.thr = H'.thr) (h2 : H.rf = H'.rf)
    (h3 : H.co = H'.co) : H = H' := by
  cases H; cases H'; simp_all

/-- The only read not racing in `T` is the second one. -/
theorem notRacy_eq {g : Eid} (h : T.NotRacyAt ev g) : g = ⟨0, 4⟩ := by
  obtain ⟨e, x, rfl, hr, hn⟩ := h
  obtain ⟨rfl, he⟩ := hr
  have key : ∀ e : Fin 4, 2 ≤ e.val → e = 2 ∨ e = 3 := by decide
  rcases key e he with rfl | rfl
  · exact absurd T_racy hn
  · rfl

/-- The rank's coherence is the run's: thread `0`'s write before thread `[0]`'s. -/
theorem co_eq {L : Lg} (hL : FVM.Memory.Binding.coList B.plab (PoolEv.key Prod.snd)
    (B.mlog L) (numThr (B.mlog L)) = [(⟨0, 0⟩, ⟨1, 0⟩)]) : (graphL L).co = G.rankCo τ := by
  funext a b
  apply propext
  have hco : (graphL L).co a b ↔ (a, b) = (⟨0, 0⟩, ⟨1, 0⟩) := by
    show (a, b) ∈ _ ↔ _
    rw [hL, List.mem_singleton]
  rw [hco]
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, by decide, (G.sameLoc_iff _ _).2 (by decide), by decide⟩
  · rintro ⟨ha, hb, hl, hlt⟩
    have key : ∀ a ∈ G.events, ∀ b ∈ G.events, G.isW a → G.isW b → τ a < τ b →
        (a, b) = (⟨0, 0⟩, ⟨1, 0⟩) := by decide +kernel
    exact key a ((G.mem_events a).2 (G.mem_of_has ha)) b ((G.mem_events b).2 (G.mem_of_has hb))
      ha hb hlt

/-- **Each read may name its source or none**: for every set of the execution's non-racing reads,
one of the two logs has the graph with them sourced. -/
theorem graph_sub (S : Eid → Prop) (hS : ∀ g, S g → T.NotRacyAt ev g) :
    ∃ s, (s = some 2 ∨ s = none) ∧ Bs.graph (logS s) = G.latestAt τ S := by
  have hS' : ∀ g, S g → g = ⟨0, 4⟩ := fun g hg => notRacy_eq (hS g hg)
  by_cases h2 : S ⟨0, 4⟩
  · refine ⟨some 2, .inl rfl, ?_⟩
    show B.graph _ = _
    rw [graph_eq]
    refine graph_ext rfl (funext fun e => ?_) (co_eq (by decide +kernel))
    by_cases he : e = ⟨0, 4⟩
    · subst he
      have : (G.latestAt τ S).rf ⟨0, 4⟩ = some ⟨1, 0⟩ := by
        simp only [Graph.latestAt, h2, ite_true]
        exact T_onGraph.latestW_ev T_rank T_valid (w := 1) (by decide) T_not_racy (by decide)
      rw [this]
      decide +kernel
    · have : (G.latestAt τ S).rf e = none := by
        simp only [Graph.latestAt, show ¬ S e from fun h => he (hS' e h), ite_false]
      rw [this]
      show FVM.Concurrency.Graph.rfOf _ e = none
      rw [show FVM.Memory.Binding.rfList _ (PoolEv.src Prod.snd) (PoolEv.key Prod.snd)
        _ _ = [(⟨0, 4⟩, ⟨1, 0⟩)] from by decide +kernel]
      simp [FVM.Concurrency.Graph.rfOf, he]
  · refine ⟨none, .inr rfl, ?_⟩
    show B.graph _ = _
    rw [graph_eq]
    refine graph_ext (by show (graphL (logS none)).thr = G.thr; decide +kernel)
      (funext fun e => ?_) (co_eq (by decide +kernel))
    have : (G.latestAt τ S).rf e = none := by
      simp only [Graph.latestAt, show ¬ S e from fun h => h2 (hS' e h ▸ h), ite_false]
    rw [this]
    show FVM.Concurrency.Graph.rfOf _ e = none
    rw [show FVM.Memory.Binding.rfList _ (PoolEv.src Prod.snd) (PoolEv.key Prod.snd)
      _ _ = [] from by decide +kernel]
    rfl

/-- **The program realises the run**: its sourced reads are among the execution's non-racing
ones. -/
theorem realizes : StampedExec.Realizes Bs race .m0 G τ := by
  obtain ⟨s, hs, hg⟩ := graph_sub _ fun _ hg => T_onGraph.runSrc_notRacy T_hbInside hg
  rcases hs with rfl | rfl
  · obtain ⟨k, hk⟩ := reach_of_okLog run_src
    exact ⟨pick, poS 22, _, k, hk, hg⟩
  · obtain ⟨k, hk⟩ := reach_of_okLog run_none
    exact ⟨pick, poS 20, _, k, hk, hg⟩

/-! ## The program runs the execution, and DRF-SC -/

/-- **The program runs the execution.** -/
def runBy : T.RunBy Bs race .m0 where
  ev := ev
  G := G
  τ := τ
  onGraph := T_onGraph
  rank := T_rank
  src e _ h := by
    obtain ⟨rfl, h⟩ := h
    revert e
    decide
  val e _ w h := by
    obtain ⟨rfl, h⟩ := h
    revert e w
    decide +kernel
  hbInside := T_hbInside
  realizes := realizes

/-- **The execution's run is a whole run the binding accepts.** -/
theorem accepted' : ∃ (pk : {β : Type} → (q : Req Mode β) → Nat → Bs.D.Ch q) (po : POrc)
    (L : Lg), Bs.BehavesW race pk po .m0 L .run ∧ Bs.graph L = G.latestAt τ (G.runSrc τ rT) :=
  runBy.accepted T_valid rfl rfl rT_rfMono (fun _ _ _ _ _ _ => trivial) (.inl rfl)

/-- **Some accepted whole run races at `x`**: otherwise DRF-SC would make the execution
sequentially consistent there. -/
theorem exists_race : ∃ (pk : {β : Type} → (q : Req Mode β) → Nat → Bs.D.Ch q) (po : POrc)
    (L : Lg), Bs.BehavesW race pk po .m0 L .run ∧
      ∃ a a', (Bs.graph L).RaceR rT a a' ∧ (Bs.graph L).loc? a = some 0 :=
  Classical.byContradiction fun hno => T_not_sc (runBy.drf_sc_except T_valid rfl rfl rT_rfMono
    (fun _ _ _ _ _ _ => trivial) (.inl rfl) (fun y => y ≠ 0)
    (fun pk po L hB a a' _ hr hl hx => hno ⟨pk, po, L, hB, a, a', hr, hx ▸ hl⟩) 0
    (fun h => h rfl))

/-- **Some accepted whole run has a race**: otherwise DRF-SC over the whole runs would make the
execution sequentially consistent. -/
theorem exists_race' : ∃ (pk : {β : Type} → (q : Req Mode β) → Nat → Bs.D.Ch q) (po : POrc)
    (L : Lg), Bs.BehavesW race pk po .m0 L .run ∧ ∃ a a', (Bs.graph L).RaceR rT a a' :=
  Classical.byContradiction fun hno => T_not_sc (runBy.drf_sc T_valid rfl rfl rT_rfMono
    (fun _ _ _ _ _ _ => trivial) (.inl rfl)
    (fun pk po L hB a a' hr => hno ⟨pk, po, L, hB, a, a', hr⟩) 0)

/-! ## Under the rule that every read has a source -/

/-- **The toy bound to SC under `rT`, every read having a source.** -/
abbrev Bf : Binding (Req Mode) Empty Empty Mode Nat Nat Empty :=
  ToyLang.base ((SC.split .forbidden).underRule rT) rT Tid.enc

theorem run_srcF : okLog (runN (Bf.prog race pick) (poS 22) 10 (0, Bf.initCfg .m0)) =
    some (logS (some 2)) := by decide +kernel

theorem run_noneF : okLog (runN (Bf.prog race pick) (poS 20) 10 (0, Bf.initCfg .m0)) =
    some (logS none) := by decide +kernel

/-- **The program realises the run under `Bf`**, with the same logs. -/
theorem realizesF : StampedExec.Realizes Bf race .m0 G τ := by
  obtain ⟨s, hs, hg⟩ := graph_sub _ fun _ hg => T_onGraph.runSrc_notRacy T_hbInside hg
  rcases hs with rfl | rfl
  · obtain ⟨k, hk⟩ := reach_of_okLog run_srcF
    exact ⟨pick, poS 22, _, k, hk, hg⟩
  · obtain ⟨k, hk⟩ := reach_of_okLog run_noneF
    exact ⟨pick, poS 20, _, k, hk, hg⟩

/-- **The program runs the execution under `Bf`**: `Bf` differs from `Bs` in its model only. -/
def runByF : T.RunBy Bf race .m0 where
  ev := ev
  G := G
  τ := τ
  onGraph := T_onGraph
  rank := T_rank
  src := runBy.src
  val := runBy.val
  hbInside := T_hbInside
  realizes := realizesF

set_option synthInstance.maxSize 1024 in
/-- Every read of the run's graph has a write to its location before it: the main thread's. -/
theorem earlier : ∀ g, G.isR g → ∃ w, G.isW w ∧ G.sameLoc g w ∧ τ w < τ g := by
  intro g hg
  have key : ∀ g ∈ G.events, G.isR g → G.isW ⟨0, 0⟩ ∧ G.sameLoc g ⟨0, 0⟩ ∧ τ ⟨0, 0⟩ < τ g := by
    decide +kernel
  exact ⟨_, key g ((G.mem_events g).2 (G.mem_of_has hg)) hg⟩

/-- **The run is accepted with every read having a source**: the racing read gets the latest
write's value. -/
theorem acceptedF : ∃ (pk : {β : Type} → (q : Req Mode β) → Nat → Bf.D.Ch q) (po : POrc)
    (L : Lg), Bf.BehavesW race pk po .m0 L .run ∧ Bf.graph L = G.latestAt τ (G.runSrc τ rT) :=
  runByF.accepted T_valid rfl rfl rT_rfMono (fun _ _ _ _ _ _ => trivial) (.inr earlier)

end FVM.Tests.Memory.Binding.DRF.Stamped.Whole
