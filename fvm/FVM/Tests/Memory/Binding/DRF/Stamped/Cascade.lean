import FVM.Libraries.Memory.Binding.DRF.Stamped.Accept

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Stamped.Accept`: a cascade of sources

A rule whose order reads the sources (`rS`): program order, and reads-from at `x` from thread `0`
into thread `1`, closed transitively; accesses at `x` by threads other than `2` act together. It
grows with the sources (`rS_rfMono`). The execution (`Tx`; `x = 0`, `y = 1`, time stamps the event
numbers): thread `0` writes `y := 1` (event `0`) and `x := 1` (event `1`); thread `2` writes
`x := 2` (event `2`); thread `1` reads `x` from event `1`, synchronising with it (event `3`), then
`y` from event `0` (event `4`). The read of `x` races with thread `2`'s write; the read of `y` does
not race, since the synchronisation orders event `0` before it. Its only data races are at `x`, so
it is sequentially consistent at `y` (`T_scAt_y`).

* **The fixpoint sources no read** (`runSrc_empty`): with the read of `x` sourced, it takes thread
  `2`'s write, the latest in the rank, which gives no edge from thread `0`; unsourced, it gives none
  either; and without that edge the read of `y` races. So the run's sourced reads are a strict
  subset of the execution's non-racing reads (`runSrc_strict`), and sourcing those instead is
  rejected (`latestAt_notRacy_rejected`), as is every choice that sources the read of `y`
  (`every_S_rejected`).
* **The run is accepted**, under either rule for sourceless reads (`run_accepted_any`,
  `run_accepted_forbidden`).
* **The run races at `y`** (`run_race_y`): DRF-SC through the run's graph, with `x` exempt, does not
  apply (`drf_hrace_fails`), though the execution is sequentially consistent at `y`.
-/

open FVM.Memory.Binding FVM.Concurrency Graph

namespace FVM.Tests.Memory.Binding.DRF.Stamped.Cascade

def hbL : List (Nat × Nat) := [(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (3, 4)]
def wrL : List (Nat × Nat) := [(0, 1), (1, 0), (2, 0)]
def rdL : List (Nat × Nat) := [(3, 0), (4, 1)]
def rfL : List (Nat × Nat × Nat) := [(3, 0, 1), (4, 1, 0)]

/-- thread `0`'s write of `x` and thread `1`'s read of it (events `1`, `3`) synchronise -/
def syncB (a b : Nat) : Bool := (a == 1 || a == 3) && (b == 1 || b == 3)

abbrev Tx : StampedExec (Fin 5) (Fin 2) where
  t e := e.val
  t_inj _ _ h := Fin.ext h
  hb a b := (a.val, b.val) ∈ hbL
  hb_trans := by decide
  hb_tot := by decide
  wr e x := (e.val, x.val) ∈ wrL
  rd e x := (e.val, x.val) ∈ rdL
  sync a b := syncB a.val b.val = true
  sync_symm := by decide
  sync_trans := by decide
  rf r x w := (r.val, x.val, w.val) ∈ rfL

set_option synthInstance.maxSize 1024 in
theorem T_valid : Tx.Valid := by
  simp only [StampedExec.Valid, StampedExec.HbCons, StampedExec.ScLastVisible]
  decide

set_option synthInstance.maxSize 1024 in
theorem T_racy_b0 : Tx.Racy 0 3 :=
  ⟨3, 2, .inl rfl, .inr (by simp only [StampedExec.MaySee]; decide), by
    simp only [StampedExec.DataRace, StampedExec.Acc]; decide⟩

set_option synthInstance.maxSize 1024 in
theorem T_notRacy_b1 : ¬ Tx.Racy 1 4 := by
  simp only [StampedExec.Racy, StampedExec.MaySee, StampedExec.DataRace, StampedExec.Acc]
  decide

set_option synthInstance.maxSize 1024 in
theorem T_races : ∀ x a b, Tx.DataRace x a b → x = 0 := by
  simp only [StampedExec.DataRace, StampedExec.Acc]
  decide

/-- in `Tx` itself, y is sequentially consistent (no data race at y) -/
theorem T_scAt_y : Tx.ScAt 1 := Tx.drf_sc_except (· = 0) T_valid T_races 1 (by decide)

theorem T_src : ∀ e x, Tx.rd e x → ∃ w, Tx.rf e x w := by decide

def evN : Nat → Eid
  | 0 => ⟨0, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨2, 0⟩
  | 3 => ⟨1, 0⟩
  | _ => ⟨1, 1⟩

def ev (e : Fin 5) (_ : Fin 2) : Eid := evN e.val

abbrev GG : Graph Unit (Fin 2) Nat Empty where
  thr := [[.wr () 1 1, .wr () 0 1], [.rd () 0 1, .rd () 1 1], [.wr () 0 2]]
  rf _ := Option.none
  co _ _ := False

/-- the rule's base edges: program order, and reads-from at `x` from thread `0` into thread `1` -/
def baseR (G : Graph Unit (Fin 2) Nat Empty) : Rel := fun a b =>
  G.po a b ∨ (G.rf b = some a ∧ G.loc? b = some 0 ∧ a.tid = 0 ∧ b.tid = 1)

/-- **The rule**: its order is the transitive closure of the base edges, so it grows with the
sources; accesses at `x` by threads other than `2` act together. -/
abbrev rS : RaceRule Unit (Fin 2) Nat Empty where
  hb G := Relation.TransGen (baseR G)
  together t l t' l' := decide (l.loc? = some 0 ∧ l'.loc? = some 0 ∧ t ≠ 2 ∧ t' ≠ 2)
  read := .inst fun _ _ _ => True
  err _ _ := Option.none

theorem rS_rfMono : rS.RfMono := by
  intro G G' hthr _ hrf a b hab
  have hlab : ∀ e, G'.lab e = G.lab e := fun e => by unfold Graph.lab; rw [hthr]
  have hpo : ∀ a b, G.po a b → G'.po a b := fun a b h =>
    transGen_mono (fun a b ⟨la, lb, h1, h2, h3⟩ =>
      ⟨la, lb, (hlab a).trans h1, (hlab b).trans h2, h3⟩) h
  have hloc : ∀ e, G'.loc? e = G.loc? e := fun e => by unfold Graph.loc?; rw [hlab]
  exact transGen_mono (fun a b h => by
    rcases h with hp | ⟨h1, h2, h3, h4⟩
    · exact .inl (hpo a b hp)
    · exact .inr ⟨hrf _ _ h1, (hloc b).trans h2, h3, h4⟩) hab

def poE : List (Eid × Eid) := [(⟨0, 0⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

theorem transGen_sub_list {R : Rel} {L : List (Eid × Eid)} (hR : ∀ a b, R a b → (a, b) ∈ L)
    (hL : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.1 → (p.1, q.2) ∈ L) {a b : Eid}
    (h : Relation.TransGen R a b) : (a, b) ∈ L := by
  induction h with
  | single h => exact hR _ _ h
  | tail _ h ih => exact hL _ ih _ (hR _ _ h) rfl

theorem po_sub {a b : Eid} (h : GG.po a b) : (a, b) ∈ poE := by
  have step : ∀ a ∈ GG.events, ∀ b ∈ GG.events,
      ((GG.lab a).bind fun la => (GG.lab b).map fun lb => RE.poStepB a la b lb) = some true →
        (a, b) ∈ poE := by decide
  have hstep : ∀ a b, GG.poStep a b → (a, b) ∈ poE := by
    rintro a b ⟨la, lb, ha, hb, he⟩
    refine step a ((GG.mem_events a).2 (GG.mem_of_lab ha)) b
      ((GG.mem_events b).2 (GG.mem_of_lab hb)) ?_
    simp [ha, hb, RE.poStepB_iff.mpr he]
  exact transGen_sub_list hstep (by decide) h

/-- **The rule's order on any graph with `GG`'s labels** lies in any transitive list containing
program order and the graph's qualifying reads-from edges. -/
theorem hb_sub {H : Graph Unit (Fin 2) Nat Empty} (hthr : H.thr = GG.thr) {L : List (Eid × Eid)}
    (hpo : ∀ p ∈ poE, p ∈ L) (hL : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.1 → (p.1, q.2) ∈ L)
    (hrf : ∀ a b, H.rf b = some a → H.loc? b = some 0 → a.tid = 0 → b.tid = 1 → (a, b) ∈ L)
    {a b : Eid} (h : rS.hb H a b) : (a, b) ∈ L := by
  have hlab : ∀ e, H.lab e = GG.lab e := fun e => by unfold Graph.lab; rw [hthr]
  have hpo' : ∀ a b, H.po a b → GG.po a b := fun a b h =>
    transGen_mono (fun a b ⟨la, lb, h1, h2, h3⟩ =>
      ⟨la, lb, (hlab a).symm.trans h1, (hlab b).symm.trans h2, h3⟩) h
  exact transGen_sub_list (R := baseR H) (fun a b hab => by
    rcases hab with hp | ⟨h1, h2, h3, h4⟩
    · exact hpo _ (po_sub (hpo' a b hp))
    · exact hrf a b h1 h2 h3 h4) hL h

theorem reads_GG : ∀ e, GG.isR e → e = ⟨1, 0⟩ ∨ e = ⟨1, 1⟩ := by
  have key : ∀ e ∈ GG.events, GG.isR e → e = ⟨1, 0⟩ ∨ e = ⟨1, 1⟩ := by decide
  intro e he
  exact key e ((GG.mem_events e).2 (GG.mem_of_has he)) he

theorem locx_tid1 : ∀ b, GG.loc? b = some 0 → b.tid = 1 → b = ⟨1, 0⟩ := by
  have key : ∀ b ∈ GG.events, GG.loc? b = some 0 → b.tid = 1 → b = ⟨1, 0⟩ := by decide
  intro b hb
  exact key b ((GG.mem_events b).2 (GG.mem_of_loc? hb)) hb

/-- **The rank**: thread `0`'s writes, thread `2`'s write, then thread `1`'s reads -/
def τ (e : Eid) : Nat := if e.tid = 0 then e.idx else if e.tid = 1 then 3 + e.idx else 2 + e.idx

/-- With the read of `x` unsourced, the rule's order on `GG.latestAt τ S` is program order. -/
theorem hb_po (S : Eid → Prop) (hS : ¬ S ⟨1, 0⟩) {a b : Eid}
    (h : rS.hb (GG.latestAt τ S) a b) : (a, b) ∈ poE :=
  hb_sub (H := GG.latestAt τ S) rfl (fun _ h => h) (by decide) (fun a b h1 h2 _ h4 => by
    have hb := locx_tid1 b h2 h4
    subst hb
    simp only [Graph.latestAt, hS, ite_false] at h1
    cases h1) h

/-- **Under program order alone, the read of `x` races with thread `2`'s write, and the read of `y`
with thread `0`'s.** -/
theorem racy_of_po (S : Eid → Prop)
    (hb : ∀ a b, rS.hb (GG.latestAt τ S) a b → (a, b) ∈ poE) :
    (GG.latestAt τ S).RaceR rS ⟨1, 0⟩ ⟨2, 0⟩ ∧ (GG.latestAt τ S).RacyReadR rS ⟨1, 0⟩ ∧
    (GG.latestAt τ S).RaceR rS ⟨1, 1⟩ ⟨0, 0⟩ ∧ (GG.latestAt τ S).RacyReadR rS ⟨1, 1⟩ := by
  have r0 : (GG.latestAt τ S).RaceR rS ⟨1, 0⟩ ⟨2, 0⟩ :=
    ⟨by decide, (by decide : GG.sameLoc ⟨1, 0⟩ ⟨2, 0⟩), .inr (by decide : GG.isW ⟨2, 0⟩),
      ⟨.rd () 0 1, .wr () 0 2, rfl, rfl, by decide⟩,
      fun h => absurd (hb _ _ h) (by decide), fun h => absurd (hb _ _ h) (by decide)⟩
  have s0 : (GG.latestAt τ S).MaySee (rS.hb (GG.latestAt τ S)) ⟨1, 0⟩ ⟨2, 0⟩ :=
    ⟨(by decide : GG.isW ⟨2, 0⟩), (by decide : GG.sameLoc ⟨1, 0⟩ ⟨2, 0⟩),
      fun h => absurd (hb _ _ h) (by decide),
      fun _ _ _ h1 h2 => absurd (hb _ _ (Relation.TransGen.trans h1 h2)) (by decide)⟩
  have r1 : (GG.latestAt τ S).RaceR rS ⟨1, 1⟩ ⟨0, 0⟩ :=
    ⟨by decide, (by decide : GG.sameLoc ⟨1, 1⟩ ⟨0, 0⟩), .inr (by decide : GG.isW ⟨0, 0⟩),
      ⟨.rd () 1 1, .wr () 1 1, rfl, rfl, by decide⟩,
      fun h => absurd (hb _ _ h) (by decide), fun h => absurd (hb _ _ h) (by decide)⟩
  have s1 : (GG.latestAt τ S).MaySee (rS.hb (GG.latestAt τ S)) ⟨1, 1⟩ ⟨0, 0⟩ :=
    ⟨(by decide : GG.isW ⟨0, 0⟩), (by decide : GG.sameLoc ⟨1, 1⟩ ⟨0, 0⟩),
      fun h => absurd (hb _ _ h) (by decide),
      fun _ _ _ h1 h2 => absurd (hb _ _ (Relation.TransGen.trans h1 h2)) (by decide)⟩
  exact ⟨r0, ⟨(by decide : GG.isR ⟨1, 0⟩), _, _, .inl rfl, .inr s0, r0⟩, r1,
    ⟨(by decide : GG.isR ⟨1, 1⟩), _, _, .inl rfl, .inr s1, r1⟩⟩

/-! ## The hypotheses of `OnGraph.run_accepted` -/

set_option synthInstance.maxSize 1024 in
theorem onGraph : Tx.OnGraph ev GG rS where
  inj := by simp only [StampedExec.Acc]; decide
  onto := by
    have key : ∀ g ∈ GG.events, ∀ x, GG.loc? g = some x → ∃ e, Tx.Acc e x ∧ ev e x = g := by
      simp only [StampedExec.Acc]; decide
    intro g x hg
    exact key g ((GG.mem_events g).2 (GG.mem_of_loc? hg)) x hg
  loc := by simp only [StampedExec.Acc]; decide
  wr := by simp only [StampedExec.Acc]; decide
  rd := by simp only [StampedExec.Acc]; decide
  sync := by
    have key : ∀ a b x, Tx.Acc a x → Tx.Acc b x →
        ((GG.lab (ev a x)).bind fun la => (GG.lab (ev b x)).map fun lb =>
          rS.together (ev a x).tid la (ev b x).tid lb) =
          some (syncB a.val b.val) := by
      simp only [StampedExec.Acc]; decide
    intro a b x la lb ha hb hla hlb
    have h := key a b x ha hb
    rw [hla, hlb] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
    show syncB a.val b.val = true ↔
      decide (la.loc? = some 0 ∧ lb.loc? = some 0 ∧ (ev a x).tid ≠ 2 ∧ (ev b x).tid ≠ 2) = true
    rw [h]

theorem po_rank : ∀ a b, GG.po a b → τ a < τ b := by
  intro a b h
  have key : ∀ p ∈ poE, τ p.1 < τ p.2 := by decide
  exact key _ (po_sub h)

set_option synthInstance.maxSize 1024 in
theorem rank : Tx.Rank ev GG τ where
  inj := by
    have key : ∀ a ∈ GG.events, ∀ b ∈ GG.events, τ a = τ b → a = b := by decide
    exact fun a b ha hb => key a ((GG.mem_events a).2 ha) b ((GG.mem_events b).2 hb)
  tot := by simp only [StampedExec.Acc]; decide
  po := po_rank
  cau a b h := absurd h (GG.not_cau_of_check (by decide) a b)

/-- `Tx`'s happens-before, carried to the graph -/
def hbE : List (Eid × Eid) := hbL.map fun p => (evN p.1, evN p.2)

set_option synthInstance.maxSize 1024 in
theorem hbInside : Tx.HbInside ev GG rS τ := by
  intro a b x ha hb h
  have rf_in : ∀ (e : Fin 5) (x : Fin 2) (u : Fin 5), Tx.rf e x u → (ev u x, ev e x) ∈ hbE := by
    decide
  have key : ∀ a b x, Tx.Acc a x → Tx.Acc b x → (ev a x, ev b x) ∈ hbE → Tx.hb a b := by
    simp only [StampedExec.Acc]; decide
  refine key a b x ha hb (hb_sub (H := GG.latestAt τ (Tx.NotRacyAt ev)) rfl (by decide) (by decide)
    (fun a' b' h1 _ _ _ => ?_) h)
  obtain ⟨e, u, y, rfl, rfl, hrf⟩ := onGraph.latestAt_src rank T_valid T_src (fun _ => id) h1
  exact rf_in e y u hrf

theorem hval : ∀ e x w, Tx.rf e x w →
    (GG.lab (ev e x)).bind Lab.rval? = (GG.lab (ev w x)).bind Lab.wval? := by decide

/-! ## The run's sourced reads are empty, though the read of `y` does not race in `Tx` -/

/-- **The run sources no read**: with none sourced, both reads race. -/
theorem runSrc_empty (g : Eid) : ¬ GG.runSrc τ rS g := fun h =>
  runSrc_le (S := fun _ => False) (fun e hR hn => by
    rcases reads_GG e hR with rfl | rfl
    · exact hn (racy_of_po _ (fun _ _ => hb_po _ id)).2.1
    · exact hn (racy_of_po _ (fun _ _ => hb_po _ id)).2.2.2) h

theorem notRacyAt_b1 : Tx.NotRacyAt ev (ev 4 1) := ⟨4, 1, rfl, by decide, T_notRacy_b1⟩

theorem not_runSrc_b1 : ¬ GG.runSrc τ rS (ev 4 1) := runSrc_empty _

/-- the read of `y` races in the run's graph -/
theorem run_racy_b1 : (GG.latestAt τ (GG.runSrc τ rS)).RacyReadR rS (ev 4 1) :=
  (racy_of_po _ (fun _ _ => hb_po _ (runSrc_empty _))).2.2.2

theorem runSrc_iff_b1 : ¬ (GG.isR (ev 4 1) ∧
    ¬ (GG.latestAt τ (GG.runSrc τ rS)).RacyReadR rS (ev 4 1)) :=
  fun h => not_runSrc_b1 ((runSrc_iff rS_rfMono).2 h)

/-! ## The run is accepted -/

set_option synthInstance.maxSize 1024 in
theorem run_accepted_any :
    (GG.latestAt τ (GG.runSrc τ rS)).Wf ∧ (GG.latestAt τ (GG.runSrc τ rS)).RaceRuleOk rS
      (fun _ _ _ => True) ((SC.cat : Cat Unit (Fin 2) Nat Empty).cons .anyValue) :=
  onGraph.run_accepted rank T_valid T_src hval rS_rfMono hbInside
    (fun _ _ _ _ _ _ => trivial) (.inl rfl)

theorem earlier_write : ∀ g, GG.isR g → ∃ w, GG.isW w ∧ GG.sameLoc g w ∧ τ w < τ g := by
  intro g hg
  rcases reads_GG g hg with rfl | rfl
  · exact ⟨⟨0, 1⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨0, 0⟩, by decide, by decide, by decide⟩

set_option synthInstance.maxSize 1024 in
theorem run_accepted_forbidden :
    (GG.latestAt τ (GG.runSrc τ rS)).Wf ∧ (GG.latestAt τ (GG.runSrc τ rS)).RaceRuleOk rS
      (fun _ _ _ => True) ((SC.cat : Cat Unit (Fin 2) Nat Empty).cons .forbidden) :=
  onGraph.run_accepted rank T_valid T_src hval rS_rfMono hbInside
    (fun _ _ _ _ _ _ => trivial) (.inr earlier_write)

/-! ## Sourcing the execution's own non-racing reads is not accepted -/

theorem notRacy_b0 : ¬ Tx.NotRacyAt ev ⟨1, 0⟩ := by
  rintro ⟨e, x, he, hr, hn⟩
  have key : ∀ (e : Fin 5) (x : Fin 2), ev e x = ⟨1, 0⟩ → Tx.rd e x → e = 3 ∧ x = 0 := by decide
  obtain ⟨rfl, rfl⟩ := key e x he hr
  exact hn T_racy_b0

theorem latestAt_notRacy_rejected (src : Sourceless) :
    ¬ (GG.latestAt τ (Tx.NotRacyAt ev)).RaceRuleOk rS (fun _ _ _ => True)
      ((SC.cat : Cat Unit (Fin 2) Nat Empty).cons src) := by
  rintro ⟨h1, -⟩
  have hr := (racy_of_po (Tx.NotRacyAt ev) (fun _ _ => hb_po _ notRacy_b0)).2.2.2
  have hnone := (h1 _ hr).1
  have hl : GG.latestW τ (ev 4 1) = some (ev 0 1) :=
    onGraph.latestW_ev rank T_valid (by decide) T_notRacy_b1 (by decide)
  have hs : Tx.NotRacyAt ev ⟨1, 1⟩ := notRacyAt_b1
  simp only [Graph.latestAt, hs, ite_true] at hnone
  rw [show (⟨1, 1⟩ : Eid) = ev 4 1 from rfl, hl] at hnone
  cases hnone

/-- **The run's sourced reads are a strict subset of the execution's non-racing reads.** -/
theorem runSrc_strict : (∀ g, GG.runSrc τ rS g → Tx.NotRacyAt ev g) ∧
    ∃ g, Tx.NotRacyAt ev g ∧ ¬ GG.runSrc τ rS g :=
  ⟨fun _ hg => onGraph.runSrc_notRacy hbInside hg, _, notRacyAt_b1,
    not_runSrc_b1⟩

/-- In the rank, the read of `x` takes thread `2`'s write, not thread `0`'s. -/
theorem latestW_b0 : GG.latestW τ ⟨1, 0⟩ = some ⟨2, 0⟩ :=
  latestW_eq rank.inj (onGraph.isLatest rank (x := 0) (e := 3) (w := 2) (.inl (by decide))
    (by decide) (by simp only [StampedExec.Latest]; decide))

/-- **Whatever reads are sourced, the rule's order on the run is program order**: the read of `x`,
sourced, takes thread `2`'s write, which gives no edge from thread `0`. -/
theorem hb_po_all (S : Eid → Prop) {a b : Eid} (h : rS.hb (GG.latestAt τ S) a b) :
    (a, b) ∈ poE :=
  hb_sub (H := GG.latestAt τ S) rfl (fun _ h => h) (by decide) (fun a b h1 h2 h3 h4 => by
    have hb := locx_tid1 b h2 h4
    subst hb
    by_cases hS : S ⟨1, 0⟩
    · simp only [Graph.latestAt, hS, ite_true, latestW_b0, Option.some.injEq] at h1
      subst h1
      exact absurd h3 (by decide)
    · simp only [Graph.latestAt, hS, ite_false] at h1
      cases h1) h

/-- **No choice of sourced reads that sources the read of `y` is accepted** in the rank `τ`. -/
theorem every_S_rejected (S : Eid → Prop) (hS : S ⟨1, 1⟩) (src : Sourceless) :
    ¬ (GG.latestAt τ S).RaceRuleOk rS (fun _ _ _ => True)
      ((SC.cat : Cat Unit (Fin 2) Nat Empty).cons src) := by
  rintro ⟨h1, -⟩
  have hr := (racy_of_po S (fun _ _ => hb_po_all S)).2.2.2
  have hnone := (h1 _ hr).1
  have hl : GG.latestW τ (ev 4 1) = some (ev 0 1) :=
    onGraph.latestW_ev rank T_valid (by decide) T_notRacy_b1 (by decide)
  simp only [Graph.latestAt, hS, ite_true] at hnone
  rw [show (⟨1, 1⟩ : Eid) = ev 4 1 from rfl, hl] at hnone
  cases hnone

/-! ## DRF-SC through the run's graph, `x` exempt -/

theorem run_hsub : ∀ a b x, ¬ (x = 0) → Tx.Acc a x → Tx.Acc b x →
    rS.hb (GG.latestAt τ (GG.runSrc τ rS)) (ev a x) (ev b x) → Tx.hb a b :=
  fun a b x _ => onGraph.runSrc_hb rS_rfMono hbInside a b x

theorem run_race_y : (GG.latestAt τ (GG.runSrc τ rS)).RaceR rS (ev 4 1) (ev 0 1) :=
  (racy_of_po _ (fun _ _ => hb_po _ (runSrc_empty _))).2.2.1

/-- **The race hypothesis of `OnGraph.drf_sc_except` fails with x exempt**: the run races at y. -/
theorem drf_hrace_fails :
    ¬ ∀ a b x, (GG.latestAt τ (GG.runSrc τ rS)).RaceR rS a b →
      (GG.latestAt τ (GG.runSrc τ rS)).loc? a = some x → x = 0 := fun h =>
  absurd (h _ _ 1 run_race_y rfl) (by decide)

end FVM.Tests.Memory.Binding.DRF.Stamped.Cascade
