import FVM.Libraries.Memory.Binding.DRF.Stamped.Graph
import FVM.Tests.Memory.Binding.DRF.Stamped

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Stamped.Graph`: the growing memory on a graph

The growing memory of `FVM.Tests.Memory.Binding.DRF.Stamped` (`grow`) on a graph of three threads
(`GG`): thread `0` writes the length and the byte, thread `1` updates the length, thread `2` reads
the length, then the byte. Under a rule whose order is the execution's happens-before carried over
to the graph, and under which two accesses act together when both are updates (`rHb`). The order is
not built from the graph: `GG` has no spawn, so its own program order orders no thread before
another, and under it the byte would race.

* the execution is on the graph (`grow_onGraph`), and the two orders agree (`hb_iff`);
* the check, racing in the execution, is a racing read of the graph (`racyReadR_check`), and back
  (`racy_check`, `racy_iff_check`); a write it may see in the graph is one it may see in the
  execution (`exists_maySee_check`);
* every race of the graph is at the length (`races_len`), from the execution's own races through
  `OnGraph.dataRace`, so the byte is sequentially consistent through the graph (`scAt_data`,
  `OnGraph.drf_sc_except`);
* since the length is not sequentially consistent, the graph has a race (`graph_racy`, from
  `OnGraph.drf_sc`);
* **the inclusion of the orders is needed** (`rAll_counter`): under a rule whose order relates every
  two events, the execution is still on the graph and the graph has no race, yet the length is not
  sequentially consistent.
-/

open FVM.Memory.Binding FVM.Concurrency

namespace FVM.Tests.Memory.Binding.DRF.Stamped.Graph

open FVM.Tests.Memory.Binding.DRF.Stamped (grow hbL grow_valid grow_races grow_racy
  grow_not_latest)

/-- the graph event of each event of `grow`, by its number -/
def evN : Nat → Eid
  | 0 => ⟨0, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨1, 0⟩
  | 3 => ⟨2, 0⟩
  | _ => ⟨2, 1⟩

/-- the graph event of each access of `grow`: one location per event -/
def ev (e : Fin 5) (_ : Fin 2) : Eid := evN e.val

/-- **The growing memory's graph**: no sources, no coherence; the races read neither. -/
abbrev GG : Graph Unit (Fin 2) Nat Empty where
  thr := [[.wr () 0 1, .wr () 1 0], [.upd () 0 1 2], [.rd () 0 1, .rd () 1 0]]
  rf _ := Option.none
  co _ _ := False

/-- `grow`'s happens-before, carried to the graph -/
def hbE : List (Eid × Eid) := hbL.map fun p => (evN p.1, evN p.2)

/-- **The rule**: its order is `grow`'s happens-before, and two updates act together. -/
abbrev rHb : RaceRule Unit (Fin 2) Nat Empty where
  hb _ a b := (a, b) ∈ hbE
  together _ l _ l' := l.isR && l.isW && l'.isR && l'.isW
  read := .model
  err _ _ := Option.none

set_option synthInstance.maxSize 1024 in
theorem grow_onGraph : grow.OnGraph ev GG rHb where
  inj := by simp only [StampedExec.Acc]; decide
  onto := by
    have key : ∀ g ∈ GG.events, ∀ x, GG.loc? g = some x → ∃ e, grow.Acc e x ∧ ev e x = g := by
      simp only [StampedExec.Acc]; decide
    intro g x hg
    exact key g ((GG.mem_events g).2 (GG.mem_of_loc? hg)) x hg
  loc := by simp only [StampedExec.Acc]; decide
  wr := by simp only [StampedExec.Acc]; decide
  rd := by simp only [StampedExec.Acc]; decide
  sync := by
    have key : ∀ a b x, grow.Acc a x → grow.Acc b x →
        ((GG.lab (ev a x)).bind fun la => (GG.lab (ev b x)).map fun lb =>
          rHb.together (ev a x).tid la (ev b x).tid lb) =
          some (decide (a.val = 2 ∧ b.val = 2)) := by
      simp only [StampedExec.Acc]; decide
    intro a b x la lb ha hb hla hlb
    have h := key a b x ha hb
    rw [hla, hlb] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
    show grow.sync a b ↔ (la.isR && la.isW && lb.isR && lb.isW) = true
    rw [h, decide_eq_true_iff]

set_option synthInstance.maxSize 1024 in
theorem hb_iff : ∀ a b x, grow.Acc a x → grow.Acc b x →
    (rHb.hb GG (ev a x) (ev b x) ↔ grow.hb a b) := by
  simp only [StampedExec.Acc]; decide

/-- **The check is a racing read of the graph**, as it is of the execution. -/
theorem racyReadR_check : GG.RacyReadR rHb (ev 3 0) :=
  grow_onGraph.racyReadR (fun a b x ha hb => (hb_iff a b x ha hb).1) (by decide) grow_racy

/-- **Every race of the graph is at the length**, as every data race of the execution is. -/
theorem races_len : ∀ a b x, GG.RaceR rHb a b → GG.loc? a = some x → x = 0 := by
  intro a b x hr hx
  obtain ⟨y, hay, hby⟩ := hr.2.1
  have hbx : GG.loc? b = some x := by rw [hby, ← hay, hx]
  obtain ⟨e, he, rfl⟩ := grow_onGraph.onto a x hx
  obtain ⟨e', he', rfl⟩ := grow_onGraph.onto b x hbx
  exact grow_races x e e' (grow_onGraph.dataRace (fun a b x ha hb => (hb_iff a b x ha hb).2)
    he he' hr)

/-- **The byte is sequentially consistent through the graph.** -/
theorem scAt_data : grow.ScAt 1 :=
  grow_onGraph.drf_sc_except (· = 0) (fun a b x _ ha hb => (hb_iff a b x ha hb).1) grow_valid
    races_len 1 (by decide)

/-- **The racing check of the graph races in the execution.** -/
theorem racy_check : grow.Racy 0 3 :=
  grow_onGraph.racy (fun a b x ha hb => (hb_iff a b x ha hb).2) (.inl (by decide)) racyReadR_check

/-- **The racing reads are the same**: the two orders agree. -/
theorem racy_iff_check : grow.Racy 0 3 ↔ GG.RacyReadR rHb (ev 3 0) :=
  grow_onGraph.racy_iff hb_iff (by decide)

set_option synthInstance.maxSize 1024 in
/-- **A write the check may see, there and back**: the grow. -/
theorem exists_maySee_check : ∃ w, grow.MaySee 0 3 w ∧ ev w 0 = ev 2 0 :=
  grow_onGraph.exists_maySee (fun a b x ha hb => (hb_iff a b x ha hb).2) (.inl (by decide))
    (grow_onGraph.maySee (fun a b x ha hb => (hb_iff a b x ha hb).1) (.inl (by decide))
      (by simp only [StampedExec.MaySee]; decide))

/-- **The graph has a race**: with none, DRF-SC through the graph would make the length
sequentially consistent. -/
theorem graph_racy : ∃ a b, GG.RaceR rHb a b :=
  Classical.byContradiction fun h => grow_not_latest
    (grow_onGraph.drf_sc (fun a b x ha hb => (hb_iff a b x ha hb).1) grow_valid
      (fun a b hr => h ⟨a, b, hr⟩) 0 3 0 (by decide))

/-- a rule whose order relates every two events -/
abbrev rAll : RaceRule Unit (Fin 2) Nat Empty := { rHb with hb := fun _ _ _ => True }

/-- **The inclusion of the orders is needed**: under `rAll` the execution is on the graph and the
graph has no race, but `rAll`'s order has an edge happens-before lacks (from the check to the
grow), and the length is not sequentially consistent. -/
theorem rAll_counter : grow.OnGraph ev GG rAll ∧ (∀ a b, ¬ GG.RaceR rAll a b) ∧
    ¬ (∀ a b x, grow.Acc a x → grow.Acc b x → rAll.hb GG (ev a x) (ev b x) → grow.hb a b) ∧
    ¬ grow.ScAt 0 :=
  ⟨⟨grow_onGraph.inj, grow_onGraph.onto, grow_onGraph.loc, grow_onGraph.wr, grow_onGraph.rd,
      grow_onGraph.sync⟩,
    fun _ _ hr => hr.2.2.2.2.1 trivial,
    fun h => absurd (h 3 2 0 (.inl (by decide)) (.inl (by decide)) trivial) (by decide),
    fun h => grow_not_latest (h 3 0 (by decide))⟩

end FVM.Tests.Memory.Binding.DRF.Stamped.Graph
