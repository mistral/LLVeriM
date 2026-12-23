import FVM.Libraries.Memory.Binding.DRF.Lift
import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.Rvwmo.PorfAcyclic

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Lift`: the lift, and measures that cannot be one

**C11's measure meets both hypotheses** for every program, so DRF-SC for programs
(`drf_scA`) is the lift's instance (`drf_scA_of_lift`).

**What a measure must leave out**, on two graphs of RVWMO, RISC-V's weak model
(`FVM.Libraries.Memory.WeakModels.Rvwmo`), which allows both:
* **store buffering** (`sbG`: each thread writes one location, then reads the other's initial
  value) is RVWMO-consistent and not SC. A measure that contains coherence (`comRule`) leaves no
  race in it, so graph-level DRF-SC fails under that measure (`not_graphDrfSc_com`); so does it
  under no races (`RaceRule.none`, `not_graphDrfSc_none`), where every two accesses act together.
* **load buffering** (`lbG`: each thread reads one location, then writes the other, each read
  reading the other thread's write) is RVWMO-consistent and not SC (`lbG_not_sc`). RVWMO's own
  order `(ppo ∪ rfe)⁺` orders every conflicting pair of it, so it is race-free under that order and
  graph-level DRF-SC fails with it as the measure (`not_graphDrfSc_rvHb`). Under program order, the
  measure of code with no synchronising access, it is racy (`lbG_racy`), and every closed prefix
  that keeps an event of thread `1` or `2` keeps all four (`lb_closed`): the prefix route finds no
  smaller racy graph.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (holds_of_check not_holds_of_check)

namespace FVM.Tests.Memory.Binding.DRF.Lift

open FVM.Concurrency Graph RE

/-! ## C11's measure -/

section C11
variable {Md X V O : Type} [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O}
  {src : Sourceless}

/-- **`drf_scA` through the lift**: C11's measure, H1 and H2 from RC11. -/
theorem drf_scA_of_lift (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFreeA rs src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) : G.RaceFreeA rs ∧ (SC.cat : Cat Md X V O).cons src G :=
  have h := RaceRule.c11_c11 rs .model fun _ _ => none
  have hl := P.drf_sc_of_witness (h.graphDrfSc hrs) (h.raceWitness hrs P)
    (fun H hr hW hsc => h.raceFreeR_iff.mpr (hdrf H hr hW hsc)) hP hG ⟨hc, hsync⟩
  ⟨h.raceFreeR_iff.mp hl.1, hl.2⟩

end C11

open FVM.Tests.Memory.WeakModels.Rvwmo FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-! ## Store buffering -/

def sbRf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]
def sbCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]
/-- store buffering: each thread writes one location, then reads the other's initial value -/
abbrev sbG : Graph RvMd Nat Nat Empty := mkG (annot sb) sbRf sbCo

theorem sbG_wf : sbG.Wf := wfB_iff.mp (by decide +kernel)

theorem sbG_rv : rv.cons .forbidden sbG := cons_of_check (by decide +kernel) (by decide +kernel)

theorem sbG_not_sc : ¬ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden sbG := fun h =>
  not_holds_of_check (ax := .acyclic (union po com)) (by decide +kernel) (by decide +kernel)
    (h.2.2 _ (by simp [SC.cat]))

/-- a measure containing coherence: `(po ∪ rf ∪ co ∪ fr)⁺`, nothing acting together -/
def comRule : RaceRule RvMd Nat Nat Empty where
  hb G := Relation.TransGen fun a b => G.po a b ∨ (com : RE RvMd Nat Nat Empty).den G a b
  together _ _ _ _ := false
  read := .model
  err _ _ := none

/-- **With coherence in the measure, graph-level DRF-SC fails for RVWMO.** -/
theorem not_graphDrfSc_com : ¬ GraphDrfSc (rv.cons .forbidden) comRule .forbidden := fun h =>
  sbG_not_sc (h sbG sbG_wf sbG_rv
    (raceFreeR_of_com_sub sbG_wf (fun _ _ hab => .single (.inr hab)) fun _ _ _ =>
      Relation.TransGen.trans))

/-- **Under no races, graph-level DRF-SC fails for RVWMO.** -/
theorem not_graphDrfSc_none :
    ¬ GraphDrfSc (rv.cons .forbidden) (RaceRule.none : RaceRule RvMd Nat Nat Empty) .forbidden :=
  fun h => sbG_not_sc (h sbG sbG_wf sbG_rv (raceFreeR_of_together fun _ _ _ _ => rfl))

/-! ## Load buffering -/

/-- LB is not SC: its `po ∪ rf` cycle (`lbG_cycle`) is inside SC's order. -/
theorem lbG_not_sc : ¬ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden lbG := fun hc =>
  lbG_cycle ((SC.porfAcyclic (Md := RvMd) (X := Nat) (V := Nat) (O := Empty) .forbidden).porf
    lbG lbG_wf hc)

/-- **Every closed prefix of LB that keeps an event of thread `1` or `2` keeps all four.** -/
theorem lb_closed {n : Nat → Nat} (hn : lbG.PorfClosed n) (h : 0 < n 1 ∨ 0 < n 2) :
    2 ≤ n 1 ∧ 2 ≤ n 2 := by
  have rf1 : lbG.porfStep ⟨2, 1⟩ ⟨1, 0⟩ := Or.inr rfl
  have rf2 : lbG.porfStep ⟨1, 1⟩ ⟨2, 0⟩ := Or.inr rfl
  rcases h with h | h
  · have h2 : 1 < n 2 := hn _ _ rf1 h
    have h1 : 1 < n 1 := hn _ _ rf2 (show 0 < n 2 by omega)
    omega
  · have h1 : 1 < n 1 := hn _ _ rf2 h
    have h2 : 1 < n 2 := hn _ _ rf1 (show 0 < n 1 by omega)
    omega

/-- the measure of code with no synchronising access: program order, two accesses acting together
when both are sequentially consistent -/
def poRule : RaceRule RvMd Nat Nat Empty where
  hb G := G.po
  together _ l _ l' := l.md ModeClass.sc && l'.md ModeClass.sc
  read := .model
  err _ _ := none

theorem lbG_not_po (a b : Eid)
    (h : (Ax.empty (inter po (stat fun x _ y _ => decide (x = a ∧ y = b))) :
      Ax RvMd Nat Nat Empty).holds lbG) (ha : lbG.mem a) (hb : lbG.mem b) : ¬ lbG.po a b := by
  intro hp
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
  exact h a b ⟨den_po ▸ hp, la, lb, hla, hlb, by simp⟩

/-- **LB is racy under program order**: thread `1`'s read of `x` and thread `2`'s write of `x`. -/
theorem lbG_racy : ¬ lbG.RaceFreeR poRule := fun hf => hf ⟨1, 0⟩ ⟨2, 1⟩
  ⟨by decide, ⟨0, rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
    lbG_not_po _ _ (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl,
    lbG_not_po _ _ (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl⟩

/-! ## RVWMO's own order is no measure -/

/-- RVWMO's own order `(ppo ∪ rfe)⁺` as a measure, nothing acting together (the strictest choice:
race freedom under it gives race freedom under any `together`) -/
def rvHbRule : RaceRule RvMd Nat Nat Empty where
  hb G := (rv.hb : RE RvMd Nat Nat Empty).den G
  together _ _ _ _ := false
  read := .model
  err _ _ := none

theorem rv_edge (a b : Eid)
    (h : ¬ (Ax.empty (inter (union FVM.Memory.WeakModels.Rvwmo.ppo rfe)
      (stat fun x _ y _ => decide (x = a ∧ y = b))) : Ax RvMd Nat Nat Empty).holds lbG) :
    rvHbRule.hb lbG a b := by
  simp only [Ax.holds] at h
  obtain ⟨x, hx⟩ := Classical.not_forall.mp h
  obtain ⟨y, hy⟩ := Classical.not_forall.mp hx
  obtain ⟨hxy, la, lb, -, -, hd⟩ := Classical.not_not.mp hy
  simp only [decide_eq_true_eq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  exact .single hxy

/-- the ordered pairs of `lbG` that RVWMO's order relates -/
def lbHb : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨2, 1⟩), (⟨2, 1⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨2, 0⟩),
    (⟨0, 1⟩, ⟨2, 0⟩)]

theorem lbHb_hb : ∀ p ∈ lbHb, rvHbRule.hb lbG p.1 p.2 := by
  have e1 := rv_edge ⟨0, 0⟩ ⟨2, 1⟩ (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e2 := rv_edge ⟨2, 1⟩ ⟨1, 0⟩ (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e3 := rv_edge ⟨0, 1⟩ ⟨1, 1⟩ (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e4 := rv_edge ⟨1, 1⟩ ⟨2, 0⟩ (not_holds_of_check (by decide +kernel) (by decide +kernel))
  intro p hp
  simp only [lbHb, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact Relation.TransGen.trans e1 e2
  · exact e3
  · exact e4
  · exact Relation.TransGen.trans e3 e4

/-- the conflicting pairs of `lbG` (distinct, one location, a write among them) that `lbHb`
orders in neither direction -/
def lbUnordered : RE RvMd Nat Nat Empty :=
  stat fun x la y lb => decide (x ≠ y) && la.loc?.isSome && decide (la.loc? = lb.loc?) &&
    (la.isW || lb.isW) && !(decide ((x, y) ∈ lbHb) || decide ((y, x) ∈ lbHb))

theorem lb_unordered : (Ax.empty lbUnordered).holds lbG :=
  holds_of_check (by decide +kernel) (by decide +kernel)

/-- **LB is race-free under RVWMO's own order**: every conflicting pair is ordered by
`(ppo ∪ rfe)⁺`. -/
theorem lbG_raceFree_rvHb : lbG.RaceFreeR rvHbRule := by
  rintro a b ⟨hne, ⟨x, hxa, hxb⟩, hw, -, hab, hba⟩
  obtain ⟨la, hla⟩ : ∃ la, lbG.lab a = some la := by
    unfold Graph.loc? at hxa; cases h : lbG.lab a <;> simp_all
  obtain ⟨lb, hlb⟩ : ∃ lb, lbG.lab b = some lb := by
    unfold Graph.loc? at hxb; cases h : lbG.lab b <;> simp_all
  have hxa' : la.loc? = some x := by simpa [Graph.loc?, hla] using hxa
  have hxb' : lb.loc? = some x := by simpa [Graph.loc?, hlb] using hxb
  have hw' : la.isW = true ∨ lb.isW = true := by
    rcases hw with ⟨l, hl, hl'⟩ | ⟨l, hl, hl'⟩
    · rw [hla] at hl; cases hl; exact .inl hl'
    · rw [hlb] at hl; cases hl; exact .inr hl'
  by_cases h1 : (a, b) ∈ lbHb
  · exact hab (lbHb_hb _ h1)
  by_cases h2 : (b, a) ∈ lbHb
  · exact hba (lbHb_hb _ h2)
  refine lb_unordered a b ⟨la, lb, hla, hlb, ?_⟩
  rcases hw' with h | h <;> simp [hne, hxa', hxb', h1, h2, h]

/-- **With RVWMO's own order as the measure, graph-level DRF-SC fails for RVWMO**: LB is
consistent, race-free under it, and not SC. -/
theorem not_graphDrfSc_rvHb : ¬ GraphDrfSc (rv.cons .forbidden) rvHbRule .forbidden :=
  fun h => lbG_not_sc (h lbG lbG_wf lbG_cons lbG_raceFree_rvHb)

end FVM.Tests.Memory.Binding.DRF.Lift
