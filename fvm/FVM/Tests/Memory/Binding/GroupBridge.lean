import FVM.Libraries.Memory.Binding.GroupBridge
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.Binding.GroupBridge`: steps with one update group

* **The shape** (`Lab.GrpReadsFirst`): a step of updates only (an `n`-location read-modify-write),
  reads then updates then writes; every step that reads before it writes (`ReadsFirst`) too.
* **Convex groups are not enough** (`cross`): two updates of two locations each, `U` (threads `0`,
  locations `0`, `1`) and `V` (thread `1`, locations `2`, `3`), and two steps `[read 0; write 3]`
  (thread `2`) and `[read 2; write 1]` (thread `3`): thread `2` reads `U`'s first location and
  `V` reads thread `2`'s write at its second; thread `3` reads `V`'s first location and `U` reads
  thread `3`'s write at its second. The graph is well formed and SC with initial values accepts it
  (`cross_pre`); each group is convex in `(po ∪ rf)⁺` (`convex_U`, `convex_V`); yet `po ∪ rf ∪ sg`
  has a cycle through both groups (`cross_not_grpAcyclic`), the cycle of the four steps, each
  update entered at its second location and left at its first.
* **A rank on groups** (`exch`): an atomic store `S` of locations `0`, `1` (thread `0`), an update
  `U` of both reading `S` at each (thread `1`), and a read of both reading `U` (thread `2`), each
  access a group. `U` is entered at its second location from `S`'s second, which is no edge to
  `U`'s first; coherence orders `S`'s first location before `U`'s, so the groups' first events are
  ordered along every edge between groups, and the graph is acyclic up to them
  (`exch_grpAcyclic`, from `grpAcyclic_of_rfEntry` with a rank; `exch_grpAcyclic_sc`, from
  `grpAcyclic_of_sc`, SC's order with coherence).
* **Under SC, reads-from into an update is coherence** (`co_of_rf_sc`): `U` reads `S` at each
  location, so `S` is coherence-before `U` there, which SC's acceptance of `exch` alone gives.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.GroupBridgeTests

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
  FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## The shape of a step -/

/-- A two-location read-modify-write: two updates. -/
example : Lab.GrpReadsFirst [(.upd .sc 0 0 1 : L), .upd .sc 1 0 1] :=
  Lab.grpReadsFirst_of_upd (by decide)

/-- Reads, an update group, writes. -/
example : Lab.GrpReadsFirst ([(.rd .rlx 5 0 : L)] ++ [.upd .sc 0 0 1, .upd .sc 1 0 1] ++
    [.wr .rlx 6 1]) :=
  Lab.grpReadsFirst_of (by decide) (by decide) (by decide)

/-- A creation alone, entering and leaving: the shape of `ReadsFirst`. -/
example : Lab.GrpReadsFirst [(.spawn 2 : L)] :=
  Lab.ReadsFirst.grpReadsFirst (by decide)

/-! ## Deciding `po ∪ rf` on a small graph -/

/-- The graph's immediate `po ∪ rf` edges, decided on labels. -/
def porfB (G : FVM.Tests.Concurrency.Model.Gr) (a c : Eid) : Bool :=
  match G.lab a, G.lab c with
  | some la, some lc => RE.poStepB a la c lc || decide (G.rf c = some a)
  | _, _ => false

theorem porfB_of {G : FVM.Tests.Concurrency.Model.Gr} (hW : G.Wf) {a c : Eid} (h : G.porfStep a c) :
    porfB G a c = true := by
  rcases h with h | h
  · rw [← RE.den_poStep] at h
    obtain ⟨la, lc, ha, hc, h⟩ := h
    simp [porfB, ha, hc, h]
  · have hm := Graph.mem_of_rf hW h
    unfold porfB
    cases hla : G.lab a with
    | none => simp [Graph.mem, hla] at hm
    | some la =>
      cases hlc : G.lab c with
      | none => simp [Graph.mem, hlc] at hm
      | some lc =>
        change G.rf c = some a at h
        simp [h]

/-- **What a set `S` reaches stays in `F`**, when `F` takes every `po ∪ rf` successor of `S` and of
itself, checked on the events. -/
theorem reach_fwd {G : FVM.Tests.Concurrency.Model.Gr} (hW : G.Wf) {S F : List Eid}
    (hcl : ∀ x ∈ G.events, ∀ y ∈ G.events, porfB G x y = true → x ∈ S ++ F → y ∈ F)
    {a e : Eid} (h : Relation.TransGen G.porfStep a e) (ha : a ∈ S ++ F) : e ∈ F := by
  have step : ∀ x y, G.porfStep x y → x ∈ S ++ F → y ∈ F := fun x y hxy hx =>
    hcl x ((mem_events x).mpr (mem_of_porfStep hW hxy).1) y
      ((mem_events y).mpr (mem_of_porfStep hW hxy).2) (porfB_of hW hxy) hx
  induction h with
  | single h => exact step _ _ h ha
  | tail _ h ih => exact step _ _ h (List.mem_append_right _ ih)

/-- **What reaches a set `S` is in `Bw`**, when `Bw` takes every `po ∪ rf` predecessor of `S` and of
itself, checked on the events. -/
theorem reach_bwd {G : FVM.Tests.Concurrency.Model.Gr} (hW : G.Wf) {S Bw : List Eid}
    (hcl : ∀ x ∈ G.events, ∀ y ∈ G.events, porfB G x y = true → y ∈ S ++ Bw → x ∈ Bw)
    {e c : Eid} (h : Relation.TransGen G.porfStep e c) : c ∈ S ++ Bw → e ∈ Bw := by
  have step : ∀ x y, G.porfStep x y → y ∈ S ++ Bw → x ∈ Bw := fun x y hxy hy =>
    hcl x ((mem_events x).mpr (mem_of_porfStep hW hxy).1) y
      ((mem_events y).mpr (mem_of_porfStep hW hxy).2) (porfB_of hW hxy) hy
  induction h with
  | single h => exact step _ _ h
  | tail _ h ih => exact fun hc => ih (List.mem_append_right _ (step _ _ h hc))

/-- **A set convex by its forward and backward closures**: nothing both reached from it and
reaching it lies outside it. -/
theorem convex_of {G : FVM.Tests.Concurrency.Model.Gr} (hW : G.Wf) {S F Bw : List Eid}
    (hf : ∀ x ∈ G.events, ∀ y ∈ G.events, porfB G x y = true → x ∈ S ++ F → y ∈ F)
    (hb : ∀ x ∈ G.events, ∀ y ∈ G.events, porfB G x y = true → y ∈ S ++ Bw → x ∈ Bw)
    (hfb : ∀ e ∈ F, e ∈ Bw → e ∈ S) : G.Convex (· ∈ S) := fun _ _ _ ha hc hae hec =>
  hfb _ (reach_fwd hW hf hae (List.mem_append_left _ ha))
    (reach_bwd hW hb hec (List.mem_append_left _ hc))

/-! ## Convex groups that cross -/

/-- Thread `0`: the update `U` of locations `0` (from `0` to `1`) and `1` (from `2` to `1`);
thread `1`: the update `V` of locations `2` and `3`; thread `2`: read location `0`, write `3`;
thread `3`: read location `2`, write `1`. Thread `2` reads `U`'s first location, `V`'s second
reads thread `2`'s write; thread `3` reads `V`'s first, `U`'s second reads thread `3`'s write. -/
abbrev cross : FVM.Tests.Concurrency.Model.Gr :=
  mkG [[.upd .sc 0 0 1, .upd .sc 1 2 1], [.upd .sc 2 0 1, .upd .sc 3 2 1],
      [.rd .sc 0 1, .wr .sc 3 2], [.rd .sc 2 1, .wr .sc 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨2, 1⟩), (⟨3, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨3, 1⟩)]
    [(⟨3, 1⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨1, 1⟩)]

theorem cross_wf : cross.Wf := wfB_iff.mp (by decide +kernel)

/-- Every read of `cross` without a source returns `0`. -/
theorem cross_initVal : cross.InitVal fun _ => 0 := by
  intro r x v hrf _ hv
  have hall : ∀ e ∈ cross.events, cross.rf e = none →
      (cross.lab e).bind Lab.rval? = none ∨ (cross.lab e).bind Lab.rval? = some 0 := by
    decide +kernel
  cases hl : cross.lab r with
  | none => rw [hl] at hv; cases hv
  | some l =>
    rcases hall r ((mem_events r).mpr (mem_of_lab hl)) hrf with h | h <;> rw [h] at hv
    · cases hv
    · exact (Option.some.inj hv).symm

/-- **SC with initial values accepts `cross`**: `U`'s first location, `V`'s first, both reads,
both writes, then `U`'s second and `V`'s second. -/
theorem cross_pre : (SC.splitInit (O := Empty) fun _ => (0 : Nat)).pre cross :=
  ⟨cons_of_check (src := .anyValue) (by decide +kernel) (by decide +kernel), cross_initVal⟩

/-- The groups: the two events of `U`, the two events of `V`. -/
def sgX (a c : Eid) : Prop := a.tid = c.tid ∧ a.tid < 2 ∧ a.idx < 2 ∧ c.idx < 2

/-- **`U` is convex in `(po ∪ rf)⁺`**: it reaches thread `2` and `V`'s second event, which reach
nothing of it. -/
theorem convex_U : cross.Convex (· ∈ [⟨0, 0⟩, ⟨0, 1⟩]) :=
  convex_of (F := [⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩]) (Bw := [⟨0, 0⟩, ⟨3, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩])
    cross_wf (by decide +kernel) (by decide +kernel) (by decide)

/-- **`V` is convex in `(po ∪ rf)⁺`**, symmetrically. -/
theorem convex_V : cross.Convex (· ∈ [⟨1, 0⟩, ⟨1, 1⟩]) :=
  convex_of (F := [⟨1, 1⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨0, 1⟩]) (Bw := [⟨1, 0⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩])
    cross_wf (by decide +kernel) (by decide +kernel) (by decide)

/-- **The groups of `cross` are not convex together**: `U`'s first event leads to `V`'s through
thread `2` and `V`'s second event, and back through thread `3` and `U`'s second event. -/
theorem cross_not_grpAcyclic : ¬ cross.GrpAcyclic sgX := by
  intro h
  have uv : Relation.TransGen (cross.grpStep sgX) ⟨0, 0⟩ ⟨1, 0⟩ :=
    .tail (b := ⟨1, 1⟩) (.tail (b := ⟨2, 1⟩) (.tail (b := ⟨2, 0⟩)
      (.single (.inl (.inr (by decide))))
      (.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))))) (.inl (.inr (by decide))))
      (.inr ⟨rfl, by decide, by decide, by decide⟩)
  have vu : Relation.TransGen (cross.grpStep sgX) ⟨1, 0⟩ ⟨0, 0⟩ :=
    .tail (b := ⟨0, 1⟩) (.tail (b := ⟨3, 1⟩) (.tail (b := ⟨3, 0⟩)
      (.single (.inl (.inr (by decide))))
      (.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))))) (.inl (.inr (by decide))))
      (.inr ⟨rfl, by decide, by decide, by decide⟩)
  rcases h _ _ uv vu with h | ⟨h, -⟩
  · cases h
  · cases h

/-! ## A rank on groups -/

/-- Thread `0`: an atomic store `S` of `1` at locations `0` and `1`; thread `1`: an update `U` of
both from `1` to `2`, reading `S` at each; thread `2`: a read of both, reading `U`. Coherence: `S`
before `U` at both locations. -/
abbrev exch : FVM.Tests.Concurrency.Model.Gr :=
  mkG [[.wr .sc 0 1, .wr .sc 1 1], [.upd .sc 0 1 2, .upd .sc 1 1 2], [.rd .sc 0 2, .rd .sc 1 2]]
    [(⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem exch_wf : exch.Wf := wfB_iff.mp (by decide +kernel)

/-- SC accepts `exch`. -/
theorem exch_sc : FVM.Tests.Concurrency.Model.sc.cons .forbidden exch :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The groups: the store `S` and the update `U`, each an access that writes; the read is no
group. -/
def sgE (a c : Eid) : Prop := a.tid = c.tid ∧ a.tid < 2 ∧ a.idx < 2 ∧ c.idx < 2

/-- The first event of an event's group. -/
def repE (a : Eid) : Eid := if a.tid < 2 ∧ a.idx < 2 then ⟨a.tid, 0⟩ else a

/-- A rank along `po ∪ rf ∪ co` of `exch`'s events. -/
def rkE (a : Eid) : Nat := 2 * a.tid + a.idx

/-! ### The groups' facts -/

theorem repE_sg : ∀ a c, sgE a c → repE a = repE c := by
  rintro ⟨ta, ia⟩ ⟨tc, ic⟩ ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  subst h1
  simp [repE, h2, h3, h4]

theorem repE_inj : ∀ a c, repE a = repE c → a = c ∨ sgE a c := by
  rintro ⟨ta, ia⟩ ⟨tc, ic⟩ h
  unfold repE at h
  split at h <;> split at h <;> simp only [Eid.mk.injEq] at h
  · rename_i ha hc; dsimp only at ha hc; exact .inr ⟨h.1, ha.1, ha.2, hc.2⟩
  · rename_i ha hc; dsimp only at ha hc; obtain ⟨rfl, rfl⟩ := h; exact absurd ⟨ha.1, by omega⟩ hc
  · rename_i ha hc; dsimp only at ha hc; obtain ⟨rfl, rfl⟩ := h; exact absurd ⟨hc.1, by omega⟩ ha
  · obtain ⟨rfl, rfl⟩ := h; exact .inl rfl

theorem repE_tid (a : Eid) : (repE a).tid = a.tid := by unfold repE; split <;> rfl

theorem repE_le (a : Eid) : (repE a).idx ≤ a.idx := by unfold repE; split <;> simp

theorem repE_mem (a : Eid) (ha : exch.mem a) : exch.mem (repE a) := by
  unfold repE
  split
  · rename_i h
    have key : ∀ e ∈ exch.events, e.tid < 2 ∧ e.idx < 2 → exch.mem ⟨e.tid, 0⟩ := by
      decide +kernel
    exact key a ((mem_events a).mpr ha) h
  · exact ha

theorem repE_cont : ∀ a e : Eid, e.tid = a.tid → (repE a).idx ≤ e.idx → e.idx ≤ a.idx →
    e = a ∨ sgE e a := by
  rintro ⟨ta, ia⟩ ⟨te, ie⟩ h1 h2 h3
  simp only at h1 h2 h3
  unfold repE at h2
  split at h2
  · rename_i ha
    dsimp only at ha h2 h1 h3
    exact .inr ⟨h1, show te < 2 by omega, show ie < 2 by omega, ha.2⟩
  · simp only at h2
    exact .inl (by simp only [Eid.mk.injEq]; omega)

theorem repE_isW (c : Eid) (l : FVM.Tests.Concurrency.Model.L) (hc : repE c ≠ c) (hl : exch.lab c = some l) :
    l.isW = true := by
  have key : ∀ e ∈ exch.events, repE e ≠ e → ∀ l, exch.lab e = some l → l.isW = true := by
    decide +kernel
  exact key c ((mem_events c).mpr (mem_of_lab hl)) hc l hl

/-- **`exch` is acyclic up to its groups**: every edge of `po ∪ rf` increases the rank, and the one
reads-from edge into a group's second event, `S`'s second location to `U`'s, goes from `S` to `U`,
whose first events coherence orders (`grpAcyclic_of_rfEntry`, with a rank for the order). -/
theorem exch_grpAcyclic : exch.GrpAcyclic sgE := by
  have hord : Acyclic fun a c => rkE a < rkE c := by
    intro a h
    have : ∀ x y, Relation.TransGen (fun a c => rkE a < rkE c) x y → rkE x < rkE y := by
      intro x y h
      induction h with
      | single h => exact h
      | tail _ h ih => exact Nat.lt_trans ih h
    exact Nat.lt_irrefl _ (this a a h)
  refine grpAcyclic_of_rfEntry exch_wf repE (fun a c => rkE a < rkE c) hord ?_ repE_sg repE_inj
    repE_tid repE_le repE_mem repE_cont repE_isW ?_
  · intro a c h
    have hm := mem_of_porfStep exch_wf h
    have key : ∀ x ∈ exch.events, ∀ y ∈ exch.events, porfB exch x y = true → rkE x < rkE y := by
      decide +kernel
    exact key a ((mem_events a).mpr hm.1) c ((mem_events c).mpr hm.2) (porfB_of exch_wf h)
  · intro a c hrf hns hc
    have key : ∀ x ∈ exch.events, ∀ y ∈ exch.events, exch.rf y = some x → ¬ sgE x y →
        repE y ≠ y → rkE (repE x) < rkE (repE y) := by
      unfold sgE; decide +kernel
    have hm := mem_of_rf exch_wf hrf
    exact .single (key a ((mem_events a).mpr hm.2) c ((mem_events c).mpr hm.1) hrf hns hc)

/-- **And under SC with no rank** (`grpAcyclic_of_sc`): SC accepts `exch`, and the reads-from edge
into `U`'s second byte comes from `S`, whose first byte coherence orders before `U`'s, the shape one
coherence key per access gives. -/
theorem exch_grpAcyclic_sc : exch.GrpAcyclic sgE := by
  refine grpAcyclic_of_sc exch_sc exch_wf repE repE_sg repE_inj repE_tid repE_le repE_mem repE_cont
    repE_isW fun a c hrf hns hc => .inl ?_
  have key : ∀ x ∈ exch.events, ∀ y ∈ exch.events, exch.rf y = some x → ¬ sgE x y →
      repE y ≠ y → coOf [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)] (repE x) (repE y) = true := by
    unfold sgE; decide +kernel
  have hm := mem_of_rf exch_wf hrf
  exact (coOf_iff _ _).mp (key a ((mem_events a).mpr hm.2) c ((mem_events c).mpr hm.1) hrf hns hc)

/-- **Under SC, reads-from into an update is coherence** (`co_of_rf_sc`): `U` reads `S`'s second
location, so `S` is coherence-before `U` there. -/
example : exch.co ⟨0, 1⟩ ⟨1, 1⟩ :=
  co_of_rf_sc exch_sc exch_wf (by decide) ((has_iff _ _).mpr (by decide))

/-- **A program-order edge of `exch` between two groups leads from the first event of one to the
first event of the other** along `po ∪ rf` (`rep_of_poStep`). -/
example {a c : Eid} (h : exch.poStep a c) (hne : a ≠ c) (hns : ¬ sgE a c) :
    Relation.TransGen exch.porfStep (repE a) (repE c) :=
  rep_of_poStep repE exch.porfStep (fun _ _ h => h) repE_tid repE_le repE_mem repE_cont repE_isW h
    hne hns

/-- **A reads-from edge of `exch` leads from its source's group's first event to the reader**
(`rep_of_rf`): `S`'s first event, then `S`'s second location, to `U`'s second. -/
example : Relation.TransGen exch.porfStep (repE ⟨0, 1⟩) ⟨1, 1⟩ :=
  rep_of_rf repE exch.porfStep (fun _ _ h => h) repE_tid repE_le (mem_of_rf exch_wf
    (show exch.rf ⟨1, 1⟩ = some ⟨0, 1⟩ by decide)).2 (show exch.rf ⟨1, 1⟩ = some ⟨0, 1⟩ by decide)

end FVM.Tests.Memory.Binding.GroupBridgeTests
