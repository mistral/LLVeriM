import FVM.Libraries.Memory.Binding.Bridge
import FVM.Libraries.Concurrency.Pool.Local

/-!
# The bridge over update groups: steps that read before they write but for one group

The bridge over whole steps (`FVM.Libraries.Memory.Binding.Bridge`, `prefixReachable_wholeB`) needs
the steps of a log acyclic along `po ∪ rf` (`BlockAcyclic`), which a step whose labels read before
they write gives (`Lab.ReadsFirst`, `blockAcyclic_of_readsFirst`). That shape admits at most one
label at which an edge may both enter and leave the step, so a step that logs a read-modify-write as
several updates, one per location it touches, fails it: an update may be entered at its second
location and left at its first. This module lets a step have one **update group**, its updates,
between its reads and its writes (`Lab.GrpReadsFirst`), and asks the graph to keep each group whole
along `po ∪ rf`.

**Groups in the graph** (`Graph.GrpAcyclic`): with a relation `sg` that relates two events of one
group, every cycle of `po ∪ rf ∪ sg` stays inside one group (two events on it are equal or
related by `sg`). It makes each group convex in `(po ∪ rf)⁺` (`Graph.GrpAcyclic.convex`): no path
leaves a group and comes back to it. **Convexity of each group alone is not enough**: two groups,
each entered at its second event and left at its first, can form a cycle of steps that is no cycle
of events, each group convex (`FVM.Tests.Memory.Binding.GroupBridge`, `cross`). The
groups must be convex together, which is what `GrpAcyclic` asks. A rank on the events constant on
each group and increasing along every edge of `po ∪ rf` between two groups gives it
(`grpAcyclic_of_rep`). For groups that are runs of consecutive events of a thread, their events
after the first writes, the first event is such a rank in any acyclic order containing `po ∪ rf`,
once every reads-from edge into a later event of a group leads from the source's group's first
event to the group's (`grpAcyclic_of_rfEntry`); under SC the order can include coherence, so a
source whose group's first event is coherence-before the group's qualifies (`grpAcyclic_of_sc`),
which one coherence key per access gives two accesses of one extent.

**Steps** (`blockAcyclic_of_grpReadsFirst`). A step of this shape has a **pivot**
(`GBlockPivot`): a labelled entry with every entry that may leave at or after it, and every entry
that may enter at or before it, or else an update of the group, the pivot then an update of the
group too. A step of a cycle of steps leads from pivot to pivot along `po ∪ rf ∪ sg`
(`gpivot_step`), when `sg` relates every two updates of one step (`BlkUpd`); a cycle of steps is
then a cycle of `po ∪ rf ∪ sg` through the pivots of two different steps, which `GrpAcyclic`
excludes when `sg` relates only events of one step. `sg := BlkUpd` itself qualifies
(`blockAcyclic_of_grpReadsFirst_blk`); an instance may name its groups otherwise (the locations of
one access), and then shows that they are its steps' updates.

**Under SC, reads-from into a writing event is coherence** (`Graph.co_of_rf_sc`): the source is
coherence-before the event that reads it, the fact the rank needs of a source of an instance's
access of the same extent.

**The moves extend what the guessing memory reaches** (`move_greaches`, `greaches_of_moves`): when
every step's memory events extend each log the guessing memory reaches, every move does, faulting or
not, so the moves of a run that ends at its first fault are, each alone and all together, logs it
reaches. An instance reads off them how its accesses lie in its steps.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph

/-! ## The shape of a step -/

namespace Lab

variable {Md X V O : Type}

/-- **An update**, a read-modify-write: a label at which an edge of `po ∪ rf` from another thread
may end and from which one may start (`entering` and `leaving`). -/
def isUpd : Lab Md X V O → Bool
  | upd .. => true
  | _ => false

/-- **The labels of a step read before they write, but for one update group**: they split as
`A ++ U ++ B`, no label of `A` may leave (`leaving`), no label of `B` may enter (`entering`), and
`U` is one label or updates only (`isUpd`). With `U` of at most one label, this is
`ReadsFirst` (`ReadsFirst.grpReadsFirst`, `grpReadsFirst_iff_readsFirst_of`). -/
def GrpReadsFirst (ls : List (Lab Md X V O)) : Prop :=
  ∃ A U B, ls = A ++ U ++ B ∧ (∀ l ∈ A, l.leaving = false) ∧ (∀ l ∈ B, l.entering = false) ∧
    (U.length ≤ 1 ∨ ∀ l ∈ U, l.isUpd = true)

/-- An update may enter. -/
theorem entering_of_isUpd {l : Lab Md X V O} (h : l.isUpd = true) : l.entering = true := by
  cases l <;> simp_all [isUpd, entering]

/-- An update may leave. -/
theorem leaving_of_isUpd {l : Lab Md X V O} (h : l.isUpd = true) : l.leaving = true := by
  cases l <;> simp_all [isUpd, leaving]

/-- **A split with a middle of at most one label reads before it writes.** -/
theorem readsFirst_of_split {A U B : List (Lab Md X V O)} (hA : ∀ l ∈ A, l.leaving = false)
    (hB : ∀ l ∈ B, l.entering = false) (hU : U.length ≤ 1) : ReadsFirst (A ++ U ++ B) := by
  unfold ReadsFirst
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.Pairwise.imp_of_mem (R := fun _ _ => True)
      (fun ha _ _ h => by rw [hA _ ha] at h; cases h)
      (List.pairwise_of_forall fun _ _ => trivial)
  · match U, hU with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  · intro a ha _ _ h; rw [hA a ha] at h; cases h
  · exact List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun _ hb _ _ => hB _ hb)
      (List.pairwise_of_forall fun _ _ => trivial)
  · intro _ _ c hc _; exact hB c hc

/-- **Labels that read before they write have the shape**, with a middle of at most one label (the
pivot of `exists_pivot`). -/
theorem ReadsFirst.grpReadsFirst {ls : List (Lab Md X V O)} (h : ReadsFirst ls) :
    GrpReadsFirst ls := by
  by_cases hr : ∃ l ∈ ls, (l.entering || l.leaving) = true
  · obtain ⟨A, x, B, rfl, -, hA, hB⟩ := exists_pivot (α := Lab Md X V O) (fun l => l.entering)
      (fun l => l.leaving) (fun l => l.entering || l.leaving) (fun _ h => by simp [h])
      (fun _ h => by simp [h]) ls h hr
    exact ⟨A, [x], B, by simp, hA, hB, .inl (by simp)⟩
  · refine ⟨ls, [], [], by simp, fun l hl => ?_, fun _ h => absurd h List.not_mem_nil,
      .inl (by simp)⟩
    cases hlv : l.leaving
    · rfl
    · exact absurd ⟨l, hl, by simp [hlv]⟩ hr

/-- **A step of updates only has the shape**: the step of an `n`-location read-modify-write. -/
theorem grpReadsFirst_of_upd {ls : List (Lab Md X V O)} (h : ∀ l ∈ ls, l.isUpd = true) :
    GrpReadsFirst ls :=
  ⟨[], ls, [], by simp, by simp, by simp, .inr h⟩

/-- **Labels none of which may leave have the shape** (a step that only reads). -/
theorem grpReadsFirst_of_reads {ls : List (Lab Md X V O)} (h : ∀ l ∈ ls, l.leaving = false) :
    GrpReadsFirst ls :=
  ⟨ls, [], [], by simp, h, by simp, .inl (by simp)⟩

/-- **Labels none of which may enter have the shape** (a step that only writes). -/
theorem grpReadsFirst_of_writes {ls : List (Lab Md X V O)} (h : ∀ l ∈ ls, l.entering = false) :
    GrpReadsFirst ls :=
  ⟨[], [], ls, by simp, by simp, h, .inl (by simp)⟩

/-- **Reads, then updates, then writes have the shape**: the reads `A` of a step may not leave,
its writes `B` may not enter. -/
theorem grpReadsFirst_of {A U B : List (Lab Md X V O)} (hA : ∀ l ∈ A, l.leaving = false)
    (hU : ∀ l ∈ U, l.isUpd = true) (hB : ∀ l ∈ B, l.entering = false) :
    GrpReadsFirst (A ++ U ++ B) :=
  ⟨A, U, B, rfl, hA, hB, .inr hU⟩

end Lab

/-! ## Groups in the graph -/

namespace Graph

variable {Md X V O : Type} (G : Graph Md X V O) (sg : Eid → Eid → Prop)

/-- **A step of `po ∪ rf`, or between two events of one group** (`sg`). -/
def grpStep : Rel := Rel.union G.porfStep sg

/-- **The set `S` is convex in `(po ∪ rf)⁺`**: every event on a path between two of its events is
one of its events. -/
def Convex (S : Eid → Prop) : Prop :=
  ∀ a c e, S a → S c → Relation.TransGen G.porfStep a e → Relation.TransGen G.porfStep e c → S e

/-- **The graph is acyclic up to the groups `sg`**: two events on a cycle of `po ∪ rf ∪ sg` are
equal or of one group. The groups are convex together: no path of `po ∪ rf` leaves a group and comes
back to it, through other groups or not. -/
def GrpAcyclic : Prop :=
  ∀ a c, Relation.TransGen (G.grpStep sg) a c → Relation.TransGen (G.grpStep sg) c a →
    a = c ∨ sg a c

variable {G} {sg}

/-- **The class of an event is convex** in a graph acyclic up to groups, for a symmetric and
transitive `sg`: the event and the events of its group. -/
theorem GrpAcyclic.convex (h : G.GrpAcyclic sg) (hsym : ∀ a c, sg a c → sg c a)
    (htr : ∀ a c d, sg a c → sg c d → sg a d) (a : Eid) :
    G.Convex (fun e => e = a ∨ sg a e) := by
  have hR : ∀ {x y}, Relation.TransGen G.porfStep x y → Relation.TransGen (G.grpStep sg) x y :=
    fun hxy => transGen_mono (fun _ _ h => .inl h) hxy
  intro x y e hx hy hxe hey
  -- `y` leads back to `x` in one step of `sg`, or they are equal
  have hyx : y = x ∨ sg y x := by
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact .inl rfl
    · exact .inr (hsym _ _ hy)
    · exact .inr hx
    · exact .inr (htr _ _ _ (hsym _ _ hy) hx)
  have hex : Relation.TransGen (G.grpStep sg) e x := by
    rcases hyx with rfl | hyx
    · exact hR hey
    · exact .tail (hR hey) (.inr hyx)
  rcases h x e (hR hxe) hex with rfl | hxe'
  · exact hx
  · rcases hx with rfl | hx
    · exact .inr hxe'
    · exact .inr (htr _ _ _ hx hxe')

/-- **A rank on groups makes a graph acyclic up to them**: a map `rep` constant on each group and
injective up to groups, and an acyclic order `ord` that every edge of `po ∪ rf` between two
distinct events of different groups increases from `rep` to `rep`. -/
theorem grpAcyclic_of_rep (rep : Eid → Eid) (ord : Rel) (hord : Acyclic ord)
    (hsg : ∀ a c, sg a c → rep a = rep c) (hinj : ∀ a c, rep a = rep c → a = c ∨ sg a c)
    (hedge : ∀ a c, G.porfStep a c → a ≠ c → ¬ sg a c → Relation.TransGen ord (rep a) (rep c)) :
    G.GrpAcyclic sg := by
  have hstep : ∀ a c, G.grpStep sg a c → rep a = rep c ∨ Relation.TransGen ord (rep a) (rep c) := by
    intro a c h
    rcases h with h | h
    · by_cases hac : a = c
      · exact .inl (congrArg rep hac)
      · by_cases hs : sg a c
        · exact .inl (hsg a c hs)
        · exact .inr (hedge a c h hac hs)
    · exact .inl (hsg a c h)
  have hpath : ∀ a c, Relation.TransGen (G.grpStep sg) a c →
      rep a = rep c ∨ Relation.TransGen ord (rep a) (rep c) := by
    intro a c h
    induction h with
    | single h => exact hstep _ _ h
    | tail _ h ih =>
      rcases ih with ih | ih <;> rcases hstep _ _ h with h' | h'
      · exact .inl (ih.trans h')
      · rw [ih]; exact .inr h'
      · rw [← h']; exact .inr ih
      · exact .inr (ih.trans h')
  intro a c hac hca
  rcases hpath a c hac with h1 | h1
  · exact hinj a c h1
  · rcases hpath c a hca with h2 | h2
    · rw [h2] at h1; exact absurd h1 (hord _)
    · exact absurd (h1.trans h2) (hord _)

/-- **A graph with no `po ∪ rf` cycle is acyclic up to groups of one event**: `grpAcyclic_of_rep`
with each event its own representative. -/
theorem grpAcyclic_of_acyclic (hac : Acyclic G.porfStep) (hsg : ∀ a c, sg a c → a = c) :
    G.GrpAcyclic sg :=
  grpAcyclic_of_rep id G.porfStep hac hsg (fun _ _ h => .inl h) fun _ _ h _ _ => .single h

/-- **A group's first event is the event itself or `ord`-before it**, for an order `ord`
containing every edge of `po ∪ rf` and a first event `rep a` of `a`'s thread at or before it. -/
theorem rep_ord (rep : Eid → Eid) (ord : Rel) (hpo : ∀ a c, G.porfStep a c → ord a c)
    (htid : ∀ a, (rep a).tid = a.tid) (hle : ∀ a, (rep a).idx ≤ a.idx) {a : Eid}
    (hma : G.mem a) : rep a = a ∨ Relation.TransGen ord (rep a) a := by
  by_cases h : rep a = a
  · exact .inl h
  · refine .inr (.single (hpo _ _ (.inl (Graph.poStep_iff_union.mpr (.inl ⟨htid a, ?_, hma⟩)))))
    refine Nat.lt_of_le_of_ne (hle a) fun hi => h ?_
    cases hr : rep a
    rw [hr] at hi
    have := htid a
    rw [hr] at this
    cases a
    simp_all

/-- **A reads-from edge leads along `ord` from its source's group's first event to the reader**,
for an order containing every edge of `po ∪ rf` (`rep_ord`). -/
theorem rep_of_rf (rep : Eid → Eid) (ord : Rel) (hpo : ∀ a c, G.porfStep a c → ord a c)
    (htid : ∀ a, (rep a).tid = a.tid) (hle : ∀ a, (rep a).idx ≤ a.idx) {a c : Eid}
    (hma : G.mem a) (hrf : G.rf c = some a) : Relation.TransGen ord (rep a) c :=
  (rep_ord rep ord hpo htid hle hma).elim (fun e => by rw [e]; exact .single (hpo _ _ (.inr hrf)))
    fun h => h.tail (hpo _ _ (.inr hrf))

/-- **An edge of program order between two events of different groups leads along `ord` from the
first event of one group to the first event of the other**, for groups that are runs of
consecutive events of one thread whose events after the first write (as in
`grpAcyclic_of_rfEntry`): an edge within a thread from outside a group enters it at its first
event or before it, a creation precedes every event of its thread, and the other edges of program
order (join, a bad join, a barrier) end at an event that does not write. -/
theorem rep_of_poStep (rep : Eid → Eid) (ord : Rel) (hpo : ∀ a c, G.porfStep a c → ord a c)
    (htid : ∀ a, (rep a).tid = a.tid) (hle : ∀ a, (rep a).idx ≤ a.idx)
    (hmem : ∀ a, G.mem a → G.mem (rep a))
    (hcont : ∀ a e, e.tid = a.tid → (rep a).idx ≤ e.idx → e.idx ≤ a.idx → e = a ∨ sg e a)
    (hW : ∀ c l, rep c ≠ c → G.lab c = some l → l.isW = true) {a c : Eid} (hst : G.poStep a c)
    (hne : a ≠ c) (hns : ¬ sg a c) : Relation.TransGen ord (rep a) (rep c) := by
  obtain ⟨hma, hmc⟩ := mem_of_poStep hst
  have into : Relation.TransGen ord a (rep c) → Relation.TransGen ord (rep a) (rep c) :=
    fun h => (rep_ord rep ord hpo htid hle hma).elim (fun e => by rw [e]; exact h)
      fun h' => h'.trans h
  by_cases hc : rep c = c
  · exact into (by rw [hc]; exact .single (hpo _ _ (.inl hst)))
  have hnw : ∀ l, G.lab c = some l → l.isW = false → False := fun l hl hf => by
    rw [hW c l hc hl] at hf; cases hf
  simp only [Graph.poStep_iff_union, Rel.union] at hst
  rcases hst with hsb | hsp | hjn | hsj | hbad | hbar
  · -- within the thread, from before the group
    obtain ⟨ht, hi, -⟩ := hsb
    have hlt : a.idx < (rep c).idx := Nat.lt_of_not_le fun hge =>
      (hcont c a ht hge (Nat.le_of_lt hi)).elim hne hns
    exact into (.single (hpo _ _ (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht.trans (htid c).symm, hlt, hmem c hmc⟩)))))
  · -- a creation precedes every event of the thread, the group's first one too
    obtain ⟨hl, -⟩ := hsp
    exact into (.single (hpo _ _ (.inl (Graph.poStep_iff_union.mpr (.inr (.inl ⟨by rw [htid]; exact hl, hmem c hmc⟩))))))
  · exact absurd hjn.1 fun h => hnw _ h rfl
  · obtain ⟨u, -, h⟩ := hsj; exact (hnw _ h rfl).elim
  · rcases hbad with ⟨u, -, h⟩ | ⟨u, -, h⟩ <;> exact (hnw _ h rfl).elim
  · obtain ⟨_, _, ⟨-, _, h⟩ | ⟨-, _, _, h, -⟩⟩ := hbar <;> exact (hnw _ h rfl).elim

/-- **Groups entered at their first event, but along reads-from, make a graph acyclic up to
them**, for an acyclic order `ord` containing every edge of `po ∪ rf` (a model's, such as SC's
`po ∪ rf ∪ co ∪ fr`): each group a run of consecutive events of one thread (`rep a`, its first
event, at or before `a` in `a`'s thread, every event between them of the group), its events after
the first writes (a store's or a read-modify-write's), and every reads-from edge into an event of
a group other than its first leading in `ord` from the source's group's first event to the
group's (`hrf`). An edge of program order into a group from outside enters at its first event or
before it, and every edge leaves a group at or after its first event, so `ord` orders the groups'
first events along every edge between groups (`grpAcyclic_of_rep`). What `hrf` asks is the
instance's: for two accesses of one extent that each write all their locations under one
coherence key, the source's first location is coherence-before the group's. -/
theorem grpAcyclic_of_rfEntry (hWf : G.Wf) (rep : Eid → Eid) (ord : Rel) (hord : Acyclic ord)
    (hpo : ∀ a c, G.porfStep a c → ord a c)
    (hsg : ∀ a c, sg a c → rep a = rep c) (hinj : ∀ a c, rep a = rep c → a = c ∨ sg a c)
    (htid : ∀ a, (rep a).tid = a.tid) (hle : ∀ a, (rep a).idx ≤ a.idx)
    (hmem : ∀ a, G.mem a → G.mem (rep a))
    (hcont : ∀ a e, e.tid = a.tid → (rep a).idx ≤ e.idx → e.idx ≤ a.idx → e = a ∨ sg e a)
    (hW : ∀ c l, rep c ≠ c → G.lab c = some l → l.isW = true)
    (hrf : ∀ a c, G.rf c = some a → ¬ sg a c → rep c ≠ c →
      Relation.TransGen ord (rep a) (rep c)) :
    G.GrpAcyclic sg := by
  refine grpAcyclic_of_rep rep ord hord hsg hinj fun a c hst hne hns => ?_
  rcases hst with hst | hrfe
  · exact rep_of_poStep rep ord hpo htid hle hmem hcont hW hst hne hns
  · by_cases hc : rep c = c
    · rw [hc]
      exact rep_of_rf rep ord hpo htid hle (mem_of_rf hWf hrfe).2 hrfe
    · exact hrf a c hrfe hns hc

/-- **Under SC, a graph is acyclic up to groups entered at their first event but along reads-from
from a source whose group's first event is coherence-before, or `po ∪ rf`-before, the group's**:
`grpAcyclic_of_rfEntry` with SC's acyclic `po ∪ rf ∪ co ∪ fr` (`SC.acyclic_of_cons`). For an
instance whose accesses write all their locations under one coherence key, the first disjunct is
what a read-modify-write reading another access of its extent gets; the second, a source the group
happens after. -/
theorem grpAcyclic_of_sc {src : Sourceless} (hc : (SC.cat : Cat Md X V O).cons src G)
    (hWf : G.Wf) (rep : Eid → Eid)
    (hsg : ∀ a c, sg a c → rep a = rep c) (hinj : ∀ a c, rep a = rep c → a = c ∨ sg a c)
    (htid : ∀ a, (rep a).tid = a.tid) (hle : ∀ a, (rep a).idx ≤ a.idx)
    (hmem : ∀ a, G.mem a → G.mem (rep a))
    (hcont : ∀ a e, e.tid = a.tid → (rep a).idx ≤ e.idx → e.idx ≤ a.idx → e = a ∨ sg e a)
    (hW : ∀ c l, rep c ≠ c → G.lab c = some l → l.isW = true)
    (hrf : ∀ a c, G.rf c = some a → ¬ sg a c → rep c ≠ c →
      G.co (rep a) (rep c) ∨ Relation.TransGen G.porfStep (rep a) (rep c)) :
    G.GrpAcyclic sg := by
  have hsub : ∀ a c, G.porfStep a c → (SC.ord : RE Md X V O).den G a c := fun a c h =>
    h.elim (fun h => SC.po_sub_ord _ _ (Relation.TransGen.single h)) fun h => .inr (.inl h)
  refine grpAcyclic_of_rfEntry hWf rep _ (SC.acyclic_of_cons hc) hsub hsg hinj htid hle hmem hcont
    hW fun a c h hns hc' => ?_
  rcases hrf a c h hns hc' with h | h
  · exact .single (.inr (.inr (.inl h)))
  · exact transGen_mono hsub h

/-- **Under SC, reads-from into a writing event is coherence**: the source is coherence-before the
event that reads it (an update), since coherence orders the two writes of one location and an edge
back would close a cycle of SC's order with the reads-from edge. -/
theorem co_of_rf_sc {src : Sourceless} (hc : (SC.cat : Cat Md X V O).cons src G) (hWf : G.Wf)
    {a c : Eid} (hrf : G.rf c = some a) (hW : G.isW c) : G.co a c := by
  obtain ⟨-, hWa, x, h1, h2⟩ := hWf.rf_dom c a hrf
  have hac := SC.acyclic_of_cons hc
  have hne : a ≠ c := by
    rintro rfl
    exact hac a (.single (.inr (.inl hrf)))
  rcases hWf.co_total a c hWa hW ⟨x, h2, h1⟩ hne with h | h
  · exact h
  · exact (hac c (Relation.TransGen.tail (.single (.inr (.inr (.inl h)))) (.inr (.inl hrf)))).elim

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph

/-! ## Steps with one update group -/

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X] {b : Binding Q Err E Md X V O}

variable (b) in
/-- **Every block's labels read before they write, but for one update group**
(`Lab.GrpReadsFirst`), its unlabelled entries skipped. -/
def GrpReadsFirst (ms : List (Tid × List (Ev E (Access X V b.AMd)))) : Prop :=
  ∀ mv ∈ ms, Lab.GrpReadsFirst (mv.2.filterMap b.lab)

variable (b) in
/-- **`a` is an event of the block at position `k`**: the event of one of its labelled entries. -/
def InBlock (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (k : Nat) (a : Eid) : Prop :=
  ∃ (P : List (Tid × List (Ev E (Access X V b.AMd)))) (β : Tid × List (Ev E (Access X V b.AMd)))
    (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A : List (Ev E (Access X V b.AMd)))
    (y : Ev E (Access X V b.AMd)) (B : List (Ev E (Access X V b.AMd))),
    ms = P ++ β :: Q ∧ P.length = k ∧ β.2 = A ++ y :: B ∧ (b.lab y).isSome ∧
      a = b.evAfter (logOf P ++ A) y

variable (b) in
/-- **Two updates of one block**: `a` and `c` are the events of two entries of one block whose
labels are updates (`Lab.isUpd`), the block's update group. -/
def BlkUpd (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (a c : Eid) : Prop :=
  ∃ (P : List (Tid × List (Ev E (Access X V b.AMd)))) (β : Tid × List (Ev E (Access X V b.AMd)))
    (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A₁ : List (Ev E (Access X V b.AMd)))
    (y : Ev E (Access X V b.AMd)) (B₁ A₂ : List (Ev E (Access X V b.AMd)))
    (z : Ev E (Access X V b.AMd)) (B₂ : List (Ev E (Access X V b.AMd))),
    ms = P ++ β :: Q ∧ β.2 = A₁ ++ y :: B₁ ∧ β.2 = A₂ ++ z :: B₂ ∧
      (b.lab y).any Lab.isUpd = true ∧ (b.lab z).any Lab.isUpd = true ∧
      a = b.evAfter (logOf P ++ A₁) y ∧ c = b.evAfter (logOf P ++ A₂) z

variable (b) in
/-- **A pivot of the block at position `k`, up to its update group**: the event of a labelled entry
of it such that no entry before it has a label that may leave (`Lab.leaving`), and every entry
after it whose label may enter (`Lab.entering`) is an update, the pivot then an update too. -/
def GBlockPivot (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (k : Nat) (p : Eid) : Prop :=
  ∃ (P : List (Tid × List (Ev E (Access X V b.AMd)))) (β : Tid × List (Ev E (Access X V b.AMd)))
    (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A : List (Ev E (Access X V b.AMd)))
    (x : Ev E (Access X V b.AMd)) (B : List (Ev E (Access X V b.AMd))),
    ms = P ++ β :: Q ∧ P.length = k ∧ β.2 = A ++ x :: B ∧ (b.lab x).isSome ∧
      (∀ y ∈ A, (b.lab y).any Lab.leaving = false) ∧
      (∀ y ∈ B, (b.lab y).any Lab.entering = true →
        (b.lab y).any Lab.isUpd = true ∧ (b.lab x).any Lab.isUpd = true) ∧
      p = b.evAfter (logOf P ++ A) x

omit [DecidableEq X] in
/-- A pivot is an event of its block. -/
theorem GBlockPivot.inBlock {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {k : Nat} {p : Eid}
    (h : b.GBlockPivot ms k p) : b.InBlock ms k p :=
  let ⟨P, β, Q, A, x, B, h1, h2, h3, h4, _, _, h5⟩ := h
  ⟨P, β, Q, A, x, B, h1, h2, h3, h4, h5⟩

omit [DecidableEq X] in
/-- **An event belongs to one block only**: two labelled entries of a log with the same event are
one entry, since a model thread's later labelled entry gets a larger index, so their blocks are
one. -/
theorem inBlock_unique {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {k k' : Nat} {a : Eid}
    (h : b.InBlock ms k a) (h' : b.InBlock ms k' a) : k = k' := by
  obtain ⟨P, β, Q, A, y, B, hms, rfl, hβ, hy, rfl⟩ := h
  obtain ⟨P', β', Q', A', y', B', hms', rfl, hβ', hy', ha⟩ := h'
  have hL : logOf ms = (logOf P ++ A) ++ y :: (B ++ logOf Q) := by simp [hms, hβ]
  have hL' : logOf ms = (logOf P' ++ A') ++ y' :: (B' ++ logOf Q') := by simp [hms', hβ']
  have ht : b.thr y.1 = b.thr y'.1 := congrArg Eid.tid ha
  have hi : labCount b.plab (b.mlog (logOf P ++ A)) (b.thr y.1) =
      labCount b.plab (b.mlog (logOf P' ++ A')) (b.thr y'.1) := congrArg Eid.idx ha
  -- the two entries are at one position of the log
  have hpos : (logOf P ++ A).length = (logOf P' ++ A').length := by
    rcases Nat.lt_trichotomy (logOf P ++ A).length (logOf P' ++ A').length with hlt | heq | hgt
    · obtain ⟨M, hM, -⟩ := split_two (hL.symm.trans hL') hlt
      have := labCount_lt_append (b := b) (A := logOf P ++ A) (B := y :: M) (x := y)
        List.mem_cons_self rfl hy
      rw [← hM, hi, ← ht] at this
      exact absurd this (Nat.lt_irrefl _)
    · exact heq
    · obtain ⟨M, hM, -⟩ := split_two (hL'.symm.trans hL) hgt
      have := labCount_lt_append (b := b) (A := logOf P' ++ A') (B := y' :: M) (x := y')
        List.mem_cons_self rfl hy'
      rw [← hM, ← hi, ht] at this
      exact absurd this (Nat.lt_irrefl _)
  -- one position is in one block
  have hAβ : A.length < β.2.length := by rw [hβ]; simp
  have hAβ' : A'.length < β'.2.length := by rw [hβ']; simp
  simp only [List.length_append] at hpos
  rcases Nat.lt_trichotomy P.length P'.length with hlt | heq | hgt
  · obtain ⟨M, hM, -⟩ := split_two (hms.symm.trans hms') hlt
    have : (logOf P').length = (logOf P).length + β.2.length + (logOf M).length := by
      simp [hM, logOf_append, logOf_cons, Nat.add_assoc]
    omega
  · exact heq
  · obtain ⟨M, hM, -⟩ := split_two (hms'.symm.trans hms) hgt
    have : (logOf P).length = (logOf P').length + β'.2.length + (logOf M).length := by
      simp [hM, logOf_append, logOf_cons, Nat.add_assoc]
    omega

omit [DecidableEq X] in
/-- **Two updates of one block are events of that block.** -/
theorem BlkUpd.inBlock {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {a c : Eid}
    (h : b.BlkUpd ms a c) : ∃ k, b.InBlock ms k a ∧ b.InBlock ms k c := by
  obtain ⟨P, β, Q, A₁, y, B₁, A₂, z, B₂, hms, h1, h2, hy, hz, rfl, rfl⟩ := h
  have hs : ∀ {w : Ev E (Access X V b.AMd)}, (b.lab w).any Lab.isUpd = true → (b.lab w).isSome :=
    fun {w} h => by cases hw : b.lab w <;> simp_all
  exact ⟨P.length, ⟨P, β, Q, A₁, y, B₁, hms, rfl, h1, hs hy, rfl⟩,
    ⟨P, β, Q, A₂, z, B₂, hms, rfl, h2, hs hz, rfl⟩⟩

omit [DecidableEq X] in
/-- **A list of entries whose labels read before they write has a pivot** when one is labelled:
no entry before it may leave, none after it may enter. -/
theorem exists_pivot_entries {l : List (Ev E (Access X V b.AMd))}
    (hR : Lab.ReadsFirst (l.filterMap b.lab)) (hs : ∃ d ∈ l, (b.lab d).isSome) :
    ∃ A x B, l = A ++ x :: B ∧ (b.lab x).isSome ∧ (∀ y ∈ A, (b.lab y).any Lab.leaving = false) ∧
      ∀ y ∈ B, (b.lab y).any Lab.entering = false := by
  have hp : l.Pairwise fun y z =>
      (b.lab y).any Lab.leaving = true → (b.lab z).any Lab.entering = false := by
    refine (List.pairwise_filterMap.mp hR).imp fun {y z} hyz hy => ?_
    cases hly : b.lab y with
    | none => rw [hly] at hy; cases hy
    | some l =>
      cases hlz : b.lab z with
      | none => rfl
      | some l' =>
        rw [hly] at hy
        exact hyz l hly l' hlz hy
  exact exists_pivot (fun y => (b.lab y).any Lab.entering) (fun y => (b.lab y).any Lab.leaving)
    (fun y => (b.lab y).isSome) (fun y _ => by cases hy : b.lab y <;> simp_all)
    (fun y _ => by cases hy : b.lab y <;> simp_all) l hp hs

omit [DecidableEq X] in
/-- **A block whose labels read before they write but for one update group has a pivot**
(`GBlockPivot`) when it has a labelled entry: the pivot of `ReadsFirst` when the middle of its
labels has at most one label, else the first update of the group. -/
theorem exists_gBlockPivot {ms P Q : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} {A B : List (Ev E (Access X V b.AMd))}
    {d : Ev E (Access X V b.AMd)} (hR : b.GrpReadsFirst ms) (h : ms = P ++ β :: Q)
    (hβ : β.2 = A ++ d :: B) (hd : (b.lab d).isSome) : ∃ p, b.GBlockPivot ms P.length p := by
  obtain ⟨Al, Ul, Bl, heq, hA, hB, hU⟩ := hR β (by rw [h]; simp)
  have hs : ∃ d ∈ β.2, (b.lab d).isSome := ⟨d, by rw [hβ]; simp, hd⟩
  -- a middle of at most one label: the labels read before they write
  have hrf : Ul.length ≤ 1 → ∃ p, b.GBlockPivot ms P.length p := fun hU1 => by
    obtain ⟨A', x, B', hx, hxs, hA', hB'⟩ :=
      exists_pivot_entries (heq ▸ Lab.readsFirst_of_split hA hB hU1) hs
    refine ⟨_, P, β, Q, A', x, B', h, rfl, hx, hxs, hA', fun y hy hy' => ?_, rfl⟩
    rw [hB' y hy] at hy'; cases hy'
  rcases hU with hU | hU
  · exact hrf hU
  cases Ul with
  | nil => exact hrf (by simp)
  | cons u Ul' =>
    -- the first update of the group is the pivot
    obtain ⟨l₁, l₂, hl, hl₁, hl₂⟩ := List.filterMap_eq_append_iff.mp heq
    obtain ⟨m₁, m₂, rfl, hm₁, hm₂⟩ := List.filterMap_eq_append_iff.mp hl₁
    obtain ⟨n₁, x, n₂, rfl, hn₁, hx, hn₂⟩ := List.filterMap_eq_cons_iff.mp hm₂
    have hxu : (b.lab x).any Lab.isUpd = true := by rw [hx]; simpa using hU u (by simp)
    refine ⟨_, P, β, Q, m₁ ++ n₁, x, n₂ ++ l₂, h, rfl, by rw [hl]; simp, by rw [hx]; rfl,
      fun y hy => ?_, fun y hy hy' => ?_, rfl⟩
    · rcases List.mem_append.mp hy with hy | hy
      · cases hly : b.lab y with
        | none => rfl
        | some ly =>
          have : ly ∈ Al := by rw [← hm₁]; exact List.mem_filterMap.mpr ⟨y, hy, hly⟩
          simpa using hA ly this
      · rw [hn₁ y hy]; rfl
    · cases hly : b.lab y with
      | none => rw [hly] at hy'; cases hy'
      | some ly =>
        rw [hly] at hy'
        rcases List.mem_append.mp hy with hy | hy
        · have : ly ∈ Ul' := by rw [← hn₂]; exact List.mem_filterMap.mpr ⟨y, hy, hly⟩
          exact ⟨by simpa using hU ly (by simp [this]), hxu⟩
        · have : ly ∈ Bl := by rw [← hl₂]; exact List.mem_filterMap.mpr ⟨y, hy, hly⟩
          simp only [Option.any_some] at hy'
          rw [hB ly this] at hy'; cases hy'

/-- The two blocks of a `BlockStep` are at different positions. -/
theorem BlockStep.ne {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n k₁ k₂ : Nat}
    (h : b.BlockStep ms n k₁ k₂) : k₁ ≠ k₂ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩ := h
  hne

/-- **A `BlockStep` leads from a pivot of its first block to one of its second along
`po ∪ rf ∪ sg`**, when `sg` relates every two updates of one block (`BlkUpd`): as `pivot_step`, an
entering event of the second block after its pivot being an update of its group, related to the
pivot by `sg`. -/
theorem gpivot_step {sg : Eid → Eid → Prop} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {n k₁ k₂ : Nat} {p₁ p₂ : Eid} (hsg : ∀ a c, b.BlkUpd ms a c → sg a c) (htg : Tagged ms)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hW : (b.graphN (logOf ms) n).Wf)
    (hs : b.BlockStep ms n k₁ k₂) (hp₁ : b.GBlockPivot ms k₁ p₁) (hp₂ : b.GBlockPivot ms k₂ p₂) :
    Relation.TransGen ((b.graphN (logOf ms) n).grpStep sg) p₁ p₂ := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, rfl, rfl, hne, hd₁, he₂, hd, he,
    hs⟩ := hs
  obtain ⟨P, β, Q, A, x, B, h, hl, hβ, hx, hA, -, rfl⟩ := hp₁
  obtain ⟨rfl, rfl, rfl⟩ := split_same (h.symm.trans h₁) hl
  obtain ⟨P', β', Q', A', x', B', h', hl', hβ', hx', -, hB', rfl⟩ := hp₂
  obtain ⟨rfl, rfl, rfl⟩ := split_same (h'.symm.trans h₂) hl'
  obtain ⟨hla, hma⟩ := block_ev h hd₁ htag hd
  obtain ⟨hlc, -⟩ := block_ev h' he₂ htag he
  obtain ⟨-, hm₁⟩ := block_ev h hβ htag hx
  obtain ⟨-, hm₂⟩ := block_ev h' hβ' htag hx'
  have htg₁ : ∀ y ∈ β.2, y.1 = β.1 := htg β (by rw [h]; simp)
  have htg₂ : ∀ y ∈ β'.2, y.1 = β'.1 := htg β' (by rw [h']; simp)
  have hxd : x.1 = d.1 := (htg₁ x (by rw [hβ]; simp)).trans (htg₁ d (by rw [hd₁]; simp)).symm
  have hxe : x'.1 = e.1 := (htg₂ x' (by rw [hβ']; simp)).trans (htg₂ e (by rw [he₂]; simp)).symm
  -- from the first pivot to a leaving first event: at or after the pivot
  have hsrc : (b.lab d).any Lab.leaving = true →
      b.evAfter (logOf P ++ A) x = b.evAfter (logOf P ++ A₁) d ∨
        (b.graphN (logOf ms) n).grpStep sg (b.evAfter (logOf P ++ A) x)
          (b.evAfter (logOf P ++ A₁) d) := fun hl => by
    refine (block_le htg₁ hβ hd₁ hx (Nat.le_of_not_lt fun hlt => ?_) hma).imp_right .inl
    obtain ⟨M, hAe, -⟩ := split_two (hd₁.symm.trans hβ) hlt
    have := hA d (by rw [hAe]; simp)
    rw [hl] at this; cases this
  -- from an entering second event to the second pivot: before it, or an update of its group
  have htgt : (b.lab e).any Lab.entering = true →
      b.evAfter (logOf P' ++ A₂) e = b.evAfter (logOf P' ++ A') x' ∨
        (b.graphN (logOf ms) n).grpStep sg (b.evAfter (logOf P' ++ A₂) e)
          (b.evAfter (logOf P' ++ A') x') := fun hl => by
    by_cases hle : A₂.length ≤ A'.length
    · exact (block_le htg₂ he₂ hβ' he hle hm₂).imp_right .inl
    · obtain ⟨M, -, hBe⟩ := split_two (hβ'.symm.trans he₂) (Nat.lt_of_not_le hle)
      obtain ⟨hue, hux⟩ := hB' e (by rw [hBe]; simp) hl
      exact .inr (.inr (hsg _ _ ⟨P', β', Q', A₂, e, B₂, A', x', B', h', he₂, hβ', hue, hux, rfl,
        rfl⟩))
  have around : ∀ {a c : Eid}, (b.evAfter (logOf P ++ A) x = a ∨
      (b.graphN (logOf ms) n).grpStep sg (b.evAfter (logOf P ++ A) x) a) →
      (b.graphN (logOf ms) n).porfStep a c →
      (c = b.evAfter (logOf P' ++ A') x' ∨
        (b.graphN (logOf ms) n).grpStep sg c (b.evAfter (logOf P' ++ A') x')) →
      Relation.TransGen ((b.graphN (logOf ms) n).grpStep sg) (b.evAfter (logOf P ++ A) x)
        (b.evAfter (logOf P' ++ A') x') := by
    rintro a c (rfl | h1) h2 (rfl | h3)
    · exact .single (.inl h2)
    · exact .tail (.single (.inl h2)) h3
    · exact .tail (.single h1) (.inl h2)
    · exact .tail (.tail (.single h1) (.inl h2)) h3
  have hs' := hs
  simp only [Graph.porfStep, Graph.poStep_iff_union, Rel.union] at hs
  rcases hs with (hsb | hsp | hjn | hsj | hbad | hbar) | hrf
  · -- program order between two blocks of one thread: the pivots are in that order too
    obtain ⟨htid, hidx, -⟩ := hsb
    have ht : b.thr x.1 = b.thr x'.1 := by rw [hxd, hxe]; exact htid
    refine .single (.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, ?_, hm₂⟩))))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact blocks_lt h h' hlt hβ hx ht
    · have := blocks_lt (A₂ := A₁) (y := d) h' h hlt he₂ he htid.symm
      exact absurd hidx (Nat.lt_asymm this)
  · -- a `spawn u` before every event of `u`: on to the second pivot
    obtain ⟨hl, -⟩ := hsp
    refine around (hsrc (by rw [← hla, hl]; rfl)) (.inl (Graph.poStep_iff_union.mpr (.inr (.inl ⟨?_, hm₂⟩)))) (.inl rfl)
    rw [hl]
    show some (Lab.spawn (b.thr e.1)) = some (Lab.spawn (b.thr x'.1))
    rw [hxe]
  · -- every event of `u` before a `join u`: from the first pivot
    obtain ⟨hl, -⟩ := hjn
    refine around (.inl rfl) (.inl (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨?_, hm₁⟩))))) (htgt (by rw [← hlc, hl]; rfl))
    rw [hl]
    show some (Lab.join (b.thr d.1)) = some (Lab.join (b.thr x.1))
    rw [hxd]
  · obtain ⟨u, ha, hc⟩ := hsj
    exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
  · rcases hbad with ⟨u, ha, hc⟩ | ⟨u, ha, hc⟩
    · exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
    · exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
  · obtain ⟨_, _, ⟨ha, _, hc⟩ | ⟨ha, _, _, hc, -⟩⟩ := hbar <;>
      exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
  · -- reads-from, from a write to a read
    obtain ⟨⟨l, hl, hlr⟩, ⟨l', hl', hlw⟩, -⟩ := hW.rf_dom _ _ hrf
    exact around (hsrc (by rw [← hla, hl']; exact Lab.leaving_of_isW hlw)) hs'
      (htgt (by rw [← hlc, hl]; exact Lab.entering_of_isR hlr))

/-- **Steps that read before they write but for one update group are acyclic along `po ∪ rf`** in
a graph acyclic up to groups (`Graph.GrpAcyclic`), for groups `sg` that relate every two updates
of one block (`BlkUpd`) and only events of one block: a cycle of blocks leads from pivot to pivot
(`gpivot_step`) along a cycle of `po ∪ rf ∪ sg` through the pivots of two different blocks, which
are neither equal (`inBlock_unique`) nor of one group. No consistency is asked of the graph:
`GrpAcyclic` takes the place of porf-acyclicity. -/
theorem blockAcyclic_of_grpReadsFirst (sg : Eid → Eid → Prop)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat} (htg : Tagged ms)
    (hR : b.GrpReadsFirst ms) (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n)
    (hW : (b.graphN (logOf ms) n).Wf) (hsg : ∀ a c, b.BlkUpd ms a c → sg a c)
    (hsgb : ∀ a c k k', sg a c → b.InBlock ms k a → b.InBlock ms k' c → k = k')
    (hga : (b.graphN (logOf ms) n).GrpAcyclic sg) : b.BlockAcyclic ms n := by
  have hfst : ∀ k₁ k₂, b.BlockStep ms n k₁ k₂ → ∃ p, b.GBlockPivot ms k₁ p := by
    rintro _ _ ⟨P₁, β₁, Q₁, _, _, _, A₁, d, B₁, _, _, _, h₁, _, rfl, _, _, hd₁, _, hd, _, _⟩
    exact exists_gBlockPivot hR h₁ hd₁ hd
  have hsnd : ∀ k₁ k₂, b.BlockStep ms n k₁ k₂ → ∃ p, b.GBlockPivot ms k₂ p := by
    rintro _ _ ⟨_, _, _, P₂, β₂, Q₂, _, _, _, A₂, e, B₂, _, h₂, _, rfl, _, _, he₂, _, he, _⟩
    exact exists_gBlockPivot hR h₂ he₂ he
  have hpath : ∀ k₁ k₂, Relation.TransGen (b.BlockStep ms n) k₁ k₂ → ∀ p₁ p₂,
      b.GBlockPivot ms k₁ p₁ → b.GBlockPivot ms k₂ p₂ →
      Relation.TransGen ((b.graphN (logOf ms) n).grpStep sg) p₁ p₂ := by
    intro k₁ k₂ h
    induction h with
    | single h => exact fun p₁ p₂ h₁ h₂ => gpivot_step hsg htg htag hW h h₁ h₂
    | tail _ h ih =>
      intro p₁ p₂ h₁ h₂
      obtain ⟨p, hp⟩ := hfst _ _ h
      exact (ih p₁ p h₁ hp).trans (gpivot_step hsg htg htag hW h hp h₂)
  intro k hk
  -- the last step of the cycle, from a block `m ≠ k` back to `k`
  have hlast : ∃ m, Relation.TransGen (b.BlockStep ms n) k m ∧ b.BlockStep ms n m k := by
    cases hk with
    | single h => exact absurd rfl h.ne
    | tail hkm hmk => exact ⟨_, hkm, hmk⟩
  obtain ⟨m, hkm, hmk⟩ := hlast
  obtain ⟨p, hp⟩ := hsnd _ _ hmk
  obtain ⟨pm, hpm⟩ := hfst _ _ hmk
  rcases hga p pm (hpath _ _ hkm p pm hp hpm) (gpivot_step hsg htg htag hW hmk hpm hp) with
    rfl | hs
  · exact hmk.ne (inBlock_unique hpm.inBlock hp.inBlock)
  · exact hmk.ne (hsgb _ _ _ _ hs hp.inBlock hpm.inBlock).symm

/-- **Steps that read before they write but for one update group are acyclic along `po ∪ rf`** in
a graph acyclic up to the blocks' update groups (`BlkUpd`): `blockAcyclic_of_grpReadsFirst` with
`sg := BlkUpd`, which relates only events of one block (`inBlock_unique`). -/
theorem blockAcyclic_of_grpReadsFirst_blk {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {n : Nat} (htg : Tagged ms) (hR : b.GrpReadsFirst ms)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hW : (b.graphN (logOf ms) n).Wf)
    (hga : (b.graphN (logOf ms) n).GrpAcyclic (b.BlkUpd ms)) : b.BlockAcyclic ms n :=
  blockAcyclic_of_grpReadsFirst (b.BlkUpd ms) htg hR htag hW (fun _ _ h => h)
    (fun _ _ _ _ hs ha hc => by
      obtain ⟨k, hk₁, hk₂⟩ := hs.inBlock
      exact (inBlock_unique ha hk₁).trans (inBlock_unique hk₂ hc)) hga

omit [DecidableEq X] in
/-- **Steps that read before they write have one update at most**: two updates of one block
(`BlkUpd`) are one event, since an update may both leave and enter a step
(`Lab.leaving_of_isUpd`, `Lab.entering_of_isUpd`), which `Lab.ReadsFirst` allows of one label
only. -/
theorem BlkUpd.eq_of_readsFirst {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {a c : Eid}
    (hR : b.ReadsFirst ms) (h : b.BlkUpd ms a c) : a = c := by
  obtain ⟨P, β, Q, A₁, y, B₁, A₂, z, B₂, hms, h1, h2, hy, hz, rfl, rfl⟩ := h
  have hp := List.pairwise_filterMap.mp (hR β (by rw [hms]; simp))
  -- an update of the block before another one would leave before the other enters
  have key : ∀ {A A' B B' : List (Ev E (Access X V b.AMd))} {y z : Ev E (Access X V b.AMd)},
      β.2 = A ++ y :: B → β.2 = A' ++ z :: B' → (b.lab y).any Lab.isUpd = true →
      (b.lab z).any Lab.isUpd = true → A.length < A'.length → False := by
    intro A A' B B' y z e1 e2 hy hz hlt
    obtain ⟨M, -, rfl⟩ := split_two (e1.symm.trans e2) hlt
    rw [e1] at hp
    have hyz := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 z (by simp)
    cases hly : b.lab y with
    | none => rw [hly] at hy; cases hy
    | some ly =>
      cases hlz : b.lab z with
      | none => rw [hlz] at hz; cases hz
      | some lz =>
        rw [hly, Option.any_some] at hy
        rw [hlz, Option.any_some] at hz
        have := hyz ly hly lz hlz (Lab.leaving_of_isUpd hy)
        rw [Lab.entering_of_isUpd hz] at this
        cases this
  rcases Nat.lt_trichotomy A₁.length A₂.length with hlt | heq | hgt
  · exact (key h1 h2 hy hz hlt).elim
  · obtain ⟨rfl, hyz⟩ := List.append_inj (h1.symm.trans h2) heq
    obtain ⟨rfl, -⟩ := List.cons.inj hyz
    rfl
  · exact (key h2 h1 hz hy hgt).elim

/-- **Steps that read before they write are acyclic up to their update groups** in a consistent
graph of a truncation-exact model: the updates of one block are one event
(`BlkUpd.eq_of_readsFirst`), and the graph has no `po ∪ rf` cycle (`porf_acyclic_of_cons`). So the
group forms of the bridge (`reports_stop_whole_iff_grpReadsFirst`) cover steps that read before
they write, with `Lab.ReadsFirst.grpReadsFirst` for the steps' labels. -/
theorem grpAcyclic_blkUpd_of_readsFirst (hte : b.model.TruncExact)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat} (hR : b.ReadsFirst ms)
    (hW : (b.graphN (logOf ms) n).Wf) (hc : b.model.cons (b.graphN (logOf ms) n)) :
    (b.graphN (logOf ms) n).GrpAcyclic (b.BlkUpd ms) :=
  Graph.grpAcyclic_of_acyclic (porf_acyclic_of_cons hte hW hc) fun _ _ h => h.eq_of_readsFirst hR

/-! ## The moves of a run extend what the guessing memory reaches -/

omit [DecidableEq X] in
/-- A fault's events are no memory events. -/
theorem fault_evs_noMem {ε : Type} (i : Tid) (f : Fault ε) :
    ∀ e ∈ (f.evs i : List (Ev E (Access X V b.AMd))), ∀ a, e.2 ≠ .mem a := by
  cases f <;> simp [Fault.evs]

omit [DecidableEq X] in
/-- **A move extends what the guessing memory reaches by its events**, faulting or not, when every
step's memory events extend each log it reaches: a running thread's step logs its own events, its
memory events, then its creation or failed self-join; a wake-up logs its join, failed join or
barrier event, or nothing. Unlike `reach_greaches_of_ext`, the faulting move is covered, and the
state the guessing memory ends in is not tracked. -/
theorem move_greaches {σ μ ε C R : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hext : ∀ (i : Tid) (m m' : μ) (H : List (Ev E (Access X V b.AMd))) (mm : b.μ),
      b.GReaches H mm → ∃ mm', b.GReaches (H ++ tagAccs i (p.ext m m')) mm')
    {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E (Access X V b.AMd))}
    {res : Except (Fault ε) Unit}
    (hm : FVM.Concurrency.move p po k i = some (.ret l (res, k')))
    {H : List (Ev E (Access X V b.AMd))} {mm : b.μ} (h : b.GReaches H mm) :
    ∃ mm', b.GReaches (H ++ l) mm' := by
  have hstep : ∀ (l₁ : List E) (m m' : μ) (rest : List (Ev E (Access X V b.AMd))),
      (∀ e ∈ rest, ∀ a, e.2 ≠ .mem a) →
      ∃ mm', b.GReaches (H ++ (tagEv i l₁ ++ tagMem p i m m' ++ rest)) mm' := by
    intro l₁ m m' rest hr
    have h1 := b.greaches_pools h (tagEv i l₁) (by simp [tagEv])
    obtain ⟨mm', h2⟩ := hext i m m' _ mm h1
    exact ⟨mm', by simpa [tagMem, List.append_assoc] using b.greaches_pools h2 rest hr⟩
  have hone : ∀ pe : PoolEv E (Access X V b.AMd), (∀ a, pe ≠ .mem a) →
      ∃ mm', b.GReaches (H ++ [(i, pe)]) mm' :=
    fun pe hpe => ⟨mm, b.greaches_pools h _ (by simpa using hpe)⟩
  unfold FVM.Concurrency.move at hm
  cases hth : k.get i with
  | none => rw [hth] at hm; cases hm
  | some th =>
    rw [hth] at hm
    dsimp only at hm
    cases hst : th.status with
    | done r => rw [hst] at hm; cases hm
    | run c =>
      rw [hst] at hm
      simp only [Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₀ x =>
        rw [hr] at hm
        obtain ⟨r, s₁⟩ := x
        change k.answer p i th l₀ (r, s₁) = .ret l (res, k') at hm
        cases r with
        | error e =>
          simp only [Cfg.answer, T.ret.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          simpa using hstep l₀ _ _ [] (by simp)
        | ok nx =>
          simp only [Cfg.answer] at hm
          split at hm
          · simp only [T.ret.injEq] at hm
            obtain ⟨rfl, -⟩ := hm
            exact hstep l₀ _ _ _ (fault_evs_noMem i _)
          · simp only [T.ret.injEq] at hm
            obtain ⟨rfl, -⟩ := hm
            exact hstep l₀ _ _ _ (by cases nx <;> simp [Next.evs])
    | blocked w =>
      rw [hst] at hm
      dsimp only at hm
      cases w with
      | join u g =>
        obtain ⟨pe, rfl, hn⟩ := Cfg.resume_join_evs hm
        exact hone pe (by rintro a rfl; simp [PoolEv.named?] at hn)
      | detach u c =>
        obtain ⟨pe, rfl, hn⟩ := Cfg.resume_detach_evs hm
        exact hone pe (by rintro a rfl; simp [PoolEv.named?] at hn)
      | cond q c =>
        simp only [Cfg.resume] at hm
        split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          exact ⟨mm, by simpa using h⟩
        · cases hm
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (res, k')) := hm
        cases res with
        | error f =>
          obtain ⟨b', why, -, rfl, -⟩ := Cfg.barMove_err h'
          exact hone _ (by intro a h; cases h)
        | ok u =>
          cases u
          obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok h'
          exact hone pe (by rintro a rfl; simp [PoolEv.isBarOrRdv] at hpe)

omit [DecidableEq X] in
/-- **Moves extend what the guessing memory reaches by their events**, one after the other
(`move_greaches`): the moves of a run, or each move alone from the empty log. -/
theorem greaches_of_moves {σ μ ε C R : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hext : ∀ (i : Tid) (m m' : μ) (H : List (Ev E (Access X V b.AMd))) (mm : b.μ),
      b.GReaches H mm → ∃ mm', b.GReaches (H ++ tagAccs i (p.ext m m')) mm')
    {po : POrc} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (hmv : ∀ mv ∈ ms, ∃ (k k' : Cfg σ μ E C R) (res : Except (Fault ε) Unit),
      FVM.Concurrency.move p po k mv.1 = some (.ret mv.2 (res, k')))
    {H : List (Ev E (Access X V b.AMd))} {mm : b.μ} (h : b.GReaches H mm) :
    ∃ mm', b.GReaches (H ++ logOf ms) mm' := by
  induction ms generalizing H mm with
  | nil => exact ⟨mm, by simpa [logOf] using h⟩
  | cons mv ms ih =>
    obtain ⟨k, k', res, hm⟩ := hmv mv (List.mem_cons_self ..)
    obtain ⟨mm', h1⟩ := move_greaches hext hm h
    obtain ⟨mm'', h2⟩ := ih (fun mv' h' => hmv mv' (List.mem_cons_of_mem _ h')) h1
    exact ⟨mm'', by simpa [List.append_assoc] using h2⟩

end Binding

end FVM.Memory.Binding
