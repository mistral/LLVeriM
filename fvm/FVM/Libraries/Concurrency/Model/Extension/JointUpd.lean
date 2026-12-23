import FVM.Libraries.Concurrency.Model.Extension.Group
import FVM.Libraries.Concurrency.Model.Extension.OneThread

/-!
# Update atomicity among joint sources

SC gives an update one event that reads and writes (`Lab.upd`): it orders it as one point
(`acyclic (po ∪ com)`) and puts it right after its source in coherence (`atomicity`; docs: graphs
and models, "Accesses wider than a location"). A language whose accesses are judged by parts
(an access of several bytes, one event per byte) may need less: a read-modify-write that reads a
location from a write it does not act atomically with (one of another extent, or one that is not
atomic) is atomic towards no write there. Its read and its write are two points, and other writes
may come between its source and itself in coherence. Dropping the `atomicity` axiom is not enough
for that: the update `u` from-reads every write `w` coherence-between its source and itself, and
`w` is coherence-before `u`, a cycle of SC's order and of extended coherence at `u` alone
(`FVM.Tests.Concurrency.Model.Extension.JointUpd`).

**The joint relation** (`JointRel`, an argument of every definition below): which reads-from
edges into an update keep its atomicity (`JointRel.rel`, its source is **joint**), and which it
reads in two parts (`JointRel.split`); together they cover reads-from. An update with a joint
source keeps the models' atomicity. Any other update (a source that is not joint, or none: the
initial value) is **read in two parts**: its read, then its write, as herd's pair of events
(`rmw`) with `atomicity` restricted to joint pairs. The graph keeps one event; the model below
reads its edges by part:
* edges into the read part: program order and reads-from; out of it, from-reads (`RE.frU`);
* edges into the write part: coherence and from-reads; out of it, program order, reads-from and
  coherence; the read part is before the write part.
So an update read in two parts lets a path through it enter at the read and leave at the write, or
stay at one part, but never enter at the write and leave at the read: its from-reads (`RE.frU`)
follow only an edge into its read (`RE.ordJ`). An update whose source is in both
relations is read whole: its two-part edges are steps of its whole ones (`SC.cons_mono`).

**Three readings.**
* **Per event** (`JointRel.event`, the default argument): the source is atomic and the two modes
  are not apart (`Lab.jointSrc`, as no tearing among joint sources, `Lab.jacc`,
  `Model.NoTear`), each event judged alone.
* **Per access** (`JointRel.acc`): moreover the events of the reader's access, from its first to
  its last (`lst`), read consecutive events of one write access, in order, each from a joint source
  (`RE.wholeAcc`). The reader's positions are not compared with the writer's: a language whose
  joint sources have the reader's extent (not apart) gets the event at the same position. An update
  whose access reads several writes, or the initial value at one event, is read in two parts at
  every event.
* **Every source** (`JointRel.any`): every reads-from edge into an update keeps its atomicity,
  whatever its source (plain, of another extent, an initial write); an update is read in two parts
  only when it reads no write. It is bounded (`JointRel.any_bounded`). Its joint sources contain
  every other reading's, so of the three it accepts the fewest graphs.
**Fewer joint sources, more graphs** (`SC.cons_mono`): a reading whose joint
sources are among another's accepts every graph the other accepts. The per-access reading's are
among the per-event reading's (`JointRel.acc_sub_event`), so it accepts every graph the per-event
one accepts (`SC.cons_acc`) and reports no less.

**Events of one access.** A language that logs an access as several events, in program order,
reads them as one access: the read parts of an access's updates all come before their write parts,
so program order from one event of an access to another is no edge into a read part. Two events
are of one access by their group, thread and first event (`RE.sameAccB`, as `Lab.aacc`, of any
mode), at different locations; from-reads relate one location only, so program order between two
events at one location stays such an edge.

* `SC.catJ grp pos J`: SC's order with the from-reads of an update read in two parts after an edge
  into its read (`RE.ordJ`), atomicity among joint sources (`RE.atomicityJ`).

**`SC.catJ` accepts every graph SC accepts**, for every reading (`SC.cons_J`, `SC.pre_J`): each of
its relations is inside SC's, a step or two. So a binding to it reports no less than a binding to
SC. It is porf-acyclic and forbids `po ; com` two-cycles (`SC.noPoComJ`), which one-thread
agreement reads. It is extensible by a sink as SC is (`SC.snoc_preJ`, through `Cat.cons_of_sink`;
`ExtList.snocs_preJ`) when the reading is bounded at
a sink (`JointRel.Bounded`), as the per-event reading is (`JointRel.event_bounded`). The per-access
reading is not: an access's last event can make the sources of its earlier events joint, so a graph
extended by it may break their atomicity (`FVM.Tests.Concurrency.Model.Extension.JointUpd`,
`tornU1`).
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Joint sources -/

/-- **A joint source**: the write labelled `lw` that the event labelled `l` reads from is atomic
and its mode is not apart from `l`'s (`Lab.apart`, the write's mode first, as synchronising
reads-from reads it, `RE.rfS`). -/
def Lab.jointSrc (lw l : Lab Md X V O) : Bool := !(lw.apart l) && lw.md ModeClass.atomic

/-- **A reading of joint sources**: the reads-from edges into an update that keep its atomicity
(`rel`, the joint relation) and those it reads in two parts (`split`), which together cover
reads-from. An update whose source is in both is read whole (module doc). -/
structure JointRel (Md X V O : Type) where
  /-- the joint relation: the sources an update keeps its atomicity towards -/
  rel : RE Md X V O
  /-- the sources an update reads in two parts -/
  split : RE Md X V O
  /-- every reads-from edge of a well-formed graph is in one of them -/
  cover : ∀ G : Graph Md X V O, G.Wf → ∀ s r, G.rfE s r → rel.den G s r ∨ split.den G s r

/-- **The per-event reading**: a source is joint when it is atomic and its mode is not apart from
the reader's (`Lab.jointSrc`), each event judged alone; the other sources are read in two
parts. -/
def JointRel.event : JointRel Md X V O where
  rel := stat fun _ lw _ l => Lab.jointSrc lw l
  split := stat fun _ lw _ l => !Lab.jointSrc lw l
  cover G hW s r h := by
    obtain ⟨⟨l, hl, -⟩, ⟨ls, hls, -⟩, -⟩ := hW.rf_dom r s h
    cases hj : Lab.jointSrc ls l
    · exact .inr ⟨ls, l, hls, hl, by simp [hj]⟩
    · exact .inl ⟨ls, l, hls, hl, hj⟩

/-- **Every source joint**: every reads-from edge into an update keeps its atomicity, whatever its
source (atomic or not, of any extent); none is read in two parts. An update reads in two parts only
when it reads no write (the initial value). It is bounded (`JointRel.any_bounded`), and every
update is local for it (`JointRel.UpdLocal`, `updLocal_any`). -/
def JointRel.any : JointRel Md X V O where
  rel := stat fun _ _ _ _ => true
  split := stat fun _ _ _ _ => false
  cover G hW s r h := by
    obtain ⟨⟨l, hl, -⟩, ⟨ls, hls, -⟩, -⟩ := hW.rf_dom r s h
    exact .inl ⟨ls, l, hls, hl, rfl⟩

namespace RE

/-- reads-from from a joint source -/
def rfJ (J : JointRel Md X V O := .event) : RE Md X V O := inter rf J.rel

/-- reads-from from a source read in two parts -/
def rfN (J : JointRel Md X V O := .event) : RE Md X V O := inter rf J.split

/-- `[u]`, `u` an update with a joint source -/
def updJ (J : JointRel Md X V O := .event) : RE Md X V O :=
  inter (filt Lab.isU) (inter id (seq (inv (rfJ J)) (rfJ J)))

/-- `[u]`, `u` an update whose source is read in two parts -/
def updN (J : JointRel Md X V O := .event) : RE Md X V O :=
  inter (filt Lab.isU) (inter id (seq (inv (rfN J)) (rfN J)))

/-- `[e]`, `e` no update -/
def nonU : RE Md X V O := filt fun l => !l.isU

/-- the from-reads kept whole: those of an event that is no update, and of an update with a joint
source -/
def frK (J : JointRel Md X V O := .event) : RE Md X V O :=
  union (seq (union nonU (updJ J)) fr) (seq nonU frNone)

/-- **the from-reads of an update read in two parts** (its source read in two parts, or none): its
read part's -/
def frU (J : JointRel Md X V O := .event) : RE Md X V O :=
  union (seq (updN J) fr) (seq (filt Lab.isU) frNone)

/-- reads-from into an event that is no update or an update with a joint source -/
def rfK (J : JointRel Md X V O := .event) : RE Md X V O := seq rf (union nonU (updJ J))

/-- reads-from into an update read in two parts: into its read part -/
def rfU (J : JointRel Md X V O := .event) : RE Md X V O := seq rf (updN J)

/-- **update atomicity among joint sources** -/
def atomicityJ (J : JointRel Md X V O := .event) : RE Md X V O := seq (updJ J) (seq fr co)

section Acc
variable [DecidableEq X] {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat)

/-- **Two events of one access at different locations**: their modes name one group (`grp`), they
are in one thread, and their indices less their positions in the access (`pos`) agree. `pos` is
each event's position in its access as logged (`Lab.aacc`); a `pos` that splits an access
separates its events, so that `poR` keeps program order between them and the models through
updates read in two parts judge the access differently. -/
def sameAccB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  match la.mode?.bind grp, lb.mode?.bind grp with
  | some g, some g' => decide (g = g' ∧ a.tid = b.tid ∧
      (a.idx : Int) - (la.mode?.map pos).getD 0 = (b.idx : Int) - (lb.mode?.map pos).getD 0) &&
      !locB la lb
  | _, _ => false

/-- program order but between two events of one access at different locations: an edge into the
read part of an update. Which events are of one access reads `pos` (`sameAccB`), which must give
each event its position in its access as logged. -/
def poR : RE Md X V O := inter po (stat fun a la b lb => !sameAccB grp pos a la b lb)

/-- **SC's order through updates read in two parts**: program order and communication, the
from-reads of such an update only after an edge into its read part (`poR`, reads-from). -/
def ordJ (J : JointRel Md X V O := .event) : RE Md X V O :=
  union po (union rf (union co (union (frK J) (seq (union (poR grp pos) rf) (frU J)))))

end Acc

end RE

/-! ## The per-access reading -/

section PerAccess
variable {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat) (lst : Md → Bool)

namespace RE

/-- **Two events of one access**, the same event included: their modes name one group, they are
in one thread, and their indices less their positions agree; an event of no group is an access
of its own. `pos` is each event's position in its access as logged (`Lab.aacc`); a `pos` that
splits an access makes each part an access of its own. -/
def accB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  match la.mode?.bind grp, lb.mode?.bind grp with
  | some g, some g' => decide (g = g' ∧ a.tid = b.tid ∧
      (a.idx : Int) - (la.mode?.map pos).getD 0 = (b.idx : Int) - (lb.mode?.map pos).getD 0)
  | none, none => decide (a = b)
  | _, _ => false

/-- **The next event of an access**: `b` follows `a` in its thread, in `a`'s group, one position
on. -/
def nextB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  match la.mode?, lb.mode? with
  | some m, some m' => decide ((grp m).isSome = true ∧ grp m = grp m' ∧ a.tid = b.tid ∧
      b.idx = a.idx + 1 ∧ pos m' = pos m + 1)
  | _, _ => false

/-- **The first event of its access**: at position `0`, or of no group. -/
def firstB (l : Lab Md X V O) : Bool :=
  match l.mode? with
  | some m => (grp m).isNone || pos m == 0
  | none => true

/-- **The last event of its access** (`lst`), or of no group. -/
def lastB (l : Lab Md X V O) : Bool :=
  match l.mode? with
  | some m => (grp m).isNone || lst m
  | none => true

/-- **The next event of an access, reading the next event of the same write access** (one thread,
one group, the next index and position), both from joint sources (per event). The two events'
positions in their accesses are not compared. -/
def nextJ : RE Md X V O :=
  inter (stat (nextB grp pos)) (seq (inv rfJ) (seq (stat (nextB grp pos)) rfJ))

/-- **The events whose access reads one write access at every event**: the identity on the events
that `nextJ` reaches from the first event of their access, and from which it reaches the last
(`lst`). -/
def wholeAcc : RE Md X V O :=
  inter
    (inter id (seq (stat fun a la b lb => accB grp pos a la b lb && firstB grp pos lb)
      (star (nextJ grp pos))))
    (inter id (seq (star (nextJ grp pos)) (seq (filt (lastB grp lst)) (stat (accB grp pos)))))

end RE

/-- **The per-access reading**: a source is joint when it is per event (`Lab.jointSrc`) and the
events of the reader's access, from its first to its last (`lst`), read consecutive events of one
write access, in order, each from a joint source (`RE.wholeAcc`). It does not compare the reader's
positions with the writer's, nor ask the writer's events to be its whole access: a reader of a
contiguous part of a larger write access counts as reading one access. An instance whose joint
sources have the reader's extent gets the event at the same position (at byte labels).
Every source may be read in two parts: for an update read whole those edges are steps of its whole
ones. -/
def JointRel.acc : JointRel Md X V O where
  rel := seq rfJ (wholeAcc grp pos lst)
  split := stat fun _ _ _ _ => true
  cover G hW s r h := by
    obtain ⟨⟨l, hl, -⟩, ⟨ls, hls, -⟩, -⟩ := hW.rf_dom r s h
    exact .inr ⟨ls, l, hls, hl, rfl⟩

/-- **The per-access joint sources are per-event ones.** -/
theorem JointRel.acc_sub_event {G : Graph Md X V O} {s r : Eid}
    (h : (JointRel.acc grp pos lst).rel.den G s r) :
    (JointRel.event : JointRel Md X V O).rel.den G s r := by
  obtain ⟨m, ⟨-, hj⟩, hw⟩ := h
  obtain ⟨rfl, -⟩ := den_id.mp hw.1.1
  exact hj

end PerAccess

/-! ## Classifying an event's from-reads and reads-from -/

section Classify

variable {G : Graph Md X V O} {J : JointRel Md X V O}

omit [ModeClass Md] in
theorem den_nonU {r : Eid} {l : Lab Md X V O} (hl : G.lab r = some l) (h : l.isU = false) :
    (nonU : RE Md X V O).den G r r :=
  den_filt.mpr ⟨rfl, l, hl, by simp [h]⟩

/-- An update whose source is joint for `J` is an update with a joint source. -/
theorem den_updJ_of {s r : Eid} {l : Lab Md X V O} (hs : G.rf r = some s) (hl : G.lab r = some l)
    (hU : l.isU = true) (hj : J.rel.den G s r) : (updJ J).den G r r :=
  ⟨den_filt.mpr ⟨rfl, l, hl, hU⟩, den_id.mpr ⟨rfl, mem_of_lab hl⟩, s, ⟨hs, hj⟩, ⟨hs, hj⟩⟩

/-- An update whose source `J` reads in two parts is an update read in two parts. -/
theorem den_updN_of {s r : Eid} {l : Lab Md X V O} (hs : G.rf r = some s) (hl : G.lab r = some l)
    (hU : l.isU = true) (hj : J.split.den G s r) : (updN J).den G r r :=
  ⟨den_filt.mpr ⟨rfl, l, hl, hU⟩, den_id.mpr ⟨rfl, mem_of_lab hl⟩, s, ⟨hs, hj⟩, ⟨hs, hj⟩⟩

theorem den_updJ {s r : Eid} {ls l : Lab Md X V O} (hs : G.rf r = some s) (hls : G.lab s = some ls)
    (hl : G.lab r = some l) (hU : l.isU = true) (hj : Lab.jointSrc ls l = true) :
    (updJ : RE Md X V O).den G r r :=
  den_updJ_of hs hl hU ⟨ls, l, hls, hl, hj⟩

/-- An event with a source and a label is no update, an update with a joint source, or one whose
source is read in two parts. -/
theorem kinds {r s : Eid} (hW : G.Wf) (hs : G.rf r = some s) :
    (nonU : RE Md X V O).den G r r ∨ (updJ J).den G r r ∨ (updN J).den G r r := by
  obtain ⟨⟨l, hl, -⟩, -, -⟩ := hW.rf_dom r s hs
  cases hU : l.isU
  · exact .inl (den_nonU hl hU)
  · rcases J.cover G hW s r hs with hj | hj
    · exact .inr (.inl (den_updJ_of hs hl hU hj))
    · exact .inr (.inr (den_updN_of hs hl hU hj))

/-- **A from-read is kept whole or is an update's read part's.** -/
theorem fr_kinds {r w : Eid} (hW : G.Wf) (h : G.fr r w) :
    (frK J).den G r w ∨ (frU J).den G r w := by
  obtain ⟨-, s, hs, -⟩ := id h
  rcases kinds (J := J) hW hs with hk | hk | hk
  · exact .inl (.inl ⟨r, .inl hk, h⟩)
  · exact .inl (.inl ⟨r, .inr hk, h⟩)
  · exact .inr (.inl ⟨r, hk, h⟩)

/-- **So is a from-read of a sourceless read.** -/
theorem frNone_kinds {r w : Eid} (h : G.frNone r w) :
    (frK J).den G r w ∨ (frU J).den G r w := by
  obtain ⟨-, -, ⟨l, hl, -⟩, -, -⟩ := id h
  cases hU : l.isU
  · exact .inl (.inr ⟨r, den_nonU hl hU, h⟩)
  · exact .inr (.inr ⟨r, den_filt.mpr ⟨rfl, l, hl, hU⟩, h⟩)

/-- **A reads-from edge enters an update's read part, or an event read whole.** -/
theorem rf_kinds {w r : Eid} (hW : G.Wf) (h : G.rfE w r) :
    (rfK J).den G w r ∨ (rfU J).den G w r := by
  rcases kinds (J := J) hW h with hk | hk | hk
  · exact .inl ⟨r, h, .inl hk⟩
  · exact .inl ⟨r, h, .inr hk⟩
  · exact .inr ⟨r, h, hk⟩

omit [ModeClass Md] in
/-- Two events at one location have labels at one location. -/
theorem locB_of_sameLoc {a b : Eid} [DecidableEq X] (h : G.sameLoc a b) :
    ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ locB la lb = true := by
  obtain ⟨x, ha, hb⟩ := h
  obtain ⟨la, hla, hxa⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨lb, hlb, hxb⟩ := Option.bind_eq_some_iff.mp hb
  exact ⟨la, lb, hla, hlb, locB_iff.mpr ⟨x, hxa, hxb⟩⟩

theorem sameLoc_of_frU {a b : Eid} (hW : G.Wf) (h : (frU J).den G a b) : G.sameLoc a b := by
  rcases h with ⟨m, hm, hfr⟩ | ⟨m, hm, hfn⟩
  · obtain ⟨rfl, -⟩ := den_filt.mp hm.1
    obtain ⟨-, s, hs, hco⟩ := hfr
    exact sameLoc_trans (hW.rf_dom _ s hs).2.2 (hW.co_dom s b hco).2.2
  · obtain ⟨rfl, -⟩ := den_filt.mp hm
    exact hfn.2.2.2.2

omit [ModeClass Md] in
/-- Two events at one location are not two events of one access at different locations. -/
theorem sameAccB_of_locB [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ}
    {pos : Md → Nat} {a b : Eid} {la lb : Lab Md X V O} (h : locB la lb = true) :
    sameAccB grp pos a la b lb = false := by
  unfold sameAccB; split <;> simp [h]

/-! ### Inside the models' relations -/

theorem frK_sub {a b : Eid} (h : (frK J).den G a b) : (frAll : RE Md X V O).den G a b := by
  rcases h with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · rcases hm with hm | hm
    · obtain ⟨rfl, -⟩ := den_filt.mp hm; exact .inl h
    · obtain ⟨rfl, -⟩ := den_filt.mp hm.1; exact .inl h
  · obtain ⟨rfl, -⟩ := den_filt.mp hm; exact .inr h

theorem frU_sub {a b : Eid} (h : (frU J).den G a b) : (frAll : RE Md X V O).den G a b := by
  rcases h with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · obtain ⟨rfl, -⟩ := den_filt.mp hm.1; exact .inl h
  · obtain ⟨rfl, -⟩ := den_filt.mp hm; exact .inr h

theorem rfK_sub {a b : Eid} (h : (rfK J).den G a b) : G.rfE a b := by
  obtain ⟨m, h, hm⟩ := h
  rcases hm with hm | hm
  · obtain ⟨rfl, -⟩ := den_filt.mp hm; exact h
  · obtain ⟨rfl, -⟩ := den_filt.mp hm.1; exact h

theorem rfU_sub {a b : Eid} (h : (rfU J).den G a b) : G.rfE a b := by
  obtain ⟨m, h, hm⟩ := h
  obtain ⟨rfl, -⟩ := den_filt.mp hm.1; exact h

/-- **Atomicity among joint sources is inside the models' atomicity.** -/
theorem atomicityJ_sub {a b : Eid} (h : (atomicityJ J).den G a b) :
    (atomicity : RE Md X V O).den G a b := by
  obtain ⟨m, hm, n, hfr, hco⟩ := h
  exact ⟨m, hm.1, n, .inl hfr, hco⟩

/-! ### Between two readings

Against a reading `J`, a reading `J'` whose joint sources are among `J`'s (`hJ`) reads whole only
updates `J` reads whole, and an update `J'` reads in two parts is one `J` reads whole or in two
parts (`J`'s cover). -/

variable {J' : JointRel Md X V O}

theorem updJ_mono (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r) {a b : Eid}
    (h : (updJ J').den G a b) : (updJ J).den G a b := by
  obtain ⟨hf, hid, m, ⟨hrf1, hj1⟩, ⟨hrf2, hj2⟩⟩ := h
  exact ⟨hf, hid, m, ⟨hrf1, hJ _ _ hrf1 hj1⟩, ⟨hrf2, hJ _ _ hrf2 hj2⟩⟩

/-- **An update read in two parts by one reading is read whole or in two parts by another.** -/
theorem updN_split (hW : G.Wf) {a b : Eid} (h : (updN J').den G a b) :
    (updJ J).den G a b ∨ (updN J).den G a b := by
  obtain ⟨hf, hid, s, ⟨hrf, -⟩, -⟩ := h
  obtain ⟨rfl, -⟩ := den_id.mp hid
  rcases J.cover G hW s _ hrf with hj | hj
  · exact .inl ⟨hf, hid, s, ⟨hrf, hj⟩, ⟨hrf, hj⟩⟩
  · exact .inr ⟨hf, hid, s, ⟨hrf, hj⟩, ⟨hrf, hj⟩⟩

theorem frK_mono (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r) {a b : Eid}
    (h : (frK J').den G a b) : (frK J).den G a b := by
  rcases h with ⟨m, hm, h⟩ | h
  · rcases hm with hm | hm
    · exact .inl ⟨m, .inl hm, h⟩
    · exact .inl ⟨m, .inr (updJ_mono hJ hm), h⟩
  · exact .inr h

theorem rfK_mono (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r) {a b : Eid}
    (h : (rfK J').den G a b) : (rfK J).den G a b := by
  obtain ⟨m, h, hm⟩ := h
  rcases hm with hm | hm
  · exact ⟨m, h, .inl hm⟩
  · exact ⟨m, h, .inr (updJ_mono hJ hm)⟩

theorem atomicityJ_mono (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r) {a b : Eid}
    (h : (atomicityJ J').den G a b) : (atomicityJ J).den G a b := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, updJ_mono hJ hm, h⟩

/-- The from-reads of an update read whole are kept whole, whatever reading names them. -/
theorem frK_of_frU {u w : Eid} (hu : (updJ J).den G u u) (h : (frU J').den G u w) :
    (frK J).den G u w := by
  rcases h with ⟨m, hm, hfr⟩ | ⟨m, hm, hfn⟩
  · obtain ⟨rfl, -⟩ := den_filt.mp hm.1
    exact .inl ⟨_, .inr hu, hfr⟩
  · obtain ⟨rfl, -⟩ := den_filt.mp hm
    obtain ⟨-, -, s, ⟨hrf, -⟩, -⟩ := hu
    have h2 : G.rf _ = none := hfn.2.1
    have h3 : G.rf _ = some s := hrf
    rw [h3] at h2
    cases h2

/-- The from-reads of an update read in two parts are its read part's, whatever reading names
them. -/
theorem frU_of_frU {u w : Eid} (hu : (updN J).den G u u) (h : (frU J').den G u w) :
    (frU J).den G u w := by
  rcases h with ⟨m, hm, hfr⟩ | h
  · obtain ⟨rfl, -⟩ := den_filt.mp hm.1
    exact .inl ⟨_, hu, hfr⟩
  · exact .inr h

/-- **The from-reads of an update read in two parts by one reading are kept whole or its read
part's by another.** -/
theorem frU_split (hW : G.Wf) {u w : Eid} (h : (frU J').den G u w) :
    (frK J).den G u w ∨ (frU J).den G u w := by
  rcases h with ⟨m, hm, hfr⟩ | h
  · obtain ⟨rfl, -⟩ := den_filt.mp hm.1
    rcases updN_split (J := J) hW hm with hu | hu
    · exact .inl (.inl ⟨_, .inr hu, hfr⟩)
    · exact .inr (.inl ⟨_, hu, hfr⟩)
  · exact .inr (.inr h)

/-- **Reads-from into an update read in two parts by one reading enters its read part, or an
update read whole, by another.** -/
theorem rfU_split (hW : G.Wf) {a b : Eid} (h : (rfU J').den G a b) :
    (rfK J).den G a b ∨ (rfU J).den G a b := by
  obtain ⟨m, hrf, hm⟩ := h
  rcases updN_split (J := J) hW hm with hu | hu
  · exact .inl ⟨m, hrf, .inr hu⟩
  · exact .inr ⟨m, hrf, hu⟩

end Classify

/-! ## Sinks -/

/-- **A reading bounded at `e`**: both its relations have a bound there (`RE.Leaves`). -/
structure JointRel.LeavesAt (J : JointRel Md X V O) (G' : Graph Md X V O) (e : Eid) : Prop where
  /-- the joint relation has a bound -/
  rel : J.rel.Leaves G' e .any
  /-- the relation read in two parts has a bound -/
  split : J.split.Leaves G' e .any

/-- **A reading bounded at a sink**: bounded at every event where program order is a sink
(`PoSink`). Then the models with update atomicity among its joint sources are extensible by a
sink (`SC.snoc_preJ`). -/
def JointRel.Bounded (J : JointRel Md X V O) : Prop :=
  ∀ (G' : Graph Md X V O) (e : Eid), PoSink G' e → J.LeavesAt G' e

/-- **The per-event reading is bounded**: its relations are static. -/
theorem JointRel.event_bounded : (JointRel.event : JointRel Md X V O).Bounded :=
  fun _ _ _ => ⟨leaves_stat _, leaves_stat _⟩

omit [ModeClass Md] in
/-- **Every source joint is bounded**: its relations are static. -/
theorem JointRel.any_bounded : (JointRel.any : JointRel Md X V O).Bounded :=
  fun _ _ _ => ⟨leaves_stat _, leaves_stat _⟩

section Leaves
variable {G' : Graph Md X V O} {e : Eid} {J : JointRel Md X V O}

omit [ModeClass Md] in
theorem RE.leaves_upd {r : RE Md X V O} (hr : r.Leaves G' e .sink) :
    (inter (filt Lab.isU) (inter id (seq (inv r) r))).Leaves G' e .loop :=
  .interL (leaves_filt _) (.interL leaves_id (.seqA (.inv hr) (.loop hr)))

theorem RE.leaves_updJ (hJ : J.LeavesAt G' e) : (updJ J).Leaves G' e .loop :=
  leaves_upd (.interL .rf hJ.rel)

theorem RE.leaves_updN (hJ : J.LeavesAt G' e) : (updN J).Leaves G' e .loop :=
  leaves_upd (.interL .rf hJ.split)

theorem RE.leaves_frK (hJ : J.LeavesAt G' e) : (frK J).Leaves G' e .sink :=
  .union (.seqLS (.union (leaves_filt _) (leaves_updJ hJ)) .fr) (.seqLS (leaves_filt _) .frNone)

theorem RE.leaves_frU (hJ : J.LeavesAt G' e) : (frU J).Leaves G' e .sink :=
  .union (.seqLS (leaves_updN hJ) .fr) (.seqLS (leaves_filt _) .frNone)

theorem RE.leaves_atomicityJ (hJ : J.LeavesAt G' e) : (atomicityJ J).Leaves G' e .sink :=
  .seqLS (leaves_updJ hJ) (.seqS .fr (.loop .co))

end Leaves

/-! ## SC through updates read in two parts -/

section SCJ

variable [DecidableEq X] {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat)

/-- **SC with update atomicity among the joint sources of `J`**: its order through updates read in
two parts (`RE.ordJ`), atomicity among joint sources. -/
def SC.catJ (J : JointRel Md X V O := .event) : Cat Md X V O where
  axs := [.acyclic (ordJ grp pos J), .irrefl (atomicityJ J), Cat.causalAx]
  hb := plus (union po rf)

/-- SC with update atomicity among the joint sources of `J`, on memories that start at `init`. -/
abbrev SC.splitInitJ (init : X → V) (J : JointRel Md X V O := .event) : SplitModel Md X V O :=
  (SplitModel.ofCat .anyValue (SC.catJ grp pos J) trueFin).withInit init

variable {J : JointRel Md X V O}

instance SC.porfAcyclicJ (src : Sourceless) :
    ((SC.catJ grp pos J : Cat Md X V O).toModel src).PorfAcyclic :=
  Cat.porfAcyclic_of src (SC.catJ grp pos J) (ordJ grp pos J) (by simp [SC.catJ])
    (by simp [SC.catJ]) fun _ _ =>
    porf_sub (fun _ _ h => .inl (den_po ▸ h)) fun _ _ h => .inr (.inl h)

theorem SC.truncExact_initJ (init : X → V) :
    (SC.splitInitJ grp pos init J : SplitModel Md X V O).TruncExact :=
  (SplitModel.truncExact_ofCat .anyValue (SC.catJ grp pos J)).withInit init

variable {grp pos} {G : Graph Md X V O}

/-- **It forbids `po ; com` two-cycles**: program order is in its order, and so is each
communication edge, or, from an update read in two parts, the edge from the event before it in
program order (at one location, so not of its access) past it. -/
theorem SC.noPoComJ (hW : G.Wf) (hac : Acyclic ((ordJ grp pos J : RE Md X V O).den G)) :
    G.NoPoCom := by
  intro a b hab hba
  have hpo : (ordJ grp pos J : RE Md X V O).den G a b := .inl (den_po ▸ hab)
  have back : (frU J).den G b a → False := fun h => by
    obtain ⟨la, lb, hla, hlb, hl⟩ := locB_of_sameLoc (sameLoc_symm (sameLoc_of_frU hW h))
    have hR : (poR grp pos : RE Md X V O).den G a b :=
      ⟨den_po ▸ hab, la, lb, hla, hlb, by simp [sameAccB_of_locB hl]⟩
    exact hac a (.single (.inr (.inr (.inr (.inr ⟨b, .inl hR, h⟩)))))
  rcases hba with h | h | h | h
  · exact hac a (.tail (.single hpo) (.inr (.inl h)))
  · exact hac a (.tail (.single hpo) (.inr (.inr (.inl h))))
  · rcases fr_kinds (J := J) hW h with h | h
    · exact hac a (.tail (.single hpo) (.inr (.inr (.inr (.inl h)))))
    · exact back h
  · rcases frNone_kinds (J := J) h with h | h
    · exact hac a (.tail (.single hpo) (.inr (.inr (.inr (.inl h)))))
    · exact back h

/-- SC's order through updates read in two parts is inside SC's order, a step or two. -/
theorem SC.ordJ_sub {a b : Eid} (h : (ordJ grp pos J : RE Md X V O).den G a b) :
    Relation.TransGen ((SC.ord : RE Md X V O).den G) a b := by
  rcases h with h | h | h | h | ⟨m, hm, h⟩
  · exact .single (.inl h)
  · exact .single (.inr (.inl h))
  · exact .single (.inr (.inr (.inl h)))
  · exact .single (.inr (.inr (.inr (frK_sub h))))
  · refine .tail (.single ?_) (.inr (.inr (.inr (frU_sub h))))
    rcases hm with hm | hm
    · exact .inl hm.1
    · exact .inr (.inl hm)

/-- **SC with update atomicity among joint sources accepts every graph SC accepts**, for every
reading: its order is inside SC's (`SC.ordJ_sub`), its atomicity inside SC's (`atomicityJ_sub`).
So a binding to it judges consistent every run a binding to SC does, and reports no less. -/
theorem SC.cons_J {src : Sourceless} (h : (SC.cat : Cat Md X V O).cons src G) :
    (SC.catJ grp pos J).cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  simp only [SC.catJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact fun a ha =>
      SC.acyclic_of_cons h a (transGen_flatten (transGen_mono (fun _ _ => SC.ordJ_sub) ha))
  · exact fun a ha => h.2.2 (.irrefl atomicity) (by simp [SC.cat]) a (atomicityJ_sub ha)
  · exact h.2.2 Cat.causalAx (by simp [SC.cat])

/-- **And so do the split forms**, on memories that start at `init`. -/
theorem SC.pre_J {init : X → V} (h : (SC.splitInit init : SplitModel Md X V O).pre G) :
    (SC.splitInitJ grp pos init J).pre G :=
  ⟨SC.cons_J h.1, h.2⟩

/-- **Fewer joint sources, a smaller order**: with a reading `J'` whose joint sources are among
`J`'s, the order is inside `J`'s, a step or two: an update `J` reads whole and `J'` in two parts
keeps its from-reads after the edge into it. -/
theorem SC.ordJ_mono {J' : JointRel Md X V O} (hW : G.Wf)
    (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r) {a b : Eid}
    (h : (ordJ grp pos J' : RE Md X V O).den G a b) :
    Relation.TransGen ((ordJ grp pos J : RE Md X V O).den G) a b := by
  rcases h with h | h | h | h | ⟨m, hm, h⟩
  · exact .single (.inl h)
  · exact .single (.inr (.inl h))
  · exact .single (.inr (.inr (.inl h)))
  · exact .single (.inr (.inr (.inr (.inl (frK_mono hJ h)))))
  · rcases frU_split (J := J) hW h with h | h
    · refine .tail (.single ?_) (.inr (.inr (.inr (.inl h))))
      rcases hm with hm | hm
      · exact .inl hm.1
      · exact .inr (.inl hm)
    · exact .single (.inr (.inr (.inr (.inr ⟨m, hm, h⟩))))

/-- **Fewer joint sources, more graphs**: SC with update atomicity among the joint sources of a
reading `J'` accepts every graph it accepts among those of `J`, when every joint source of `J'`
is one of `J`'s. -/
theorem SC.cons_mono {J' : JointRel Md X V O} {src : Sourceless} (hW : G.Wf)
    (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    (h : (SC.catJ grp pos J).cons src G) : (SC.catJ grp pos J').cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  simp only [SC.catJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact fun a ha => h.2.2 (.acyclic (ordJ grp pos J)) (by simp [SC.catJ]) a
      (transGen_flatten (transGen_mono (fun _ _ => SC.ordJ_mono hW hJ) ha))
  · exact fun a ha => h.2.2 (.irrefl (atomicityJ J)) (by simp [SC.catJ]) a (atomicityJ_mono hJ ha)
  · exact h.2.2 Cat.causalAx (by simp [SC.catJ])

/-- **Its axioms are sinks** where program order is, for a reading bounded there. -/
theorem SC.axs_leavesJ {G' : Graph Md X V O} {e : Eid} (h : PoSink G' e) (hJ : J.LeavesAt G' e) :
    ∀ ax ∈ (SC.catJ grp pos J : Cat Md X V O).axs, ax.Leaves G' e := by
  intro ax hm
  simp only [SC.catJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .union h.po (.union .rf (.union .co (.union (leaves_frK hJ)
      (.seqS (.union (.interL h.po (leaves_stat _)) .rf) (.loop (leaves_frU hJ))))))
  · exact leaves_atomicityJ hJ
  · exact Cat.causalAx_leaves h.po h.not_cau

variable {init : X → V} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid}

/-- **SC with update atomicity among joint sources is extensible** as SC is (`snoc_pre`), for a
reading bounded at a sink (the per-event one by default): appending to a thread no event joins a
read or an update from a coherence-maximal write (or of the initial value), a write
coherence-last at its location, or a fence. -/
theorem SC.snoc_preJ (hw : G.Wf) (hc : (SC.splitInitJ grp pos init J : SplitModel Md X V O).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (h : ExtOk init G l x src)
    (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (G.snoc t l src).Wf ∧
      (SC.splitInitJ grp pos init J : SplitModel Md X V O).pre (G.snoc t l src) :=
  have hp := poSink_snoc hlive h
  ⟨wf_snoc hw h, Cat.cons_of_sink (newSink_snoc hw h) (SC.axs_leavesJ hp (hJ _ _ hp))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

/-- **And by a group**, appended to a thread no event joins. -/
theorem ExtList.snocs_preJ {es : List (Lab Md X V O × Option Eid)} (h : ExtList init t G es)
    (hw : G.Wf) (hc : (SC.splitInitJ grp pos init J : SplitModel Md X V O).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (G.snocs t es).Wf ∧ (SC.splitInitJ grp pos init J : SplitModel Md X V O).pre (G.snocs t es) :=
  h.preserve (fun _ _ _ _ hw hc hlive hx => (SC.snoc_preJ hw hc hlive hx hJ).2) hw hc hlive

end SCJ

/-! ## The per-access reading accepts more -/

section PerAccessCons
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {lst : Md → Bool} {G : Graph Md X V O}

/-- **SC with update atomicity among per-access joint sources accepts every graph it accepts among
per-event ones** (`SC.cons_mono`, `JointRel.acc_sub_event`): a binding to it reports no less. -/
theorem SC.cons_acc {src : Sourceless} (hW : G.Wf) (h : (SC.catJ grp pos).cons src G) :
    (SC.catJ grp pos (JointRel.acc grp pos lst)).cons src G :=
  SC.cons_mono hW (fun _ _ _ h => JointRel.acc_sub_event _ _ _ h) h

end PerAccessCons

end FVM.Concurrency
