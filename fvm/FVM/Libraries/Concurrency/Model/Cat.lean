import FVM.Libraries.Concurrency.Model.Modes
import FVM.Libraries.Concurrency.Graph.Construct

/-!
# A fragment of the cat language

The library's graph models are written in a fragment of the cat language, as relational expressions
over the graph's base relations with three kinds of axioms (docs: graphs and models, "Models in a
relational language").

* `RE`: static relations (computed from two events' names and labels: the order within a thread,
  program order's immediate edges, same location, `[p]`, mode filters), reads-from `rf`,
  coherence `co`, from-reads `fr` of reads with a source, from-reads `frNone` of sourceless reads,
  union, intersection, sequence, transitive closure and inverse.
* `Ax`: `acyclic r`, `irrefl r`, `empty r`.
* `Cat`: a list of axioms, a happens-before expression and a list of flags; `Cat.toModel src c` is
  the `GraphModel` of `c` under the rule `src` for sourceless reads.

**Flags** (cat's `flag`) are checks that report instead of filtering: consistency does not read them
(`Cat.cons_flags`), a graph that fails a flag's check raises it (`Cat.Raises`), and a binding maps
a raised flag to a consequence for the run. A flag raised on a prefix stays raised
(`Cat.Raises.of_restrict`).

**Ordering models** (an instruction set's) read fences by the pairs of event kinds they order
(`RE.fenced`), and dependencies and the pairing of a split read-modify-write as static relations
(`RE.dep`, `RE.rmw`) on what the later event's mode cites (`Model.Modes`). The relations that read
the other classifiers of instruction sets, scopes and coherence are in `Model.Kinds`,
`Model.Scope` and `Model.Coherent`.

**Program order** is `RE.po`, the transitive closure of a static relation that is the graph's
`poStep`: the order within a thread and the cross-thread edges, of creation, join, spawn to join,
failed joins and barriers (`den_po`). The order within a thread alone is `RE.sb`.

**The causal axiom** (`Cat.causalAx`, docs: graphs and models, "The causal order"): the graph's
causal edges (`Graph.cau`) are the static relation `RE.cau` (`den_cau`), and the axiom
`irrefl (cau ; (po ∪ rf ∪ cau)*)` forbids a cycle of program order, reads-from and causal edges
through a causal edge (`Graph.causalAx_iff`). With `po ∪ rf` acyclic it makes `po ∪ rf ∪ cau`
acyclic (`Graph.acyclic_porfc_of`, `Graph.acyclic_porfc_iff_causal`); on a graph with no causal
edge it holds, so appending it to a model changes no verdict there
(`Cat.cons_append_causalAx_iff`). It reads no mode (`Cat.causalAx_comap`).

**Sourceless reads.** A read with no source write (`rf r = none`) is what the graph has for a
read of a location no write reaches (with an initialising thread, which writes the initial
values, a read of an initialised location has a source; docs: graphs and models, "The initial
state"). The rule for them is an explicit
parameter of every model, `Sourceless`:
* `forbidden`: every read has a source; a graph with a sourceless read is inconsistent;
* `anyValue`: a sourceless read is allowed and its value is the language's (`ValOk` does not
  check it; a language may make it an undefined value). It is coherence-before every write to
  its location (`frNone`, herd's convention for reads of the initial value), so in a model whose
  coherence axiom covers `hb ; frNone` no write to its location happens before it.
`frNone` is empty under `forbidden`, so the models put it in their communication relation in
both cases.

**Prefix-closed.** Every model of this fragment is prefix-closed (`Cat.prefixClosed`), with no
assumption on the axioms: the base relations of a prefix are contained in those of the graph
(`RE.den_restrict`), every operator is monotone, and the three axiom forms are antimonotone.
Difference and complement are allowed only inside a static relation, where a prefix keeps them
exact. Outside the fragment the property fails: a dynamic difference in a release sequence (as in
Dat3M's `c11.cat`) accepts a graph and rejects a prefix of it.

**Credits.** The language of models is a fragment of the cat language of herd (J. Alglave,
L. Maranget, M. Tautschnig, "Herding Cats: Modelling, Simulation, Testing, and Data Mining for Weak
Memory", TOPLAS 36(2), 2014). That a model whose primitive relations are used only positively is
prefix-closed is an observation of Kater (M. Kokologiannakis, O. Lahav, V. Vafeiadis, "Kater:
Automating Weak Memory Model Metatheory and Consistency Checking", POPL 2023) (docs: credits,
"Graphs and models").
-/

namespace FVM.Concurrency
open Graph

variable {Md X V O : Type}

/-- **From-reads of a sourceless read**: a read with no source is coherence-before every other
write to its location (it reads before all of them). -/
def Graph.frNone (G : Graph Md X V O) : Rel :=
  fun r w => r ≠ w ∧ G.rf r = none ∧ G.isR r ∧ G.isW w ∧ G.sameLoc r w

/-- What a model does with a read that has no source write. -/
inductive Sourceless where
  /-- every read has a source: a sourceless read makes the graph inconsistent -/
  | forbidden
  /-- a sourceless read is allowed; what its value means is the language's -/
  | anyValue
  deriving DecidableEq, Repr

/-- The condition a rule puts on a graph. -/
def Sourceless.ok (G : Graph Md X V O) : Sourceless → Prop
  | .forbidden => ∀ r, G.isR r → (G.rf r).isSome
  | .anyValue => True

namespace Graph
variable {G : Graph Md X V O}

theorem sameLoc_symm {a b : Eid} (h : G.sameLoc a b) : G.sameLoc b a :=
  let ⟨x, ha, hb⟩ := h; ⟨x, hb, ha⟩

theorem sameLoc_trans {a b c : Eid} (h1 : G.sameLoc a b) (h2 : G.sameLoc b c) : G.sameLoc a c := by
  obtain ⟨x, ha, hb⟩ := h1; obtain ⟨y, hb', hc⟩ := h2
  rw [hb] at hb'; cases hb'; exact ⟨x, ha, hc⟩

/-- **The read `r` sees the write `w`**: it reads from `w` or from a write coherence-after it. -/
def Sees (G : Graph Md X V O) (r w : Eid) : Prop := ∃ w', G.rf r = some w' ∧ (w' = w ∨ G.co w w')

/-- A read at the location of another write, not from-reads-before it (neither reading a write
coherence-before it nor sourceless), sees it. How a model's coherence axiom gives visibility. -/
theorem Wf.sees_of_not_fr (hG : G.Wf) {r w : Eid} (hr : G.isR r) (hw : G.isW w)
    (hl : G.sameLoc r w) (hne : r ≠ w) (hfr : ¬ G.fr r w) (hfrN : ¬ G.frNone r w) :
    G.Sees r w := by
  cases hrf : G.rf r with
  | none => exact absurd ⟨hne, hrf, hr, hw, hl⟩ hfrN
  | some w' =>
    refine ⟨w', hrf, ?_⟩
    by_cases heq : w' = w
    · exact .inl heq
    have ⟨_, hw', hl'⟩ := hG.rf_dom r w' hrf
    rcases hG.co_total w w' hw hw' (sameLoc_trans (sameLoc_symm hl) hl') (Ne.symm heq) with h | h
    · exact .inr h
    · exact absurd ⟨hne, w', hrf, h⟩ hfr

end Graph

/-- Relational expressions over a graph. `stat s`: a relation computed from the two events' names
and labels only (a Boolean function, so that a model can be evaluated on a finite graph). -/
inductive RE (Md X V O : Type) where
  /-- the pairs of events whose names and labels pass `s` -/
  | stat (s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool)
  /-- reads-from, from the write to the read -/
  | rf
  /-- coherence -/
  | co
  /-- from a read with a source to the writes coherence-after its source -/
  | fr
  /-- from a sourceless read to every other write to its location -/
  | frNone
  /-- the pairs in either expression -/
  | union (a b : RE Md X V O)
  /-- the pairs in both expressions -/
  | inter (a b : RE Md X V O)
  /-- a step of `a`, then a step of `b` -/
  | seq (a b : RE Md X V O)
  /-- one or more steps of `a` -/
  | plus (a : RE Md X V O)
  /-- `a` read backwards -/
  | inv (a : RE Md X V O)

namespace RE

/-- the relation an expression denotes on a graph -/
def den (G : Graph Md X V O) : RE Md X V O → Rel
  | stat s => fun a b => ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ s a la b lb = true
  | rf => G.rfE
  | co => G.co
  | fr => G.fr
  | frNone => G.frNone
  | union a b => Rel.union (a.den G) (b.den G)
  | inter a b => Rel.inter (a.den G) (b.den G)
  | seq a b => Rel.seq (a.den G) (b.den G)
  | plus a => Rel.plus (a.den G)
  | inv a => Rel.inv (a.den G)

/-! ### Derived expressions -/

/-- the order within a thread, on names -/
def sbB (a b : Eid) : Bool := decide (a.tid = b.tid ∧ a.idx < b.idx)

/-- the immediate program-order edges (`Lab.poEdge`) between two events, decided on their names
and labels -/
def poStepB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  decide (Lab.poEdge a la b lb)

theorem poStepB_iff {a b : Eid} {la lb : Lab Md X V O} :
    poStepB a la b lb = true ↔ Lab.poEdge a la b lb :=
  decide_eq_true_iff

/-- the order within a thread -/
def sb : RE Md X V O := stat fun a _ b _ => sbB a b

/-- the immediate program-order edges (`Graph.poStep`) as a static relation -/
def poStep : RE Md X V O := stat poStepB

/-- **program order**, its cross-thread edges included (`den_po`) -/
def po : RE Md X V O := plus poStep

/-- the causal edges (`Lab.cauEdge`) between two events, decided on their names and labels -/
def cauB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  decide (Lab.cauEdge a la b lb)

/-- **the causal edges** (`Graph.cau`) as a static relation (`den_cau`): orders every run puts on
two events that carry no visibility -/
def cau : RE Md X V O := stat cauB

/-- `[p]`: the identity on events whose label passes `p` -/
def filt (p : Lab Md X V O → Bool) : RE Md X V O := stat fun a la b _ => decide (a = b) && p la

/-- the identity on events -/
def id : RE Md X V O := stat fun a _ b _ => decide (a = b)

/-- `r?`: reflexive closure, on events -/
def opt (r : RE Md X V O) : RE Md X V O := union id r

/-- `r*`, on events -/
def star (r : RE Md X V O) : RE Md X V O := opt (plus r)

/-- different threads -/
def ext : RE Md X V O := stat fun a _ b _ => decide (a.tid ≠ b.tid)

/-- external reads-from -/
def rfe : RE Md X V O := inter rf ext

/-- the pairs of events whose modes are not apart (`Lab.apart`, `ModeClass.apart`, the first
event's mode first; false when either has no mode) -/
def napart [ModeClass Md] : RE Md X V O := stat fun _ la _ lb => !la.apart lb

/-- **Synchronising reads-from**: reads-from from a write whose mode is not apart from the reading
access's (`ModeClass.apart`, the write's mode first). Two accesses with apart modes do not act
atomically together (accesses of different extents to overlapping memory, say), so a model that
synchronises through `rfS` makes a read that reads from a write with a mode apart from its own
acquire nothing from it. With no apart modes it is reads-from (`rfS_of_noApart`). -/
def rfS [ModeClass Md] : RE Md X V O := inter rf napart

/-- from-reads of every read, sourceless ones included -/
def frAll : RE Md X V O := union fr frNone

/-- communication: `rf ∪ co ∪ fr`, sourceless reads included -/
def com : RE Md X V O := union rf (union co frAll)

/-- extended coherence order -/
def eco : RE Md X V O := plus com

/-- update atomicity: no write comes between an update's source and the update in coherence -/
def atomicity : RE Md X V O := seq (filt Lab.isU) (seq frAll co)

/-- the same thread -/
def int : RE Md X V O := stat fun a _ b _ => decide (a.tid = b.tid)

/-- internal reads-from: from a write to a read of its thread -/
def rfi : RE Md X V O := inter rf int

/-- external coherence -/
def coe : RE Md X V O := inter co ext

/-- external from-reads, sourceless reads included -/
def fre : RE Md X V O := inter frAll ext

/-- `[k]`: the events of kind `k`, as a fence orders them: a read or a write by its direction alone
(an update is both), as the models of explicit accesses read them, whatever the event's kind; an
instruction set's finer classes by the event's kind (`Lab.ofKind`). `RE.ofKind` reads a read's and
a write's kind too. -/
def acc [ModeClass Md] : AccKind → RE Md X V O
  | .read => filt Lab.isR
  | .write => filt Lab.isW
  | k => filt (Lab.ofKind k)

/-! ### Fences, dependencies and split read-modify-writes

What an ordering model reads beyond the modes' annotations (`Model.Modes`). Dependencies and the
pairing of a split read-modify-write are named in the later event's mode by the earlier event's
position in the thread, so both are static relations: exact on prefixes, and every model built
with them prefix-closed (`Cat.prefixClosed`), with no relation of their own in the graph. -/

section Order
variable [ModeClass Md]

/-- **Fence order of kinds `k` then `k'`**: `[k] ; po ; [F] ; po ; [k']`, for a fence `F` whose mode
orders the accesses of kind `k` before it with those of kind `k'` after it (`ModeClass.orders`). -/
def fenced (k k' : AccKind) : RE Md X V O :=
  seq (acc k) (seq po (seq (filt fun l => l.isF && l.md fun m => ModeClass.orders m k k')
    (seq po (acc k'))))

/-- `b`'s label cites the event at position `a.idx` of its thread, earlier than `b`, through `cites`
of its mode -/
def citesB (cites : Md → Nat → Bool) (a b : Eid) (lb : Lab Md X V O) : Bool :=
  decide (a.tid = b.tid) && decide (a.idx < b.idx) && lb.md fun m => cites m a.idx

/-- **Dependency of kind `k`**: from an earlier event of a thread to a later event of that thread
whose mode cites it with kind `k` (`ModeClass.deps`). -/
def dep (k : DepKind) : RE Md X V O :=
  stat fun a _ b lb => citesB (fun m i => decide ((k, i) ∈ ModeClass.deps m)) a b lb

/-- **The pairing of a split read-modify-write**: from a read to a later write of its thread whose
mode names it as its paired read (`ModeClass.pair?`). -/
def rmw : RE Md X V O :=
  stat fun a la b lb =>
    la.isR && lb.isW && citesB (fun m i => decide (ModeClass.pair? m = some i)) a b lb

end Order

section Loc
variable [DecidableEq X]

/-- two labels access the same location -/
def locB (la lb : Lab Md X V O) : Bool := la.loc?.isSome && decide (la.loc? = lb.loc?)

theorem locB_iff {la lb : Lab Md X V O} :
    locB la lb = true ↔ ∃ x, la.loc? = some x ∧ lb.loc? = some x := by
  unfold locB; cases la.loc? <;> simp [eq_comm]

/-- same location -/
def loc : RE Md X V O := stat fun _ la _ lb => locB la lb

/-- not the same location (different locations, or not both accesses) -/
def nloc : RE Md X V O := stat fun _ la _ lb => !locB la lb

/-- `po ∩ loc` -/
def poLoc : RE Md X V O := inter po loc

/-- `sb ∩ loc`: same thread, same location -/
def sbLoc : RE Md X V O := inter sb loc

end Loc

/-! ### Denotations -/

variable {G : Graph Md X V O}

theorem den_filt {p : Lab Md X V O → Bool} {a b : Eid} :
    (filt p).den G a b ↔ a = b ∧ G.has p a := by
  constructor
  · rintro ⟨la, lb, ha, -, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, la, ha, h.2⟩
  · rintro ⟨rfl, la, ha, hp⟩; exact ⟨la, la, ha, ha, by simp [hp]⟩

theorem den_id {a b : Eid} : (id : RE Md X V O).den G a b ↔ a = b ∧ G.mem a := by
  constructor
  · rintro ⟨la, lb, ha, -, h⟩; exact ⟨of_decide_eq_true h, mem_of_lab ha⟩
  · rintro ⟨rfl, ha⟩
    obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
    exact ⟨la, la, hla, hla, decide_eq_true rfl⟩

theorem den_sb : sb.den G = G.sb := by
  funext a b; apply propext
  constructor
  · rintro ⟨_, lb, _, hb, h⟩
    obtain ⟨ht, hi⟩ := of_decide_eq_true h
    exact ⟨ht, hi, mem_of_lab hb⟩
  · rintro ⟨ht, hi, hb⟩
    have ha : G.mem a := by rw [mem_iff] at hb ⊢; rw [ht]; omega
    obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨la, lb, hla, hlb, decide_eq_true ⟨ht, hi⟩⟩

theorem den_poStep : poStep.den G = G.poStep := by
  funext a b; simp only [den, poStep, poStepB_iff]; exact propext poStep_iff_poEdge.symm

/-- `RE.po` is the graph's program order. -/
theorem den_po : po.den G = G.po := by
  show Rel.plus (poStep.den G) = G.po
  rw [den_poStep]; rfl

/-- `RE.cau` is the graph's causal edges. -/
theorem den_cau : cau.den G = G.cau := by
  funext a b; simp only [den, cau, cauB, decide_eq_true_eq]; rfl

theorem den_loc [DecidableEq X] {a b : Eid} : (loc : RE Md X V O).den G a b ↔ G.sameLoc a b := by
  constructor
  · rintro ⟨la, lb, ha, hb, h⟩
    obtain ⟨x, h1, h2⟩ := locB_iff.mp h
    exact ⟨x, by simp [Graph.loc?, ha, h1], by simp [Graph.loc?, hb, h2]⟩
  · rintro ⟨x, h1, h2⟩
    have ma := mem_of_loc? h1
    have mb := mem_of_loc? h2
    obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ma
    obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp mb
    refine ⟨la, lb, hla, hlb, locB_iff.mpr ⟨x, ?_, ?_⟩⟩
    · simpa [Graph.loc?, hla] using h1
    · simpa [Graph.loc?, hlb] using h2

theorem frAll_sub_eco {r w : Eid} (h : (frAll : RE Md X V O).den G r w) :
    (eco : RE Md X V O).den G r w :=
  .single (.inr (.inr h))

/-- Synchronising reads-from: a reads-from edge between two labels whose modes are not apart. -/
theorem den_rfS [ModeClass Md] {w r : Eid} : (rfS : RE Md X V O).den G w r ↔
    G.rf r = some w ∧ ∃ lw lr, G.lab w = some lw ∧ G.lab r = some lr ∧ lw.apart lr = false := by
  constructor
  · rintro ⟨h1, lw, lr, hw, hr, h⟩
    exact ⟨h1, lw, lr, hw, hr, by simpa using h⟩
  · rintro ⟨h1, lw, lr, hw, hr, h⟩
    exact ⟨h1, lw, lr, hw, hr, by simp [h]⟩

/-- Synchronising reads-from is reads-from. -/
theorem rf_of_rfS [ModeClass Md] {w r : Eid} (h : (rfS : RE Md X V O).den G w r) :
    G.rf r = some w :=
  h.1

/-- A reads-from edge between labels whose modes are not apart synchronises. -/
theorem rfS_of {w r : Eid} [ModeClass Md] {lw lr : Lab Md X V O} (hrf : G.rf r = some w)
    (hlw : G.lab w = some lw) (hlr : G.lab r = some lr) (h : lw.apart lr = false) :
    (rfS : RE Md X V O).den G w r :=
  den_rfS.mpr ⟨hrf, lw, lr, hlw, hlr, h⟩

/-- With no apart modes, a reads-from edge between two events is synchronising. -/
theorem rfS_of_mem [ModeClass Md] (h : ∀ m m' : Md, ModeClass.apart m m' = false) {w r : Eid}
    (hrf : G.rf r = some w) (hw : G.mem w) (hr : G.mem r) : (rfS : RE Md X V O).den G w r := by
  obtain ⟨lr, hlr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨lw, hlw⟩ := Option.isSome_iff_exists.mp hw
  exact rfS_of hrf hlw hlr (Lab.apart_of_noApart h lw lr)

/-- **With no apart modes, synchronising reads-from is reads-from**, on a well-formed graph. -/
theorem rfS_of_noApart [ModeClass Md] (hG : G.Wf) (h : ∀ m m' : Md, ModeClass.apart m m' = false)
    {w r : Eid} (hrf : G.rf r = some w) : (rfS : RE Md X V O).den G w r :=
  rfS_of_mem h hrf (mem_of_rf hG hrf).2 (mem_of_rf hG hrf).1

theorem citesB_iff {cites : Md → Nat → Bool} {a b : Eid} {lb : Lab Md X V O} :
    citesB cites a b lb = true ↔
      a.tid = b.tid ∧ a.idx < b.idx ∧ ∃ m, lb.mode? = some m ∧ cites m a.idx = true := by
  unfold citesB Lab.md
  cases lb.mode? <;> simp [and_assoc]

/-- A static relation of cited events lies in the order within a thread. -/
theorem sb_of_cites {cites : Md → Nat → Bool} {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool}
    (hs : ∀ a la b lb, s a la b lb = true → citesB cites a b lb = true) {a b : Eid}
    (h : (stat s).den G a b) : G.sb a b := by
  obtain ⟨la, lb, -, hb, h⟩ := h
  obtain ⟨ht, hi, -⟩ := citesB_iff.mp (hs a la b lb h)
  exact ⟨ht, hi, mem_of_lab hb⟩

/-- **Dependencies lie in the order within a thread.** -/
theorem sb_of_dep [ModeClass Md] {k : DepKind} {a b : Eid} (h : (dep k : RE Md X V O).den G a b) :
    G.sb a b :=
  sb_of_cites (fun _ _ _ _ h => h) h

/-- **The pairing of a split read-modify-write lies in the order within a thread.** -/
theorem sb_of_rmw [ModeClass Md] {a b : Eid} (h : (rmw : RE Md X V O).den G a b) : G.sb a b :=
  sb_of_cites (fun _ _ _ _ h => by simp only [Bool.and_eq_true] at h; exact h.2) h

/-- A dependency, by its labels. -/
theorem den_dep [ModeClass Md] {k : DepKind} {a b : Eid} : (dep k : RE Md X V O).den G a b ↔
    G.mem a ∧ a.tid = b.tid ∧ a.idx < b.idx ∧
      ∃ lb m, G.lab b = some lb ∧ lb.mode? = some m ∧ (k, a.idx) ∈ ModeClass.deps m := by
  constructor
  · rintro ⟨la, lb, ha, hb, h⟩
    obtain ⟨ht, hi, m, hm, hk⟩ := citesB_iff.mp h
    exact ⟨mem_of_lab ha, ht, hi, lb, m, hb, hm, of_decide_eq_true hk⟩
  · rintro ⟨ha, ht, hi, lb, m, hb, hm, hk⟩
    obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
    exact ⟨la, lb, hla, hb, citesB_iff.mpr ⟨ht, hi, m, hm, decide_eq_true hk⟩⟩

/-- `po ∪ rf` is inside any expression containing `po` and `rf`, up to closure. -/
theorem porf_sub {r : RE Md X V O} (hpo : Rel.Sub G.po (r.den G))
    (hrf : Rel.Sub G.rfE (r.den G)) : Rel.Sub G.porf (Relation.TransGen (r.den G)) :=
  fun a b h => h.elim (fun h => .single (hpo a b h)) (fun h => .single (hrf a b h))

/-! ### Prefixes -/

/-- **The relations of a prefix are contained in those of the graph.** -/
theorem den_restrict (G : Graph Md X V O) (n : Nat → Nat) :
    ∀ (e : RE Md X V O), Rel.Sub (e.den (G.restrict n)) (e.den G)
  | stat s => by
    rintro a b ⟨la, lb, ha, hb, h⟩
    exact ⟨la, lb, (lab_of_restrict ha).2, (lab_of_restrict hb).2, h⟩
  | rf => fun _ _ h => (rf_restrict_some h).2
  | co => fun _ _ h => h.1
  | fr => by
    rintro r w ⟨hne, w0, h1, h2⟩
    exact ⟨hne, w0, (rf_restrict_some h1).2, h2.1⟩
  | frNone => by
    rintro r w ⟨hne, h1, hR, hW, hL⟩
    obtain ⟨hR, ir⟩ := (has_restrict n _ r).mp hR
    refine ⟨hne, ?_, hR, ((has_restrict n _ w).mp hW).1, sameLoc_of_restrict hL⟩
    simpa [rf_restrict, ir] using h1
  | union a b => fun x y h => h.elim (fun h => .inl (den_restrict G n a x y h))
      (fun h => .inr (den_restrict G n b x y h))
  | inter a b => fun x y h => ⟨den_restrict G n a x y h.1, den_restrict G n b x y h.2⟩
  | seq a b => fun x y ⟨z, h1, h2⟩ => ⟨z, den_restrict G n a x z h1, den_restrict G n b z y h2⟩
  | plus a => fun _ _ h => transGen_mono (den_restrict G n a) h
  | inv a => fun x y h => den_restrict G n a y x h

end RE

/-- Axioms of a cat model. -/
inductive Ax (Md X V O : Type) where
  /-- `r` has no cycle -/
  | acyclic (r : RE Md X V O)
  /-- `r` relates no event to itself -/
  | irrefl (r : RE Md X V O)
  /-- `r` relates no two events -/
  | empty (r : RE Md X V O)

/-- An axiom holds on a graph. -/
def Ax.holds (G : Graph Md X V O) : Ax Md X V O → Prop
  | .acyclic r => Acyclic (r.den G)
  | .irrefl r => Irrefl (r.den G)
  | .empty r => ∀ a b, ¬ r.den G a b

/-- The axioms are antimonotone: they survive any restriction. -/
theorem Ax.holds_restrict (G : Graph Md X V O) (n : Nat → Nat) :
    ∀ ax : Ax Md X V O, ax.holds G → ax.holds (G.restrict n)
  | .acyclic r, h => Acyclic.mono (RE.den_restrict G n r) h
  | .irrefl r, h => fun a ha => h a (RE.den_restrict G n r a a ha)
  | .empty r, h => fun a b hab => h a b (RE.den_restrict G n r a b hab)

/-- **A flag** of a cat model (cat's `flag`): a check that reports instead of filtering. A graph
that fails the check raises the flag (`Cat.Raises`); a binding maps a raised flag to a consequence
for the run (an instruction set's "constrained unpredictable" outcomes, say, read as undefined
behaviour). -/
structure Flag (Md X V O : Type) where
  /-- the name the flag is reported under (cat's `as name`) -/
  name : String
  /-- the check; the flag is raised on a graph that fails it -/
  check : Ax Md X V O

/-- A cat model: axioms, a happens-before expression and flags. -/
structure Cat (Md X V O : Type) where
  /-- the axioms a consistent graph satisfies -/
  axs : List (Ax Md X V O)
  /-- the model's happens-before, with which a binding's race rule may measure races -/
  hb : RE Md X V O
  /-- the flags, reported on a consistent graph and never filtering it (`Cat.Raises`,
  `Cat.cons_flags`). None by default. -/
  flags : List (Flag Md X V O) := []

/-- The consistency of a cat model under the rule `src` for sourceless reads: values along
reads-from, the rule, and the axioms. -/
def Cat.cons (src : Sourceless) (c : Cat Md X V O) (G : Graph Md X V O) : Prop :=
  G.ValOk ∧ src.ok G ∧ ∀ ax ∈ c.axs, ax.holds G

/-- **The flag `f` of `c` is raised on `G`**: `f` is one of `c`'s flags and `G` fails its check.
Consistency does not read the flags (`Cat.cons_flags`): a binding judges them on a consistent graph,
of the whole run when the model needs it. -/
def Cat.Raises (c : Cat Md X V O) (G : Graph Md X V O) (f : Flag Md X V O) : Prop :=
  f ∈ c.flags ∧ ¬ f.check.holds G

/-- **Flags do not filter**: a model's consistency is the same whatever its flags. -/
theorem Cat.cons_flags (src : Sourceless) (c : Cat Md X V O) (fs : List (Flag Md X V O))
    (G : Graph Md X V O) : ({ c with flags := fs } : Cat Md X V O).cons src G ↔ c.cons src G :=
  Iff.rfl

/-- **A flag raised on a prefix stays raised on the graph**: the checks of the fragment are
antimonotone (`Ax.holds_restrict`), so no later event discharges a flag. A flag outside the fragment
(a complement of a dynamic relation) can be discharged by later events, which is why a binding
judges flags on the whole run. -/
theorem Cat.Raises.of_restrict {c : Cat Md X V O} {G : Graph Md X V O} {n : Nat → Nat}
    {f : Flag Md X V O} (h : c.Raises (G.restrict n) f) : c.Raises G f :=
  ⟨h.1, fun hf => h.2 (Ax.holds_restrict G n f.check hf)⟩

/-- The model whose axioms are `c`'s and the checks of its flags: it rejects the graphs that raise
a flag. -/
def Cat.filterFlags (c : Cat Md X V O) : Cat Md X V O where
  axs := c.axs ++ c.flags.map Flag.check
  hb := c.hb

/-- **Filtering the flags** is consistency and no raised flag. -/
theorem Cat.cons_filterFlags (src : Sourceless) (c : Cat Md X V O) (G : Graph Md X V O) :
    c.filterFlags.cons src G ↔ c.cons src G ∧ ∀ f, ¬ c.Raises G f := by
  simp only [Cat.cons, Cat.filterFlags, Cat.Raises, List.mem_append, List.mem_map, not_and,
    Classical.not_not]
  constructor
  · rintro ⟨hv, hs, h⟩
    exact ⟨⟨hv, hs, fun ax hax => h ax (.inl hax)⟩, fun f hf => h _ (.inr ⟨f, hf, rfl⟩)⟩
  · rintro ⟨⟨hv, hs, h⟩, hf⟩
    refine ⟨hv, hs, fun ax hax => ?_⟩
    rcases hax with hax | ⟨f, hfm, rfl⟩
    · exact h ax hax
    · exact hf f hfm

/-- The graph model of a cat model under the rule `src` for sourceless reads. -/
def Cat.toModel (src : Sourceless) (c : Cat Md X V O) : GraphModel Md X V O where
  cons := c.cons src
  hb G := c.hb.den G

theorem Sourceless.ok_restrict {G : Graph Md X V O} {n : Nat → Nat} :
    ∀ {src : Sourceless}, src.ok G → src.ok (G.restrict n)
  | .forbidden, h => fun r hr => by
    obtain ⟨hr, ir⟩ := (has_restrict n _ r).mp hr
    simpa [rf_restrict, ir] using h r hr
  | .anyValue, _ => trivial

/-- **Every cat model is prefix-closed**, whatever its axioms and its rule for sourceless reads. -/
instance Cat.prefixClosed (src : Sourceless) (c : Cat Md X V O) :
    (c.toModel src).PrefixClosed where
  restrict G n _ hn h := ⟨h.1.restrict hn.rfClosed, Sourceless.ok_restrict h.2.1,
    fun ax hax => ax.holds_restrict G n (h.2.2 ax hax)⟩

/-! ## The causal axiom -/

/-- **The causal axiom**: no cycle of `po ∪ rf ∪ cau` passes through a causal edge,
`irrefl (cau ; (po ∪ rf ∪ cau)*)`. The causal edges (`Graph.cau`) are orders every run puts on two
events that carry no visibility: a model that keeps them out of its happens-before and its global
orders still keeps a read from taking a write that every run makes after it. The axiom forbids no
cycle of `po ∪ rf` alone, so a model that admits load buffering keeps it; on a graph with no
causal edge it holds (`Cat.causalAx_holds_of`). With `po ∪ rf` acyclic it makes `po ∪ rf ∪ cau`
acyclic (`Graph.acyclic_porfc_of`). -/
def Cat.causalAx : Ax Md X V O :=
  .irrefl (RE.seq RE.cau (RE.star (RE.union RE.po (RE.union RE.rf RE.cau))))

namespace Graph
variable {G : Graph Md X V O}

/-- A path of `po ∪ rf ∪ cau` is a path of `po ∪ rf`, or passes through a causal edge. -/
private theorem porfc_split {a b : Eid} (h : Relation.TransGen G.porfc a b) :
    Relation.TransGen G.porf a b ∨ ∃ x y, (a = x ∨ Relation.TransGen G.porfc a x) ∧ G.cau x y ∧
      (y = b ∨ Relation.TransGen G.porfc y b) := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact .inl (.single h)
    · exact .inr ⟨_, _, .inl rfl, h, .inl rfl⟩
  | tail hab hbc ih =>
    rcases hbc with h | h
    · rcases ih with ih | ⟨x, y, h1, h2, rfl | h3⟩
      · exact .inl (.tail ih h)
      · exact .inr ⟨x, y, h1, h2, .inr (.single (.inl h))⟩
      · exact .inr ⟨x, y, h1, h2, .inr (.tail h3 (.inl h))⟩
    · exact .inr ⟨_, _, .inr hab, h, .inl rfl⟩

/-- The relation the causal axiom closes is `po ∪ rf ∪ cau`. -/
private theorem porfc_den {a b : Eid} :
    (RE.union RE.po (RE.union RE.rf RE.cau) : RE Md X V O).den G a b ↔ G.porfc a b := by
  simp only [RE.den, RE.den_po, RE.den_cau, porfc, porf, Rel.union, or_assoc]

/-- **The causal axiom is the absence of a cycle of `po ∪ rf ∪ cau` through a causal edge.** -/
theorem causalAx_iff : (Cat.causalAx : Ax Md X V O).holds G ↔
    ∀ a b, G.cau a b → ¬ (b = a ∨ Relation.TransGen G.porfc b a) := by
  have hstar : ∀ b a, G.mem a → ((RE.star (RE.union RE.po (RE.union RE.rf RE.cau)) :
      RE Md X V O).den G b a ↔ (b = a ∨ Relation.TransGen G.porfc b a)) := by
    intro b a ha
    simp only [RE.star, RE.opt, RE.den]
    constructor
    · rintro (h | h)
      · exact .inl (RE.den_id.mp h).1
      · exact .inr (transGen_mono (fun _ _ => porfc_den.mp) h)
    · rintro (rfl | h)
      · exact .inl (RE.den_id.mpr ⟨rfl, ha⟩)
      · exact .inr (transGen_mono (fun _ _ => porfc_den.mpr) h)
  constructor
  · intro h a b hab hba
    exact h a ⟨b, RE.den_cau ▸ hab, (hstar b a (mem_of_cau hab).1).mpr hba⟩
  · rintro h a ⟨b, hab, hba⟩
    rw [RE.den_cau] at hab
    exact h a b hab ((hstar b a (mem_of_cau hab).1).mp hba)

/-- **`po ∪ rf ∪ cau` is acyclic when `po ∪ rf` is and the causal axiom holds**: a model that keeps
`po ∪ rf` acyclic and has the causal axiom keeps program order, reads-from and the causal edges
acyclic. -/
theorem acyclic_porfc_of (hp : Acyclic G.porf) (hc : (Cat.causalAx : Ax Md X V O).holds G) :
    Acyclic G.porfc := by
  intro a ha
  rcases porfc_split ha with h | ⟨x, y, h1, h2, h3⟩
  · exact hp a h
  · refine causalAx_iff.mp hc x y h2 ?_
    rcases h3 with rfl | h3 <;> rcases h1 with rfl | h1
    · exact .inl rfl
    · exact .inr h1
    · exact .inr h3
    · exact .inr (h3.trans h1)

/-- **And conversely**: `po ∪ rf ∪ cau` acyclic is `po ∪ rf` acyclic and the causal axiom. -/
theorem acyclic_porfc_iff_causal : Acyclic G.porfc ↔
    Acyclic G.porf ∧ (Cat.causalAx : Ax Md X V O).holds G := by
  refine ⟨fun h => ⟨Acyclic.mono (fun _ _ => .inl) h, causalAx_iff.mpr fun a b hab hba => ?_⟩,
    fun h => acyclic_porfc_of h.1 h.2⟩
  rcases hba with rfl | hba
  · exact h b (.single (.inr hab))
  · exact h a ((Relation.TransGen.single (.inr hab)).trans hba)

end Graph

/-- **The causal axiom holds on a graph with no causal edge**, as on every graph with no event
that orders only causally (`Graph.cau_eq_empty_of`): appending it to a model changes no verdict on
such graphs. -/
theorem Cat.causalAx_holds_of {G : Graph Md X V O} (h : ∀ a b, ¬ G.cau a b) :
    (Cat.causalAx : Ax Md X V O).holds G :=
  Graph.causalAx_iff.mpr fun a b hab => absurd hab (h a b)

/-- **A cat model is porf-acyclic** when one of its axioms is `acyclic r` with `po ∪ rf ⊆ r⁺`
and another is the causal axiom: `po ∪ rf` is acyclic, and with the causal axiom so is
`po ∪ rf ∪ cau` (`Graph.acyclic_porfc_of`). -/
theorem Cat.porfAcyclic_of (src : Sourceless) (c : Cat Md X V O) (r : RE Md X V O)
    (hr : Ax.acyclic r ∈ c.axs) (hca : Cat.causalAx ∈ c.axs)
    (hsub : ∀ G : Graph Md X V O, G.Wf → Rel.Sub G.porf (Relation.TransGen (r.den G))) :
    (c.toModel src).PorfAcyclic where
  porfc G hG h := Graph.acyclic_porfc_of
    (fun a ha => (h.2.2 _ hr) a (transGen_flatten (transGen_mono (hsub G hG) ha)))
    (h.2.2 _ hca)

/-- **Appending the causal axiom to a model changes no verdict on a graph with no causal edge.** -/
theorem Cat.cons_append_causalAx_iff {src : Sourceless} {c : Cat Md X V O} {G : Graph Md X V O}
    (h : ∀ a b, ¬ G.cau a b) :
    ({ c with axs := c.axs ++ [Cat.causalAx] } : Cat Md X V O).cons src G ↔ c.cons src G := by
  simp only [Cat.cons, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hv, hs, hax⟩
    exact ⟨hv, hs, fun ax hm => hax ax (.inl hm)⟩
  · rintro ⟨hv, hs, hax⟩
    exact ⟨hv, hs, fun ax hm => hm.elim (hax ax) fun he => he ▸ Cat.causalAx_holds_of h⟩

/-! ## Changing the mode type -/

section MapMd
variable {Md' : Type} (f : Md → Md')

/-- the graph with every mode mapped by `f` -/
def Graph.mapMd (G : Graph Md X V O) : Graph Md' X V O :=
  ⟨G.thr.map (List.map (Lab.mapMd f)), G.rf, G.co⟩

theorem Graph.lab_mapMd (G : Graph Md X V O) (e : Eid) :
    (G.mapMd f).lab e = (G.lab e).map (Lab.mapMd f) := by
  unfold Graph.mapMd Graph.lab
  simp only [List.getElem?_map]
  cases G.thr[e.tid]? <;> simp [List.getElem?_map]

/-- an expression over `Md'`, read over `Md` through `f` -/
def RE.comap : RE Md' X V O → RE Md X V O
  | .stat s => .stat fun a la b lb => s a (la.mapMd f) b (lb.mapMd f)
  | .rf => .rf
  | .co => .co
  | .fr => .fr
  | .frNone => .frNone
  | .union a b => .union a.comap b.comap
  | .inter a b => .inter a.comap b.comap
  | .seq a b => .seq a.comap b.comap
  | .plus a => .plus a.comap
  | .inv a => .inv a.comap

/-- **An expression on the mapped graph is its pull-back on the graph.** -/
theorem RE.den_comap (G : Graph Md X V O) :
    ∀ e : RE Md' X V O, (e.comap f).den G = e.den (G.mapMd f)
  | .stat s => by
    funext a b; apply propext
    simp only [comap, den, Graph.lab_mapMd]
    constructor
    · rintro ⟨la, lb, ha, hb, h⟩; exact ⟨_, _, by rw [ha]; rfl, by rw [hb]; rfl, h⟩
    · rintro ⟨la', lb', ha, hb, h⟩
      cases ha' : G.lab a <;> rw [ha'] at ha <;> cases ha
      cases hb' : G.lab b <;> rw [hb'] at hb <;> cases hb
      exact ⟨_, _, rfl, rfl, h⟩
  | .rf => rfl
  | .co => rfl
  | .fr => rfl
  | .frNone => by
    funext a b
    simp only [comap, den, Graph.frNone, Graph.isR, Graph.isW, Graph.has, Graph.sameLoc,
      Graph.loc?, Graph.lab_mapMd]
    apply propext
    constructor
    · rintro ⟨h1, h2, ⟨l, hl, hr⟩, ⟨l', hl', hw⟩, x, hx, hx'⟩
      refine ⟨h1, h2, ⟨_, by rw [hl]; rfl, by simpa using hr⟩,
        ⟨_, by rw [hl']; rfl, by simpa using hw⟩, x, ?_, ?_⟩
      · cases h : G.lab a <;> simp_all
      · cases h : G.lab b <;> simp_all
    · rintro ⟨h1, h2, ⟨l, hl, hr⟩, ⟨l', hl', hw⟩, x, hx, hx'⟩
      cases ha : G.lab a <;> rw [ha] at hl <;> cases hl
      cases hb : G.lab b <;> rw [hb] at hl' <;> cases hl'
      refine ⟨h1, h2, ⟨_, rfl, by simpa using hr⟩, ⟨_, rfl, by simpa using hw⟩, x, ?_, ?_⟩
      · simpa [ha] using hx
      · simpa [hb] using hx'
  | .union a b => by simp only [comap, den, den_comap G a, den_comap G b]
  | .inter a b => by simp only [comap, den, den_comap G a, den_comap G b]
  | .seq a b => by simp only [comap, den, den_comap G a, den_comap G b]
  | .plus a => by simp only [comap, den, den_comap G a]
  | .inv a => by simp only [comap, den, den_comap G a]

@[simp] theorem RE.poStepB_mapMd (a b : Eid) (la lb : Lab Md X V O) :
    RE.poStepB a (la.mapMd f) b (lb.mapMd f) = RE.poStepB a la b lb := by
  simp only [RE.poStepB, decide_eq_decide]
  cases la <;> cases lb <;> simp [Lab.poEdge, Lab.mapMd]

@[simp] theorem RE.cauB_mapMd (a b : Eid) (la lb : Lab Md X V O) :
    RE.cauB a (la.mapMd f) b (lb.mapMd f) = RE.cauB a la b lb := by
  simp only [RE.cauB, decide_eq_decide]
  cases la <;> cases lb <;> simp [Lab.cauEdge, Lab.mapMd]

@[simp] theorem RE.locB_mapMd [DecidableEq X] (la lb : Lab Md X V O) :
    RE.locB (la.mapMd f) (lb.mapMd f) = RE.locB la lb := by
  simp [RE.locB]

/-- a cat axiom over `Md'`, read over `Md` through `f` -/
def Ax.comap : Ax Md' X V O → Ax Md X V O
  | .acyclic r => .acyclic (r.comap f)
  | .irrefl r => .irrefl (r.comap f)
  | .empty r => .empty (r.comap f)

theorem Ax.holds_comap (G : Graph Md X V O) (ax : Ax Md' X V O) :
    (ax.comap f).holds G ↔ ax.holds (G.mapMd f) := by
  cases ax <;> simp only [comap, holds, RE.den_comap]

/-- **The causal axiom reads no mode**: pulled back along any map of modes, it is itself. -/
@[simp] theorem Cat.causalAx_comap : (Cat.causalAx : Ax Md' X V O).comap f = Cat.causalAx := by
  simp only [Cat.causalAx, Ax.comap, RE.comap, RE.cau, RE.star, RE.opt, RE.id, RE.po, RE.poStep,
    RE.cauB_mapMd, RE.poStepB_mapMd]

/-- a flag over `Md'`, read over `Md` through `f` -/
def Flag.comap (fl : Flag Md' X V O) : Flag Md X V O := ⟨fl.name, fl.check.comap f⟩

/-- a cat model over `Md'`, read over `Md` through `f` -/
def Cat.comap (c : Cat Md' X V O) : Cat Md X V O :=
  ⟨c.axs.map (Ax.comap f), c.hb.comap f, c.flags.map (Flag.comap f)⟩

/-- **A flag raised on the mapped graph is raised, pulled back, on the graph.** -/
theorem Cat.raises_mapMd {c : Cat Md' X V O} {G : Graph Md X V O} {fl : Flag Md' X V O}
    (h : c.Raises (G.mapMd f) fl) : (c.comap f).Raises G (fl.comap f) :=
  ⟨List.mem_map_of_mem h.1, fun hf => h.2 ((Ax.holds_comap f G fl.check).mp hf)⟩

/-- **A model on the mapped graph is its pull-back on the graph.** -/
theorem Cat.cons_mapMd (src : Sourceless) (c : Cat Md' X V O) (G : Graph Md X V O) :
    c.cons src (G.mapMd f) ↔ (c.comap f).cons src G := by
  have hv : (G.mapMd f).ValOk ↔ G.ValOk := by
    simp only [ValOk, Graph.lab_mapMd]
    constructor <;> intro h r w hrw <;> have := h r w hrw <;>
      cases hr : G.lab r <;> cases hw : G.lab w <;> simp_all [Graph.mapMd]
  have hs : src.ok (G.mapMd f) ↔ src.ok G := by
    cases src with
    | forbidden =>
      simp only [Sourceless.ok, Graph.isR, Graph.has, Graph.lab_mapMd]
      constructor <;> intro h r ⟨l, hl, hr⟩
      · exact h r ⟨_, by rw [hl]; rfl, by simpa using hr⟩
      · cases hl' : G.lab r <;> rw [hl'] at hl <;> cases hl
        exact h r ⟨_, hl', by simpa using hr⟩
    | anyValue => exact Iff.rfl
  simp only [Cat.cons, Cat.comap, List.mem_map, hv, hs]
  constructor
  · rintro ⟨hv, hs, h⟩; refine ⟨hv, hs, ?_⟩
    rintro _ ⟨ax, hax, rfl⟩; exact (Ax.holds_comap f G ax).mpr (h ax hax)
  · rintro ⟨hv, hs, h⟩
    exact ⟨hv, hs, fun ax hax => (Ax.holds_comap f G ax).mp (h _ ⟨ax, hax, rfl⟩)⟩

end MapMd

end FVM.Concurrency
