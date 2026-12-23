import FVM.Libraries.Concurrency.Model.Split
import FVM.Libraries.Memory.WeakModels.RC11
import FVM.Core.Memory.ErrKind

/-!
# What a race does: a binding's race rule

Two accesses *race* when they touch one location, at least one of them writes, they do not act
together, and the order races are measured with orders neither of them
(docs: bindings, "What a race does"). Languages differ in that order, in which accesses act
together, in what a racing read reads and in whether a race is an error. A binding takes all four
as one parameter, a `RaceRule`:

* `hb`: the order races are measured with, on a graph;
* `together`: which two accesses act together, read off both events' threads and labels, so that a
  scope that depends on where the two threads are can be expressed;
* `read`: what a racing read reads, either the value the model gives it, as any read
  (`RaceRead.model`), or a value the language gives it, checked on the graph (`RaceRead.inst`);
* `err`: the error a race between two accesses ends the run in, or none.

The library's rules are symmetric (`RaceRule.Symm`; C11's shape when the mode type's apartness is,
`ModeClass.ApartSymm`, and the error is), but no property is required of a rule: symmetry, no race
inside one thread, an order exact on closed prefixes, an order that a change of coherence leaves
alone are hypotheses of the theorems that need them, so that an order which is not transitive, or
goes through coherence, can still be a rule's.

* **Races and racing reads** (`Graph.RaceR`, `Graph.RacyReadR`): a racing read is a read such that
  two among it and the writes it may see race, the read itself included (`Graph.MaySee`: the writes
  to its location it does not happen before and no write hides from it).
* **The model under a rule** (`SplitModel.underRule`): for `.model`, the model itself; for
  `.inst ok`, the model judged on whole runs with each racing read revalued (`Graph.RaceRuleOk`):
  every racing read names no source and its label passes `ok`, and the model accepts the graph once
  each racing read is given some value and some source (`Graph.RevalAt`). Whether a read races can
  depend on a write logged after it, which is why such a rule is judged on whole runs.
* **Races as errors** (`Graph.RaceErr`): the error kinds a graph's races end its run in, read on the
  whole graph; a binding reports them as behaviours and in its safety judgement
  (`FVM.Libraries.Memory.Binding.Behave`, `FVM.Libraries.Memory.Binding.Safe`).
* **No races** (`RaceRule.none`): every two accesses act together, the model decides every read and
  no race is an error; under it a model is unchanged (`SplitModel.underRule_none`).
* **Bookkeeping accesses** (`RaceRule.Exempts`, `RaceRule.exempt`): accesses a language's binding
  emits for its own purposes (a pseudo-location that encodes an order of fences, say), which must
  never race with one another.
* **Errors from a model's flags** (`Cat.FlagErr`): a check that a cat model reports rather than
  filters is not a race; the error kinds its raised flags end a run in, through a map from flags to
  `Option ErrKind`, read on the whole graph as races are.
* **A smaller order, more racing reads** (`Graph.RacyReadR.anti`).
* **C11's shape** (`RaceRule.C11`, `RaceRule.c11`): RC11's happens-before over a release sequence,
  two accesses acting together when both are atomic and their modes are not apart. The DRF-SC
  theorems are stated for rules of this shape, through their bridge to the race notion those
  theorems keep (`FVM.Libraries.Memory.Binding.RaceVal`).
* **The race rule** (`RaceRule.raceVal`): C11's shape, a racing read named no source and given a
  label the language allows, no race an error; the rule a language with an undefined value for
  racing reads is judged under, over models and bindings in `FVM.Libraries.Memory.Binding.RaceVal`.
-/

namespace FVM.Concurrency

open FVM.Memory

variable {Md X V O : Type}

/-- The label with the value it reads set to `v`, for a read or an update; any other label is
unchanged. -/
def Lab.setRval (v : V) : Lab Md X V O → Lab Md X V O
  | .rd m x _ => .rd m x v
  | .upd m x _ w => .upd m x v w
  | l => l

namespace Graph

variable (G : Graph Md X V O)

/-- **The read `r` may see the write `w`** under `hb`: `w` writes `r`'s location, `r` does not
happen before it, and no write to that location happens after `w` and before `r`. -/
def MaySee (hb : Rel) (r w : Eid) : Prop :=
  G.isW w ∧ G.sameLoc r w ∧ ¬ hb r w ∧
    ∀ w', G.isW w' → G.sameLoc r w' → hb w w' → ¬ hb w' r

/-- **`G'` is `G` with the events of `S` given other read values and sources**: the same coherence,
the same sources off `S`, and each label the same, or, at an event of `S`, the same up to the value
it reads. -/
def RevalAt (S : Eid → Prop) (G' : Graph Md X V O) : Prop :=
  G'.co = G.co ∧ (∀ e, ¬ S e → G'.rf e = G.rf e) ∧
    ∀ e, G'.lab e = G.lab e ∨ (S e ∧ ∃ v, G'.lab e = (G.lab e).map (Lab.setRval v))

theorem RevalAt.refl (S : Eid → Prop) : G.RevalAt S G :=
  ⟨rfl, fun _ _ => rfl, fun _ => .inl rfl⟩

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory

variable {Md X V O : Type}

/-! ## The parameter -/

/-- **What a racing read reads.** -/
inductive RaceRead (Md X V O : Type) where
  /-- the value the model gives it, as any read: the rule adds nothing to the model -/
  | model
  /-- a value the language gives it: it names no source and its label passes `ok`, which may read
  the graph and the read's event (`ok G r l`); the model judges the graph with each racing read
  given some value and some source -/
  | inst (ok : Graph Md X V O → Eid → Lab Md X V O → Prop)

/-- **A racing read's value checked on its label alone**: `ok` passes or fails the label, whatever
the graph. -/
def RaceRead.label (ok : Lab Md X V O → Prop) : RaceRead Md X V O := .inst fun _ _ => ok

/-- **What a race does**: a binding's race rule (docs: bindings, "What a race does"). Two
accesses race when they touch one location, at least one writes, they do not act together, and `hb`
orders neither of them (`Graph.RaceR`). -/
structure RaceRule (Md X V O : Type) where
  /-- the order races are measured with, on a graph. As the measure of a theorem that race-free
  programs are sequentially consistent, it contains program order and synchronisation, and never
  coherence or reads-from that do not synchronise: a model's own ordering relation, such as RVWMO's
  `(ppo ∪ rfe)⁺` or an order that goes through coherence, is not one; and since `together` sees
  only two threads and two labels, not the fences around them, code that synchronises plain
  accesses with fences stays racy under such a measure. A rule whose races are errors, rather than
  the measure of that theorem, may use the model's own order. -/
  hb : Graph Md X V O → Rel
  /-- two accesses that act together, from their events' threads and their labels (`together t l
  t' l'`, an access of thread `t` labelled `l` and one of thread `t'` labelled `l'`): unordered by
  `hb`, they do not race. A scoped language says here which scopes include the other thread, in one
  of three ways: its thread numbers carry its hierarchy (a launch whose spawn tree nests the
  groups), the rule fixes the geometry, or the modes carry the issuing thread's place, decided by
  `ModeClass.apart` (C11's shape, `RaceRule.C11`). Thread numbers of a flat launch whose group size
  the run chooses do not carry the groups. -/
  together : Nat → Lab Md X V O → Nat → Lab Md X V O → Bool
  /-- what a racing read reads -/
  read : RaceRead Md X V O
  /-- the error a race between two accesses with these labels ends the run in; `none`: the run
  goes on -/
  err : Lab Md X V O → Lab Md X V O → Option ErrKind

/-- **Symmetry**: whether two accesses act together, and the error their race ends the run in, do
not depend on their order. The library's rules have it (C11's shape when the apartness of modes and
its error are symmetric, `RaceRule.C11.symm`); nothing requires it, and a theorem that needs it
takes it as a hypothesis (`Graph.RaceR.symm`). -/
structure RaceRule.Symm (r : RaceRule Md X V O) : Prop where
  /-- acting together does not depend on the order of the two accesses -/
  together : ∀ t l t' l', r.together t l t' l' = r.together t' l' t l
  /-- nor does the error a race ends the run in -/
  err : ∀ l l', r.err l l' = r.err l' l

/-- **No races**: every two accesses act together, the model decides every read, and no race is an
error. The order is program order, never read. A language whose model alone says what a racing
read reads, and that makes no race an error, has this rule. -/
def RaceRule.none : RaceRule Md X V O where
  hb G := (RE.po : RE Md X V O).den G
  together _ _ _ _ := true
  read := .model
  err _ _ := Option.none

theorem RaceRule.none_symm : (RaceRule.none : RaceRule Md X V O).Symm :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

section C11
open FVM.Memory.WeakModels
variable [ModeClass Md]

/-! ## C11's shape, and the rule that gives racing reads the language's value -/

/-- **A rule of C11's shape over the release sequence `rs`**: races measured with RC11's
happens-before over `rs`, and two accesses acting together exactly when both are atomic and their
modes are not apart, whatever their threads. The DRF-SC theorems, the coincidence fragment and the
theorem on plain races are stated for these rules, through the race notion they share with them
(`RaceRule.C11.raceR_iff`, `FVM.Libraries.Memory.Binding.RaceVal`). The apartness of modes may
carry scope inclusion and proxies (two accesses whose scopes do not include each other's thread, or
that go through different proxies, are apart), so these theorems cover a scoped language whose model
is RC11 with scopes in its modes. A model whose order is not RC11's happens-before (a GPU model's
causality order) shares only the `together` of this shape, and none of these theorems. -/
structure RaceRule.C11 (r : RaceRule Md X V O) (rs : RE Md X V O) : Prop where
  /-- races are measured with RC11's happens-before over `rs` -/
  hb : r.hb = (RC11.hb rs).den
  /-- two accesses act together when both are atomic and their modes are not apart -/
  together : ∀ t l t' l', r.together t l t' l' =
    (l.md ModeClass.atomic && l'.md ModeClass.atomic && !l.apart l')

/-- **The rule of C11's shape over `rs`** with what a racing read reads (`read`) and the error a
race ends the run in (`err`). -/
def RaceRule.c11 (rs : RE Md X V O) (read : RaceRead Md X V O)
    (err : Lab Md X V O → Lab Md X V O → Option FVM.Memory.ErrKind) : RaceRule Md X V O where
  hb := (RC11.hb rs).den
  together _ l _ l' := l.md ModeClass.atomic && l'.md ModeClass.atomic && !l.apart l'
  read := read
  err := err

theorem RaceRule.c11_c11 (rs : RE Md X V O) (read : RaceRead Md X V O)
    (err : Lab Md X V O → Lab Md X V O → Option FVM.Memory.ErrKind) :
    (RaceRule.c11 rs read err).C11 rs :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

/-- **A rule of C11's shape is symmetric** when its mode type's apartness is
(`ModeClass.ApartSymm`) and its error is: whether two accesses act together then does not depend on
their order. -/
theorem RaceRule.C11.symm [ModeClass.ApartSymm Md] {r : RaceRule Md X V O} {rs : RE Md X V O}
    (hc : r.C11 rs) (he : ∀ l l', r.err l l' = r.err l' l) : r.Symm := by
  refine ⟨fun t l t' l' => ?_, he⟩
  rw [hc.together, hc.together, Lab.apart_comm l l', Bool.and_comm (l.md ModeClass.atomic)]

/-- **The rule of C11's shape is symmetric** when the apartness of modes and its error are. -/
theorem RaceRule.c11_symm [ModeClass.ApartSymm Md] (rs : RE Md X V O) (read : RaceRead Md X V O)
    {err : Lab Md X V O → Lab Md X V O → Option FVM.Memory.ErrKind}
    (he : ∀ l l', err l l' = err l' l) : (RaceRule.c11 rs read err).Symm :=
  (RaceRule.c11_c11 rs read err).symm he

/-- **The race rule**: C11's shape over `rs`, a racing read named no source and given a label `ok`
allows, no race an error. It is the rule a binding with an undefined value for racing reads is
judged under (`Binding.raceVal`, `FVM.Libraries.Memory.Binding.RaceVal`); with `ok` =
`Lab.ReadsVal p` a racing read reads `p`.

**A one-thread scope.** An atomic access that synchronises only with accesses of its own thread
acts together with an atomic access of another thread only when both are of one thread, an extra
condition on the two thread numbers. A rule with that condition is not of C11's shape, and the
DRF-SC theorems need either a lemma that the condition removes only pairs no theorem of that shape
relies on, or no such access in a program of more than one thread. A language with such a scope
keeps those accesses out of its programs with more than one thread, and is then judged under this
rule. -/
def RaceRule.raceVal (rs : RE Md X V O) (ok : Lab Md X V O → Prop) : RaceRule Md X V O :=
  RaceRule.c11 rs (.label ok) fun _ _ => Option.none

theorem RaceRule.raceVal_c11 (rs : RE Md X V O) (ok : Lab Md X V O → Prop) :
    (RaceRule.raceVal rs ok).C11 rs :=
  RaceRule.c11_c11 rs _ _

theorem RaceRule.raceVal_symm [ModeClass.ApartSymm Md] (rs : RE Md X V O)
    (ok : Lab Md X V O → Prop) : (RaceRule.raceVal rs ok).Symm :=
  RaceRule.c11_symm rs _ fun _ _ => rfl

end C11

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory

variable {Md X V O : Type}

/-! ## Races, racing reads, race errors -/

namespace Graph

variable (G : Graph Md X V O)

/-- **`a` and `b` race under the rule `r`**: two accesses to one location, at least one of them a
write, that do not act together (`RaceRule.together`, read off their threads and labels), and that
`r.hb` orders neither way. -/
def RaceR (r : RaceRule Md X V O) (a b : Eid) : Prop :=
  a ≠ b ∧ G.sameLoc a b ∧ (G.isW a ∨ G.isW b) ∧
    (∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ r.together a.tid la b.tid lb = false) ∧
    ¬ r.hb G a b ∧ ¬ r.hb G b a

/-- **A racing read under `r`**: two accesses among the read and the writes it may see race, a
race between two of those writes included. -/
def RacyReadR (r : RaceRule Md X V O) (rd : Eid) : Prop :=
  G.isR rd ∧ ∃ a b, (a = rd ∨ G.MaySee (r.hb G) rd a) ∧ (b = rd ∨ G.MaySee (r.hb G) rd b) ∧
    G.RaceR r a b

/-- **The race errors of a graph under `r`**: `k` is the kind of the error some race of `G` ends the
run in (`RaceRule.err`). -/
def RaceErr (r : RaceRule Md X V O) (k : ErrKind) : Prop :=
  ∃ a b la lb, G.RaceR r a b ∧ G.lab a = some la ∧ G.lab b = some lb ∧ r.err la lb = some k

/-- **Consistency under a rule that gives racing reads the language's value**: every racing read
under `r` names no source and has a label `ok` passes, on `G`; and `cons` accepts the well-formed
graph with each racing read given some value and some source. -/
def RaceRuleOk (r : RaceRule Md X V O) (ok : Graph Md X V O → Eid → Lab Md X V O → Prop)
    (cons : Graph Md X V O → Prop) : Prop :=
  (∀ rd, G.RacyReadR r rd → G.rf rd = none ∧ ∃ l, G.lab rd = some l ∧ ok G rd l) ∧
    ∃ G', G'.Wf ∧ G.RevalAt (G.RacyReadR r) G' ∧ cons G'

variable {G} {r r' : RaceRule Md X V O} {a b : Eid}

/-- **Races are symmetric** under a symmetric rule. -/
theorem RaceR.symm (hs : r.Symm) (h : G.RaceR r a b) : G.RaceR r b a :=
  let ⟨h1, ⟨x, h2, h3⟩, h4, ⟨la, lb, ha, hb, ht⟩, h5, h6⟩ := h
  ⟨Ne.symm h1, ⟨x, h3, h2⟩, h4.symm, ⟨lb, la, hb, ha, (hs.together b.tid lb a.tid la).trans ht⟩,
    h6, h5⟩

/-- **Under `RaceRule.none` nothing races.** -/
theorem not_raceR_none : ¬ G.RaceR RaceRule.none a b :=
  fun ⟨_, _, _, ⟨_, _, _, _, ht⟩, _⟩ => Bool.noConfusion ht

/-- **A smaller order may see more writes**: what a read may see under `hb` it may see under any
`hb'` inside `hb`. -/
theorem MaySee.anti {hb hb' : Rel} (hsub : ∀ a b, hb' a b → hb a b) {rd w : Eid}
    (h : G.MaySee hb rd w) : G.MaySee hb' rd w :=
  let ⟨h1, h2, h3, h4⟩ := h
  ⟨h1, h2, fun h => h3 (hsub _ _ h), fun w' hw hl hww hwr =>
    h4 w' hw hl (hsub _ _ hww) (hsub _ _ hwr)⟩

/-- **A smaller order and fewer pairs acting together, more races**: a race under `r` is one under
`r'` when `r'.hb` lies inside `r.hb` and two accesses that act together under `r'` act together
under `r`. -/
theorem RaceR.anti (ht : ∀ t l t' l', r'.together t l t' l' = true → r.together t l t' l' = true)
    (hsub : ∀ a b, r'.hb G a b → r.hb G a b) (h : G.RaceR r a b) : G.RaceR r' a b := by
  obtain ⟨h1, h2, h3, ⟨la, lb, ha, hb, hf⟩, h5, h6⟩ := h
  refine ⟨h1, h2, h3, ⟨la, lb, ha, hb, ?_⟩, fun h => h5 (hsub _ _ h), fun h => h6 (hsub _ _ h)⟩
  cases hr' : r'.together a.tid la b.tid lb
  · rfl
  · exact absurd ((ht _ _ _ _ hr').symm.trans hf) (by decide)

/-- **A smaller order, more racing reads**: a racing read under `r` is one under `r'` when `r'.hb`
lies inside `r.hb` and `r'` makes no more pairs act together. Under fewer happens-before edges a
read may see more writes and more pairs race, so a rule that measures races with less order counts
more reads as racing. -/
theorem RacyReadR.anti
    (ht : ∀ t l t' l', r'.together t l t' l' = true → r.together t l t' l' = true)
    (hsub : ∀ a b, r'.hb G a b → r.hb G a b) {rd : Eid} (h : G.RacyReadR r rd) :
    G.RacyReadR r' rd :=
  let ⟨hr, a, b, ha, hb, hab⟩ := h
  ⟨hr, a, b, ha.imp_right (MaySee.anti hsub), hb.imp_right (MaySee.anti hsub),
    hab.anti ht hsub⟩

/-- A race error is a race. -/
theorem RaceErr.raceR {k : ErrKind} (h : G.RaceErr r k) : ∃ a b, G.RaceR r a b :=
  let ⟨a, b, _, _, h, _⟩ := h
  ⟨a, b, h⟩

/-- **A rule that makes no race an error raises no race error.** -/
theorem not_raceErr (hr : ∀ l l', r.err l l' = Option.none) {k : ErrKind} : ¬ G.RaceErr r k :=
  fun ⟨_, _, la, lb, _, _, _, he⟩ => by rw [hr la lb] at he; cases he

end Graph

/-! ## The model under a rule -/

/-- **A model under a race rule**: for a rule whose racing reads get the model's value
(`RaceRead.model`), the model itself; for one whose racing reads get the language's value
(`RaceRead.inst ok`), the model judged with each racing read under `r` revalued
(`Graph.RaceRuleOk`), all of it the whole-run part, `r.hb` its happens-before. -/
def SplitModel.underRule (s : SplitModel Md X V O) (r : RaceRule Md X V O) :
    SplitModel Md X V O :=
  match r.read with
  | .model => s
  | .inst ok =>
    { pre := fun _ => True
      fin := fun G => G.RaceRuleOk r ok s.cons
      hb := r.hb
      pre_restrict := fun _ _ _ _ _ => trivial }

/-- **A rule whose racing reads get the model's value leaves the model unchanged.** -/
theorem SplitModel.underRule_model (s : SplitModel Md X V O) {r : RaceRule Md X V O}
    (h : r.read = .model) : s.underRule r = s := by
  unfold SplitModel.underRule
  rw [h]

/-- **Under no races the model is the model**, by definition. -/
theorem SplitModel.underRule_none (s : SplitModel Md X V O) :
    s.underRule RaceRule.none = s := rfl

/-! ## Errors from a model's flags -/

/-- **The errors a cat model's raised flags end a run in**: `k` is `fe f` for a flag `f` of `c`
that `G` raises (`Cat.Raises`). `fe` maps each flag to the kind of error it ends a run in, or to
`none` for a flag that is only reported. A check that is a path condition rather than a pair of
unordered accesses (an instruction set's rule that two descriptor writes are separated by an
invalidating sequence, say) is a flag, not a race. -/
def Cat.FlagErr (c : Cat Md X V O) (fe : Flag Md X V O → Option ErrKind) (G : Graph Md X V O)
    (k : ErrKind) : Prop :=
  ∃ f, c.Raises G f ∧ fe f = some k

/-- **A flag error raised on a prefix stays raised on the graph** (`Cat.Raises.of_restrict`): the
checks of the fragment are antimonotone, so no later event discharges it. -/
theorem Cat.FlagErr.of_restrict {c : Cat Md X V O} {fe : Flag Md X V O → Option ErrKind}
    {G : Graph Md X V O} {n : Nat → Nat} {k : ErrKind} (h : c.FlagErr fe (G.restrict n) k) :
    c.FlagErr fe G k :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.of_restrict, he⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory

variable {Md X V O : Type}

/-! ## Bookkeeping accesses -/

/-- **`r` exempts the accesses `bk` marks from racing with one another**: two accesses both marked
by `bk` act together, whatever their threads. A language whose binding emits accesses for its own
bookkeeping (writes to a pseudo-location that encodes a model's order of fences, say) marks them so;
those accesses never race with one another (`Graph.not_raceR_of_exempts`), and the language's own
accesses, which never touch them, are judged as before. -/
def RaceRule.Exempts (r : RaceRule Md X V O) (bk : Lab Md X V O → Bool) : Prop :=
  ∀ t l t' l', bk l = true → bk l' = true → r.together t l t' l' = true

/-- **`r` with the accesses `bk` marks acting together**: the rule that exempts them
(`RaceRule.exempt_exempts`), the same as `r` on every other pair. -/
def RaceRule.exempt (r : RaceRule Md X V O) (bk : Lab Md X V O → Bool) : RaceRule Md X V O :=
  { r with together := fun t l t' l' => (bk l && bk l') || r.together t l t' l' }

theorem RaceRule.exempt_exempts (r : RaceRule Md X V O) (bk : Lab Md X V O → Bool) :
    (r.exempt bk).Exempts bk :=
  fun _ _ _ _ hl hl' => by simp [RaceRule.exempt, hl, hl']

/-- Exempting bookkeeping accesses keeps a rule symmetric. -/
theorem RaceRule.Symm.exempt {r : RaceRule Md X V O} (hs : r.Symm) (bk : Lab Md X V O → Bool) :
    (r.exempt bk).Symm :=
  ⟨fun t l t' l' => by simp only [RaceRule.exempt, Bool.and_comm (bk l), hs.together t l t' l'],
    hs.err⟩

end FVM.Memory.Binding

namespace FVM.Concurrency.Graph

open FVM.Memory.Binding

variable {Md X V O : Type}

/-- **Two bookkeeping accesses never race** under a rule that exempts them. -/
theorem not_raceR_of_exempts {G : Graph Md X V O} {r : RaceRule Md X V O}
    {bk : Lab Md X V O → Bool} (h : r.Exempts bk) {a b : Eid} (ha : G.has bk a)
    (hb : G.has bk b) : ¬ G.RaceR r a b := by
  rintro ⟨-, -, -, ⟨la, lb, hla, hlb, ht⟩, -, -⟩
  obtain ⟨la', hla', hka⟩ := ha
  obtain ⟨lb', hlb', hkb⟩ := hb
  rw [hla] at hla'
  rw [hlb] at hlb'
  cases hla'
  cases hlb'
  rw [h _ _ _ _ hka hkb] at ht
  exact absurd ht (by decide)

end FVM.Concurrency.Graph
