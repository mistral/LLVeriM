import FVM.Libraries.Concurrency.Model.Cat

/-!
# Split models: a part checked step by step and a whole-run part

A `SplitModel` gives consistency as `pre ∧ fin`: `pre` is closed under closed prefixes (as
`GraphModel.PrefixClosed`), `fin` is arbitrary. A step-by-step construction checks `pre` at every
step and `fin` once, on the complete graph (docs: graphs and models, "Split models and
truncation-exactness"). A model that needs the whole run (a read justified by a later write) has a
`fin` that is not prefix-closed.

The main theorems need `pre` **porf-acyclic** (`[s.preModel.PorfAcyclic]`: a well-formed graph
consistent under `pre` has no `po ∪ rf ∪ cau` cycle, so no `po ∪ rf` one), since the construction
adds events along `po ∪ rf`. Then a read that a later write justifies has no source in the graph:
`fin` can admit load buffering only through reads without a source, never through a `po ∪ rf` cycle,
which `pre` rejects. A split in which `pre` lets a sourceless read return an undefined value and
`fin` requires a racing write to justify it is of that kind; SC is not. A model that allows load
buffering through `po ∪ rf` has no such `pre`: it is checked on the whole graph, and its split form
`ofCat src c trueFin` has a consistent graph built under no `pre`, since a built graph has no
`po ∪ rf` cycle (`Built.porf_acyclic`; such a model: `FVM.Tests.Concurrency.Model.Cat`, `lb_cons`).

* **`pre` over-approximates** (`built_pre_of_cons`, `safety_of_pre`, for `pre` porf-acyclic):
  every well-formed consistent graph is built under `pre` alone, so a property of every graph
  built under `pre` holds of every consistent graph (sound for safety). Without porf-acyclicity,
  the consistent graphs with no `po ∪ rf` cycle are (`built_pre_of_cons_porf`).
* **Exact when `fin` is prefix-closed** (`built_iff_of_fin`): then `pre ∧ fin` is prefix-closed,
  and with `pre` porf-acyclic the construction theorem (`built_iff`) applies to it.
* **Consistent = built under `pre`, then `fin`** (`cons_iff_built_pre`, for `pre`
  porf-acyclic); building under the whole model builds under `pre` (`Built.toPre`), not
  conversely in general: a graph whose sourceless read a later write justifies is built under
  `pre` and passes `fin`, but its prefixes without that write fail `fin`;
  `FVM.Tests.Concurrency.Model.Split` has a `fin` that every small prefix fails.
* **Truncation-exact** (`TruncExact`): `pre` porf-acyclic and `fin` closed under closed prefixes;
  then the construction of `pre ∧ fin` is exact (`TruncExact.built_iff`).
* `ofCat src c fin`: a split model whose `pre` is a cat model; `ofCat src c trueFin` is the cat
  model itself, and is truncation-exact when the cat model is porf-acyclic (`truncExact_ofCat`).
-/

namespace FVM.Concurrency
open Graph

variable {Md X V O : Type}

/-- **A model split as `pre ∧ fin`**, `pre` closed under closed prefixes, `fin` arbitrary. -/
structure SplitModel (Md X V O : Type) where
  /-- the part checked on every partial graph -/
  pre : Graph Md X V O → Prop
  /-- the part checked once, on the complete graph -/
  fin : Graph Md X V O → Prop
  /-- happens-before, with which a binding's race rule may measure races -/
  hb : Graph Md X V O → Rel
  /-- `pre` survives the restriction of a well-formed graph to a `po ∪ rf`-closed prefix -/
  pre_restrict : ∀ (G : Graph Md X V O) (n : Nat → Nat), G.Wf → G.PorfClosed n → pre G →
    pre (G.restrict n)

/-- The whole-run part of a model without one. -/
def trueFin : Graph Md X V O → Prop := fun _ => True

namespace SplitModel
variable (s : SplitModel Md X V O)

/-- consistency: `pre ∧ fin` -/
def cons (G : Graph Md X V O) : Prop := s.pre G ∧ s.fin G

/-- the whole model -/
def toModel : GraphModel Md X V O where
  cons := s.cons
  hb := s.hb

/-- the step-checked part, as a model -/
def preModel : GraphModel Md X V O where
  cons := s.pre
  hb := s.hb

instance preModel_prefixClosed : s.preModel.PrefixClosed where
  restrict := s.pre_restrict

/-- A split model whose step-checked part is a cat model. -/
def ofCat (src : Sourceless) (c : Cat Md X V O) (fin : Graph Md X V O → Prop) :
    SplitModel Md X V O where
  pre := c.cons src
  fin := fin
  hb := (c.toModel src).hb
  pre_restrict := (Cat.prefixClosed src c).restrict

/-! ## `pre` over-approximates -/

variable {s}

/-- Every well-formed consistent graph is built under `pre` alone, `pre` porf-acyclic. -/
theorem built_pre_of_cons [s.preModel.PorfAcyclic] {G : Graph Md X V O} (hw : G.Wf)
    (hc : s.cons G) : Built s.preModel G :=
  (built_iff (m := s.preModel) G).mpr ⟨hw, hc.1⟩

/-- Without porf-acyclicity of `pre`: the consistent graphs with no `po ∪ rf` cycle are built
under `pre`. -/
theorem built_pre_of_cons_porf {G : Graph Md X V O} (hw : G.Wf) (hc : s.cons G)
    (hac : Acyclic G.porf) : Built s.preModel G :=
  (built_iff_porf (m := s.preModel) G).mpr ⟨hw, hc.1, hac⟩

/-- **Soundness for safety**: a property of every graph built under `pre` holds of every
well-formed consistent graph, `pre` porf-acyclic. -/
theorem safety_of_pre [s.preModel.PorfAcyclic] (P : Graph Md X V O → Prop)
    (h : ∀ G, Built s.preModel G → P G) : ∀ G, G.Wf → s.cons G → P G :=
  fun G hw hc => h G (built_pre_of_cons hw hc)

/-! ## Exactness when `fin` is prefix-closed -/

/-- `fin` survives closed prefixes. -/
def FinClosed (s : SplitModel Md X V O) : Prop :=
  ∀ (G : Graph Md X V O) (n : Nat → Nat), G.Wf → G.PorfClosed n → s.fin G → s.fin (G.restrict n)

/-- When `fin` is prefix-closed, so is the whole model. -/
theorem toModel_prefixClosed (hfin : s.FinClosed) : s.toModel.PrefixClosed where
  restrict G n hw hn h := ⟨s.pre_restrict G n hw hn h.1, hfin G n hw hn h.2⟩

theorem toModel_porfAcyclic [h : s.preModel.PorfAcyclic] : s.toModel.PorfAcyclic :=
  ⟨fun G hw hc => h.porfc G hw hc.1⟩

/-- **The construction is exact** when `fin` is prefix-closed and `pre` porf-acyclic. -/
theorem built_iff_of_fin [s.preModel.PorfAcyclic] (hfin : s.FinClosed) (G : Graph Md X V O) :
    Built s.toModel G ↔ G.Wf ∧ s.cons G := by
  haveI := toModel_prefixClosed hfin
  haveI : s.toModel.PorfAcyclic := toModel_porfAcyclic
  exact built_iff G

/-- Without porf-acyclicity: when `fin` is prefix-closed, built ⇔ well-formed, consistent and
with no `po ∪ rf` cycle. -/
theorem built_iff_porf_of_fin (hfin : s.FinClosed) (G : Graph Md X V O) :
    Built s.toModel G ↔ G.Wf ∧ s.cons G ∧ Acyclic G.porf := by
  haveI := toModel_prefixClosed hfin
  exact built_iff_porf G

/-! ## When `fin` is not prefix-closed -/

/-- **Consistent = built under `pre`, then `fin` at the end**, `pre` porf-acyclic. Without it the
right-to-left direction still holds and the left-to-right one fails: the split form of a model
that allows load buffering has a well-formed consistent graph with a `po ∪ rf` cycle
(`FVM.Tests.Concurrency.Model.Cat`, `lb_cons`). -/
theorem cons_iff_built_pre [s.preModel.PorfAcyclic] (G : Graph Md X V O) :
    G.Wf ∧ s.cons G ↔ Built s.preModel G ∧ s.fin G := by
  rw [built_iff (m := s.preModel)]
  exact ⟨fun ⟨hw, hp, hf⟩ => ⟨⟨hw, hp⟩, hf⟩, fun ⟨⟨hw, hp⟩, hf⟩ => ⟨hw, hp, hf⟩⟩

/-- Building is monotone in consistency. -/
theorem built_mono {m m' : GraphModel Md X V O} (h : ∀ G, m.cons G → m'.cons G)
    {G : Graph Md X V O} (hb : Built m G) : Built m' G := by
  induction hb with
  | empty hs hw hc => exact .empty hs hw (h _ hc)
  | add t ht _ hsink hw hc ih => exact .add t ht ih hsink hw (h _ hc)

/-- Building under the whole model (checking `pre ∧ fin` at every step) builds under `pre`. -/
theorem Built.toPre {G : Graph Md X V O} (h : Built s.toModel G) : Built s.preModel G :=
  built_mono (m := s.toModel) (fun _ hc => hc.1) h

/-! ## Truncation-exactness -/

/-- **Truncation-exact**: `pre` porf-acyclic and `fin` closed under closed prefixes (restrictions
to a set of events closed under `po ∪ rf` predecessors, the thread-creation edges included). Every
consistent graph is then reached through consistent closed prefixes, along any order extending
`po ∪ rf` (`TruncExact.built_iff`). -/
structure TruncExact (s : SplitModel Md X V O) : Prop where
  /-- a graph `pre` accepts has no `po ∪ rf ∪ cau` cycle -/
  porf : s.preModel.PorfAcyclic
  /-- `fin` survives restriction to a closed prefix -/
  fin_restrict : s.FinClosed

/-- **A graph a truncation-exact model's step-checked part accepts has no `po ∪ rf ∪ cau`
cycle**: program order, reads-from and the causal edges order its events. -/
theorem TruncExact.porfc_acyclic (h : s.TruncExact) {G : Graph Md X V O} (hw : G.Wf)
    (hc : s.pre G) : Acyclic G.porfc :=
  h.porf.porfc G hw hc

/-- Under truncation-exactness the construction of `pre ∧ fin` is exact. -/
theorem TruncExact.built_iff (h : s.TruncExact) (G : Graph Md X V O) :
    Built s.toModel G ↔ G.Wf ∧ s.cons G := by
  haveI := h.porf
  exact built_iff_of_fin h.fin_restrict G

/-- A truncation-exact model is prefix-closed. -/
theorem TruncExact.prefixClosed (h : s.TruncExact) : s.toModel.PrefixClosed :=
  toModel_prefixClosed h.fin_restrict

/-! ## Cat models as split models -/

theorem trueFin_closed (src : Sourceless) (c : Cat Md X V O) : (ofCat src c trueFin).FinClosed :=
  fun _ _ _ _ _ => trivial

/-- The split form of a cat model with no whole-run part is the cat model. -/
theorem cons_ofCat_trueFin (src : Sourceless) (c : Cat Md X V O) (G : Graph Md X V O) :
    (ofCat src c trueFin).cons G ↔ c.cons src G :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Porf-acyclicity of a cat model carries to its split form. -/
instance porf_ofCat (src : Sourceless) (c : Cat Md X V O) [h : (c.toModel src).PorfAcyclic]
    (fin : Graph Md X V O → Prop) : (ofCat src c fin).preModel.PorfAcyclic := ⟨h.porfc⟩

/-- A porf-acyclic cat model with no whole-run part is truncation-exact. -/
theorem truncExact_ofCat (src : Sourceless) (c : Cat Md X V O) [(c.toModel src).PorfAcyclic] :
    (ofCat src c trueFin).TruncExact :=
  ⟨porf_ofCat src c trueFin, trueFin_closed src c⟩

end SplitModel

end FVM.Concurrency
