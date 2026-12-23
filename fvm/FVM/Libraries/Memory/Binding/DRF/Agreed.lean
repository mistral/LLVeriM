import FVM.Libraries.Memory.Binding.DRF.Stamped.Interleave
import FVM.Libraries.Memory.Binding.Chain

/-!
# Races that agree: writes of one value, reads of that value

Two writes to one location of one value may race without harm: whichever of them a read takes, it
returns that value; so may a read and a write of the value the read's source writes. This module
says so at the graph level: along a rank of the events, the graph's re-choice, in which each read
reads the latest write before it, is sequentially consistent and keeps every read's value exactly
when that latest write writes what the read's source writes (docs: bindings, "Writes that
agree"). Provisional: no released language uses it yet, so a release may change or remove it
without an alias (docs: building a language on FVM, "Keeping in step with FVM").

* **Writes that agree** (`Graph.AgreedW`): two writes, neither an update, to one location, of one
  value; their modes may differ. Decided on the labels (`Graph.agreedW_iff`).
* **Accesses that agree** (`Graph.Agreed`): writes that agree, or a pure read and a write of what
  the read's source writes (`Graph.AgreedR`).
* **Ordered but for accesses that agree** (`Graph.OrderedBut`): of two events at one location, one
  of them a write, `ord` orders one before the other, or they agree. It grows with `ord`
  (`Graph.OrderedBut.mono`) and is decided on the graph's events (`Graph.orderedBut_iff`).
* **Reads coherent with an order** (`Graph.CohWith`): a read's source comes before it in `ord`, no
  write to its location comes between them, and a read with no source has no write to its location
  before it; checked on the graph's events (`Graph.CohWith.of_events`).
* **The re-choice along a rank** (`Graph.rechoose`): the graph's events and labels, each read
  reading from the latest write to its location before it in the rank, coherence the rank.
* **The exact form** (`Graph.sc_rechoose_of_readsLatest`): when program order and the causal edges
  go forward in a rank injective on the events and every read reads the latest write before it
  (`Graph.ReadsLatest`: that write writes what the read's source writes, none for none), the
  re-choice is well formed and SC-consistent, and each read's source in it writes what its source
  in the graph writes. No order is asked. The condition is exact: the re-choice keeps the value of
  every read's source exactly when every read reads the latest write (`Graph.rechoose_wval_iff`).
* **A sufficient condition by an order** (`Graph.sc_rechoose_agreed`): `ord` holds program order
  and the causal edges, goes forward in the rank, the reads are coherent with it and it orders
  every conflict but between accesses that agree; then every read reads the latest write
  (`Graph.latestW_agreed`). Some re-choice is SC whenever `ord` is acyclic
  (`Graph.exists_sc_agreed`). It is coarser than the exact form, a deviation named here: the order
  puts each read's source before the read, so a read whose value comes from a write that every
  rank puts after it (load buffering of one value, which a model without RC11's no-thin-air axiom
  accepts) is rejected though some rank has every read read the latest write; and a race other than
  between writes that agree or between a pure read and a write of its source's value, one involving
  an update say, must be ordered, though the latest write may still agree with the read's source.
* **Every read reads the latest write** (`Graph.valLast_of_agreed`), along a rank such as a log's
  order, when `ord` orders the conflicts at a read's location up to it, but between accesses that
  agree (`Graph.OrderedButUpTo`), asked only of a read whose earlier reads already read the latest
  write. Agreement can then come from a proof about sequential runs: two writes of one value whose
  value a thread computed from reads that returned what a sequential run gives them. The re-choice
  is then SC (`Graph.sc_rechoose_of_valLast`).
* **A binding's consistent runs** (`Binding.consRF_of_readsLatest`, `Binding.consRF_of_agreed`):
  when the graph of every judged log consistent as a whole has its values, and a rank along which
  every read reads the latest write, or an order under which its races are only between accesses
  that agree (`Graph.AgreedOrder`), every consistent run has an SC re-choice (`Binding.AgreedSC`):
  the property of the runs that the transfer (`Binding.safe_of_sim`) takes as `RF`. FVM gives no
  rank of a log's events with program order and the causal edges going forward: the language
  supplies it, and the log form joins the chain through `Binding.consRF_of_readsLatest`.

The graph itself need not be SC: two threads that write one value to two locations in opposite
orders (2+2W) are accepted by RC11 and not by SC, yet their re-choice is SC
(`FVM.Tests.Memory.Binding.DRF.Agreed`).

**Scope.** The route needs a race rule whose racing reads take the model's value
(`RaceRead.model`). Under one whose racing reads take the language's value (`RaceRead.inst`), a read
after two racing writes that agree is a racing read with no source, which no order makes coherent
(`CohWith.none_first`) and which the latest write before it does not agree with; under the rule
`.forbidden` for sourceless reads, such a graph breaks the rule too.

**Why the values agree** (`Graph.latestW_agreed`). A read's source `w` in the graph and the latest
write `m` to its location before it in the rank both come before it in the rank. When they differ,
`w` comes first, so `ord` does not order `m` before `w`. Either the read and `m` agree, and `m`
writes what `w` writes; or `ord` orders `m` before the read, since the rank puts `m` first, and then
`ord` does not order `w` before `m` either, as a write between a read's source and the read breaks
coherence: `w` and `m` are writes that agree. A read with no source has no latest write: one would
be ordered before it, which coherence forbids, or agree with it, which a sourceless read cannot.
-/

namespace FVM.Concurrency.Graph

variable {Md X V O : Type}

/-! ## Writes that agree, conflicts ordered but for them, coherent reads -/

section Defs
variable (G : Graph Md X V O)

/-- **`a` and `b` are writes that agree**: two writes, neither an update, to one location, of one
value. Their modes may differ. -/
def AgreedW (a b : Eid) : Prop :=
  ∃ m m' x v, G.lab a = some (.wr m x v) ∧ G.lab b = some (.wr m' x v)

/-- **The pure read `r` agrees with the write `w`**: `r` does not write, and its source writes what
`w` writes. Whichever of the two the read takes, it returns that value. -/
def AgreedR (w r : Eid) : Prop :=
  ¬ G.isW r ∧ (G.rf r).bind (fun s => (G.lab s).bind Lab.wval?) = (G.lab w).bind Lab.wval?

/-- **`a` and `b` agree**: writes that agree (`AgreedW`), or a pure read and a write of what the
read's source writes (`AgreedR`), either way round. A race between them changes no read's value. -/
def Agreed (a b : Eid) : Prop :=
  G.AgreedW a b ∨ G.AgreedR a b ∨ G.AgreedR b a

/-- **`ord` orders every conflict, but between accesses that agree**: of two events at one location,
at least one of them a write, `ord` orders one before the other, unless they agree (`Agreed`). A
sufficient condition for every read to read the latest write (`latestW_agreed`), coarser than
that exact one (`sc_rechoose_of_readsLatest`). -/
def OrderedBut (ord : Rel) : Prop :=
  ∀ a b, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) → ord a b ∨ ord b a ∨ G.Agreed a b

/-- **The reads of `G` are coherent with `ord`**: a read's source comes before it in `ord`; no write
to its location comes after its source and before it in `ord`; a read with no source has no write
to its location before it in `ord`. -/
structure CohWith (ord : Rel) : Prop where
  /-- a read's source comes before it -/
  rf_ord : ∀ r w, G.rf r = some w → ord w r
  /-- no write to its location comes between a read's source and the read -/
  rf_last : ∀ r w w', G.rf r = some w → G.isW w' → G.sameLoc r w' → ord w w' → ¬ ord w' r
  /-- a read with no source has no write to its location before it -/
  none_first : ∀ r w, G.isR r → G.rf r = none → G.isW w → G.sameLoc r w → ¬ ord w r

/-- **The re-choice of `G` along the rank `τ`**: `G`'s threads and labels, each read reading from
the latest write to its location before it in `τ` (no source when there is none), coherence the
rank on the writes to each location. Unlike `Graph.interleave`, no label changes. -/
noncomputable def rechoose (τ : Eid → Nat) : Graph Md X V O where
  thr := G.thr
  rf e := if G.isR e then G.latestW τ e else none
  co := G.rankCo τ

end Defs

/-- whether two labels are writes that agree: neither an update, one location, one value -/
def _root_.FVM.Concurrency.Lab.agreeB [DecidableEq X] [DecidableEq V] :
    Lab Md X V O → Lab Md X V O → Bool
  | .wr _ x v, .wr _ x' v' => decide (x = x') && decide (v = v')
  | _, _ => false

variable {G : Graph Md X V O}

/-- Writes that agree, decided on the labels. -/
theorem agreedW_iff [DecidableEq X] [DecidableEq V] (a b : Eid) :
    G.AgreedW a b ↔ ∃ la ∈ (G.lab a).toList, ∃ lb ∈ (G.lab b).toList, la.agreeB lb = true := by
  unfold AgreedW
  cases G.lab a with
  | none => simp
  | some la =>
    cases G.lab b with
    | none => simp
    | some lb =>
      cases la <;> cases lb <;> simp [Lab.agreeB]
      constructor
      · rintro ⟨-, -, x, v, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Writes that agree are decided on the labels (`agreedW_iff`). -/
instance [DecidableEq X] [DecidableEq V] (a b : Eid) : Decidable (G.AgreedW a b) :=
  decidable_of_iff _ (agreedW_iff a b).symm

/-- Accesses that agree are decided on the labels and the sources. -/
instance [DecidableEq X] [DecidableEq V] (a b : Eid) : Decidable (G.Agreed a b) := by
  unfold Agreed AgreedR; infer_instance

/-- **Agreement is symmetric.** -/
theorem AgreedW.symm {a b : Eid} (h : G.AgreedW a b) : G.AgreedW b a := by
  obtain ⟨m, m', x, v, ha, hb⟩ := h
  exact ⟨m', m, x, v, hb, ha⟩

/-- **Agreement is symmetric.** -/
theorem Agreed.symm {a b : Eid} (h : G.Agreed a b) : G.Agreed b a :=
  h.elim (fun h => .inl h.symm) fun h => .inr h.symm

/-- Writes that agree write one value. -/
theorem AgreedW.wval_eq {a b : Eid} (h : G.AgreedW a b) :
    (G.lab a).bind Lab.wval? = (G.lab b).bind Lab.wval? := by
  obtain ⟨m, m', x, v, ha, hb⟩ := h
  rw [ha, hb]; rfl

/-- The second of two writes that agree reads nothing: it is no update. -/
theorem AgreedW.not_isR {a b : Eid} (h : G.AgreedW a b) : ¬ G.isR b := by
  obtain ⟨m, m', x, v, -, hb⟩ := h
  rintro ⟨l, hl, hR⟩
  rw [hb] at hl; cases hl; simp [Lab.isR] at hR

/-- **Two writes that agree write one value**: neither is a pure read. -/
theorem Agreed.wval_eq {a b : Eid} (h : G.Agreed a b) (ha : G.isW a) (hb : G.isW b) :
    (G.lab a).bind Lab.wval? = (G.lab b).bind Lab.wval? := by
  rcases h with h | h | h
  · exact h.wval_eq
  · exact absurd hb h.1
  · exact absurd ha h.1

/-- **A read that agrees with a write `m` reads what `m` writes**: its source writes it. -/
theorem Agreed.rf_wval {m r : Eid} (h : G.Agreed m r) (hm : G.isW m) (hr : G.isR r) :
    (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?) = (G.lab m).bind Lab.wval? := by
  rcases h with h | h | h
  · exact absurd hr h.not_isR
  · exact h.2
  · exact absurd hm h.1

/-- **Ordering more keeps every conflict ordered.** -/
theorem OrderedBut.mono {ord ord' : Rel} (h : G.OrderedBut ord) (hs : Rel.Sub ord ord') :
    G.OrderedBut ord' :=
  fun a b hne hl hw => (h a b hne hl hw).imp (hs a b) (Or.imp (hs b a) id)

/-- **Ordered but for accesses that agree, on the graph's events**: two events at one location are
events of the graph, so the check ranges over `G.events` and is decided when `ord` is. -/
theorem orderedBut_iff {ord : Rel} : G.OrderedBut ord ↔
    ∀ a ∈ G.events, ∀ b ∈ G.events, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) →
      ord a b ∨ ord b a ∨ G.Agreed a b := by
  refine ⟨fun h a _ b _ => h a b, fun h a b hne hl hw => ?_⟩
  obtain ⟨x, ha, hb⟩ := hl
  exact h a ((mem_events a).mpr (mem_of_loc? ha)) b ((mem_events b).mpr (mem_of_loc? hb)) hne
    ⟨x, ha, hb⟩ hw

/-- **Coherence with `ord`, from the graph's events**: in a well-formed graph a read and its source
are events, so the three checks range over `G.events` and are decided when `ord` is. -/
theorem CohWith.of_events {ord : Rel} (hG : G.Wf)
    (h1 : ∀ r ∈ G.events, ∀ w ∈ G.events, G.rf r = some w → ord w r)
    (h2 : ∀ r ∈ G.events, ∀ w ∈ G.events, ∀ w' ∈ G.events, G.rf r = some w → G.isW w' →
      G.sameLoc r w' → ord w w' → ¬ ord w' r)
    (h3 : ∀ r ∈ G.events, ∀ w ∈ G.events, G.isR r → G.rf r = none → G.isW w → G.sameLoc r w →
      ¬ ord w r) :
    G.CohWith ord where
  rf_ord r w hrf := by
    obtain ⟨hr, hw, -⟩ := hG.rf_dom r w hrf
    exact h1 r ((mem_events r).mpr (mem_of_has hr)) w ((mem_events w).mpr (mem_of_has hw)) hrf
  rf_last r w w' hrf hw' := by
    obtain ⟨hr, hw, -⟩ := hG.rf_dom r w hrf
    exact h2 r ((mem_events r).mpr (mem_of_has hr)) w ((mem_events w).mpr (mem_of_has hw)) w'
      ((mem_events w').mpr (mem_of_has hw')) hrf hw'
  none_first r w hr hn hw :=
    h3 r ((mem_events r).mpr (mem_of_has hr)) w ((mem_events w).mpr (mem_of_has hw)) hr hn hw

/-- **Program order inside a transitive relation** that holds of its immediate edges between the
graph's events. -/
theorem po_sub_of_events {r : Rel} (hs : ∀ a ∈ G.events, ∀ b ∈ G.events, G.poStep a b → r a b)
    (ht : ∀ a b c, r a b → r b c → r a c) : Rel.Sub G.po r := by
  intro a b h
  induction h with
  | single h =>
    obtain ⟨ha, hb⟩ := mem_of_po (.single h)
    exact hs _ ((mem_events _).mpr ha) _ ((mem_events _).mpr hb) h
  | tail h0 h ih =>
    obtain ⟨ha, hb⟩ := mem_of_po (.single h)
    exact ht _ _ _ ih (hs _ ((mem_events _).mpr ha) _ ((mem_events _).mpr hb) h)

/-- **The causal edges inside a relation** that holds of those between the graph's events. -/
theorem cau_sub_of_events {r : Rel} (hs : ∀ a ∈ G.events, ∀ b ∈ G.events, G.cau a b → r a b) :
    Rel.Sub G.cau r := by
  intro a b h
  obtain ⟨la, lb, ha, hb, -⟩ := id h
  exact hs a ((mem_events a).mpr (mem_of_lab ha)) b ((mem_events b).mpr (mem_of_lab hb)) h

/-! ## The re-choice along a rank -/

section Rechoose
variable {ord : Rel} {τ : Eid → Nat}

/-- The re-choice has `G`'s threads. -/
theorem rechoose_thr : (G.rechoose τ).thr = G.thr := rfl

/-- The re-choice has `G`'s labels. -/
theorem rechoose_lab (e : Eid) : (G.rechoose τ).lab e = G.lab e := rfl

/-- **`ord` orders the conflicts at `r`'s location up to `r` in `τ`, but between accesses that
agree**: `OrderedBut` restricted to two events at `r`'s location ranked at most `r`. -/
def OrderedButUpTo (G : Graph Md X V O) (ord : Rel) (τ : Eid → Nat) (r : Eid) : Prop :=
  ∀ a b, a ≠ b → G.sameLoc r a → G.sameLoc a b → (G.isW a ∨ G.isW b) → τ a ≤ τ r → τ b ≤ τ r →
    ord a b ∨ ord b a ∨ G.Agreed a b

/-- **`r` reads the latest write before it in `τ`**: the latest write to its location before it in
`τ` writes what its source writes, none for none. In a graph with its values (`ValOk`), `r` then
returns the value of that write (`ReadsLatest.rval`). -/
def ReadsLatest (G : Graph Md X V O) (τ : Eid → Nat) (r : Eid) : Prop :=
  (G.latestW τ r).bind (fun w => (G.lab w).bind Lab.wval?) =
    (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?)

/-- Conflicts ordered everywhere are ordered up to every event. -/
theorem OrderedBut.upTo (h : G.OrderedBut ord) (r : Eid) : G.OrderedButUpTo ord τ r :=
  fun a b hne _ hl hw _ _ => h a b hne hl hw

/-- **Ordered up to `r`, on the graph's events**: decided when `ord` is. -/
theorem orderedButUpTo_iff {r : Eid} : G.OrderedButUpTo ord τ r ↔
    ∀ a ∈ G.events, ∀ b ∈ G.events, a ≠ b → G.sameLoc r a → G.sameLoc a b →
      (G.isW a ∨ G.isW b) → τ a ≤ τ r → τ b ≤ τ r → ord a b ∨ ord b a ∨ G.Agreed a b := by
  refine ⟨fun h a _ b _ => h a b, fun h a b hne hr hl hw => ?_⟩
  obtain ⟨x, ha, hb⟩ := hl
  exact h a ((mem_events a).mpr (mem_of_loc? ha)) b ((mem_events b).mpr (mem_of_loc? hb)) hne hr
    ⟨x, ha, hb⟩ hw

/-- **A read that reads the latest write returns its value**, in a graph with its values. -/
theorem ReadsLatest.rval (hval : G.ValOk) {r w : Eid} (h : G.ReadsLatest τ r)
    (hw : G.latestW τ r = some w) : (G.lab r).bind Lab.rval? = (G.lab w).bind Lab.wval? := by
  unfold ReadsLatest at h
  rw [hw, Option.bind_some] at h
  cases hrf : G.rf r with
  | none =>
    rw [hrf, Option.bind_none] at h
    obtain ⟨v, hv⟩ := wval_of_isW (latestW_some hw).1
    rw [h] at hv; cases hv
  | some w0 =>
    rw [hrf, Option.bind_some] at h
    exact (hval r w0 hrf).trans h.symm

/-- **The re-choice keeps the value of every read's source exactly when every read reads the latest
write before it**: at a read, the re-choice's source is that latest write, so the two statements
are one. -/
theorem rechoose_wval_iff (hG : G.Wf) :
    (∀ r, ((G.rechoose τ).rf r).bind (fun w => (G.lab w).bind Lab.wval?) =
      (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?)) ↔ ∀ r, G.isR r → G.ReadsLatest τ r := by
  constructor
  · intro h r hr
    have hs := h r
    change (if G.isR r then G.latestW τ r else none).bind _ = _ at hs
    rw [ite_eq_left hr] at hs
    exact hs
  · intro hRL r
    show (if G.isR r then G.latestW τ r else none).bind _ = _
    by_cases hr : G.isR r
    · rw [ite_eq_left hr]; exact hRL r hr
    · rw [ite_eq_right hr]
      cases hrf : G.rf r with
      | none => rfl
      | some w => exact absurd (hG.rf_dom r w hrf).1 hr

/-- **The re-choice is SC when every read reads the latest write before it**, the exact form:
program order and the causal edges go forward in the rank `τ`, injective on `G`'s events, and every
read reads the latest write before it (`ReadsLatest`). Then the re-choice along `τ` is well formed
and SC-consistent, under the rule `src` for sourceless reads that `G` obeys, and each read's source
in it writes what its source in `G` writes (none for none): every read returns the same value. No
order is asked, and the hypothesis is exact (`rechoose_wval_iff`). `G`'s values and rule (`hval`,
`hsrc`) are those of its consistency under any model (`Cat.cons`). -/
theorem sc_rechoose_of_readsLatest {src : Sourceless} (hG : G.Wf) (hval : G.ValOk)
    (hsrc : src.ok G) (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hpo : ∀ a b, G.po a b → τ a < τ b) (hcau : ∀ a b, G.cau a b → τ a < τ b)
    (hRL : ∀ r, G.isR r → G.ReadsLatest τ r) :
    (G.rechoose τ).Wf ∧ (SC.cat : Cat Md X V O).cons src (G.rechoose τ) ∧
      ∀ r, ((G.rechoose τ).rf r).bind (fun w => (G.lab w).bind Lab.wval?) =
        (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?) := by
  have hsame := (rechoose_wval_iff hG).mpr hRL
  have hrf : ∀ r w, (G.rechoose τ).rf r = some w →
      (G.rechoose τ).isR r ∧ (G.rechoose τ).IsLatest τ r w := by
    intro r w h
    change (if G.isR r then G.latestW τ r else none) = some w at h
    by_cases hr : G.isR r
    · rw [ite_eq_left hr] at h; exact ⟨hr, latestW_some h⟩
    · rw [ite_eq_right hr] at h; cases h
  refine (scCons_of_rank (G := G.rechoose τ) (τ := τ) hinj hpo hcau (fun _ _ => Iff.rfl) hrf ?_ ?_
    ?_).imp_right fun h => ⟨h, hsame⟩
  · intro r hr hn w hw hl hlt
    change (if G.isR r then G.latestW τ r else none) = none at hn
    rw [ite_eq_left (show G.isR r from hr)] at hn
    exact latestW_none hn w hw hl hlt
  · intro r w h
    have hs := hsame r
    rw [h] at hs
    cases hrf0 : G.rf r with
    | none =>
      rw [hrf0] at hs
      obtain ⟨v, hv⟩ := wval_of_isW (G := G) (hrf r w h).2.1
      rw [Option.bind_some, Option.bind_none] at hs
      rw [hs] at hv; cases hv
    | some w0 =>
      rw [hrf0, Option.bind_some, Option.bind_some] at hs
      exact (hval r w0 hrf0).trans hs.symm
  · cases src with
    | anyValue => trivial
    | forbidden =>
      intro r hr
      obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hsrc r hr)
      cases h' : (G.rechoose τ).rf r with
      | some _ => rfl
      | none =>
        have hs := hsame r
        rw [h', hw0, Option.bind_none, Option.bind_some] at hs
        obtain ⟨v, hv⟩ := wval_of_isW (G := G) (hG.rf_dom r w0 hw0).2.1
        rw [← hs] at hv; cases hv

/-- **A read's latest write agrees with its source, from the conflicts up to it**: in the rank
`τ`, the latest write to `r`'s location before it writes the value its source writes, and there is
none when it has no source, when `ord` orders the conflicts at `r`'s location up to `r` but between
accesses that agree (`OrderedButUpTo`). -/
theorem latestW_agreedUpTo (hG : G.Wf) (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hτ : ∀ a b, ord a b → τ a < τ b) (hcoh : G.CohWith ord) {r : Eid}
    (hob : G.OrderedButUpTo ord τ r) (hr : G.isR r) : G.ReadsLatest τ r := by
  unfold ReadsLatest
  cases hrf : G.rf r with
  | some w =>
    obtain ⟨-, hw, hl⟩ := hG.rf_dom r w hrf
    have hwr := hτ _ _ (hcoh.rf_ord r w hrf)
    obtain ⟨m, hm⟩ := exists_isLatest hw hl hwr
    rw [latestW_eq hinj hm]
    obtain ⟨hmW, hml, hmr, hmax⟩ := hm
    show (G.lab m).bind Lab.wval? = (G.lab w).bind Lab.wval?
    by_cases hmw : m = w
    · rw [hmw]
    · have hwm : τ w < τ m := by
        rcases Nat.lt_trichotomy (τ w) (τ m) with h | h | h
        · exact h
        · exact absurd (hinj _ _ (mem_of_has hw) (mem_of_has hmW) h).symm hmw
        · exact absurd hwr (hmax w hw hl h)
      rcases hob m r (by rintro rfl; omega) hml (sameLoc_symm hml) (.inl hmW) (by omega)
        (Nat.le_refl _) with hmr' | h | h
      · rcases hob w m (Ne.symm hmw) hl (sameLoc_trans (sameLoc_symm hl) hml) (.inl hw)
          (by omega) (by omega) with h | h | h
        · exact absurd hmr' (hcoh.rf_last r w m hrf hmW hml h)
        · exact absurd (hτ _ _ h) (by omega)
        · exact (h.wval_eq hw hmW).symm
      · exact absurd (hτ _ _ h) (by omega)
      · have hs := h.rf_wval hmW hr
        rw [hrf, Option.bind_some] at hs
        exact hs.symm
  | none =>
    cases hlw : G.latestW τ r with
    | none => rfl
    | some m =>
      obtain ⟨hmW, hml, hmr, -⟩ := latestW_some hlw
      exfalso
      rcases hob m r (by rintro rfl; omega) hml (sameLoc_symm hml) (.inl hmW) (by omega)
          (Nat.le_refl _) with h | h | h
      · exact hcoh.none_first r m hr hrf hmW hml h
      · exact absurd (hτ _ _ h) (by omega)
      · have hs := h.rf_wval hmW hr
        rw [hrf, Option.bind_none] at hs
        obtain ⟨v, hv⟩ := wval_of_isW hmW
        rw [← hs] at hv; cases hv

/-- **A read's latest write agrees with its source**: in the rank `τ`, the latest write to a read's
location before it writes the value its source writes, and there is none when it has no source,
when `ord` orders every conflict but between accesses that agree. -/
theorem latestW_agreed (hG : G.Wf) (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hτ : ∀ a b, ord a b → τ a < τ b) (hcoh : G.CohWith ord) (hob : G.OrderedBut ord) {r : Eid}
    (hr : G.isR r) : G.ReadsLatest τ r :=
  latestW_agreedUpTo hG hinj hτ hcoh (hob.upTo r) hr

/-- **Every read reads the latest write before it**, by strong induction along the rank `τ` (a
log's order): `ord` goes forward in `τ`, injective on `G`'s events, and `G`'s reads are coherent
with it (`CohWith`). The conflicts need be ordered, but between accesses that agree, only up to a
read whose earlier reads already read the latest write (`hob`): agreement may then come from those
reads having returned the values a sequential run gives them. In a graph with its values, each read
then returns the value of that write (`ReadsLatest.rval`), and the re-choice is SC
(`sc_rechoose_of_valLast`). -/
theorem valLast_of_agreed (hG : G.Wf) (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hτ : ∀ a b, ord a b → τ a < τ b) (hcoh : G.CohWith ord)
    (hob : ∀ r, G.isR r → (∀ r', G.isR r' → τ r' < τ r → G.ReadsLatest τ r') →
      G.OrderedButUpTo ord τ r) :
    ∀ r, G.isR r → G.ReadsLatest τ r := by
  have key : ∀ n r, τ r = n → G.isR r → G.ReadsLatest τ r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro r hn hr
      exact latestW_agreedUpTo hG hinj hτ hcoh
        (hob r hr fun r' hr' hlt => ih (τ r') (hn ▸ hlt) r' rfl hr') hr
  exact fun r => key (τ r) r rfl

/-- **The log form gives an SC re-choice**: under `valLast_of_agreed`'s hypotheses, with program
order and the causal edges inside `ord`, every read reads the latest write before it, so the
re-choice along `τ` is well formed and SC-consistent, every read's source writing what its source in
`G` writes (`sc_rechoose_of_readsLatest`). -/
theorem sc_rechoose_of_valLast {src : Sourceless} (hG : G.Wf) (hval : G.ValOk) (hsrc : src.ok G)
    (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b) (hτ : ∀ a b, ord a b → τ a < τ b)
    (hpo : Rel.Sub G.po ord) (hcau : Rel.Sub G.cau ord) (hcoh : G.CohWith ord)
    (hob : ∀ r, G.isR r → (∀ r', G.isR r' → τ r' < τ r → G.ReadsLatest τ r') →
      G.OrderedButUpTo ord τ r) :
    (G.rechoose τ).Wf ∧ (SC.cat : Cat Md X V O).cons src (G.rechoose τ) ∧
      ∀ r, ((G.rechoose τ).rf r).bind (fun w => (G.lab w).bind Lab.wval?) =
        (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?) :=
  sc_rechoose_of_readsLatest hG hval hsrc hinj (fun a b h => hτ a b (hpo a b h))
    (fun a b h => hτ a b (hcau a b h)) (valLast_of_agreed hG hinj hτ hcoh hob)

/-- **The re-choice of a graph whose conflicts are ordered but between accesses that agree is SC.**
Program order and the causal edges are inside `ord`, which goes forward in the rank `τ`, injective
on `G`'s events; `G`'s reads are coherent with `ord` (`CohWith`); and `ord` orders every conflict
but between accesses that agree (`OrderedBut`). Then every read reads the latest write before it
(`latestW_agreed`), so the re-choice along `τ` is well formed and SC-consistent, under the rule
`src` for sourceless reads that `G` obeys, and each read's source in it writes what its source in
`G` writes (none for none) (`sc_rechoose_of_readsLatest`, of which this is a sufficient, coarser
case). -/
theorem sc_rechoose_agreed {src : Sourceless} (hG : G.Wf) (hval : G.ValOk) (hsrc : src.ok G)
    (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b) (hτ : ∀ a b, ord a b → τ a < τ b)
    (hpo : Rel.Sub G.po ord) (hcau : Rel.Sub G.cau ord) (hcoh : G.CohWith ord)
    (hob : G.OrderedBut ord) :
    (G.rechoose τ).Wf ∧ (SC.cat : Cat Md X V O).cons src (G.rechoose τ) ∧
      ∀ r, ((G.rechoose τ).rf r).bind (fun w => (G.lab w).bind Lab.wval?) =
        (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?) :=
  sc_rechoose_of_readsLatest hG hval hsrc hinj (fun a b h => hτ a b (hpo a b h))
    (fun a b h => hτ a b (hcau a b h)) fun _ hr => latestW_agreed hG hinj hτ hcoh hob hr

/-- **Some re-choice is SC** when `ord` is acyclic and relates events of `G`: the re-choice along
the positions of a linearization of `ord` (`exists_lin`), with `G`'s threads, is well formed and
SC-consistent, every read returning the value it returns in `G`. -/
theorem exists_sc_agreed {src : Sourceless} (hG : G.Wf) (hval : G.ValOk) (hsrc : src.ok G)
    (hac : Acyclic ord) (hdom : ∀ a b, ord a b → G.mem a ∧ G.mem b)
    (hpo : Rel.Sub G.po ord) (hcau : Rel.Sub G.cau ord) (hcoh : G.CohWith ord)
    (hob : G.OrderedBut ord) :
    ∃ G' : Graph Md X V O, G'.thr = G.thr ∧ G'.Wf ∧ (SC.cat : Cat Md X V O).cons src G' ∧
      ∀ r, (G'.rf r).bind (fun w => (G.lab w).bind Lab.wval?) =
        (G.rf r).bind (fun w => (G.lab w).bind Lab.wval?) := by
  obtain ⟨l, hl⟩ := exists_lin G ord hac hdom
  have hk : ∀ e, e ∈ l → l[l.idxOf e]? = some e := fun e he => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem he), List.getElem_idxOf]
  have hinj : ∀ a b, G.mem a → G.mem b → l.idxOf a = l.idxOf b → a = b := by
    intro a b ha hb h
    have h1 := hk a ((hl.mem_iff a).mpr ha)
    rw [h, hk b ((hl.mem_iff b).mpr hb)] at h1
    exact (Option.some.inj h1).symm
  have hτ : ∀ a b, ord a b → l.idxOf a < l.idxOf b := by
    intro a b h
    obtain ⟨i, j, hij, hi, hj⟩ := hl.ext a b h
    have hil : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
    have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
    have e1 : i = l.idxOf a :=
      (hl.nodup.getElem?_inj hil).mp (hi.trans (hk a (List.mem_of_getElem? hi)).symm)
    have e2 : j = l.idxOf b :=
      (hl.nodup.getElem?_inj hjl).mp (hj.trans (hk b (List.mem_of_getElem? hj)).symm)
    omega
  exact ⟨G.rechoose l.idxOf, rfl,
    sc_rechoose_agreed hG hval hsrc hinj hτ hpo hcau hcoh hob⟩

end Rechoose

/-- **An order under which a graph's races are only between accesses that agree**: acyclic, between
the graph's events, holding program order and the causal edges, the reads coherent with it
(`Graph.CohWith`), every conflict ordered but between accesses that agree (`Graph.OrderedBut`).
What `exists_sc_agreed` asks of the order: a sufficient condition, coarser than a rank along which
every read reads the latest write (`Graph.sc_rechoose_of_readsLatest`). -/
structure AgreedOrder (G : Graph Md X V O) (ord : Rel) : Prop where
  /-- the order has no cycle -/
  acyclic : Acyclic ord
  /-- it relates events of the graph -/
  dom : ∀ a b, ord a b → G.mem a ∧ G.mem b
  /-- it holds program order -/
  po : Rel.Sub G.po ord
  /-- it holds the causal edges -/
  cau : Rel.Sub G.cau ord
  /-- the reads are coherent with it -/
  coh : G.CohWith ord
  /-- it orders every conflict but between accesses that agree -/
  ordered : G.OrderedBut ord

end FVM.Concurrency.Graph

/-! ## A binding's consistent runs: some re-choice is SC -/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Concurrency.Graph FVM.Memory.WeakModels

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X]
  (b : Binding Q Err E Md X V O)

/-- **Some re-choice of a log's graph is SC**: a graph with the threads, so the labels, of
`b.graph L`, well formed and SC-consistent under `src`, so that every read returns the value it
returns in the log, its label being kept; and in which each read's source writes what its source
in `b.graph L` writes, so that a read has a source exactly when it has one in the log. -/
def AgreedSC (src : Sourceless) (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∃ G' : Graph Md X V O, G'.thr = (b.graph L).thr ∧ G'.Wf ∧ (SC.cat : Cat Md X V O).cons src G' ∧
    ∀ r, (G'.rf r).bind (fun w => ((b.graph L).lab w).bind Lab.wval?) =
      ((b.graph L).rf r).bind (fun w => ((b.graph L).lab w).bind Lab.wval?)

variable {b} {σ μ ε C R : Type} {q : Prog σ μ ε E C R (Access X V b.AMd)} {k₀ : Cfg σ μ E C R}
  {src : Sourceless}

/-- **Every consistent run has an SC re-choice when, along a rank, every read reads the latest
write**, the exact form (`ConsRF` for `AgreedSC`): the graph of every judged log consistent as a
whole has its values and obeys the rule `src` (as consistency under a cat model gives, `Cat.cons`),
and some rank of its events, injective on them, in which program order and the causal edges go
forward, has every read read the latest write before it (`Graph.ReadsLatest`); then its re-choice
along that rank is SC (`Graph.sc_rechoose_of_readsLatest`). The rank is the language's to give,
such as a log's order, and the log form (`Graph.valLast_of_agreed`) gives the reads' half.
`AgreedSC` is the property of the consistent runs that the transfer (`Binding.safe_of_sim`) takes,
in place of SC-consistency of the graph itself, which 2+2W with values that agree does not have. -/
theorem consRF_of_readsLatest
    (h : ∀ L, b.SafeLogs q k₀ L → b.WCons L →
      (b.graph L).ValOk ∧ src.ok (b.graph L) ∧ ∃ τ : Eid → Nat,
        (∀ e e', (b.graph L).mem e → (b.graph L).mem e' → τ e = τ e' → e = e') ∧
        (∀ e e', (b.graph L).po e e' → τ e < τ e') ∧ (∀ e e', (b.graph L).cau e e' → τ e < τ e') ∧
        ∀ r, (b.graph L).isR r → (b.graph L).ReadsLatest τ r) :
    ConsRF notWrite notAccess b.wholeModel q k₀ (b.AgreedSC src) := by
  intro po L A hr hw
  obtain ⟨hval, hsrc, τ, hinj, hpo, hcau, hRL⟩ := h L ⟨po, A, hr⟩ hw
  exact ⟨(b.graph L).rechoose τ, rfl, sc_rechoose_of_readsLatest hw.1 hval hsrc hinj hpo hcau hRL⟩

/-- **Every consistent run has an SC re-choice when its races are only between accesses that
agree** (`ConsRF` for `AgreedSC`): the graph of every judged log consistent as a whole has its
values and obeys the rule `src`, and some order makes its races only between accesses that agree
(`Graph.AgreedOrder`); then some re-choice of it is SC (`Graph.exists_sc_agreed`). A sufficient
condition for `consRF_of_readsLatest`'s, coarser than it. -/
theorem consRF_of_agreed
    (h : ∀ L, b.SafeLogs q k₀ L → b.WCons L →
      (b.graph L).ValOk ∧ src.ok (b.graph L) ∧ ∃ ord, (b.graph L).AgreedOrder ord) :
    ConsRF notWrite notAccess b.wholeModel q k₀ (b.AgreedSC src) := by
  intro po L A hr hw
  obtain ⟨hval, hsrc, ord, ho⟩ := h L ⟨po, A, hr⟩ hw
  exact exists_sc_agreed hw.1 hval hsrc ho.acyclic ho.dom ho.po ho.cau ho.coh ho.ordered

end Binding

end FVM.Memory.Binding
