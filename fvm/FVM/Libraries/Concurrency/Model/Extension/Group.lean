import FVM.Libraries.Concurrency.Model.Extension.Update
import FVM.Libraries.Concurrency.Model.NoTear

/-!
# Extending a graph by a group of events

One request of a language may log several events (docs: graphs and models, "Accesses wider than a
location"): one per location of an access wider than a
location (the bytes of a multi-byte access), all on the requesting thread, in one step.
`Graph.snocs G t es` appends the labels of `es`, with their sources, to thread `t` one after the
other (`Graph.snoc`). The extension is consistent when each event is (`ExtList`): its extension
condition (`ExtOk`, updates and fences allowed) holds in the graph extended by the events before
it. Then
each new event is a sink when it is added, so SC's axioms survive one event at a time
(`ExtList.snocs_pre`, through `ExtList.preserve`, which serves any model extensible by a sink).
Every prefix
of the group is an `ExtList` too (`ExtList.take`), so the graphs a step-by-step judgement checks
inside the step are consistent as well.

**A group at distinct locations** (`ExtList.of_distinct`): when the events of `es` access pairwise
distinct locations, each event's condition in `G` itself is enough, since a write to one location
leaves the coherence-maximal write of another, and its having no write, unchanged
(`ExtOk.snoc_other`). A write group (`ExtOk.write`), a read group reading the coherence-maximal
writes of `G`, and an update group reading them are of this kind.

**No tearing** (`Model.NoTear`), for every choice of untorn modes (`untorn`). The events of one
access are appended one after the other on its thread, so the `k`-th new event is at the thread's
next index plus `k`: when its position in the access is `k`, every new event names the same access
(`Lab.aacc`: group, thread and first event), which no event of `G` names (`srcReads_of_next`: an
access whose first event comes at or after the thread's next event has none). The extension keeps
`NoTear` when the sources of the new events lie in one untorn access `h` (`noTear_snocs`): every
event of the access reading from an untorn access reads from `h` (`SrcReads`), which holds at the
start and is kept by each new event (`SrcReads.snoc`), and each new event agrees with the events of
its access before it (`noTear_snoc`). So the condition is on the new access alone, whatever group
the language names for it. With the extension of each event, the models with no tearing are
extensible by such an access (`ExtList.snocs_pre_noTear`). That the coherence-maximal writes at
the locations of an untorn read are one write access is the language's: it holds when the events
of a write access share one coherence key, so that two write accesses are in one coherence order at
every location they share, and when no two untorn accesses of different extents overlap.

**No tearing among joint sources** (`Model.NoTear`, `Graph.NoTearJ`). The same, for the joint
sources (`Lab.jacc`): the extension keeps `NoTearJ` when the joint sources of the new events lie in
one untorn access (`noTearJ_snocs`, through `noTearJ_snoc` and `AccReads.snoc`, from
`accReads_of_next`). That the joint sources of the coherence-maximal writes at the locations of an
untorn read are one write access is the language's: it holds when the events of a write access
share one coherence key.

**No tearing in coherence** (`Model.NoTear`, `Graph.NoTearC`). The extension keeps
`NoTearC` when the new events are one new access among all modes (`Lab.aacc` with every mode
untorn) and every source is an event of `G` that no write of `G` is coherence-after
(`noTearC_snocs`): the sources' groups are not compared. The extension keeps the labels, sources and
coherence of `G`'s events (`lab_snocs_of_mem`, `rf_snocs_of_mem`, `co_snocs_of_mem`), and its new
events are the thread's next ones (`mem_snocs`, `lab_rf_snocs_new`).

**Keys.** The new events of a write group share its coherence key, placed above every key
(`Model.Extension.Update`): the extension above needs keys above existing ones only, which `Nat`
has; the completeness of a decoder whose updates read older writes needs keys between and below too,
which `Rat` has (`DenseKeys`).
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-- **`G` with the labels of `es` appended to thread `t`** one after the other, each reading from
the source paired with it. -/
def Graph.snocs (G : Graph Md X V O) (t : Nat) : List (Lab Md X V O × Option Eid) → Graph Md X V O
  | [] => G
  | (l, src) :: es => (G.snoc t l src).snocs t es

/-- **Each event of `es` extends the graph extended by the events before it**: its extension
condition (`ExtOk`) holds there, at its location. -/
inductive ExtList (init : X → V) (t : Nat) :
    Graph Md X V O → List (Lab Md X V O × Option Eid) → Prop where
  /-- no event -/
  | nil (G : Graph Md X V O) : ExtList init t G []
  /-- the first event extends `G` at `x`, the others extend the graph it gives -/
  | cons {G : Graph Md X V O} {l : Lab Md X V O} {src : Option Eid}
      {es : List (Lab Md X V O × Option Eid)} (x : X) :
      ExtOk init G l x src → ExtList init t (G.snoc t l src) es → ExtList init t G ((l, src) :: es)

namespace Graph

variable {G : Graph Md X V O} {t : Nat}

theorem snocs_cons (l : Lab Md X V O) (src : Option Eid) (es : List (Lab Md X V O × Option Eid)) :
    G.snocs t ((l, src) :: es) = (G.snoc t l src).snocs t es := rfl

theorem lab_snocs_of_mem {e : Eid} (h : G.mem e) :
    ∀ es : List (Lab Md X V O × Option Eid), (G.snocs t es).lab e = G.lab e := by
  intro es
  induction es generalizing G with
  | nil => rfl
  | cons p es ih => rw [snocs_cons, ih (mem_snoc.mpr (.inl h)), lab_snoc_of_mem h]

end Graph

/-! ## The extension stays consistent -/

section Ext

variable {init : X → V} {t : Nat}

/-- The new event of an extension joins no thread, so the extended thread stays unjoined. -/
theorem ExtOk.live_snoc {G : Graph Md X V O} {l : Lab Md X V O} {x : X} {src : Option Eid}
    (h : ExtOk init G l x src) (hlive : ∀ a, G.lab a ≠ some (.join t)) :
    ∀ a, (G.snoc t l src).lab a ≠ some (.join t) := by
  intro a ha
  by_cases han : a = G.next t
  · subst han; rw [lab_snoc_next] at ha; exact h.not_join _ (Option.some.inj ha)
  · rw [lab_snoc_ne han] at ha; exact hlive a ha

/-- **A property every one-event extension keeps is kept by a group**: one event at a time, each
extension condition in the graph extended so far. -/
theorem ExtList.preserve {P : Graph Md X V O → Prop}
    (step : ∀ (G : Graph Md X V O) (l : Lab Md X V O) (x : X) (src : Option Eid), G.Wf → P G →
      (∀ a, G.lab a ≠ some (.join t)) → ExtOk init G l x src → P (G.snoc t l src))
    {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)} (h : ExtList init t G es)
    (hw : G.Wf) (hP : P G) (hlive : ∀ a, G.lab a ≠ some (.join t)) :
    (G.snocs t es).Wf ∧ P (G.snocs t es) := by
  induction h with
  | nil => exact ⟨hw, hP⟩
  | cons x hx _ ih =>
    exact ih (wf_snoc hw hx) (step _ _ _ _ hw hP hlive hx) (hx.live_snoc hlive)

/-- Every prefix of a group extends the graph too. -/
theorem ExtList.take {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)}
    (h : ExtList init t G es) : ∀ k, ExtList init t G (es.take k) := by
  induction h with
  | nil G => intro k; simpa using ExtList.nil G
  | cons x hx _ ih =>
    intro k
    cases k with
    | zero => exact .nil _
    | succ k => exact .cons x hx (ih k)

/-- **SC with initial values is extensible by a group**, appended to a thread no event joins. -/
theorem ExtList.snocs_pre {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)}
    (h : ExtList init t G es) (hw : G.Wf) (hc : (SC.splitInit init : SplitModel Md X V O).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) :
    (G.snocs t es).Wf ∧ (SC.splitInit init : SplitModel Md X V O).pre (G.snocs t es) :=
  h.preserve (fun _ _ _ _ hw hc hlive hx => (snoc_pre hw hc hlive hx).2) hw hc hlive

/-! ### Groups at distinct locations -/

/-- **An extension condition survives an event that writes elsewhere**: appending a label that
writes no location of `l'` keeps the coherence-maximal write of `l'`'s location, and its having
none. -/
theorem ExtOk.snoc_other {G : Graph Md X V O} {l l' : Lab Md X V O} {x' : X}
    {src src' : Option Eid} (h : ExtOk init G l' x' src') (hx : l.isW = true → l.loc? ≠ l'.loc?) :
    ExtOk init (G.snoc t l src) l' x' src' where
  loc := h.loc
  not_spawn := h.not_spawn
  not_join := h.not_join
  not_bad := h.not_bad
  not_bar := h.not_bar
  not_drop := h.not_drop
  not_cauSrc := h.not_cauSrc
  src_some w hw := by
    obtain ⟨hR, hW, hloc, hmax, hval⟩ := h.src_some w hw
    have hn := ne_next (t := t) (mem_of_isW hW)
    refine ⟨hR, (has_snoc_ne hn).mpr hW, by rw [loc_snoc_ne hn, hloc], fun b hb => ?_,
      by rw [lab_snoc_of_mem (mem_of_isW hW), hval]⟩
    rcases hb with hb | ⟨_, hWl, _, hl⟩
    · exact hmax b hb
    · exact hx hWl (by rw [← hl, hloc, h.loc_of_isR hR])
  src_none hn hR := by
    obtain ⟨hno, hval⟩ := h.src_none hn hR
    refine ⟨fun w hW hloc => ?_, hval⟩
    by_cases hwn : w = G.next t
    · subst hwn
      exact hx (has_snoc_next.mp hW) (by rw [h.loc_of_isR hR]; rwa [loc_snoc_next] at hloc)
    · rw [isW_snoc_ne hwn] at hW; rw [loc_snoc_ne hwn] at hloc
      exact hno w hW hloc

/-- **A group at pairwise distinct locations extends `G`** when each of its events does, in `G`
itself: no event changes the coherence-maximal write at another's location. -/
theorem ExtList.of_distinct {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)}
    (hd : es.Pairwise fun a b => a.1.loc? ≠ b.1.loc?)
    (h : ∀ e ∈ es, ∃ x, ExtOk init G e.1 x e.2) : ExtList init t G es := by
  induction es generalizing G with
  | nil => exact .nil _
  | cons e es ih =>
    obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hd
    obtain ⟨x, hx⟩ := h e (by simp)
    refine .cons x hx (ih hd2 fun e' he' => ?_)
    obtain ⟨x', hx'⟩ := h e' (by simp [he'])
    exact ⟨x', hx'.snoc_other fun _ => hd1 e' he'⟩

end Ext

/-! ## No tearing -/

section NoTear

variable {γ : Type} [ModeClass Md] {grp : Md → Option γ} {pos : Md → Nat} {untorn : Md → Bool}

namespace Graph

variable {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}

theorem agrp_snoc_next : (G.snoc t l src).agrp grp (G.next t) untorn = l.agrp grp untorn := by
  simp [agrp, lab_snoc_next]

theorem agrp_snoc_ne {e : Eid} (he : e ≠ G.next t) :
    (G.snoc t l src).agrp grp e untorn = G.agrp grp e untorn := by
  simp [agrp, lab_snoc_ne he]

omit [ModeClass Md] in
/-- Appending to thread `t` makes it one event longer. -/
theorem len_snoc_self : (G.snoc t l src).len t = G.len t + 1 := by
  rw [len_eq, len_eq (G := G), thr_snoc]; simp

theorem aacc_snoc_next :
    (G.snoc t l src).aacc grp pos (G.next t) untorn = l.aacc grp pos (G.next t) untorn := by
  simp [aacc, lab_snoc_next]

theorem aacc_snoc_ne {e : Eid} (he : e ≠ G.next t) :
    (G.snoc t l src).aacc grp pos e untorn = G.aacc grp pos e untorn := by
  simp [aacc, lab_snoc_ne he]

theorem srcAcc_snoc_next (hsrc : ∀ w, src = some w → G.mem w) :
    (G.snoc t l src).srcAcc grp pos (G.next t) untorn =
      src.bind fun w => G.aacc grp pos w untorn := by
  unfold srcAcc
  rw [rf_snoc_next]
  cases src with
  | none => rfl
  | some w => exact aacc_snoc_ne (ne_next (hsrc w rfl))

theorem srcAcc_snoc_ne (hw : G.Wf) {e : Eid} (he : e ≠ G.next t) :
    (G.snoc t l src).srcAcc grp pos e untorn = G.srcAcc grp pos e untorn := by
  unfold srcAcc
  rw [rf_snoc_ne he]
  cases hr : G.rf e with
  | none => rfl
  | some w => exact aacc_snoc_ne (ne_next (mem_of_rf hw hr).2)

end Graph

/-- **Every event of the access `a` whose source belongs to an untorn access reads from `h`.** -/
def SrcReads (grp : Md → Option γ) (pos : Md → Nat) (G : Graph Md X V O) (a h : γ × Nat × Int)
    (untorn : Md → Bool := ModeClass.untorn) : Prop :=
  ∀ r h', G.aacc grp pos r untorn = some a → G.srcAcc grp pos r untorn = some h' → h' = h

/-- **An access whose first event comes at or after its thread's next event has no event of
`G`**, so it reads from any access. -/
theorem srcReads_of_next {G : Graph Md X V O} {a : γ × Nat × Int}
    (ha : (G.len a.2.1 : Int) ≤ a.2.2) (h : γ × Nat × Int) : SrcReads grp pos G a h untorn := by
  intro r h' hr _
  simp only [aacc, Lab.aacc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨l, hl, g, -, rfl⟩ := hr
  have := (mem_iff r).mp (mem_of_lab hl)
  dsimp only at ha
  omega

/-- **One more event keeps no tearing** when, of the access `a` and reading from the untorn access
`h`, every event of `a` before it that reads from an untorn access reads from `h`. -/
theorem noTear_snoc {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}
    (hw : G.Wf) (hsrc : ∀ w, src = some w → G.mem w) (hT : G.NoTear grp pos untorn)
    (hnew : ∀ a h, l.aacc grp pos (G.next t) untorn = some a →
      (src.bind fun w => G.aacc grp pos w untorn) = some h → SrcReads grp pos G a h untorn) :
    (G.snoc t l src).NoTear grp pos untorn := by
  intro r r' a h h' hr hr' hs hs'
  by_cases hrn : r = G.next t
  · subst hrn
    rw [aacc_snoc_next] at hr; rw [srcAcc_snoc_next hsrc] at hs
    by_cases hrn' : r' = G.next t
    · subst hrn'; exact Option.some.inj (hs.symm.trans (by rwa [srcAcc_snoc_next hsrc] at hs'))
    · rw [aacc_snoc_ne hrn'] at hr'; rw [srcAcc_snoc_ne hw hrn'] at hs'
      exact (hnew a h hr hs r' h' hr' hs').symm
  · rw [aacc_snoc_ne hrn] at hr; rw [srcAcc_snoc_ne hw hrn] at hs
    by_cases hrn' : r' = G.next t
    · subst hrn'
      rw [aacc_snoc_next] at hr'; rw [srcAcc_snoc_next hsrc] at hs'
      exact hnew a h' hr' hs' r h hr hs
    · rw [aacc_snoc_ne hrn'] at hr'; rw [srcAcc_snoc_ne hw hrn'] at hs'
      exact hT r r' a h h' hr hr' hs hs'

/-- **One more event keeps `SrcReads`** when, of the access `a`, it reads from `h` or from no
untorn access. -/
theorem SrcReads.snoc {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}
    {a h : γ × Nat × Int} (hw : G.Wf) (hsrc : ∀ w, src = some w → G.mem w)
    (hg : SrcReads grp pos G a h untorn)
    (hl : l.aacc grp pos (G.next t) untorn = some a →
      ∀ h', (src.bind fun w => G.aacc grp pos w untorn) = some h' → h' = h) :
    SrcReads grp pos (G.snoc t l src) a h untorn := by
  intro r h' hr hs
  by_cases hrn : r = G.next t
  · subst hrn
    rw [aacc_snoc_next] at hr; rw [srcAcc_snoc_next hsrc] at hs
    exact hl hr h' hs
  · rw [aacc_snoc_ne hrn] at hr; rw [srcAcc_snoc_ne hw hrn] at hs
    exact hg r h' hr hs

/-- **An access whose sources are one write access keeps no tearing**: the `k`-th new event, at
the thread's next index plus `k`, belongs to the access `a` (or to no untorn group), every source
is an event of `G` of the untorn access `h` (or of none), and every event of `a` already in `G`
reads from `h`; so does every event of `a` after the extension. -/
theorem noTear_snocs {init : X → V} {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf) (hT : G.NoTear grp pos untorn)
    (hg : SrcReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', G.aacc grp pos w untorn = some h' → h' = h) :
    (G.snocs t es).NoTear grp pos untorn ∧ SrcReads grp pos (G.snocs t es) a h untorn := by
  induction hl with
  | nil => exact ⟨hT, hg⟩
  | @cons G l src es x hx _ ih =>
    have hs : ∀ w, src = some w → G.mem w := fun w hw' => mem_of_isW (hx.src_some w hw').2.1
    have hh : ∀ h', (src.bind fun w => G.aacc grp pos w untorn) = some h' → h' = h := by
      intro h' hb
      cases hsw : src with
      | none => rw [hsw] at hb; cases hb
      | some w => rw [hsw] at hb; exact (hsrc (l, src) (by simp) w hsw).2 h' hb
    have hl0 : ∀ a', l.aacc grp pos (G.next t) untorn = some a' → a' = a :=
      fun a' ha' => hes 0 (by simp) a' ha'
    refine ih (wf_snoc hw hx) (noTear_snoc hw hs hT fun a' h'' ha' hb => ?_)
      (hg.snoc hw hs fun ha' => hh) (fun k hk a' ha' => ?_) (fun e he w hew => ?_)
    · rw [hl0 a' ha', hh h'' hb]; exact hg
    · have e1 := hes (k + 1) (by simp; omega) a'
      simp only [List.getElem_cons_succ] at e1
      apply e1
      rw [len_snoc_self] at ha'
      rwa [show G.len t + (k + 1) = G.len t + 1 + k by omega]
    · obtain ⟨hm, hgr⟩ := hsrc e (by simp [he]) w hew
      exact ⟨mem_snoc.mpr (.inl hm),
        fun h' hw' => hgr h' (by rwa [aacc_snoc_ne (ne_next hm)] at hw')⟩

/-- **SC with initial values and no tearing is extensible by an access whose sources are one write
access** (`noTear_snocs`), appended to a thread no event joins. -/
theorem ExtList.snocs_pre_noTear {init : X → V} {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf)
    (hc : ((SC.splitInit init : SplitModel Md X V O).withNoTear grp pos untorn).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hg : SrcReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', G.aacc grp pos w untorn = some h' → h' = h) :
    (G.snocs t es).Wf ∧
      ((SC.splitInit init : SplitModel Md X V O).withNoTear grp pos untorn).pre (G.snocs t es) :=
  have h1 := hl.snocs_pre hw hc.1 hlive
  ⟨h1.1, h1.2, (noTear_snocs hl hw hc.2 hg hes hsrc).1⟩

end NoTear

/-! ## No tearing among joint sources -/

section NoTearJ

variable {γ : Type} [ModeClass Md] {grp : Md → Option γ} {pos : Md → Nat} {untorn : Md → Bool}

namespace Graph

variable {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}

theorem jsrc_snoc_next (hsrc : ∀ w, src = some w → G.mem w) :
    (G.snoc t l src).jsrc grp pos (G.next t) untorn =
      src.bind fun w => (G.lab w).bind fun lw => l.jacc grp pos w lw untorn := by
  unfold jsrc
  rw [rf_snoc_next, lab_snoc_next]
  cases src with
  | none => rfl
  | some w => simp [lab_snoc_ne (ne_next (hsrc w rfl))]

theorem jsrc_snoc_ne (hw : G.Wf) {e : Eid} (he : e ≠ G.next t) :
    (G.snoc t l src).jsrc grp pos e untorn = G.jsrc grp pos e untorn := by
  unfold jsrc
  rw [rf_snoc_ne he, lab_snoc_ne he]
  cases hr : G.rf e with
  | none => rfl
  | some w => simp [lab_snoc_ne (ne_next (mem_of_rf hw hr).2)]

end Graph

/-- **Every event of the access `a` whose joint source belongs to an untorn access reads from
`h`.** -/
def AccReads (grp : Md → Option γ) (pos : Md → Nat) (G : Graph Md X V O) (a h : γ × Nat × Int)
    (untorn : Md → Bool := ModeClass.untorn) : Prop :=
  ∀ r h', G.aacc grp pos r untorn = some a → G.jsrc grp pos r untorn = some h' → h' = h

/-- **An access whose first event comes at or after its thread's next event has no event of
`G`**, so it reads from any access. -/
theorem accReads_of_next {G : Graph Md X V O} {a : γ × Nat × Int}
    (ha : (G.len a.2.1 : Int) ≤ a.2.2) (h : γ × Nat × Int) : AccReads grp pos G a h untorn := by
  intro r h' hr _
  simp only [aacc, Lab.aacc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨l, hl, g, -, rfl⟩ := hr
  have := (mem_iff r).mp (mem_of_lab hl)
  dsimp only at ha
  omega

/-- **One more event keeps no tearing among joint sources** when, of the access `a` and with a
joint source in the untorn access `h`, every event of `a` before it with a joint source in an
untorn access reads from `h`. -/
theorem noTearJ_snoc {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}
    (hw : G.Wf) (hsrc : ∀ w, src = some w → G.mem w) (hT : G.NoTearJ grp pos untorn)
    (hnew : ∀ a h, l.aacc grp pos (G.next t) untorn = some a →
      (src.bind fun w => (G.lab w).bind fun lw => l.jacc grp pos w lw untorn) = some h →
        AccReads grp pos G a h untorn) :
    (G.snoc t l src).NoTearJ grp pos untorn := by
  intro r r' a h h' hr hr' hs hs'
  by_cases hrn : r = G.next t
  · subst hrn
    rw [aacc_snoc_next] at hr; rw [jsrc_snoc_next hsrc] at hs
    by_cases hrn' : r' = G.next t
    · subst hrn'; exact Option.some.inj (hs.symm.trans (by rwa [jsrc_snoc_next hsrc] at hs'))
    · rw [aacc_snoc_ne hrn'] at hr'; rw [jsrc_snoc_ne hw hrn'] at hs'
      exact (hnew a h hr hs r' h' hr' hs').symm
  · rw [aacc_snoc_ne hrn] at hr; rw [jsrc_snoc_ne hw hrn] at hs
    by_cases hrn' : r' = G.next t
    · subst hrn'
      rw [aacc_snoc_next] at hr'; rw [jsrc_snoc_next hsrc] at hs'
      exact hnew a h' hr' hs' r h hr hs
    · rw [aacc_snoc_ne hrn'] at hr'; rw [jsrc_snoc_ne hw hrn'] at hs'
      exact hT r r' a h h' hr hr' hs hs'

/-- **One more event keeps `AccReads`** when, of the access `a`, its joint source is in `h` or in no
untorn access. -/
theorem AccReads.snoc {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}
    {a h : γ × Nat × Int} (hw : G.Wf) (hsrc : ∀ w, src = some w → G.mem w)
    (hg : AccReads grp pos G a h untorn)
    (hl : l.aacc grp pos (G.next t) untorn = some a →
      ∀ h', (src.bind fun w => (G.lab w).bind fun lw => l.jacc grp pos w lw untorn) = some h' →
        h' = h) :
    AccReads grp pos (G.snoc t l src) a h untorn := by
  intro r h' hr hs
  by_cases hrn : r = G.next t
  · subst hrn
    rw [aacc_snoc_next] at hr; rw [jsrc_snoc_next hsrc] at hs
    exact hl hr h' hs
  · rw [aacc_snoc_ne hrn] at hr; rw [jsrc_snoc_ne hw hrn] at hs
    exact hg r h' hr hs

/-- **An access whose joint sources are one write access keeps no tearing among joint sources**:
the `k`-th new event, at the thread's next index plus `k`, belongs to the access `a` (or to no
untorn group), every source is an event of `G` whose joint access with the new label is `h` (or
none), and every event of `a` already in `G` reads from `h`; so does every event of `a` after the
extension. -/
theorem noTearJ_snocs {init : X → V} {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf) (hT : G.NoTearJ grp pos untorn)
    (hg : AccReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', ((G.lab w).bind fun lw => e.1.jacc grp pos w lw untorn) = some h' →
        h' = h) :
    (G.snocs t es).NoTearJ grp pos untorn ∧ AccReads grp pos (G.snocs t es) a h untorn := by
  induction hl with
  | nil => exact ⟨hT, hg⟩
  | @cons G l src es x hx _ ih =>
    have hs : ∀ w, src = some w → G.mem w := fun w hw' => mem_of_isW (hx.src_some w hw').2.1
    have hh : ∀ h',
        (src.bind fun w => (G.lab w).bind fun lw => l.jacc grp pos w lw untorn) = some h' →
          h' = h := by
      intro h' hb
      cases hsw : src with
      | none => rw [hsw] at hb; cases hb
      | some w => rw [hsw] at hb; exact (hsrc (l, src) (by simp) w hsw).2 h' hb
    have hl0 : ∀ a', l.aacc grp pos (G.next t) untorn = some a' → a' = a :=
      fun a' ha' => hes 0 (by simp) a' ha'
    refine ih (wf_snoc hw hx) (noTearJ_snoc hw hs hT fun a' h'' ha' hb => ?_)
      (hg.snoc hw hs fun ha' => hh) (fun k hk a' ha' => ?_) (fun e he w hew => ?_)
    · rw [hl0 a' ha', hh h'' hb]; exact hg
    · have e1 := hes (k + 1) (by simp; omega) a'
      simp only [List.getElem_cons_succ] at e1
      apply e1
      rw [len_snoc_self] at ha'
      rwa [show G.len t + (k + 1) = G.len t + 1 + k by omega]
    · obtain ⟨hm, hgr⟩ := hsrc e (by simp [he]) w hew
      exact ⟨mem_snoc.mpr (.inl hm), fun h' hw' => hgr h' (by rwa [lab_snoc_of_mem hm] at hw')⟩

/-- **SC with initial values and no tearing among joint sources is extensible by an access whose
joint sources are one write access** (`noTearJ_snocs`), appended to a thread no event joins. -/
theorem ExtList.snocs_pre_noTearJ {init : X → V} {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf)
    (hc : ((SC.splitInit init : SplitModel Md X V O).withNoTearJ grp pos untorn).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hg : AccReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', ((G.lab w).bind fun lw => e.1.jacc grp pos w lw untorn) = some h' →
        h' = h) :
    (G.snocs t es).Wf ∧
      ((SC.splitInit init : SplitModel Md X V O).withNoTearJ grp pos untorn).pre (G.snocs t es) :=
  have h1 := hl.snocs_pre hw hc.1 hlive
  ⟨h1.1, h1.2, (noTearJ_snocs hl hw hc.2 hg hes hsrc).1⟩

end NoTearJ

/-! ## No tearing in coherence -/

section NoTearC

namespace Graph

variable {G : Graph Md X V O} {t : Nat}

theorem rf_snocs_of_mem {e : Eid} (h : G.mem e) :
    ∀ es : List (Lab Md X V O × Option Eid), (G.snocs t es).rf e = G.rf e := by
  intro es
  induction es generalizing G with
  | nil => rfl
  | cons p es ih => rw [snocs_cons, ih (mem_snoc.mpr (.inl h)), rf_snoc_ne (ne_next h)]

/-- Coherence into an event of `G` in an extension is `G`'s. -/
theorem co_snocs_of_mem {a b : Eid} (hb : G.mem b) :
    ∀ es : List (Lab Md X V O × Option Eid), (G.snocs t es).co a b → G.co a b := by
  intro es
  induction es generalizing G with
  | nil => exact id
  | cons p es ih =>
    intro h
    rw [snocs_cons] at h
    exact (co_snoc (ih (mem_snoc.mpr (.inl hb)) h)).resolve_right (ne_next hb)

/-- **An event of an extension is an event of `G` or a new one**: the `k`-th new event is at the
thread's next index plus `k`. -/
theorem mem_snocs {e : Eid} :
    ∀ es : List (Lab Md X V O × Option Eid), (G.snocs t es).mem e →
      G.mem e ∨ ∃ k < es.length, e = ⟨t, G.len t + k⟩ := by
  intro es
  induction es generalizing G with
  | nil => exact .inl
  | cons p es ih =>
    intro h
    rw [snocs_cons] at h
    rcases ih h with h1 | ⟨k, hk, rfl⟩
    · rcases mem_snoc.mp h1 with h2 | rfl
      · exact .inl h2
      · exact .inr ⟨0, by simp, rfl⟩
    · refine .inr ⟨k + 1, by simp; omega, ?_⟩
      rw [len_snoc_self]
      congr 1
      omega

/-- **The `k`-th new event of an extension** carries the `k`-th label and source. -/
theorem lab_rf_snocs_new :
    ∀ (es : List (Lab Md X V O × Option Eid)) (k : Nat) (hk : k < es.length),
      (G.snocs t es).lab ⟨t, G.len t + k⟩ = some (es[k]'hk).1 ∧
      (G.snocs t es).rf ⟨t, G.len t + k⟩ = (es[k]'hk).2 := by
  intro es
  induction es generalizing G with
  | nil => intro k hk; simp at hk
  | cons p es ih =>
    obtain ⟨l, src⟩ := p
    intro k hk
    rw [snocs_cons]
    cases k with
    | zero =>
      have hm : (G.snoc t l src).mem (G.next t) := mem_snoc.mpr (.inr rfl)
      exact ⟨(lab_snocs_of_mem hm es).trans lab_snoc_next,
        (rf_snocs_of_mem hm es).trans rf_snoc_next⟩
    | succ k =>
      have h := ih (G := G.snoc t l src) k (by simp at hk; omega)
      rw [len_snoc_self, show G.len t + 1 + k = G.len t + (k + 1) by omega] at h
      simpa using h

end Graph

variable {γ : Type} [ModeClass Md] {grp : Md → Option γ} {pos : Md → Nat} {untorn : Md → Bool}

/-- **An access whose sources are coherence-maximal keeps no tearing in coherence**: the `k`-th
new event, at the thread's next index plus `k`, belongs to the access `a` among all modes (or to
none), an access whose first event comes at or after the thread's next event, so no event of `G`
is of it; and every source is an event of `G` with no write of `G` coherence-after it. The
readers' groups are not compared: a new byte reads the coherence-latest write, and no write of
`G` is coherence-after it. -/
theorem noTearC_snocs {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a : γ × Nat × Int}
    (hw : G.Wf) (hT : G.NoTearC grp pos untorn) (ha : (G.len a.2.1 : Int) ≤ a.2.2)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ (fun _ => true) = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w → G.mem w ∧ ∀ b, ¬ G.co w b) :
    (G.snocs t es).NoTearC grp pos untorn := by
  -- no event of `G` is of the access `a`
  have hfresh : ∀ e, G.mem e → G.aacc grp pos e (fun _ => true) ≠ some a := by
    intro e he hea
    simp only [aacc, Lab.aacc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hea
    obtain ⟨l, -, g, -, rfl⟩ := hea
    have := (mem_iff e).mp he
    dsimp only at ha
    omega
  have hold : ∀ {e} (u : Md → Bool), G.mem e →
      (G.snocs t es).aacc grp pos e u = G.aacc grp pos e u := fun u he => by
    simp only [aacc, lab_snocs_of_mem he]
  -- a new event is of the access `a`, reading from an event of `G` that is coherence-maximal
  have hnew : ∀ {e}, (G.snocs t es).mem e → ¬ G.mem e →
      (∀ a', (G.snocs t es).aacc grp pos e (fun _ => true) = some a' → a' = a) ∧
      ∀ s, (G.snocs t es).rf e = some s → G.mem s ∧ ∀ b, ¬ G.co s b := by
    intro e he hne
    rcases mem_snocs es he with h | ⟨k, hk, rfl⟩
    · exact absurd h hne
    obtain ⟨hl, hr⟩ := lab_rf_snocs_new es k hk
    refine ⟨fun a' h => hes k hk a' ?_, fun s hs => hsrc _ (List.getElem_mem hk) s (hr ▸ hs)⟩
    simpa only [aacc, hl, Option.bind_some] using h
  -- every source is an event of `G`
  have hsrcG : ∀ {r s}, (G.snocs t es).mem r → (G.snocs t es).rf r = some s → G.mem s := by
    intro r s hr hs
    by_cases hrG : G.mem r
    · rw [rf_snocs_of_mem hrG] at hs
      exact mem_of_isW (hw.rf_dom r s hs).2.1
    · exact ((hnew hr hrG).2 s hs).1
  have hmem : ∀ {e u a'}, (G.snocs t es).aacc grp pos e u = some a' → (G.snocs t es).mem e := by
    intro e u a' h
    simp only [aacc, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, -⟩ := h
    exact mem_of_lab hl
  intro r r' A s s' w hr hr' hs hs' hW hl hww hsome hco
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  have hrm := hmem hr
  have hrm' := hmem hr'
  have hsG := hsrcG hrm hs
  have hsG' := hsrcG hrm' hs'
  have hbG : G.aacc grp pos s' (fun _ => true) = some b := (hold _ hsG').symm.trans hb
  have hba : b ≠ a := fun h => hfresh s' hsG' (h ▸ hbG)
  -- the write is an event of `G`
  have hwm : (G.snocs t es).mem w := mem_of_isW hW
  have hwG : G.mem w := Classical.byContradiction fun hwG =>
    hba ((hnew hwm hwG).1 b (hww.trans hb))
  have hcoG : G.co s w := co_snocs_of_mem hwG es hco
  by_cases hrG : G.mem r
  · by_cases hrG' : G.mem r'
    · refine hT r r' A s s' w ((hold _ hrG).symm.trans hr) ((hold _ hrG').symm.trans hr')
        ((rf_snocs_of_mem hrG es).symm.trans hs) ((rf_snocs_of_mem hrG' es).symm.trans hs')
        ?_ ?_ ?_ (by rw [hbG]; rfl) hcoG
      · obtain ⟨l, hlw, hWl⟩ := hW
        exact ⟨l, (lab_snocs_of_mem hwG es).symm.trans hlw, hWl⟩
      · obtain ⟨x, hx, hx'⟩ := hl
        refine ⟨x, ?_, ?_⟩
        · simpa only [loc?, lab_snocs_of_mem hwG] using hx
        · simpa only [loc?, lab_snocs_of_mem hrG] using hx'
      · rw [hbG, ← hold _ hwG]; exact hww.trans hb
    · -- `r'` is new, so the access is `a`, which no event of `G` is of
      have hA : A = a := (hnew hrm' hrG').1 A (aacc_any_of_aacc hr')
      subst hA
      exact hfresh r hrG ((hold _ hrG).symm.trans (aacc_any_of_aacc hr))
  · -- `r` is new: its source is coherence-maximal in `G`
    exact ((hnew hrm hrG).2 s hs).2 w hcoG

end NoTearC

end FVM.Concurrency
