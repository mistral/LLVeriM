import FVM.Libraries.Concurrency.Model.Cat

/-!
# Whole accesses in a model's order

An access that covers several locations logs one event per location, and its events form an
access group, which the language names through their modes (`grp : Md → Option γ`, an argument,
as for no tearing; docs: graphs and models, "Whole accesses in a model's order"). A model judges
these events one by one: its global order may put another access's event between two events of one
access, and then a read takes part of a write and misses the rest. An instruction set's access is
single-copy atomic, so the model must order whole accesses.

**The lift.** Two events belong to one access (`RE.sameAccess grp`) when they are in one thread and
their modes name one group. The lift of a relation `r` over accesses (`RE.liftAccess grp r`) is
`(r ∩ otherAccess) ; sameAccess?`: an edge of `r` between two accesses, extended to every event of
the target access, and no edge inside an access. A model lifts the relation of its main axiom and
keeps its coherence axiom per location. The lift is an expression of the cat fragment, so a lifted
model is prefix-closed with no further proof (`Cat.prefixClosed`) and the litmus checker decides it.

**What the lift gives.**
* Its acyclicity is the acyclicity of `r` on the graph whose nodes are accesses: no cycle of `r`
  edges between accesses, whatever events the edges enter and leave by (`acyclic_liftAccess_iff`).
* With no groups it is `r`, on a well-formed graph (`den_liftAccess_of_none`), so a model lifted
  with no groups is the model.
* Finer groups accept every graph that coarser ones accept when `r` relates no two events of one
  coarser access (`liftAccess_sub`): giving a misaligned access one group per piece is sound for
  the accesses whose pieces the model leaves unordered.
* **Single-copy atomicity** (`Graph.Wf.sees_of_liftAccess`), when `r` holds external reads-from and
  from-reads: a read access that reads a location from another thread's write access sees that
  access's write, or a later one, at each other location it reads where that access writes. Two
  write accesses of other threads that a read access reads from, each with a write at the
  location the read takes from the other, are one access when `r` holds coherence too
  (`Graph.Wf.untorn_of_liftAccess`): no tearing between such accesses.

**The lift and no tearing.** No tearing (`Graph.NoTear`, `Graph.NoTearJ`, `Graph.NoTearC`,
`Model.NoTear`) is a check beside a per-location model that reads labels, reads-from and its
sources' accesses or coherence. It cannot
be exact for an instruction set: a read that takes a write's low half and misses the high half that
the same thread wrote before it, behind a write-write fence, is torn only through program order and
the fence, and the same reads-from and coherence without the fence are allowed (the tests of
`Memory.WeakModels`, mixed sizes). The four serve different languages:
* the lift, in the model, for instruction sets, whose accesses are single-copy atomic and whose
  mixed-size outcomes the architecture defines;
* `NoTear` for a language whose untorn accesses to overlapping memory all have one extent, beside a
  per-location model judged in order: it joins the step-checked part of a split model;
* `NoTearJ` for a language whose untorn accesses of different extents do not act atomically
  together (their modes are apart): a read among them gets the language's own value;
* `NoTearC` for a language whose untorn read takes no location from a write that is
  coherence-before, there, the write access it reads another location from, whatever its sources
  (plain writes, writes of another extent, the initial write): it compares the sources by
  coherence rather than by group, and reading the coherence-latest write at every location meets
  it.

**Credits.** The lift is the composition that herdtools7's `aarch64.cat` applies to its observed
order, `obs ; sca-class?`, with `sca-class` relating the events of one single-copy-atomic access;
single-copy atomicity of mixed-size accesses is studied by S. Flur et al., "Mixed-size Concurrency:
ARM, POWER, C/C++11, and SC", POPL 2017 (docs: credits, "Graphs and models"). Arm's `aarch64.cat`
is Copyright (C) 2016-present, Arm Ltd., under the BSD-3-Clause licence
(`fvm/LICENSES/herdtools7-aarch64-BSD-3-Clause.txt`).
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O γ : Type}

/-- **The access group of a label**: the group its mode names (`grp`, the language's); none for a
label without a mode, or whose mode names none. -/
def Lab.group (grp : Md → Option γ) (l : Lab Md X V O) : Option γ := l.mode?.bind grp

theorem Lab.group_mapMd {Md' : Type} (f : Md → Md') (grp : Md' → Option γ) (l : Lab Md X V O) :
    (l.mapMd f).group grp = l.group (grp ∘ f) := by
  cases l <;> rfl

namespace RE

variable {G : Graph Md X V O}

/-- **Expressions relate events** of a well-formed graph. -/
theorem mem_of_den (hG : G.Wf) :
    ∀ (e : RE Md X V O) {a b : Eid}, e.den G a b → G.mem a ∧ G.mem b
  | .stat _, _, _, ⟨_, _, ha, hb, _⟩ => ⟨mem_of_lab ha, mem_of_lab hb⟩
  | .rf, _, _, h => (mem_of_rf hG h).symm
  | .co, a, b, h => ⟨mem_of_has (hG.co_dom a b h).1, mem_of_has (hG.co_dom a b h).2.1⟩
  | .fr, _, b, ⟨_, w0, h1, h2⟩ => ⟨(mem_of_rf hG h1).1, mem_of_has (hG.co_dom w0 b h2).2.1⟩
  | .frNone, _, _, ⟨_, _, hr, hw, _⟩ => ⟨mem_of_has hr, mem_of_has hw⟩
  | .union x y, _, _, h => h.elim (mem_of_den hG x) (mem_of_den hG y)
  | .inter x _, _, _, h => mem_of_den hG x h.1
  | .seq x y, _, _, ⟨_, h1, h2⟩ => ⟨(mem_of_den hG x h1).1, (mem_of_den hG y h2).2⟩
  | .plus x, _, _, h => by
    induction h with
    | single h1 => exact mem_of_den hG x h1
    | tail _ h2 ih => exact ⟨ih.1, (mem_of_den hG x h2).2⟩
  | .inv x, _, _, h => (mem_of_den hG x h).symm

variable [DecidableEq γ] (grp : Md → Option γ)

/-- two events belong to one access: one thread, and modes that name one group -/
def sameAccessB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  decide (a.tid = b.tid ∧ (la.group grp).isSome ∧ la.group grp = lb.group grp)

/-- **One access**: the pairs of events of one thread whose modes name one group (`grp`). The
lift tells accesses by thread and group only, so the language gives distinct accesses of a thread
distinct groups; groups may repeat across threads. No tearing asks less: its access
(`Lab.aacc`) also reads the access's first event. -/
def sameAccess : RE Md X V O := stat (sameAccessB grp)

/-- the pairs of events of different accesses -/
def otherAccess : RE Md X V O := stat fun a la b lb => !sameAccessB grp a la b lb

/-- **`r` lifted over accesses**: `(r ∩ otherAccess) ; sameAccess?`. An edge of `r` into one event
of an access reaches every event of it, and the edges inside an access are dropped, so the lift is
acyclic exactly when `r` is acyclic between accesses (`acyclic_liftAccess_iff`). -/
def liftAccess (r : RE Md X V O) : RE Md X V O :=
  seq (inter r (otherAccess grp)) (opt (sameAccess grp))

variable {grp}

theorem sameAccessB_iff {a b : Eid} {la lb : Lab Md X V O} :
    sameAccessB grp a la b lb = true ↔
      a.tid = b.tid ∧ ∃ g, la.group grp = some g ∧ lb.group grp = some g := by
  unfold sameAccessB
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨ht, hs, he⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨ht, g, hg, he.symm.trans hg⟩
  · rintro ⟨ht, g, hg, hg'⟩
    exact ⟨ht, by simp [hg], hg.trans hg'.symm⟩

theorem den_sameAccess {a b : Eid} : (sameAccess grp : RE Md X V O).den G a b ↔
    ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ a.tid = b.tid ∧
      ∃ g, la.group grp = some g ∧ lb.group grp = some g := by
  simp only [sameAccess, den, sameAccessB_iff]

theorem tid_of_sameAccess {a b : Eid} (h : (sameAccess grp : RE Md X V O).den G a b) :
    a.tid = b.tid := by
  obtain ⟨-, -, -, -, ht, -⟩ := den_sameAccess.mp h
  exact ht

theorem sameAccess_symm {a b : Eid} (h : (sameAccess grp : RE Md X V O).den G a b) :
    (sameAccess grp : RE Md X V O).den G b a := by
  obtain ⟨la, lb, ha, hb, ht, g, hg, hg'⟩ := den_sameAccess.mp h
  exact den_sameAccess.mpr ⟨lb, la, hb, ha, ht.symm, g, hg', hg⟩

theorem sameAccess_trans {a b c : Eid} (h1 : (sameAccess grp : RE Md X V O).den G a b)
    (h2 : (sameAccess grp : RE Md X V O).den G b c) :
    (sameAccess grp : RE Md X V O).den G a c := by
  obtain ⟨la, lb, ha, hb, ht, g, hg, hg'⟩ := den_sameAccess.mp h1
  obtain ⟨lb', lc, hb', hc, ht', g', hg'', hg'''⟩ := den_sameAccess.mp h2
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  obtain rfl := Option.some.inj (hg'.symm.trans hg'')
  exact den_sameAccess.mpr ⟨la, lc, ha, hc, ht.trans ht', g, hg, hg'''⟩

/-- `sameAccess?`: one event, or two events of one access. -/
theorem den_optSame {a b : Eid} : (opt (sameAccess grp) : RE Md X V O).den G a b ↔
    (a = b ∧ G.mem a) ∨ (sameAccess grp : RE Md X V O).den G a b := by
  simp only [opt, den, Rel.union]
  rw [den_id]

theorem tid_of_optSame {a b : Eid} (h : (opt (sameAccess grp) : RE Md X V O).den G a b) :
    a.tid = b.tid := by
  rcases den_optSame.mp h with ⟨rfl, -⟩ | h
  · rfl
  · exact tid_of_sameAccess h

theorem optSame_symm {a b : Eid} (h : (opt (sameAccess grp) : RE Md X V O).den G a b) :
    (opt (sameAccess grp) : RE Md X V O).den G b a := by
  rcases den_optSame.mp h with ⟨rfl, ha⟩ | h
  · exact den_optSame.mpr (.inl ⟨rfl, ha⟩)
  · exact den_optSame.mpr (.inr (sameAccess_symm h))

theorem optSame_trans {a b c : Eid} (h1 : (opt (sameAccess grp) : RE Md X V O).den G a b)
    (h2 : (opt (sameAccess grp) : RE Md X V O).den G b c) :
    (opt (sameAccess grp) : RE Md X V O).den G a c := by
  rcases den_optSame.mp h1 with ⟨rfl, -⟩ | h1
  · exact h2
  · rcases den_optSame.mp h2 with ⟨rfl, -⟩ | h2
    · exact den_optSame.mpr (.inr h1)
    · exact den_optSame.mpr (.inr (sameAccess_trans h1 h2))

theorem den_otherAccess {a b : Eid} : (otherAccess grp : RE Md X V O).den G a b ↔
    G.mem a ∧ G.mem b ∧ ¬ (sameAccess grp : RE Md X V O).den G a b := by
  constructor
  · rintro ⟨la, lb, ha, hb, h⟩
    refine ⟨mem_of_lab ha, mem_of_lab hb, fun hs => ?_⟩
    obtain ⟨la', lb', ha', hb', hs⟩ := hs
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    simp [hs] at h
  · rintro ⟨ha, hb, hn⟩
    obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨la, lb, hla, hlb, ?_⟩
    cases h : sameAccessB grp a la b lb
    · simp [h]
    · exact absurd ⟨la, lb, hla, hlb, h⟩ hn

/-- Events of different threads are of different accesses. -/
theorem otherAccess_of_tid {a b : Eid} (ha : G.mem a) (hb : G.mem b) (ht : a.tid ≠ b.tid) :
    (otherAccess grp : RE Md X V O).den G a b :=
  den_otherAccess.mpr ⟨ha, hb, fun h => ht (tid_of_sameAccess h)⟩

/-- An edge of the lift: an edge of `r` into another access, then an event of that access. -/
theorem den_liftAccess {r : RE Md X V O} {a b : Eid} : (liftAccess grp r).den G a b ↔
    ∃ c, r.den G a c ∧ (otherAccess grp).den G a c ∧ (opt (sameAccess grp)).den G c b :=
  ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨c, h1, h2, h3⟩, fun ⟨c, h1, h2, h3⟩ => ⟨c, ⟨h1, h2⟩, h3⟩⟩

/-- An edge of `r` between two accesses is an edge of the lift. -/
theorem liftAccess_of {r : RE Md X V O} {a b : Eid} (h : r.den G a b)
    (ho : (otherAccess grp).den G a b) : (liftAccess grp r).den G a b :=
  den_liftAccess.mpr ⟨b, h, ho, den_optSame.mpr (.inl ⟨rfl, (den_otherAccess.mp ho).2.1⟩)⟩

/-- An edge of the lift, then a step inside an access, is an edge of the lift. -/
theorem liftAccess_optSame {r : RE Md X V O} {a b c : Eid} (h : (liftAccess grp r).den G a b)
    (hs : (opt (sameAccess grp)).den G b c) : (liftAccess grp r).den G a c := by
  obtain ⟨d, hr, ho, hd⟩ := den_liftAccess.mp h
  exact den_liftAccess.mpr ⟨d, hr, ho, optSame_trans hd hs⟩

theorem transGen_liftAccess_optSame {r : RE Md X V O} {a b c : Eid}
    (h : Relation.TransGen ((liftAccess grp r).den G) a b)
    (hs : (opt (sameAccess grp)).den G b c) : Relation.TransGen ((liftAccess grp r).den G) a c := by
  cases h with
  | single h => exact .single (liftAccess_optSame h hs)
  | tail h h' => exact .tail h (liftAccess_optSame h' hs)

/-- **The lift is acyclic exactly when `r` is acyclic between accesses**: on the relation
`sameAccess? ; liftAccess`, which relates an event to an event of another access when an edge of
`r` goes from the first's access to the second's, a cycle is a cycle of accesses. -/
theorem acyclic_liftAccess_iff {r : RE Md X V O} :
    Acyclic ((liftAccess grp r).den G) ↔
      Acyclic ((seq (opt (sameAccess grp)) (liftAccess grp r)).den G) := by
  constructor
  · intro h a ha
    have key : ∀ b, Relation.TransGen ((seq (opt (sameAccess grp)) (liftAccess grp r)).den G) a b →
        ∃ a', (opt (sameAccess grp)).den G a a' ∧
          Relation.TransGen ((liftAccess grp r).den G) a' b := by
      intro b hab
      induction hab with
      | single hab =>
        obtain ⟨a', hs, hl⟩ := hab
        exact ⟨a', hs, .single hl⟩
      | tail _ hbc ih =>
        obtain ⟨a', hs, hp⟩ := ih
        obtain ⟨b', hs', hl⟩ := hbc
        exact ⟨a', hs, .tail (transGen_liftAccess_optSame hp hs') hl⟩
    obtain ⟨a', hs, hp⟩ := key a ha
    exact h a' (transGen_liftAccess_optSame hp hs)
  · intro h a ha
    refine h a (transGen_mono (fun x y hxy => ⟨x, ?_, hxy⟩) ha)
    obtain ⟨c, -, ho, -⟩ := den_liftAccess.mp hxy
    exact den_optSame.mpr (.inl ⟨rfl, (den_otherAccess.mp ho).1⟩)

/-- **Coarser groups, a larger lift**: when every access of `grp` lies within an access of
`grp'`, and `r` relates no two events of one access of `grp'`, the lift over `grp` is inside the
lift over `grp'`, so its acyclicity follows. -/
theorem liftAccess_sub {γ' : Type} [DecidableEq γ'] {grp' : Md → Option γ'} {r : RE Md X V O}
    (hs : Rel.Sub ((sameAccess grp).den G) ((sameAccess grp').den G))
    (hr : ∀ a b, r.den G a b → ¬ (sameAccess grp').den G a b) :
    Rel.Sub ((liftAccess grp r).den G) ((liftAccess grp' r).den G) := by
  intro a b h
  obtain ⟨c, hrc, ho, hcb⟩ := den_liftAccess.mp h
  obtain ⟨ha, hc, -⟩ := den_otherAccess.mp ho
  refine den_liftAccess.mpr ⟨c, hrc, den_otherAccess.mpr ⟨ha, hc, hr a c hrc⟩, ?_⟩
  rcases den_optSame.mp hcb with h | h
  · exact den_optSame.mpr (.inl h)
  · exact den_optSame.mpr (.inr (hs _ _ h))

theorem not_sameAccess_of_none (h : ∀ m, grp m = none) {a b : Eid} :
    ¬ (sameAccess grp : RE Md X V O).den G a b := by
  intro hs
  obtain ⟨la, -, -, -, -, g, hg, -⟩ := den_sameAccess.mp hs
  unfold Lab.group at hg
  cases hm : la.mode? <;> simp [hm, h] at hg

/-- **With no groups, the lift is `r`**, on a well-formed graph: no two events share an access, so
the lift drops no edge and adds none. -/
theorem den_liftAccess_of_none (hG : G.Wf) (h : ∀ m, grp m = none) (r : RE Md X V O) :
    (liftAccess grp r).den G = r.den G := by
  funext a b
  apply propext
  constructor
  · intro hl
    obtain ⟨c, hr, -, hcb⟩ := den_liftAccess.mp hl
    rcases den_optSame.mp hcb with ⟨rfl, -⟩ | hs
    · exact hr
    · exact absurd hs (not_sameAccess_of_none h)
  · intro hr
    have ⟨ha, hb⟩ := mem_of_den hG r hr
    exact liftAccess_of hr (den_otherAccess.mpr ⟨ha, hb, not_sameAccess_of_none h⟩)

/-- **The lift reads modes through `grp` only**: pulled back along a map of modes, it is the lift of
the pulled-back relation over the composed groups. -/
theorem comap_liftAccess {Md' : Type} (f : Md → Md') (grp : Md' → Option γ) (r : RE Md' X V O) :
    (liftAccess grp r).comap f = liftAccess (grp ∘ f) (r.comap f) := by
  simp only [liftAccess, sameAccess, otherAccess, sameAccessB, opt, RE.id, comap,
    Lab.group_mapMd]
  rfl

end RE

open RE

variable [DecidableEq γ] {grp : Md → Option γ} {G : Graph Md X V O}

/-- **Single-copy atomicity**: under an acyclic lift of a relation that holds external reads-from
and from-reads, a read access that reads a location from a write access of another thread sees
that access's write, or a later one, at each other location it reads where that access writes. The
read `y` of the access reads `w'`, `w` is the write access's event at the location of the access's
read `x`; were `x` from-reads-before `w`, the lift would go from the read access to the write access
by `x`, and back by `y`. -/
theorem Graph.Wf.sees_of_liftAccess (hG : G.Wf) {r : RE Md X V O}
    (hac : Acyclic ((liftAccess grp r).den G)) (hrf : Rel.Sub (rfe.den G) (r.den G))
    (hfr : Rel.Sub (frAll.den G) (r.den G)) {x y w' w : Eid}
    (hxy : (opt (sameAccess grp)).den G x y) (hy : G.rf y = some w') (ht : w'.tid ≠ y.tid)
    (hww : (opt (sameAccess grp)).den G w' w) (hx : G.isR x) (hw : G.isW w)
    (hl : G.sameLoc x w) : G.Sees x w := by
  have hne : x.tid ≠ w.tid := fun h =>
    ht ((tid_of_optSame hww).trans (h.symm.trans (tid_of_optSame hxy)))
  have hxw : x ≠ w := fun h => hne (h ▸ rfl)
  suffices hfa : ¬ (frAll : RE Md X V O).den G x w from
    hG.sees_of_not_fr hx hw hl hxw (fun hf => hfa (.inl hf)) (fun hf => hfa (.inr hf))
  intro hfa
  have ⟨hmy, hmw'⟩ := mem_of_rf hG hy
  have hext : (ext : RE Md X V O).den G w' y := by
    obtain ⟨lw, hlw⟩ := Option.isSome_iff_exists.mp hmw'
    obtain ⟨ly, hly⟩ := Option.isSome_iff_exists.mp hmy
    exact ⟨lw, ly, hlw, hly, decide_eq_true ht⟩
  have e1 : (liftAccess grp r).den G x w' := den_liftAccess.mpr
    ⟨w, hfr _ _ hfa, otherAccess_of_tid (mem_of_has hx) (mem_of_has hw) hne, optSame_symm hww⟩
  have e2 : (liftAccess grp r).den G w' x := den_liftAccess.mpr
    ⟨y, hrf _ _ ⟨hy, hext⟩, otherAccess_of_tid hmw' hmy ht, optSame_symm hxy⟩
  exact hac x (.tail (.single e1) e2)

/-- **No tearing between write accesses that cover the read**: under an acyclic lift of a relation
that holds external reads-from, from-reads and coherence, a read access whose reads `x` and `y` read
from write accesses of other threads, each with a write at the other read's location, reads from
one write access. Each read sees the other access's write at its location (single-copy atomicity,
`Graph.Wf.sees_of_liftAccess`), so two distinct accesses would be coherence-before each other. -/
theorem Graph.Wf.untorn_of_liftAccess (hG : G.Wf) {r : RE Md X V O}
    (hac : Acyclic ((liftAccess grp r).den G)) (hrf : Rel.Sub (rfe.den G) (r.den G))
    (hfr : Rel.Sub (frAll.den G) (r.den G)) (hco : Rel.Sub ((RE.co : RE Md X V O).den G) (r.den G))
    {x y w₁ w₂ w₁' w₂' : Eid} (hxy : (opt (sameAccess grp)).den G x y)
    (hx : G.rf x = some w₁) (hy : G.rf y = some w₂) (ht₁ : w₁.tid ≠ x.tid)
    (ht₂ : w₂.tid ≠ y.tid) (h₁ : (opt (sameAccess grp)).den G w₁ w₁')
    (h₂ : (opt (sameAccess grp)).den G w₂ w₂') (hw₁ : G.isW w₁') (hw₂ : G.isW w₂')
    (hl₁ : G.sameLoc y w₁') (hl₂ : G.sameLoc x w₂') :
    (opt (sameAccess grp)).den G w₁ w₂ := by
  -- each read sees the other access's write at its location
  obtain ⟨u, hu, hu'⟩ :=
    hG.sees_of_liftAccess hac hrf hfr hxy hy ht₂ h₂ (hG.rf_dom x w₁ hx).1 hw₂ hl₂
  obtain ⟨v, hv, hv'⟩ :=
    hG.sees_of_liftAccess hac hrf hfr (optSame_symm hxy) hx ht₁ h₁ (hG.rf_dom y w₂ hy).1 hw₁ hl₁
  rw [hx] at hu; obtain rfl := Option.some.inj hu
  rw [hy] at hv; obtain rfl := Option.some.inj hv
  refine Classical.byContradiction fun hn => ?_
  have hn' : ∀ a b, (opt (sameAccess grp)).den G w₁ a → (opt (sameAccess grp)).den G w₂ b →
      ¬ (sameAccess grp).den G a b := fun a b ha hb hab =>
    hn (optSame_trans ha (optSame_trans (den_optSame.mpr (.inr hab)) (optSame_symm hb)))
  rcases hu' with rfl | hu'
  · exact hn (optSame_symm h₂)
  rcases hv' with rfl | hv'
  · exact hn h₁
  have hm₁ := mem_of_has hw₁
  have hm₂ := mem_of_has hw₂
  have hmw₁ := (mem_of_rf hG hx).2
  have hmw₂ := (mem_of_rf hG hy).2
  -- `w₂'` is coherence-before `w₁`, and `w₁'` before `w₂`: a cycle between the two accesses
  have e1 : (liftAccess grp r).den G w₂' w₁' := den_liftAccess.mpr
    ⟨w₁, hco _ _ hu', den_otherAccess.mpr ⟨hm₂, hmw₁, fun h =>
      hn' w₁ w₂' (den_optSame.mpr (.inl ⟨rfl, hmw₁⟩)) h₂ (sameAccess_symm h)⟩, h₁⟩
  have e2 : (liftAccess grp r).den G w₁' w₂' := den_liftAccess.mpr
    ⟨w₂, hco _ _ hv', den_otherAccess.mpr ⟨hm₁, hmw₂, fun h =>
      hn' w₁' w₂ h₁ (den_optSame.mpr (.inl ⟨rfl, hmw₂⟩)) h⟩, h₂⟩
  exact hac w₂' (.tail (.single e1) e2)

end FVM.Concurrency
