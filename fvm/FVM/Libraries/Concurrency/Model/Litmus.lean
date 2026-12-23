import FVM.Libraries.Concurrency.Model.Check

/-!
# Litmus outcomes, decided

Whether a model allows an outcome of a small concurrent program, a litmus test, decided by
evaluation with `Model.Check` (docs: graphs and models, "FVM.Libraries.Concurrency.Model.Check").
The outcome is given by the program's threads, whose labels fix the values read, and by the
coherence pairs that its final values require.

* **Outcomes.** `Allowed src c thr coReq`: some well-formed graph with the threads `thr` and the
  coherence pairs `coReq` is consistent under the model `c`, with the rule `src` for sourceless
  reads.
* **The verdict.** `verdict thr src c coReq` lists the reads-from choices whose sources write the
  values read and every orientation of coherence between writes to one location (`rfChoices`,
  `coChoices`), and judges each choice on `evS` (`judge`, `judge_eq`). `some true` proves the
  outcome allowed (`allowed_of_verdict`); `some false` proves it forbidden
  (`not_allowed_of_verdict`), since every well-formed graph with values along reads-from that the
  rule for sourceless reads accepts is one of the choices (`complete`). A choice whose closure
  check fails leaves the verdict undecided, `none`.

The verdict, the outcomes and their two theorems are in the namespace `FVM.Concurrency.Check`; the
enumeration of the choices and the judgement of each are in `FVM.Concurrency.Check.Litmus`, apart
from the names that opening `FVM.Concurrency.Check` brings into scope.
-/

namespace FVM.Concurrency.Check

open Graph

variable {Md X V O : Type}

namespace Litmus

/-! ## Every well-formed graph with given threads is one of finitely many -/

/-- every choice of one option per element -/
def choose {α β : Type} : List α → (α → List β) → List (List β)
  | [], _ => [[]]
  | a :: l, f => (f a).flatMap fun b => (choose l f).map (b :: ·)

/-- A choice of one option per element is listed by `choose`. -/
theorem mem_choose {α β : Type} (opts : α → List β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, g a ∈ opts a) → l.map g ∈ choose l opts
  | [], _ => by simp [choose]
  | a :: l, h => by
    simp only [choose, List.map_cons, List.mem_flatMap, List.mem_map]
    exact ⟨g a, h a List.mem_cons_self, l.map g,
      mem_choose opts g l (fun b hb => h b (List.mem_cons_of_mem _ hb)), rfl⟩

/-- the pairs of elements, the first before the second -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairsOf l

/-- Two distinct elements of a list are a pair of `pairsOf`, in one order or the other. -/
theorem pairsOf_mem {α : Type} {x y : α} :
    ∀ {l : List α}, x ∈ l → y ∈ l → x ≠ y → (x, y) ∈ pairsOf l ∨ (y, x) ∈ pairsOf l
  | [], hx, _, _ => by cases hx
  | a :: l, hx, hy, hne => by
    simp only [pairsOf, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact .inl (.inl ⟨y, hy', rfl⟩)
    · exact .inr (.inl ⟨x, hx', rfl⟩)
    · rcases pairsOf_mem hx' hy' hne with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-- Graphs with the same threads have the same labels. -/
theorem lab_of_thr {G H : Graph Md X V O} (h : G.thr = H.thr) : G.lab = H.lab := by
  funext e; unfold Graph.lab; rw [h]

/-- Graphs with the same threads have the same events. -/
theorem events_of_thr {G H : Graph Md X V O} (h : G.thr = H.thr) : G.events = H.events := by
  unfold Graph.events Graph.len; rw [h]

section Choices
variable [DecidableEq X] [DecidableEq V] (thr : List (List (Lab Md X V O)))

/-- the graph of the threads alone: its labels and events are those of every graph with them -/
abbrev bare : Graph Md X V O := mkG thr [] []

/-- the value `r` reads is the value `w` writes -/
def valEqB (r w : Eid) : Bool :=
  decide (((bare thr).lab r).bind Lab.rval? = ((bare thr).lab w).bind Lab.wval?)

/-- the reads -/
def readsOf : List Eid := (bare thr).events.filter (isRB (bare thr))

/-- the sources a read may have: none (under `anyValue` only), or a write to its location of the
value it reads -/
def rfOpts (src : Sourceless) (r : Eid) : List (Option (Eid × Eid)) :=
  (match src with | .anyValue => [none] | .forbidden => []) ++
    ((bare thr).events.filter fun w =>
      isWB (bare thr) w && sameLocB (bare thr) r w && valEqB thr r w).map fun w => some (r, w)

/-- the reads-from choices -/
def rfChoices (src : Sourceless) : List (List (Eid × Eid)) :=
  (choose (readsOf thr) (rfOpts thr src)).map (List.filterMap id)

/-- the pairs of distinct writes to one location -/
def wpairs : List (Eid × Eid) :=
  (pairsOf (bare thr).events).filter fun p =>
    isWB (bare thr) p.1 && isWB (bare thr) p.2 && sameLocB (bare thr) p.1 p.2 && p.1 != p.2

/-- the coherence choices: an orientation of every pair -/
def coChoices : List (List (Eid × Eid)) := choose (wpairs thr) fun p => [p, (p.2, p.1)]

/-- **Completeness of the choices**: a well-formed graph with the threads `thr` and values along
reads-from is `mkG thr rfL coL` for a listed choice. -/
theorem complete (G : Graph Md X V O) (hthr : G.thr = thr) (hG : G.Wf) (hv : G.ValOk)
    {src : Sourceless} (hs : src.ok G) :
    ∃ rfL ∈ rfChoices thr src, ∃ coL ∈ coChoices thr, G = mkG thr rfL coL := by
  have hl : G.lab = (bare thr).lab := lab_of_thr hthr
  have hev : G.events = (bare thr).events := events_of_thr hthr
  have hR : ∀ e, isRB (bare thr) e = isRB G e := fun e => by simp only [isRB, hl]
  have hW : ∀ e, isWB (bare thr) e = isWB G e := fun e => by simp only [isWB, hl]
  have hL : ∀ a b, sameLocB (bare thr) a b = sameLocB G a b := fun a b => by
    unfold sameLocB Graph.loc?; rw [hl]
  have hmem : ∀ {e}, G.mem e → e ∈ (bare thr).events := fun h => hev ▸ (mem_events _).mpr h
  -- reads-from
  let g : Eid → Option (Eid × Eid) := fun r => (G.rf r).map (r, ·)
  have hrfL : ((readsOf thr).map g).filterMap id ∈ rfChoices thr src := by
    refine List.mem_map.mpr ⟨_, mem_choose _ g _ fun r hr => ?_, rfl⟩
    cases hrw : G.rf r with
    | none =>
      cases src with
      | anyValue => simp [g, hrw, rfOpts]
      | forbidden =>
        have hR : G.isR r := by
          rw [← isRB_iff, ← hR]; exact (List.mem_filter.mp hr).2
        have := hs r hR
        rw [hrw] at this; cases this
    | some w =>
      have ⟨h1, h2, h3⟩ := hG.rf_dom r w hrw
      have hval := hv r w hrw
      simp only [g, hrw, Option.map_some, rfOpts, List.mem_append, List.mem_map, List.mem_filter,
        Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      refine .inr ?_
      refine ⟨w, ⟨hmem (mem_of_has h2), ⟨by rw [hW]; exact isWB_iff.mpr h2,
        by rw [hL]; exact sameLocB_iff.mpr h3⟩, ?_⟩, rfl⟩
      simp only [valEqB, ← hl, hval, decide_true]
  have hrf : G.rf = rfOf (((readsOf thr).map g).filterMap id) := by
    funext r
    show G.rf r = rfOf (((readsOf thr).map fun x => (G.rf x).map (x, ·)).filterMap id) r
    rw [rfOf_filterMap G.rf r (readsOf thr)]
    split
    · rfl
    · rename_i hr
      cases hrw : G.rf r with
      | none => rfl
      | some w =>
        refine absurd (List.mem_filter.mpr ⟨hmem (mem_of_rf hG hrw).1, ?_⟩) hr
        rw [hR]; exact isRB_iff.mpr (hG.rf_dom r w hrw).1
  -- coherence
  classical
  let f : Eid × Eid → Eid × Eid := fun p => if G.co p.1 p.2 then p else (p.2, p.1)
  have hcoL : (wpairs thr).map f ∈ coChoices thr :=
    mem_choose _ f _ fun p _ => by by_cases h : G.co p.1 p.2 <;> simp [f, h]
  have hwp : ∀ {a b}, (a, b) ∈ wpairs thr ↔ (a, b) ∈ pairsOf (bare thr).events ∧
      G.isW a ∧ G.isW b ∧ G.sameLoc a b ∧ a ≠ b := by
    intro a b
    simp only [wpairs, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, hW, hL, isWB_iff,
      sameLocB_iff, and_assoc]
  have hco : G.co = fun a b => (a, b) ∈ (wpairs thr).map f := by
    funext a b; apply propext
    constructor
    · intro hab
      obtain ⟨ha, hb, hlab⟩ := hG.co_dom a b hab
      have hne : a ≠ b := by rintro rfl; exact hG.co_irrefl a hab
      rcases pairsOf_mem (hmem (mem_of_has ha)) (hmem (mem_of_has hb)) hne with h | h
      · exact List.mem_map.mpr ⟨(a, b), hwp.mpr ⟨h, ha, hb, hlab, hne⟩, by simp [f, hab]⟩
      · refine List.mem_map.mpr ⟨(b, a), hwp.mpr ⟨h, hb, ha, sameLoc_symm hlab, Ne.symm hne⟩, ?_⟩
        have : ¬ G.co b a := fun hba => hG.co_irrefl a (hG.co_trans a b a hab hba)
        simp [f, this]
    · intro h
      obtain ⟨⟨p1, p2⟩, hp, hfp⟩ := List.mem_map.mp h
      by_cases hc : G.co p1 p2
      · simp only [f, hc, ↓reduceIte, Prod.mk.injEq] at hfp
        obtain ⟨rfl, rfl⟩ := hfp; exact hc
      · simp only [f, hc, ↓reduceIte, Prod.mk.injEq] at hfp
        obtain ⟨rfl, rfl⟩ := hfp
        obtain ⟨-, h1, h2, h3, h4⟩ := hwp.mp hp
        exact (hG.co_total _ _ h1 h2 h3 h4).resolve_left hc
  refine ⟨_, hrfL, _, hcoL, ?_⟩
  calc G = ⟨G.thr, G.rf, G.co⟩ := rfl
    _ = mkG thr _ _ := by rw [hthr, hrf, hco]; rfl

/-! ## Judging each choice -/

/-- the coherence pairs an outcome requires (final values) are chosen -/
def coReqB (coReq coL : List (Eid × Eid)) : Bool := coReq.all fun p => decide (p ∈ coL)

/-- What the checker says of one choice: `some b` when its evaluation is exact, `b` telling
whether the graph is well-formed, has the required coherence and is consistent. Each axiom is
decided with its closure checks on `evS` (`judge_eq`). -/
def judge (src : Sourceless) (c : Cat Md X V O) (coReq rfL coL : List (Eid × Eid)) :
    Option Bool :=
  if coReqB coReq coL && wfB thr rfL coL && valB (mkG thr rfL coL) (bare thr).events &&
      srcB (mkG thr rfL coL) (bare thr).events src then
    let rs := c.axs.map (axS (bare thr) (mkG thr rfL coL) (coOf coL) (bare thr).events)
    if rs.all (fun p : Bool × Bool => p.2) then some (rs.all (fun p : Bool × Bool => p.1))
    else none
  else some false

/-- `judge`, with the closure checks (`okB`) and the axioms (`holdsB`) apart -/
theorem judge_eq (src : Sourceless) (c : Cat Md X V O) (coReq rfL coL : List (Eid × Eid)) :
    judge thr src c coReq rfL coL =
      if coReqB coReq coL && wfB thr rfL coL && valB (mkG thr rfL coL) (bare thr).events &&
          srcB (mkG thr rfL coL) (bare thr).events src then
        if okB (bare thr) (mkG thr rfL coL) (coOf coL) (bare thr).events c then
          some (c.axs.all (holdsB (bare thr) (mkG thr rfL coL) (coOf coL) (bare thr).events))
        else none
      else some false := by
  simp only [judge, okB, List.all_map, Function.comp_def, axS_eq]
  rfl

/-- the judgements of every choice -/
def judgeAll (src : Sourceless) (c : Cat Md X V O) (coReq : List (Eid × Eid)) :
    List (Option Bool) :=
  (rfChoices thr src).flatMap fun rfL => (coChoices thr).map fun coL =>
    judge thr src c coReq rfL coL

end Choices

/-- the first decisive judgement: `some true` at the first consistent choice, `some false` when
every choice is decided inconsistent, `none` when a choice is undecided first -/
def verdictOf : List (Option Bool) → Option Bool
  | [] => some false
  | some true :: _ => some true
  | some false :: js => verdictOf js
  | none :: _ => none

/-- A first decisive judgement `some true` is one of the judgements. -/
theorem verdictOf_true : ∀ {js : List (Option Bool)}, verdictOf js = some true → some true ∈ js
  | [], h => by cases h
  | some true :: _, _ => List.mem_cons_self
  | some false :: js, h => List.mem_cons_of_mem _ (verdictOf_true (js := js) h)
  | none :: _, h => by cases h

/-- A first decisive judgement `some false` is every judgement. -/
theorem verdictOf_false : ∀ {js : List (Option Bool)}, verdictOf js = some false →
    ∀ j ∈ js, j = some false
  | [], _ => by simp
  | some true :: _, h => by cases h
  | some false :: js, h => by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rfl
    · exact verdictOf_false (js := js) h j hj
  | none :: _, h => by cases h

section JudgeSpec
variable [DecidableEq X] [DecidableEq V] {thr : List (List (Lab Md X V O))} {src : Sourceless}
  {c : Cat Md X V O} {coReq : List (Eid × Eid)}

omit [DecidableEq X] [DecidableEq V] in
/-- The graph of the threads alone has the labels of every graph from lists with these threads. -/
theorem bare_lab {rfL coL : List (Eid × Eid)} : (bare thr).lab = (mkG thr rfL coL).lab :=
  lab_of_thr rfl

omit [DecidableEq X] [DecidableEq V] in
/-- The graph of the threads alone lists the events of every graph from lists with these threads.
-/
theorem bare_events {rfL coL : List (Eid × Eid)} (e : Eid) (he : (mkG thr rfL coL).mem e) :
    e ∈ (bare thr).events :=
  (events_of_thr (G := mkG thr rfL coL) (H := bare thr) rfl) ▸ (mem_events e).mpr he

/-- A choice judged `some true` is a well-formed graph with the required coherence, consistent
under the model. -/
theorem judge_true {rfL coL : List (Eid × Eid)} (h : judge thr src c coReq rfL coL = some true) :
    (mkG thr rfL coL).Wf ∧ (∀ p ∈ coReq, (mkG thr rfL coL).co p.1 p.2) ∧
      c.cons src (mkG thr rfL coL) := by
  rw [judge_eq] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hr, hw⟩, hv⟩, hs⟩ := hc
    have hW := wfB_iff.mp hw
    split at h
    · rename_i hok
      have hcons := (consB_iff bare_lab hW (coOf_iff (rfL := rfL)) bare_events hok
        (src := src)).mp (by simp only [consB, hv, hs, Bool.and_self, Bool.true_and]
                             exact Option.some.inj h)
      exact ⟨hW, fun p hp => by simpa [coReqB, mkG] using
        (List.all_eq_true.mp hr) p hp, hcons⟩
    · cases h
  · cases h

/-- A decided judgement of a well-formed graph with the required coherence, consistent under the
model, is `some true`. -/
theorem judge_of {rfL coL : List (Eid × Eid)} (hs : (judge thr src c coReq rfL coL).isSome)
    (hW : (mkG thr rfL coL).Wf) (hr : ∀ p ∈ coReq, (mkG thr rfL coL).co p.1 p.2)
    (hc : c.cons src (mkG thr rfL coL)) : judge thr src c coReq rfL coL = some true := by
  have hevs : ∀ e, (mkG thr rfL coL).mem e → e ∈ (bare thr).events := bare_events
  have hcond : (coReqB coReq coL && wfB thr rfL coL && valB (mkG thr rfL coL) (bare thr).events &&
      srcB (mkG thr rfL coL) (bare thr).events src) = true := by
    simp only [Bool.and_eq_true, wfB_iff.mpr hW, valB_iff hW hevs, srcB_iff hevs]
    exact ⟨⟨⟨List.all_eq_true.mpr fun p hp => by simpa [mkG] using hr p hp, trivial⟩, hc.1⟩,
      hc.2.1⟩
  rw [judge_eq] at hs ⊢
  simp only [hcond, ↓reduceIte] at hs ⊢
  split at hs
  · rename_i hok
    simp only [hok, ↓reduceIte]
    have := (consB_iff bare_lab hW (coOf_iff (rfL := rfL)) hevs hok (src := src)).mpr hc
    simp only [consB, Bool.and_eq_true] at this
    rw [this.2]
  · cases hs

end JudgeSpec

end Litmus

open Litmus

/-! ## Verdicts -/

/-- **The verdict on an outcome**: `some true` allowed, `some false` forbidden, `none` undecided
(`allowed_of_verdict`, `not_allowed_of_verdict`). -/
def verdict [DecidableEq X] [DecidableEq V] (thr : List (List (Lab Md X V O))) (src : Sourceless)
    (c : Cat Md X V O) (coReq : List (Eid × Eid)) : Option Bool :=
  verdictOf (judgeAll thr src c coReq)

/-- **An outcome is allowed**: some well-formed graph with these threads (whose labels fix the
values read) and these coherence pairs is consistent. -/
def Allowed (src : Sourceless) (c : Cat Md X V O) (thr : List (List (Lab Md X V O)))
    (coReq : List (Eid × Eid)) : Prop :=
  ∃ G : Graph Md X V O, G.thr = thr ∧ G.Wf ∧ (∀ p ∈ coReq, G.co p.1 p.2) ∧ c.cons src G

section VerdictSpec
variable [DecidableEq X] [DecidableEq V] {thr : List (List (Lab Md X V O))} {src : Sourceless}
  {c : Cat Md X V O} {coReq : List (Eid × Eid)}

/-- **A verdict `some true` proves the outcome allowed.** -/
theorem allowed_of_verdict (h : verdict thr src c coReq = some true) :
    Allowed src c thr coReq := by
  have hj := verdictOf_true h
  simp only [judgeAll, List.mem_flatMap, List.mem_map] at hj
  obtain ⟨rfL, -, coL, -, hj⟩ := hj
  exact ⟨mkG thr rfL coL, rfl, judge_true hj⟩

/-- **A verdict `some false` proves the outcome forbidden**: every graph that could allow it is a
choice (`complete`), judged `some false`. -/
theorem not_allowed_of_verdict (h : verdict thr src c coReq = some false) :
    ¬ Allowed src c thr coReq := by
  rintro ⟨G, hthr, hW, hr, hc⟩
  obtain ⟨rfL, hrfL, coL, hcoL, rfl⟩ := complete thr G hthr hW hc.1 hc.2.1
  have hm : judge thr src c coReq rfL coL ∈ judgeAll thr src c coReq :=
    List.mem_flatMap.mpr ⟨rfL, hrfL, List.mem_map.mpr ⟨coL, hcoL, rfl⟩⟩
  have hf := verdictOf_false h _ hm
  have := judge_of (by rw [hf]; rfl) hW hr hc
  rw [hf] at this; cases this

end VerdictSpec

end FVM.Concurrency.Check
