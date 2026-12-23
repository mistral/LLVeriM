import FVM.Libraries.Memory.WeakModels.Coh

/-!
# Where coherence-only and RC11 coincide

Coherence-only (`Coh.cat rs`) is RC11 without its no-thin-air axiom `acyclic (po ∪ rf)`, over the
same happens-before (`Coh.rc11_iff`). Its coherence axiom `irrefl (hb ; eco?)` makes happens-before
irreflexive, and happens-before contains program order. So a `po ∪ rf` cycle of a consistent graph
is not inside happens-before: it has a reads-from edge `w → r` outside it. From `r` the cycle goes
on through program order to an event that some read reads from (`r` itself, when `r` is an update
that is read).

**The coincidence fragment** (`Graph.CohFrag hb`): for every reads-from edge `w → r` outside `hb`,
no event that some read reads from is `r` or follows `r` in program order. On it a consistent graph
has no `po ∪ rf` cycle, and the two models agree:
* `Graph.CohFrag.porf_acyclic`: for any happens-before that contains program order, is transitive
  and is irreflexive by a coherence axiom `irrefl (hb ; e?)`;
* `Coh.porf_acyclic_of_frag`, `Coh.rc11_of_frag`, `Coh.rc11_iff_of_frag`: for coherence-only;
* `Coh.rc11_iff_of_rf_hb`: on a graph whose reads-from edges are all in happens-before, which is
  in the fragment (`Graph.CohFrag.of_rf_hb`).
The argument is one on relations (`Rel.acyclic_union_of_frag`). The condition is sufficient, not
necessary: a reads-from edge outside happens-before followed by a write that a read reads from
leaves the fragment without closing a cycle (`FVM.Tests.Memory.WeakModels.CohFrag`).

The models with update atomicity among joint sources have their forms in
`FVM.Libraries.Memory.WeakModels.Extension.JointUpd` (`Coh.porf_acyclic_of_fragJ`,
`Coh.rc11J_iff_of_frag`). Race-freedom does not keep a graph in the fragment. In a consistent graph
a read never happens before its source write, so under a race rule that exempts atomic accesses of
the same location, a reads-from edge outside happens-before into a read that does not race joins two
such accesses; but the fragment also restricts what follows that read: relaxed load buffering has no
race and lies outside it (`FVM.Tests.Memory.WeakModels.CohFrag`, `GLB`). A graph whose reads-from
edges all lie in happens-before is in it (`Graph.CohFrag.of_rf_hb`).
-/

namespace FVM.Concurrency
open Graph RE

/-- **A cycle of `po ∪ rf` needs an edge of `rf` outside `hb` followed by a source**: for a
relation `hb` that contains `po`, is transitive and is irreflexive at the targets of `po ∪ rf`, a
cycle of `po ∪ rf` is in `hb` unless it has an edge `w → r` of `rf` outside `hb`, after which it
goes on in `po`, to an event that `rf` leaves (`r` included). With no such event, there is no
cycle. -/
theorem Rel.acyclic_union_of_frag {po rf hb : Rel} (hpo : Rel.Sub po hb)
    (hptr : ∀ a b c, po a b → po b c → po a c) (htr : ∀ a b c, hb a b → hb b c → hb a c)
    (hirr : ∀ a b, Rel.union po rf b a → ¬ hb a a)
    (hfrag : ∀ w r, rf w r → ¬ hb w r → ∀ e b, (e = r ∨ po r e) → ¬ rf e b) :
    Acyclic (Rel.union po rf) := by
  -- after an edge of `rf` outside `hb`, a path stays in `po`
  have stay : ∀ w r, rf w r → ¬ hb w r → ∀ b c, (b = r ∨ po r b) →
      Relation.TransGen (Rel.union po rf) b c → po b c := by
    intro w r hrf hn b c hbr hbc
    induction hbc with
    | single h =>
      rcases h with h | h
      · exact h
      · exact absurd h (hfrag w r hrf hn _ _ hbr)
    | @tail m c _ h ih =>
      have hm : m = r ∨ po r m := .inr (hbr.elim (fun e => e ▸ ih) (fun h' => hptr _ _ _ h' ih))
      rcases h with h | h
      · exact hptr _ _ _ ih h
      · exact absurd h (hfrag w r hrf hn _ _ hm)
  -- a path is in `hb`, or it passed an edge of `rf` outside `hb` and stayed in `po` since
  have path : ∀ a c, Relation.TransGen (Rel.union po rf) a c →
      hb a c ∨ ∃ w r, rf w r ∧ ¬ hb w r ∧ (c = r ∨ po r c) := by
    intro a c h
    induction h with
    | @single c h =>
      rcases h with h | h
      · exact .inl (hpo _ _ h)
      · by_cases hh : hb a c
        · exact .inl hh
        · exact .inr ⟨_, _, h, hh, .inl rfl⟩
    | @tail m c _ h ih =>
      rcases ih with ih | ⟨w, r, hrf, hn, hr⟩
      · rcases h with h | h
        · exact .inl (htr _ _ _ ih (hpo _ _ h))
        · by_cases hh : hb m c
          · exact .inl (htr _ _ _ ih hh)
          · exact .inr ⟨_, _, h, hh, .inl rfl⟩
      · rcases h with h | h
        · exact .inr ⟨w, r, hrf, hn, .inr (hr.elim (fun e => e ▸ h) (fun h' => hptr _ _ _ h' h))⟩
        · exact absurd h (hfrag w r hrf hn _ _ hr)
  intro a ha
  have hin : ∀ c, Relation.TransGen (Rel.union po rf) a c → ∃ b, Rel.union po rf b c := by
    intro c h
    cases h with
    | single h => exact ⟨a, h⟩
    | tail _ h => exact ⟨_, h⟩
  obtain ⟨b, hba⟩ := hin a ha
  rcases path a a ha with h | ⟨w, r, hrf, hn, hr⟩
  · exact hirr a b hba h
  · exact hirr a b hba (hpo _ _ (stay w r hrf hn a a hr ha))

variable {Md X V O : Type}

namespace Graph

/-- **No read reads from `r` or from an event after it in program order.** -/
def UnreadFrom (G : Graph Md X V O) (r : Eid) : Prop :=
  ∀ e b, (e = r ∨ G.po r e) → G.rf b ≠ some e

/-- **The coincidence fragment** over the happens-before `hb`: for every reads-from edge `w → r`
outside `hb`, no read reads from `r` or from an event after it in program order. -/
def CohFrag (G : Graph Md X V O) (hb : RE Md X V O) : Prop :=
  ∀ w r, G.rf r = some w → ¬ hb.den G w r → G.UnreadFrom r

variable {G : Graph Md X V O}

/-- **A graph whose reads-from edges are all in `hb` is in the fragment.** -/
theorem CohFrag.of_rf_hb {hb : RE Md X V O} (h : ∀ w r, G.rf r = some w → hb.den G w r) :
    G.CohFrag hb :=
  fun w r hrf hn => absurd (h w r hrf) hn

/-- **The fragment grows with happens-before.** -/
theorem CohFrag.mono {hb hb' : RE Md X V O} (hsub : Rel.Sub (hb.den G) (hb'.den G))
    (h : G.CohFrag hb) : G.CohFrag hb' :=
  fun w r hrf hn => h w r hrf fun h' => hn (hsub w r h')

/-- **A consistent graph in the fragment is acyclic in `po ∪ rf`**, for a happens-before that
contains program order, is transitive, and is irreflexive by a coherence axiom
`irrefl (hb ; e?)`. -/
theorem CohFrag.porf_acyclic {hb e : RE Md X V O} (hf : G.CohFrag hb) (hG : G.Wf)
    (hpo : Rel.Sub G.po (hb.den G)) (htr : ∀ a b c, hb.den G a b → hb.den G b c → hb.den G a c)
    (hirr : Irrefl ((seq hb (opt e)).den G)) :
    Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) := by
  have hden : (RE.po : RE Md X V O).den G = G.po := den_po
  refine Rel.acyclic_union_of_frag (po := (RE.po : RE Md X V O).den G) (rf := G.rfE)
    (fun a b h => hpo a b (hden ▸ h)) (fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2)
    htr (fun a b hba haa => ?_) (fun w r hrf hn e b he hrf' => ?_)
  · have hm : G.mem a := by
      rcases hba with h | h
      · exact (mem_of_po (hden ▸ h)).2
      · exact mem_of_has (hG.rf_dom a b h).1
    exact hirr a ⟨a, haa, .inl (den_id.mpr ⟨rfl, hm⟩)⟩
  · exact hf w r hrf hn e b (he.imp_right fun h => hden ▸ h) hrf'

end Graph

end FVM.Concurrency

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O}

/-- RC11's happens-before is transitive. -/
theorem RC11.hb_trans {rs : RE Md X V O} {a b c : Eid} (h1 : (RC11.hb rs).den G a b)
    (h2 : (RC11.hb rs).den G b c) : (RC11.hb rs).den G a c :=
  Relation.TransGen.trans h1 h2

end FVM.Memory.WeakModels

namespace FVM.Concurrency

open FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O}

/-- **Over RC11's happens-before**, a graph in the fragment that satisfies a coherence axiom
`irrefl (hb ; e?)` is acyclic in `po ∪ rf`. -/
theorem Graph.CohFrag.porf_acyclic_rc11 {rs e : RE Md X V O} (hf : G.CohFrag (RC11.hb rs))
    (hG : G.Wf) (hirr : Irrefl ((seq (RC11.hb rs) (opt e)).den G)) :
    Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) :=
  hf.porf_acyclic hG (RC11.po_sub_hb rs) (fun _ _ _ => RC11.hb_trans) hirr

end FVM.Concurrency

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O}

namespace Coh
variable [DecidableEq X] {src : Sourceless} {rs : RE Md X V O}

/-- **A coherence-only consistent graph in the fragment is acyclic in `po ∪ rf`.** -/
theorem porf_acyclic_of_frag (hG : G.Wf) (hc : (cat rs).cons src G)
    (hf : G.CohFrag (RC11.hb rs)) : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) :=
  hf.porf_acyclic_rc11 hG (irrefl_hb_eco hc)

/-- **A coherence-only consistent graph in the fragment is RC11-consistent.** -/
theorem rc11_of_frag (hG : G.Wf) (hc : (cat rs).cons src G) (hf : G.CohFrag (RC11.hb rs)) :
    (RC11.cat rs).cons src G :=
  rc11_iff.mpr ⟨hc, porf_acyclic_of_frag hG hc hf⟩

/-- **On the fragment the two models agree.** -/
theorem rc11_iff_of_frag (hG : G.Wf) (hf : G.CohFrag (RC11.hb rs)) :
    (RC11.cat rs).cons src G ↔ (cat rs).cons src G :=
  ⟨fun h => (rc11_iff.mp h).1, fun h => rc11_of_frag hG h hf⟩

/-- **On a graph whose reads-from edges are all in happens-before the two models agree**: the
graph is in the fragment. -/
theorem rc11_iff_of_rf_hb (hG : G.Wf) (h : ∀ w r, G.rf r = some w → (RC11.hb rs).den G w r) :
    (RC11.cat rs).cons src G ↔ (cat rs).cons src G :=
  rc11_iff_of_frag hG (.of_rf_hb h)

end Coh

end FVM.Memory.WeakModels
