import FVM.Libraries.Memory.Binding.DRF.LockProg
import FVM.Libraries.Memory.Binding.DRF.Binding

/-!
# DRF-SC with locks under the race rule, for an execution with no racing read

**If the SC executions of a program under the race rule have no conflict of either kind, an
execution of it that RC11 accepts under the rule, in the general fragment of locks with no gate
read, and with no racing read, has none, and RC11 and SC both accept it** (`drf_sc_lockRuleA`). The
rule is `Graph.RaceValOk` (`FVM.Libraries.Memory.Binding.RaceVal`), conflicts are `Graph.ConflictA`
(`FVM.Libraries.Memory.Binding.DRF.LockProg`). No order of the ordered locations is asked of the
execution: it comes from the program's SC executions, as in `drf_sc_lockProgA`.

**The proof** is the prefix route of `FVM.Libraries.Memory.Binding.DRF.LockProg` on the execution
itself: with no racing read, the rule is the model (`Graph.raceValOk_iff`), so the execution is
RC11-consistent. Its conflicting SC witness keeps the accesses, the apart pairs and the
happens-before of a closed prefix of it (`Graph.Keeps`), so a racing read of the witness is one of
the prefix (`Graph.Keeps.racyReadA`), hence of the execution (`racyRead_restrict`): there is none,
and SC accepts the witness under the rule. The witness never needs the rule's value. The case of
programs with no apart atomics is `LockProg.noApart`.

**An execution with a racing read** is not reached by the prefix route: a closed prefix of an
execution under the rule is not one under the rule, since a read that races only with a later write
keeps the rule's label in the prefix, where it does not race. The witness route (`drf_sc_ruleA`,
`FVM.Libraries.Memory.Binding.DRF.Rule`) reaches it when the atomic accesses to ordered locations
are ordered, which locks built from updates (`FVM.Libraries.Memory.Binding.DRF.LockChain`) and
locations written once are of every execution.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Racing reads of witnesses and of prefixes -/

section Racy
variable {G H : Graph Md X V O} {rs : RE Md X V O}

/-- **A racing read of a graph that keeps `G`'s accesses, apart pairs and happens-before is one of
`G`**, apart races included: `Graph.Keeps` keeps the apart pairs, so no hypothesis on `H` is
needed. -/
theorem Graph.Keeps.racyReadA (hk : G.Keeps rs H) {r : Eid}
    (h : H.RacyRead ((RC11.hb rs).den H) r) : G.RacyRead ((RC11.hb rs).den G) r := by
  have hloc : ∀ {a b}, H.sameLoc a b → G.sameLoc a b := fun ⟨x, h1, h2⟩ =>
    ⟨x, (hk.loc _).symm.trans h1, (hk.loc _).symm.trans h2⟩
  have hsee : ∀ {w}, H.MaySee ((RC11.hb rs).den H) r w → G.MaySee ((RC11.hb rs).den G) r w :=
    fun ⟨hW, hl, hn, hall⟩ => ⟨(hk.isW _).mp hW, hloc hl, fun h => hn (hk.hb _ _ h),
      fun w' hW' ⟨x, h1, h2⟩ h1' h2' => hall w' ((hk.isW _).mpr hW')
        ⟨x, (hk.loc _).trans h1, (hk.loc _).trans h2⟩ (hk.hb _ _ h1') (hk.hb _ _ h2')⟩
  obtain ⟨hR, a, b, ha, hb, ⟨hne, hl, hw, hat, h1, h2⟩ | ⟨hne, hl, hw, hap, h1, h2⟩⟩ := h
  · exact ⟨(hk.isR r).mp hR, a, b, ha.imp id hsee, hb.imp id hsee, .inl ⟨hne, hloc hl,
      hw.imp (hk.isW _).mp (hk.isW _).mp,
      fun ⟨x1, x2⟩ => hat ⟨(hk.atomic _).mpr x1, (hk.atomic _).mpr x2⟩,
      fun h => h1 (hk.hb _ _ h), fun h => h2 (hk.hb _ _ h)⟩⟩
  · exact ⟨(hk.isR r).mp hR, a, b, ha.imp id hsee, hb.imp id hsee, .inr ⟨hne, hloc hl,
      hw.imp (hk.isW _).mp (hk.isW _).mp, (hk.apart a b).mp hap,
      fun h => h1 (hk.hb _ _ h), fun h => h2 (hk.hb _ _ h)⟩⟩

end Racy

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

section Racy
variable {G H : Graph Md X V O} {rs : RE Md X V O}

/-- **A racing read of a closed prefix is one of the graph**: the writes that hide a write from a
read of the prefix happen before it, so they are in the prefix too, and a race or an apart race
among events of the prefix is one of the graph. -/
theorem racyRead_restrict (hrs : rs.Back) {n : Nat → Nat} (hn : G.PorfClosed n) {r : Eid}
    (h : (G.restrict n).RacyRead ((RC11.hb rs).den (G.restrict n)) r) :
    G.RacyRead ((RC11.hb rs).den G) r := by
  have hkept : ∀ {p : Lab Md X V O → Bool} {e}, (G.restrict n).has p e →
      G.has p e ∧ e.idx < n e.tid :=
    fun h => (has_restrict _ _ _).mp h
  obtain ⟨hR, a, b, ha, hb, hab⟩ := h
  obtain ⟨hR', kr⟩ := hkept hR
  have hsee : ∀ {w}, (G.restrict n).MaySee ((RC11.hb rs).den (G.restrict n)) r w →
      G.MaySee ((RC11.hb rs).den G) r w ∧ w.idx < n w.tid := by
    rintro w ⟨hW, hl, hnot, hall⟩
    obtain ⟨hW', kw⟩ := hkept hW
    refine ⟨⟨hW', (sameLoc_restrict kr kw).mp hl,
      fun h => hnot ((hb_restrict_iff hrs hn kr kw).mpr h),
      fun w' hW'' hl' h1 h2 => ?_⟩, kw⟩
    have kw' : w'.idx < n w'.tid := hn.of_star (.inr (hb_porf hrs h2)) kr
    exact hall w' ((has_restrict _ _ _).mpr ⟨hW'', kw'⟩) ((sameLoc_restrict kr kw').mpr hl')
      ((hb_restrict_iff hrs hn kw kw').mpr h1) ((hb_restrict_iff hrs hn kw' kr).mpr h2)
  have hk : ∀ {e}, (e = r ∨ (G.restrict n).MaySee ((RC11.hb rs).den (G.restrict n)) r e) →
      (e = r ∨ G.MaySee ((RC11.hb rs).den G) r e) ∧ e.idx < n e.tid := by
    rintro e (rfl | h)
    · exact ⟨.inl rfl, kr⟩
    · exact ⟨.inr (hsee h).1, (hsee h).2⟩
  obtain ⟨ha', ka⟩ := hk ha
  obtain ⟨hb', kb⟩ := hk hb
  exact ⟨hR', a, b, ha', hb', hab.imp (race_restrict_iff hrs hn ka kb).mp
    (apartRace_restrict_iff hrs hn ka kb).mp⟩

end Racy

/-! ## DRF-SC with locks under the race rule -/

section Rule
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {ok : Lab Md X V O → Prop}

/-- **A program's SC executions under the race rule have no conflict of either kind**: no conflict
and no apart race. -/
def LockProg.ScRuleLockFreeA (P : LockProg Md X V O) (cons : Graph Md X V O → Prop)
    (rs : RE Md X V O) (ord : X → Bool) (ok : Lab Md X V O → Prop) : Prop :=
  ∀ H : Graph Md X V O, P.runs H.lab → H.Wf → H.RaceValOk cons ((RC11.hb rs).den H) ok →
    H.LockFreeA rs ord

/-- **DRF-SC with locks under the race rule, for an execution with no racing read, conflicts of
either kind counted**: if the SC executions of a program under the rule have no conflict and no
apart race, an execution of it that RC11 accepts under the rule, in the general fragment of locks
with no gate read and with no racing read, has neither, and RC11 and SC accept it. The witness
keeps the prefix's apart pairs (`Graph.Keeps.racyReadA`), so no apart-freedom of the program's SC
executions is assumed. -/
theorem drf_sc_lockRuleA (P : LockProg Md X V O) (hrs : RsLock rs)
    (hdrf : P.ScRuleLockFreeA ((SC.cat : Cat Md X V O).cons src) rs ord ok) {G : Graph Md X V O}
    (hP : P.runs G.lab) (hG : G.Wf)
    (hc : G.RaceValOk ((RC11.cat rs).cons src) ((RC11.hb rs).den G) ok)
    (hsync : G.LockModes ord (fun _ => False)) (hno : ∀ r, ¬ G.RacyRead ((RC11.hb rs).den G) r) :
    G.LockFreeA rs ord ∧ (RC11.cat rs).cons src G ∧ (SC.cat : Cat Md X V O).cons src G := by
  have hrc := (raceValOk_iff (Cat.readsEvents src _) hG hno).mp hc
  have hfree : G.LockFreeA rs ord := by
    refine Classical.byContradiction fun hr => ?_
    obtain ⟨n, hn, hw⟩ := exists_lwitnessA hrs hG hrc hsync hr
    have hPn := P.closed G hG hP n hn
    have hok : ∀ H : Graph Md X V O, H.Wf → (SC.cat : Cat Md X V O).cons src H →
        (G.restrict n).Keeps rs H → H.RaceValOk ((SC.cat : Cat Md X V O).cons src)
          ((RC11.hb rs).den H) ok := fun H hW hsc hk =>
      (raceValOk_iff (Cat.readsEvents src _) hW
        fun r h => hno r (racyRead_restrict hrs.back hn (hk.racyReadA h))).mpr hsc
    rcases hw with ⟨H, hl, hW, hsc, hr', hk⟩ | ⟨m, l, v, hlm, hnone, hlive, hR, hna, hall⟩
    · exact hr' (hdrf H (hl ▸ hPn) hW (hok H hW hsc hk))
    · obtain ⟨l', hrecv, hP'⟩ := P.recv _ m l hPn hlm hnone hlive hR hna v
      obtain ⟨H, hl, hW, hsc, hr', hk⟩ := hall l' hrecv
      exact hr' (hdrf H (hl ▸ hP') hW (hok H hW hsc hk))
  exact ⟨hfree, hrc, drf_sc_lock_nogateA hrs hG hrc hsync hfree.ordFree hfree.raceFree
    hfree.rfApartFree fun _ h => h⟩

end Rule

end FVM.Memory.Binding
