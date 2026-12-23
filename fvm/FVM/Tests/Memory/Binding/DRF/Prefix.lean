import FVM.Tests.Memory.Binding.DRF.Graph

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Prefix`: the first race has an SC witness

Store buffering with plain accesses where both reads see `0` (`sbNaW`) is RC11-consistent, in the
fragment (no access synchronises) and racy (by the checkers), so it has a minimal racy closed
prefix (`exists_minRacy`), every race of which involves every maximal event
(`MinRacy.maximal_mem`), and a closed prefix whose labels have a racy SC witness
(`exists_witness`). Here the first race is thread `1`'s write of `x` against thread `2`'s read of
`x`: a minimal racy prefix keeps thread `1`'s write and thread `2`'s events up to that read, and
the witness has the read return `1`.

The same first race through the route over a measure: RC11 meets the route's laws under the rule of
C11's shape (`rc11_prefixLaws`, from `RaceRule.C11.prefixLaws`), `sbNaWG` races under that rule,
and the route gives its first race an SC witness (`PrefixLaws.exists_witness`, through
`PrefixLaws.witness` and its first case, `PrefixLaws.snoc_witness`), which is one with races of
either kind (`WitnessOf.mono`).

The laws hold beyond RC11: SC meets them (`FVM.Tests.Memory.Binding.DRF.PrefixSc`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (racy_of_check scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-- the graph of store buffering with plain accesses, both reads seeing `0` -/
abbrev sbNaWG : FVM.Tests.Concurrency.Model.Gr := mkG sbNaW sbRlxRf sb11Co

theorem sbNaWG_wf : sbNaWG.Wf := wfB_iff.mp (by decide +kernel)
theorem sbNaWG_rc11 : rc11.cons .forbidden sbNaWG :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem sbNaWG_sync : sbNaWG.ScSync := scSync_of_check (by decide +kernel)
theorem sbNaWG_racy : ¬ sbNaWG.RaceFree RC11.rs11 :=
  racy_of_check (by decide +kernel) (by decide +kernel)

example : ∃ n, sbNaWG.PorfClosed n ∧ MinRacy RC11.rs11 (sbNaWG.restrict n) :=
  exists_minRacy _ _ (Nat.le_refl _) sbNaWG_wf sbNaWG_racy

/-- **The first race of `sbNaWG` has an SC witness.** -/
example : ∃ n, sbNaWG.PorfClosed n ∧ Witness RC11.rs11 .forbidden (sbNaWG.restrict n).lab :=
  exists_witness rs11_ok sbNaWG_wf sbNaWG_rc11 sbNaWG_sync sbNaWG_racy

/-- A minimal racy prefix has at most two maximal events. -/
example {n : Nat → Nat} (hn : sbNaWG.PorfClosed n) (h : MinRacy RC11.rs11 (sbNaWG.restrict n)) :
    ∃ a b, ∀ e, (sbNaWG.restrict n).Maximal e → e = a ∨ e = b :=
  h.maximal_two rs11_ok.back (sbNaWG_wf.restrict hn.rfClosed)

/-- Every race of a minimal racy prefix involves its maximal events. -/
example {n : Nat → Nat} (hn : sbNaWG.PorfClosed n) (h : MinRacy RC11.rs11 (sbNaWG.restrict n))
    {e a b : Eid} (he : (sbNaWG.restrict n).Maximal e)
    (hab : (sbNaWG.restrict n).Race ((RC11.hb RC11.rs11).den (sbNaWG.restrict n)) a b) :
    a = e ∨ b = e :=
  h.maximal_mem rs11_ok.back (sbNaWG_wf.restrict hn.rfClosed) he hab

/-- the rule of C11's shape over the C++11 release sequence, as a race measure -/
abbrev c11r : RaceRule Mo Nat Nat Empty := RaceRule.c11 RC11.rs11 .model fun _ _ => none

/-- **RC11 meets the prefix route's laws** under the rule of C11's shape, among the graphs whose
synchronising events are SC. -/
theorem rc11_prefixLaws :
    PrefixLaws (fun G : Gr => (RC11.cat RC11.rs11).cons .forbidden G ∧ G.ScModes) c11r .forbidden
      (fun l => l.md ModeClass.atomic = false) :=
  (RaceRule.c11_c11 _ _ _).prefixLaws rs11_ok

theorem sbNaWG_raceR : ¬ ∀ a b, ¬ sbNaWG.RaceR c11r a b :=
  fun h => sbNaWG_racy fun ⟨a, b, hab⟩ =>
    h a b ((RaceRule.c11_c11 _ _ _).raceR_iff.mpr (.inl hab))

/-- **The route gives the first race of `sbNaWG` an SC witness.** -/
theorem sbNaWG_witnessR : ∃ n, sbNaWG.PorfClosed n ∧
    WitnessOf (fun H => ¬ ∀ a b, ¬ H.RaceR c11r a b) .forbidden
      (fun l => l.md ModeClass.atomic = false) (sbNaWG.restrict n).lab :=
  rc11_prefixLaws.exists_witness sbNaWG_wf ⟨sbNaWG_rc11, sbNaWG_sync.scModes⟩ sbNaWG_raceR

/-- The route's witness is one with races of either kind. -/
example : ∃ n, sbNaWG.PorfClosed n ∧ WitnessA RC11.rs11 .forbidden (sbNaWG.restrict n).lab :=
  let ⟨n, hn, hw⟩ := sbNaWG_witnessR
  ⟨n, hn, hw.mono fun _ hr hf => hr fun a b hab =>
    hf a b ((RaceRule.c11_c11 _ _ _).raceR_iff.mp hab)⟩

/-- A witness with data races is the route's witness with `RaceFree`. -/
example {L : Eid → Option (Lab Mo Nat Nat Empty)} : Witness RC11.rs11 .forbidden L ↔
    WitnessOf (fun H => ¬ H.RaceFree RC11.rs11) .forbidden
      (fun l => l.md ModeClass.atomic = false) L :=
  Iff.rfl

/-- Every race under the measure of a minimal racy prefix involves its maximal events. -/
example {n : Nat → Nat} (hn : sbNaWG.PorfClosed n)
    (h : MinFail (fun G => ∀ a b, ¬ G.RaceR c11r a b) (sbNaWG.restrict n)) {e a b : Eid}
    (he : (sbNaWG.restrict n).Maximal e) (hab : (sbNaWG.restrict n).RaceR c11r a b) :
    a = e ∨ b = e :=
  rc11_prefixLaws.maximal_mem (sbNaWG_wf.restrict hn.rfClosed) h he hab

/-- A closed prefix has the races under the measure of the graph between its events. -/
example {n : Nat → Nat} (hn : sbNaWG.PorfClosed n) {a b : Eid} (ha : a.idx < n a.tid)
    (hb : b.idx < n b.tid) : (sbNaWG.restrict n).RaceR c11r a b ↔ sbNaWG.RaceR c11r a b :=
  raceR_restrict_iff rc11_prefixLaws.exact hn ha hb

/-- In a race-free graph of the model, a `po ∪ rf` path is happens-before. -/
example {G : Gr} (hG : G.Wf) (hc : (RC11.cat RC11.rs11).cons .forbidden G ∧ G.ScModes)
    (hfree : ∀ a b, ¬ G.RaceR c11r a b) {a b : Eid} (h : Rel.plus G.porf a b) :
    (RC11.hb RC11.rs11).den G a b :=
  rc11_prefixLaws.hb_of_porf hG hc hfree h

end FVM.Tests.Memory.Binding.DRF
