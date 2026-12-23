import FVM.Tests.Memory.Binding.DRF.Graph

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Prefix`: SC meets the route's laws

The laws hold beyond RC11: SC meets them (`scLaws`) under a measure of C11's shape that is not
RC11's, `(po ∪ [A] ; rf ; [A])⁺`, with atomic accesses acting together and the others plain, so the
route gives a first race of an SC graph its witness (`wwG`, two plain writes). Under SC the last law
is immediate.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (holds_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## SC meets the laws -/

section ScInstance
open RE
variable {Md X V O : Type} [ModeClass Md]

/-- `[A] ; rf ; [A]`: reads-from between atomic accesses -/
def scSyncRf : RE Md X V O :=
  RE.seq (RE.filt (Lab.md ModeClass.atomic)) (RE.seq RE.rf (RE.filt (Lab.md ModeClass.atomic)))

/-- `(po ∪ [A] ; rf ; [A])⁺` -/
def scHb : RE Md X V O := RE.plus (RE.union RE.po scSyncRf)

/-- a measure of C11's shape that is not RC11's: atomics synchronise through reads-from, whatever
their modes -/
def scRule : RaceRule Md X V O where
  hb G := (scHb : RE Md X V O).den G
  together _ l _ l' := l.md ModeClass.atomic && l'.md ModeClass.atomic
  read := .model
  err _ _ := none

theorem scHb_back : (scHb : RE Md X V O).Back :=
  RE.Back.plus (RE.Back.union RE.Back.po
    (RE.Back.seq (RE.Back.filt _) (RE.Back.seq RE.Back.rf (RE.Back.filt _))))

theorem scHb_ord {G : Graph Md X V O} {a b : Eid} (h : (scHb : RE Md X V O).den G a b) :
    Relation.TransGen ((SC.ord : RE Md X V O).den G) a b := by
  refine transGen_mono (fun _ _ h => ?_) h
  rcases h with h | ⟨c, h1, d, h2, h3⟩
  · exact .inl h
  · obtain ⟨rfl, -⟩ := den_filt.mp h1
    obtain ⟨rfl, -⟩ := den_filt.mp h3
    exact .inr (.inl h2)

/-- **SC meets the prefix route's laws** under `scRule`, the accesses that are not atomic plain. -/
theorem scLaws (src : Sourceless) :
    PrefixLaws (fun G : Graph Md X V O => (SC.cat : Cat Md X V O).cons src G) scRule src
      (fun l => l.md ModeClass.atomic = false) where
  valOk _ _ hc := ⟨hc.1, hc.2.1⟩
  restrict G n hG hn hc := (Cat.prefixClosed src _).restrict G n hG hn hc
  porf G hG hc := acyclic_porf_iff.mp ((SC.porfAcyclic src).porf G hG hc)
  exact := ⟨fun G n a b hab => den_restrict G n _ a b hab,
    fun G n hn a b ha hb hab => scHb_back.restrict G n hn a b ha hb hab⟩
  po_sub G a b h := .single (.inl (by rw [den_po]; exact h))
  trans G _ _ _ := Relation.TransGen.trans
  sink G G' e hs hpo :=
    Leaves.sound hs (.plusS (.union hpo.po (.seqLS (leaves_filt _) (.seqS .rf (leaves_filt _)))))
  into G a b l _ hl hpl hF hab := by
    have key : ∀ c, (RE.union RE.po scSyncRf : RE Md X V O).den G c b → G.po c b := by
      intro c h
      rcases h with h | ⟨d, -, d', -, h3⟩
      · rw [den_po] at h; exact h
      · obtain ⟨rfl, l0, h0, hA⟩ := den_filt.mp h3
        rw [hl] at h0; cases h0; rw [hpl] at hA; cases hA
    cases hab with
    | single h => exact ⟨a, .inl rfl, key a h⟩
    | tail h1 h2 => exact ⟨_, .inr h1, key _ h2⟩
  recv l l' v hr := ⟨fun hpl => by rw [hr.md]; exact hpl, fun t t' k => by simp [scRule, hr.md]⟩
  rf_sub G hG hc hfree w rd hrf := by
    have hac := SC.acyclic_of_cons hc
    have hd := hG.rf_dom rd w hrf
    obtain ⟨lw, hlw, -⟩ := hd.2.1
    obtain ⟨lr, hlr, -⟩ := hd.1
    have hwr : (SC.ord : RE Md X V O).den G w rd := .inr (.inl hrf)
    by_cases hA : lw.md ModeClass.atomic = true ∧ lr.md ModeClass.atomic = true
    · exact .single (.inr ⟨w, den_filt.mpr ⟨rfl, lw, hlw, hA.1⟩, rd, hrf,
        den_filt.mpr ⟨rfl, lr, hlr, hA.2⟩⟩)
    · have hne : w ≠ rd := by
        intro h; rw [h] at hwr; exact hac rd (.single hwr)
      have hback : ¬ (scHb : RE Md X V O).den G rd w :=
        fun h => hac w (Relation.TransGen.trans (.single hwr) (scHb_ord h))
      refine Classical.byContradiction fun hn => hfree w rd
        ⟨hne, sameLoc_symm hd.2.2, .inl hd.2.1, ⟨lw, lr, hlw, hlr, ?_⟩, hn, hback⟩
      simp only [scRule]
      cases h1 : lw.md ModeClass.atomic <;> cases h2 : lr.md ModeClass.atomic <;> simp_all
  coh G _ hc := by
    have hac := SC.acyclic_of_cons hc
    intro a ⟨c, h1, h2⟩
    rcases h2 with h2 | h2
    · obtain ⟨rfl, -⟩ := den_id.mp h2; exact hac _ (scHb_ord h1)
    · exact hac _ (Relation.TransGen.trans (scHb_ord h1) (transGen_mono (fun _ _ h => .inr h) h2))
  atom G _ hc := by
    have hac := SC.acyclic_of_cons hc
    intro a ⟨c, hf, he⟩
    obtain ⟨rfl, -⟩ := den_filt.mp hf
    exact hac _ (transGen_mono (fun _ _ h => .inr h) he)
  sc _ _ hc _ := hc

end ScInstance

/-- SC's laws at the tests' modes. -/
example : PrefixLaws (fun G : Gr => (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden G) scRule
    .forbidden (fun l => l.md ModeClass.atomic = false) :=
  scLaws .forbidden

/-! ## A racy SC graph and its witness under SC's laws -/

/-- two plain writes of `x`, in threads `1` and `2`, after thread `0`'s initial plain write -/
def wwThr : Thr := [[.wr .na 0 0, .spawn 1, .spawn 2], [.wr .na 0 1], [.wr .na 0 2]]
def wwCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩)]
abbrev wwG : Gr := mkG wwThr [] wwCo

theorem wwG_wf : wwG.Wf := wfB_iff.mp (by decide +kernel)
theorem wwG_sc : sc.cons .forbidden wwG := cons_of_check (by decide +kernel) (by decide +kernel)

theorem not_scHb {G : Gr} {a b : Eid}
    (h : (Ax.empty (RE.inter scHb (RE.stat fun x _ y _ => decide (x = a ∧ y = b)))).holds G)
    (ha : G.mem a) (hb : G.mem b) : ¬ (scRule : RaceRule Mo Nat Nat Empty).hb G a b := by
  intro hr
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
  exact h a b ⟨hr, la, lb, hla, hlb, by simp⟩

/-- **`wwG` races under `scRule`**: the two plain writes, which no synchronisation orders. -/
theorem wwG_racy : ¬ ∀ a b, ¬ wwG.RaceR scRule a b := fun hf => hf ⟨1, 0⟩ ⟨2, 0⟩
  ⟨by decide, ⟨0, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
    not_scHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl,
    not_scHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl⟩

/-- **The route gives `wwG`'s race an SC witness under SC's laws** (`PrefixLaws.exists_witness`). -/
example : ∃ n, wwG.PorfClosed n ∧ WitnessOf (fun H => ¬ ∀ a b, ¬ H.RaceR scRule a b) .forbidden
    (fun l => l.md ModeClass.atomic = false) (wwG.restrict n).lab :=
  (scLaws .forbidden).exists_witness wwG_wf wwG_sc wwG_racy

end FVM.Tests.Memory.Binding.DRF
