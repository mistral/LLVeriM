import FVM.Libraries.Memory.Binding.DRF.LockRv

/-!
# Free reads: an SC execution that keeps them, with other values

A **free read** is a read that writes nothing and whose value its thread ignores: whatever it
returns, the thread's later events are the same. A `trylock` allowed to fail spuriously is one when
it fails (its failure returns "busy" whatever value it read), and so is a condition variable's wait
when it reads the wake-up counter only to compare it with the counter's later value, wake-ups being
allowed to be spurious. Such a read may read an ordered location without being ordered with its
writes (a counter read concurrent with a signal's update): it is outside the order the fragment of
locks asks (`Graph.OrdFree`), as a gate read is, but it cannot be removed as a gate read is, since
its thread would not have the same events without it.

**The revaluation lemma** (`Graph.ScOn.reval_free`): a graph SC on the events that are neither
gate reads nor free reads is SC on the events that are not gate reads once each free read reads
from the last write to its location before it in an order extending SC's order between the other
events and program order (`Graph.scRev`, coherence unchanged): the revaluation of the free reads
(`Graph.RevalAt`). The order exists since program order between kept events is SC's, so a cycle
through free reads, whose only edges are program order, is a cycle of kept events. A free read with
no write to its location before it in that order gets `d` of its location and value; under the rule
`forbidden` every free read has a write to its location before it in program order.

**DRF-SC with locks and free reads** (`drf_sc_lock_freeA`): treating the free reads as gate reads in
the general fragment and the order (`Graph.LockModes`, `Graph.OrdFree`), an RC11-consistent
race-free graph no reads-from edge of which is an apart race (`Graph.RfApartFree`, as `drf_sc_lockA`
asks) has a revaluation of its free reads that is SC but at its gate reads. The revalued graph has
the same events and labels but at the free reads, so it is an execution of the program whenever the
program accepts any value at a free read (the condition on the program, which names its free reads
by the labels of its runs, as it names its gate reads). With no gate read it is SC
(`drf_sc_lock_free_nogateA`). In the fragment with no two atomic accesses to one location apart
(`Graph.LockSync`) race-freedom gives the condition on reads-from (`drf_sc_lock_free`,
`drf_sc_lock_free_nogate`).

**Causal edges**: the revaluation keeps the causal axiom when no free read reaches the source of a
causal edge (a spawn, an early join, an unordered arrival or drop, or a detach) along program order
and reads-from (`hfc`); a free read before an unordered spawn whose thread writes its location may
have no SC revaluation (`FVM.Tests.Memory.Binding.DRF.Cau`).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

namespace Graph

section Free
variable {src : Sourceless} {gate free : Eid → Prop}

/-- SC's order between kept events, or program order between events that are not gate reads: the
order the revaluation of free reads extends. -/
def FreeOrd (gate free : Eid → Prop) (G : Graph Md X V O) : Rel := fun a b =>
  ¬ gate a ∧ ¬ gate b ∧ ((¬ (gate a ∨ free a) ∧ ¬ (gate b ∨ free b) ∧
    (SC.ord : RE Md X V O).den G a b) ∨ G.po a b)

omit [ModeClass Md] [DecidableEq X] in
theorem tg_kept {K : Rel} {keep : Eid → Prop} (hK : ∀ a b, K a b → keep a ∧ keep b) {a b : Eid}
    (h : Relation.TransGen K a b) : keep a ∧ keep b := by
  induction h with
  | single h1 => exact hK _ _ h1
  | tail _ h2 ih => exact ⟨ih.1, (hK _ _ h2).2⟩

omit [ModeClass Md] [DecidableEq X] in
/-- **The order of the revaluation is acyclic**: a path of it is program order, or program order,
then SC's order between kept events, then program order; a cycle of the second kind closes into a
cycle of kept events, since program order between kept events is SC's. -/
theorem freeOrd_acyclic (h : Acyclic fun a b => ¬ (gate a ∨ free a) ∧ ¬ (gate b ∨ free b) ∧
      (SC.ord : RE Md X V O).den G a b)
    (hpo : ∀ e, ¬ G.po e e) : Acyclic (G.FreeOrd gate free) := by
  let K : Rel := fun a b => ¬ (gate a ∨ free a) ∧ ¬ (gate b ∨ free b) ∧
    (SC.ord : RE Md X V O).den G a b
  have hK : ∀ a b, K a b → ¬ (gate a ∨ free a) ∧ ¬ (gate b ∨ free b) := fun _ _ h => ⟨h.1, h.2.1⟩
  have hpoK : ∀ a b, ¬ (gate a ∨ free a) → ¬ (gate b ∨ free b) → G.po a b → K a b :=
    fun a b ha hb hab => ⟨ha, hb, SC.po_sub_ord _ _ hab⟩
  have inv : ∀ x y, Relation.TransGen (G.FreeOrd gate free) x y → G.po x y ∨
      ∃ x' y', (x = x' ∨ G.po x x') ∧ Relation.TransGen K x' y' ∧ (y' = y ∨ G.po y' y) := by
    intro x y hxy
    induction hxy with
    | single h1 =>
      rcases h1.2.2 with hk | hp
      · exact .inr ⟨_, _, .inl rfl, .single hk, .inl rfl⟩
      · exact .inl hp
    | tail _ h2 ih =>
      rcases ih with hp | ⟨x', y', hx, hk, hy⟩ <;> rcases h2.2.2 with hk2 | hp2
      · exact .inr ⟨_, _, .inr hp, .single hk2, .inl rfl⟩
      · exact .inl (hp.trans hp2)
      · rcases hy with rfl | hy
        · exact .inr ⟨x', _, hx, hk.tail hk2, .inl rfl⟩
        · have hy' := (tg_kept hK hk).2
          exact .inr ⟨x', _, hx, (hk.tail (hpoK _ _ hy' hk2.1 hy)).tail hk2, .inl rfl⟩
      · rcases hy with rfl | hy
        · exact .inr ⟨x', y', hx, hk, .inr hp2⟩
        · exact .inr ⟨x', y', hx, hk, .inr (hy.trans hp2)⟩
  intro a ha
  rcases inv a a ha with hp | ⟨x', y', hx, hk, hy⟩
  · exact hpo a hp
  · obtain ⟨kx, ky⟩ := tg_kept hK hk
    have hback : y' = x' ∨ G.po y' x' := by
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact .inl rfl
      · exact .inr hy
      · exact .inr hx
      · exact .inr (hy.trans hx)
    rcases hback with rfl | hb
    · exact h _ hk
    · exact h _ (hk.tail (hpoK _ _ ky kx hb))

/-- **The revaluation of the free reads along `l`**: `G.scRev` at the free reads, with `G`'s
coherence. -/
noncomputable def revFree (G : Graph Md X V O) (free : Eid → Prop) (l : List Eid)
    (d : X → V → V) : Graph Md X V O :=
  { G.scRev free l d with co := G.co }

omit [ModeClass Md] [DecidableEq X] in
theorem revFree_lab (l : List Eid) (d : X → V → V) (e : Eid) :
    (G.revFree free l d).lab e = (G.scRev free l d).lab e := rfl

omit [ModeClass Md] [DecidableEq X] in
theorem revFree_same (l : List Eid) (d : X → V → V) : G.SameButRval (G.revFree free l d) :=
  scRev_same

omit [ModeClass Md] [DecidableEq X] in
/-- **SC on the events that are neither gate reads nor free reads gives SC on the events that are
not gate reads, once the free reads are revalued**: each reads from the last write to its location
before it in an order extending SC's order between the kept events and program order. The writes
are kept (gate and free reads write nothing); program order has no cycle (RC11 asks it); under the
rule `forbidden` every free read has a write to its location before it in program order. The
revaluation keeps `G`'s causal axiom when no free read reaches the source of a causal edge along
`po ∪ rf` (`hfc`, `SameButRval.causalAx`): otherwise the only write that order leaves a free read
may be one of a thread spawned unordered after it (`FVM.Tests.Memory.Binding.DRF.Cau`). -/
theorem ScOn.reval_free (hG : G.Wf) (h : G.ScOn src (fun e => ¬ (gate e ∨ free e)))
    (hfree : ∀ r, free r → G.isR r ∧ ¬ G.isW r) (hgate : ∀ e, gate e → ¬ G.isW e)
    (hdisj : ∀ e, free e → ¬ gate e)
    (hpo : ∀ e, ¬ G.po e e)
    (hsrc : src = .anyValue ∨ ∀ r, free r → ∃ w, G.isW w ∧ G.sameLoc r w ∧ G.po w r)
    (hfc : ∀ r a b, free r → G.cau a b → ¬ (r = a ∨ Relation.TransGen G.porf r a))
    (d : X → V → V) :
    ∃ G', G.RevalAt free G' ∧ G'.Wf ∧ G'.ScOn src (fun e => ¬ gate e) := by
  classical
  have hkW : ∀ e, G.isW e → ¬ (gate e ∨ free e) := fun e hw h' =>
    h'.elim (fun hg => hgate e hg hw) (fun hf => (hfree e hf).2 hw)
  have hmemO : ∀ a b, (SC.ord : RE Md X V O).den G a b → G.mem a ∧ G.mem b := by
    intro a b hab
    rcases hab with hab | hab | hab | ⟨-, w0, hrf, hco⟩ | ⟨-, -, hr, hw, -⟩
    · exact mem_of_po (den_po ▸ hab)
    · exact ⟨mem_of_has (hG.rf_dom _ _ hab).2.1, mem_of_has (hG.rf_dom _ _ hab).1⟩
    · exact ⟨mem_of_has (hG.co_dom _ _ hab).1, mem_of_has (hG.co_dom _ _ hab).2.1⟩
    · exact ⟨mem_of_has (hG.rf_dom _ _ hrf).1, mem_of_has (hG.co_dom _ _ hco).2.1⟩
    · exact ⟨mem_of_has hr, mem_of_has hw⟩
  obtain ⟨l, hl⟩ := exists_lin G (G.FreeOrd gate free) (freeOrd_acyclic h.2.2.1 hpo)
    fun a b hab => hab.2.2.elim (fun h' => hmemO a b h'.2.2) mem_of_po
  have hnd := hl.nodup
  have hsame : G.SameButRval (G.revFree free l d) := revFree_same l d
  have hrfF : ∀ r, free r → (G.revFree free l d).rf r =
      lastBefore l (fun w => G.isW w ∧ G.sameLoc r w) r := fun r hr => scRev_rf_of (d := d) hr
  have hrfK : ∀ r, ¬ free r → (G.revFree free l d).rf r = G.rf r := fun r hr =>
    scRev_rf_of_not (d := d) hr
  have hco : (G.revFree free l d).co = G.co := rfl
  have hK : ∀ a b, ¬ (gate a ∨ free a) → ¬ (gate b ∨ free b) →
      (SC.ord : RE Md X V O).den G a b → Before l a b := fun a b ka kb hab =>
    hl.ext a b ⟨fun hg => ka (.inl hg), fun hg => kb (.inl hg), .inl ⟨ka, kb, hab⟩⟩
  have hmemR : ∀ r, G.isR r → r ∈ l := fun r hr => (hl.mem_iff r).mpr (mem_of_has hr)
  -- the revaluation is well formed
  have hW' : (G.revFree free l d).Wf := by
    refine ⟨fun r w hrw => ?_, fun a b hab => ?_, fun a hab => hG.co_irrefl a hab,
      fun a b c h1 h2 => hG.co_trans a b c h1 h2, fun a b ha hb hab hne => ?_⟩
    · rw [hsame.isR_iff, hsame.isW_iff, hsame.sameLoc_iff]
      by_cases hf : free r
      · rw [hrfF r hf] at hrw
        obtain ⟨⟨hw, hlw⟩, -⟩ := lastBefore_some hnd (hmemR r (hfree r hf).1) hrw
        exact ⟨(hfree r hf).1, hw, hlw⟩
      · rw [hrfK r hf] at hrw; exact hG.rf_dom r w hrw
    · rw [hsame.isW_iff, hsame.isW_iff, hsame.sameLoc_iff]; exact hG.co_dom a b hab
    · rw [hsame.isW_iff] at ha hb; rw [hsame.sameLoc_iff] at hab
      exact hG.co_total a b ha hb hab hne
  -- every edge of SC's order between events that are not gate reads is in `l`'s order
  have hord : ∀ a b, ¬ gate a → ¬ gate b →
      (SC.ord : RE Md X V O).den (G.revFree free l d) a b → Before l a b := by
    intro a b ga gb hab
    rcases hab with hab | hab | hab | hab
    · have hp : G.po a b := by rw [← hsame.po_eq]; exact den_po ▸ hab
      exact hl.ext a b ⟨ga, gb, .inr hp⟩
    · change (G.revFree free l d).rf b = some a at hab
      by_cases hf : free b
      · rw [hrfF b hf] at hab
        exact (lastBefore_some hnd (hmemR b (hfree b hf).1) hab).2.1
      · rw [hrfK b hf] at hab
        exact hK a b (hkW a (hG.rf_dom b a hab).2.1) (fun h' => h'.elim gb hf) (.inr (.inl hab))
    · exact hK a b (hkW a (hG.co_dom a b hab).1) (hkW b (hG.co_dom a b hab).2.1)
        (.inr (.inr (.inl hab)))
    · rcases hab with ⟨hne, w0, hrf, hcw⟩ | ⟨hne, hrf, hR, hW, hlc⟩
      · have hR : G.isR a := by
          by_cases hf : free a
          · exact (hfree a hf).1
          · rw [hrfK a hf] at hrf; exact (hG.rf_dom a w0 hrf).1
        by_cases hf : free a
        · rw [hrfF a hf] at hrf
          obtain ⟨⟨-, hl0⟩, -, hmax⟩ := lastBefore_some hnd (hmemR a hR) hrf
          have hb := (hl.mem_iff b).mpr (mem_of_has (hG.co_dom _ _ hcw).2.1)
          rcases before_total (hmemR a hR) hb hne with h1 | h1
          · exact h1
          · exfalso
            have hwb : Before l w0 b := hK w0 b (hkW w0 (hG.co_dom _ _ hcw).1)
              (hkW b (hG.co_dom _ _ hcw).2.1) (.inr (.inr (.inl hcw)))
            rcases hmax b ⟨(hG.co_dom _ _ hcw).2.1, sameLoc_trans hl0 (hG.co_dom _ _ hcw).2.2⟩
              h1 with rfl | h2
            · exact before_irrefl hnd hwb
            · exact before_asymm hnd h2 hwb
        · rw [hrfK a hf] at hrf
          exact hK a b (fun h' => h'.elim ga hf) (hkW b (hG.co_dom _ _ hcw).2.1)
            (.inr (.inr (.inr (.inl ⟨hne, w0, hrf, hcw⟩))))
      · have hW' := (hsame.isW_iff b).mp hW
        have hl' := (hsame.sameLoc_iff a b).mp hlc
        have hR' := (hsame.isR_iff a).mp hR
        by_cases hf : free a
        · rw [hrfF a hf] at hrf
          rcases before_total (hmemR a hR') ((hl.mem_iff b).mpr (mem_of_has hW')) hne with
            h1 | h1
          · exact h1
          · exact absurd h1 (lastBefore_none (hmemR a hR') hrf hnd ⟨hW', hl'⟩)
        · rw [hrfK a hf] at hrf
          exact hK a b (fun h' => h'.elim ga hf) (hkW b hW')
            (.inr (.inr (.inr (.inr ⟨hne, hrf, hR', hW', hl'⟩))))
  refine ⟨G.revFree free l d, ⟨hco, fun e he => hrfK e he, fun e => ?_⟩, hW', ?_, ?_, ?_, ?_,
    hsame.causalAx (fun e he => hrfK e he) h.2.2.2.2 hfc⟩
  · by_cases hf : free e
    · rcases hsame e with h' | h'
      · exact .inl h'
      · exact .inr ⟨hf, h'⟩
    · exact .inl (scRev_lab_of_not hf)
  · -- values along reads-from
    intro r w hrw
    rw [hsame.bind_wval]
    by_cases hf : free r
    · rw [hrfF r hf] at hrw
      obtain ⟨⟨hw, -⟩, -⟩ := lastBefore_some hnd (hmemR r (hfree r hf).1) hrw
      obtain ⟨lr, hlr, hR⟩ := (hfree r hf).1
      obtain ⟨x, v, hx, hv⟩ := Lab.read_cases hR
      obtain ⟨lw, hlw, hWw⟩ := hw
      obtain ⟨vw, hvw⟩ := wval_isSome hWw
      rw [revFree_lab, scRev_lab_of hf, hlr, Option.map_some, Option.bind_some,
        Lab.mapRval_eq hx hv, Lab.rval_setRval hR, hlw, Option.bind_some, hvw]
      unfold scVal
      rw [hrw]; simp [hlw, hvw]
    · rw [hrfK r hf] at hrw
      rw [revFree_lab, scRev_lab_of_not hf]
      exact h.1 r w hrw
  · -- the rule for sourceless reads
    cases src with
    | anyValue => trivial
    | forbidden =>
      have hall := hsrc.resolve_left (by intro h'; cases h')
      intro r hr
      by_cases hf : free r
      · rw [hrfF r hf]
        obtain ⟨w, hw, hlw, hpw⟩ := hall r hf
        cases hlb : lastBefore l (fun w => G.isW w ∧ G.sameLoc r w) r with
        | none =>
          exact absurd (hl.ext w r ⟨fun hg => hgate w hg hw, fun hg => hdisj r hf hg,
            .inr hpw⟩) (lastBefore_none (hmemR r (hfree r hf).1) hlb hnd ⟨hw, hlw⟩)
        | some _ => rfl
      · rw [hrfK r hf]; exact h.2.1 r ((hsame.isR_iff r).mp hr)
  · -- acyclicity between events that are not gate reads
    exact fun a ha => before_irrefl hnd (before_of_transGen hnd
      (fun _ _ ⟨ga, gb, hab⟩ => hord _ _ ga gb hab) ha)
  · -- update atomicity
    rintro c ⟨c', hc, e, hfr, hce⟩
    obtain ⟨rfl, hU⟩ := den_filt.mp hc
    have hUa : G.has Lab.isU c := (hsame.has_iff Lab.rvalBlind_isU c).mp hU
    have hWc : G.isW c := let ⟨lc, hlc, hu⟩ := hUa; ⟨lc, hlc, Lab.isU_isW hu⟩
    have kc := hkW c hWc
    have hnf : ¬ free c := fun hf => kc (.inr hf)
    refine h.2.2.2.1 c ⟨c, den_filt.mpr ⟨rfl, hUa⟩, e, ?_, hce⟩
    rcases hfr with ⟨hne, w0, hrf, hcw⟩ | ⟨hne, hrf, hR, hW, hlc⟩
    · rw [hrfK c hnf] at hrf; exact .inl ⟨hne, w0, hrf, hcw⟩
    · rw [hrfK c hnf] at hrf
      exact .inr ⟨hne, hrf, (hsame.isR_iff c).mp hR, (hsame.isW_iff e).mp hW,
        (hsame.sameLoc_iff c e).mp hlc⟩

end Free

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

section Main
variable [ScLaws Md] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {gate free : Eid → Prop}

/-- **DRF-SC with locks and free reads, in the general fragment**: an RC11-consistent race-free
graph in the general fragment of locks (`Graph.LockModes`, atomic accesses to one location possibly
apart), its free reads treated as gate reads in the fragment and the order, no reads-from edge of
which is an apart race, has a revaluation of its free reads (each from the last write before it in
an order extending SC's order and program order) that is SC but at its gate reads
(`drf_sc_lockA`, then `Graph.ScOn.reval_free`). A free read may race apart with a write it does not
read from: its value is ignored, and the revaluation replaces it. -/
theorem drf_sc_lock_freeA (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockModes ord (fun e => gate e ∨ free e))
    (hord : G.OrdFree rs ord (fun e => gate e ∨ free e)) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) (hdisj : ∀ e, free e → ¬ gate e)
    (hsrc : src = .anyValue ∨ ∀ r, free r → ∃ w, G.isW w ∧ G.sameLoc r w ∧ G.po w r)
    (hfc : ∀ r a b, free r → G.cau a b → ¬ (r = a ∨ Relation.TransGen G.porf r a))
    (d : X → V → V) :
    ∃ G', G.RevalAt free G' ∧ G'.Wf ∧ G'.ScOn src (fun e => ¬ gate e) :=
  (drf_sc_lockA hrs hG (Coh.of_rc11 hc) hsync hord hfree hrfa).reval_free hG
    (fun r hr => let h := hsync.gate r (.inr hr); ⟨h.1, h.2.1⟩)
    (fun e he => (hsync.gate e (.inl he)).2.1) hdisj
    (fun e he => hb_irrefl hrs.back hG hc e (RC11.po_sub_hb rs _ _ he)) hsrc hfc d

/-- **DRF-SC with locks and free reads**: an RC11-consistent race-free graph in the fragment of
locks, its free reads treated as gate reads in the fragment and the order, has a revaluation of
its free reads that is SC but at its gate reads. The case of `drf_sc_lock_freeA` with no two
atomic accesses to one location apart (`Graph.LockSync`), where race-freedom gives that no
reads-from edge is an apart race (`RaceFree.rfApartFree`). -/
theorem drf_sc_lock_free (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockSync ord (fun e => gate e ∨ free e))
    (hord : G.OrdFree rs ord (fun e => gate e ∨ free e)) (hfree : G.RaceFree rs)
    (hdisj : ∀ e, free e → ¬ gate e)
    (hsrc : src = .anyValue ∨ ∀ r, free r → ∃ w, G.isW w ∧ G.sameLoc r w ∧ G.po w r)
    (hfc : ∀ r a b, free r → G.cau a b → ¬ (r = a ∨ Relation.TransGen G.porf r a))
    (d : X → V → V) :
    ∃ G', G.RevalAt free G' ∧ G'.Wf ∧ G'.ScOn src (fun e => ¬ gate e) :=
  drf_sc_lock_freeA hrs hG hc hsync.toLockModes hord hfree (hfree.rfApartFree hsync.nap) hdisj
    hsrc hfc d

/-- **With no gate read, the revaluation of the free reads is SC**, in the general fragment. -/
theorem drf_sc_lock_free_nogateA (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockModes ord free) (hord : G.OrdFree rs ord free) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs)
    (hsrc : src = .anyValue ∨ ∀ r, free r → ∃ w, G.isW w ∧ G.sameLoc r w ∧ G.po w r)
    (hfc : ∀ r a b, free r → G.cau a b → ¬ (r = a ∨ Relation.TransGen G.porf r a))
    (d : X → V → V) :
    ∃ G', G.RevalAt free G' ∧ G'.Wf ∧ (SC.cat : Cat Md X V O).cons src G' := by
  have hsync' : G.LockModes ord (fun e => False ∨ free e) :=
    ⟨hsync.sync, fun e he => hsync.gate e (he.resolve_left id)⟩
  have hord' : G.OrdFree rs ord (fun e => False ∨ free e) := fun a b hne hl hw ho ha hb =>
    hord a b hne hl hw ho (fun h' => ha (.inr h')) (fun h' => hb (.inr h'))
  obtain ⟨G', hrev, hW', hon⟩ := drf_sc_lock_freeA (gate := fun _ => False) hrs hG hc hsync' hord'
    hfree hrfa (fun _ _ h => h) hsrc hfc d
  exact ⟨G', hrev, hW', scOn_true_iff.mp hon⟩

/-- **With no gate read, the revaluation of the free reads is SC**: the case of
`drf_sc_lock_free_nogateA` with no two atomic accesses to one location apart. -/
theorem drf_sc_lock_free_nogate (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockSync ord free) (hord : G.OrdFree rs ord free) (hfree : G.RaceFree rs)
    (hsrc : src = .anyValue ∨ ∀ r, free r → ∃ w, G.isW w ∧ G.sameLoc r w ∧ G.po w r)
    (hfc : ∀ r a b, free r → G.cau a b → ¬ (r = a ∨ Relation.TransGen G.porf r a))
    (d : X → V → V) :
    ∃ G', G.RevalAt free G' ∧ G'.Wf ∧ (SC.cat : Cat Md X V O).cons src G' :=
  drf_sc_lock_free_nogateA hrs hG hc hsync.toLockModes hord hfree (hfree.rfApartFree hsync.nap)
    hsrc hfc d

end Main

end FVM.Memory.Binding
