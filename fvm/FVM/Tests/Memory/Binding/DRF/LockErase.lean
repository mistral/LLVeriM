import FVM.Libraries.Memory.Binding.DRF.LockErase
import FVM.Tests.Memory.Binding.DRF.LockToy

/-!
# Tests of `DRF.LockErase`: the hypothesis with gate reads from the plain one

* **With no gate read the conditions hold** (`erased_nogate`): every graph is its own erasure,
  with the same happens-before, so the plain hypothesis of a program (`ScRuleFree`, its
  revaluations SC but for the causal axiom, `Graph.ScOnO`, which the execution keeps) gives the
  hypothesis with gate reads, for the empty set of gate reads.
* **On the toy mutex of `FVM.Tests.Memory.Binding.DRF.LockToy`** (`toy_ruleGateFree`): the theorem's
  hypothesis `ScRuleGateFree` for the binding's runs follows from the plain hypothesis of the erased
  program once the erasures of its runs are given (a program condition), with the same
  happens-before between kept events; the toy's failed attempts acquire, so a program with a failed
  attempt does not meet the program condition, and the test shows the plumbing only; its failed
  attempts write nothing and race with nothing.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.LockErase

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Tests.Memory.Binding.DRF
open FVM.Tests.Memory.Binding.DRF.LockRule
open FVM.Tests.Memory.Binding.DRF.LockToy

/-- A graph is its own erasure when every event is kept. -/
theorem erased_refl {G : FVM.Tests.Concurrency.Model.Gr} {keep : Eid → Prop} (hk : ∀ e, keep e) : G.Erased keep G id :=
  ⟨fun e' hm => ⟨e', hk e', hm, rfl⟩, fun _ _ _ _ _ _ h => h, fun _ _ => rfl,
    fun r _ => by show G.rf r = _; cases G.rf r <;> rfl, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fun _ _ _ _ h => h⟩

/-- **With no gate read, the plain hypothesis gives the one with gate reads.** -/
theorem erased_nogate (P : (Eid → Option L) → Prop) (ok : L → Prop)
    (h : ScRuleFree P (fun E : Gr => E.ScOnO .forbidden fun _ => True) RC11.rs11 ok) :
    ScRuleGateFree P (fun _ _ => False) .forbidden RC11.rs11 ok :=
  scRuleGateFree_of_erased P P (fun _ _ => False)
    (fun H hP hW => ⟨H, id, hP, hW, erased_refl fun _ h => h, fun _ _ _ _ _ _ => Iff.rfl⟩)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim) h

/-- **On the toy mutex**: given the erasures of its runs, with the same happens-before between kept
events, the plain hypothesis of the erased program gives `ScRuleGateFree` for the binding's
runs: failed attempts are reads of `m`, which write nothing, and race with nothing, since the only
plain access to `m` is its initialisation, before every attempt (`take_nr`'s argument). -/
theorem toy_ruleGateFree {pick : {β : Type} → (q : MReq β) → Nat → bR.D.Ch q}
    (PE : (Eid → Option L) → Prop)
    (hP : ∀ H : FVM.Tests.Concurrency.Model.Gr, bR.RunLabs mutexProg pick (.root 0) H.lab → H.Wf →
      ∃ (E : FVM.Tests.Concurrency.Model.Gr) (f : Eid → Eid), PE E.lab ∧ E.Wf ∧
        H.Erased (fun e => ¬ mgate H.lab e) E f ∧
        H.HbErased RC11.rs11 (fun e => ¬ mgate H.lab e) E f)
    (hsc : ScRuleFree PE (fun E : Gr => E.ScOnO .forbidden fun _ => True) RC11.rs11
      (Lab.ReadsVal 7)) :
    ScRuleGateFree (bR.RunLabs mutexProg pick (.root 0)) mgate .forbidden RC11.rs11
      (Lab.ReadsVal 7) := by
  refine scRuleGateFree_of_erased _ PE mgate hP (fun H _ e ⟨v, _, hv⟩ ⟨l, hl, hw⟩ => ?_)
    (fun H hR _ g b hg hrace => ?_) hsc
  · rw [hv] at hl; cases hl; cases hw
  · have hP := runLabs_mutex hR
    obtain ⟨v, -, hv⟩ := hg
    obtain ⟨-, ⟨x, hxg, hxb⟩, -, hat, hab, hba⟩ := hrace
    have hx : x = 3 := by simpa [Graph.loc?, hv, Lab.loc?] using hxg.symm
    subst hx
    have hga : H.IsAtomic g := ⟨_, hv, rfl⟩
    have hpo : ∀ c, H.loc? c = some 3 → c.tid ≠ 0 → hb11 H ⟨0, 1⟩ c := fun c hc h0 => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (mem_of_loc? hc)
      exact RC11.po_sub_hb _ _ _ (init_po hP hl h0 (Nat.le_refl 1))
    have hg0 : g.tid ≠ 0 := fun h0 => by
      rcases tid0 hP hv h0 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    rcases at_m hP hxb with rfl | ⟨-, hba'⟩
    · exact hba (hpo g hxg hg0)
    · exact hat ⟨hga, hba'⟩

end FVM.Tests.Memory.Binding.DRF.LockErase
