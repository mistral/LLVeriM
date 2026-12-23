import FVM.Libraries.Memory.WeakModels.Rvwmo
import FVM.Libraries.Memory.WeakModels.RC11
import FVM.Tests.Memory.WeakModels.Rvwmo.PorfAcyclic

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: across a mode map

Modes, threads and litmus shapes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`. `lb_data_forbidden`
and `mp_allowed`: `FVM.Tests.Memory.WeakModels.Rvwmo.PorfAcyclic`.
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (Allowed not_allowed_of_verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model

/-! ## Across a mode map -/

/-- A mode reduced to what the models read: its annotations, the pairs of access kinds it orders as
a fence, exclusivity, dependencies and pairing. -/
structure ClsMd where
  /-- releases -/
  rel : Bool
  /-- acquires -/
  acq : Bool
  /-- sequentially consistent -/
  sc : Bool
  /-- the pairs of access kinds a fence of the mode orders -/
  orders : AccKind → AccKind → Bool
  /-- exclusive -/
  excl : Bool
  /-- the dependencies -/
  deps : List (DepKind × Nat)
  /-- the paired read -/
  pair? : Option Nat

/-- Every classified mode is atomic, as every `RvMd` is; no two are apart. -/
instance : ModeClass ClsMd where
  atomic _ := true
  rel := ClsMd.rel
  acq := ClsMd.acq
  sc := ClsMd.sc
  orders := ClsMd.orders
  excl := ClsMd.excl
  deps := ClsMd.deps
  pair? := ClsMd.pair?

/-- the classification of a mode -/
def cls (m : RvMd) : ClsMd :=
  ⟨ModeClass.rel m, ModeClass.acq m, ModeClass.sc m, ModeClass.orders m, ModeClass.excl m,
    ModeClass.deps m, ModeClass.pair? m⟩

/-- `cls` keeps what RC11 reads. -/
theorem cls_preserves : ModeClass.Preserves cls := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- `cls` keeps what an ordering model reads. -/
theorem cls_preservesOrd : ModeClass.PreservesOrd cls :=
  cls_preserves.toOrd (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ => rfl)

/-- RVWMO over the classified modes is RVWMO over `RvMd`. -/
example : (Rvwmo.cat : Cat ClsMd Nat Nat Empty).comap cls = rv := Rvwmo.comap_cat cls_preservesOrd

/-- RC11 too. -/
example : (RC11.cat11 : Cat ClsMd Nat Nat Empty).comap cls = RC11.cat11 :=
  RC11.comap_cat11 cls_preserves

/-- **`LB+datas`, classified, is forbidden**: the dependencies carry over. -/
theorem lbData_cls (G : Graph RvMd Nat Nat Empty) (hthr : G.thr = annot lb (data := lbD))
    (hG : G.Wf) : ¬ (Rvwmo.cat : Cat ClsMd Nat Nat Empty).cons .forbidden (G.mapMd cls) :=
  fun hc => lb_data_forbidden ⟨G, hthr, hG, (fun _ h => by cases h),
    (Rvwmo.cons_mapMd cls_preservesOrd _ _).mp hc⟩

/-- **`SB+fence.rw.rws`, classified, is forbidden**: the fence orders carry over. -/
theorem sbF_cls (G : Graph RvMd Nat Nat Empty) (hthr : G.thr = annot sbF) (hG : G.Wf) :
    ¬ (Rvwmo.cat : Cat ClsMd Nat Nat Empty).cons .forbidden (G.mapMd cls) :=
  fun hc => (not_allowed_of_verdict (by decide +kernel) : ¬ Allowed .forbidden rv (annot sbF) [])
    ⟨G, hthr, hG, (fun _ h => by cases h), (Rvwmo.cons_mapMd cls_preservesOrd _ _).mp hc⟩

/-- **Two split increments both succeeding from `0`, classified, are forbidden**: exclusivity and
the pairing carry over. -/
theorem lrsc2_cls (G : Graph RvMd Nat Nat Empty) (hthr : G.thr = annot lrsc2 (rmw := lrscD))
    (hG : G.Wf) : ¬ (Rvwmo.cat : Cat ClsMd Nat Nat Empty).cons .forbidden (G.mapMd cls) :=
  fun hc => (not_allowed_of_verdict (by decide +kernel) :
      ¬ Allowed .forbidden rv (annot lrsc2 (rmw := lrscD)) [])
    ⟨G, hthr, hG, (fun _ h => by cases h), (Rvwmo.cons_mapMd cls_preservesOrd _ _).mp hc⟩

/-- **`MP`, classified, stays allowed.** -/
theorem mp_cls : ∃ G : Graph RvMd Nat Nat Empty, G.thr = annot mp ∧ G.Wf ∧
    (Rvwmo.cat : Cat ClsMd Nat Nat Empty).cons .forbidden (G.mapMd cls) :=
  let ⟨G, hthr, hG, _, hc⟩ := mp_allowed
  ⟨G, hthr, hG, (Rvwmo.cons_mapMd cls_preservesOrd _ _).mpr hc⟩

end FVM.Tests.Memory.WeakModels.Rvwmo
