import FVM.Tests.Concurrency.PoolLogic.RdvRule
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Spec

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.RdvRule.Spec`: the meeting rule's front end

The two-thread exchange of the meeting rule's tests (`RdvRule.Exchange`: main creates a strict
rendezvous and spawns `A` and `B`, which meet and swap their inputs), its program and assertions
reused, specified by its parts (`RdvSpec`) and turned into the pool specification by
`RdvSpec.toRdvPSpec`. What the front end derives is not written here: stability at the rendezvous
requests' assertions (only `stableInv`, `stablePost` and `stableWt`, each the identity since the
assertions read no memory), and how each step ends (`ends`, from the triple's postcondition
`rdvNextAssn`, which carries `RdvEndOk`). The results are the direct specification's: `A` ends
with `B`'s input and `B` with `A`'s (`a_result`, `b_result`), and no rendezvous fault is reached
(`no_bar_fault`), under every schedule.
-/

namespace FVM.Tests.Concurrency.PoolLogic.RdvSpec

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule

/-- **The exchange's specification by its parts**, for inputs `v`: the step triples from what each
step ends in (`Exchange.nx_ok`, `Exchange.end_ok`), assertions stable since they read no memory,
and the leave of the meeting as the direct specification's (`Exchange.spec`). -/
def spec (v : Nat → Nat) : RdvSpec (Exchange.prog v) Unit where
  S := S0
  Inv := Exchange.Iv v
  Post := Exchange.Po v
  Wt := Exchange.Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact (LTriple.pure (Q := rdvNextAssn (Exchange.Iv v) (Exchange.Po v) (Exchange.Wt' v) L i x
        V) (Exchange.nxOf v i c)).conseq
      (fun o s hi a h => rdvNextAssn_of_nxK (Exchange.end_ok v i V c h.1)
        (Exchange.nx_ok v i x V c o s hi a h))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  gathered := (Exchange.spec v).ob

/-- **The invariant at the start**, main alone, holding no slot and owning nothing
(`RdvSpec.init`). -/
theorem start_inv (v : Nat → Nat) (po : POrc) :
    PInv (spec v).toRdvPSpec po ((KG Exchange.K).start ()) Exchange.k₀ := by
  refine RdvSpec.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (Exchange.IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **`A` ends with `B`'s input**, under every schedule. -/
theorem a_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat Exchange.K Nat} (hr : Reach (Exchange.prog v) po Exchange.k₀ l k)
    {th : Thr TM TM Nat Exchange.K Nat} {y : Nat} (hth : k.get Exchange.tA = some th)
    (hd : th.status = .done y) (hj : th.joined = false) : y = v 1 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v).toRdvPSpec (start_inv v po) hr hth hd hj
  rw [own_elim hown fun _ h => h.1]; exact ite_eq_left rfl

/-- **`B` ends with `A`'s input**, under every schedule. -/
theorem b_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat Exchange.K Nat} (hr : Reach (Exchange.prog v) po Exchange.k₀ l k)
    {th : Thr TM TM Nat Exchange.K Nat} {y : Nat} (hth : k.get Exchange.tB = some th)
    (hd : th.status = .done y) (hj : th.joined = false) : y = v 0 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v).toRdvPSpec (start_inv v po) hr hth hd hj
  rw [own_elim hown fun _ h => h.1]
  unfold Exchange.res; rw [ite_eq_right Exchange.tA_ne_tB.symm, ite_eq_left rfl]

/-- **No rendezvous fault, `stuck` included, under every schedule.** -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat Exchange.K Nat} {i b : Tid} {why : BarFail}
    (hr : Reach (Exchange.prog v) po Exchange.k₀ l k)
    (he : MoveFault (Exchange.prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v).toRdvPSpec (start_inv v po) hr he

end FVM.Tests.Concurrency.PoolLogic.RdvSpec
