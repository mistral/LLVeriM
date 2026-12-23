import FVM.Libraries.Memory.Binding.Safe
import FVM.Libraries.Memory.Binding.Sim
import FVM.Libraries.Memory.Binding.DRF.Rule
import FVM.Libraries.Concurrency.PoolLogic.LogicAfterUB

/-!
# The chain from a proof of a sequential program to the safety judgement

A program proved in the pool's logic is a program over a sequential memory that logs its accesses
(`p`); the safety judgement is about a program over a memory that guesses its reads (`q`), judged
on its runs' logs by a binding (`Binding.Safe`). **The chain** (`Binding.safe_of_chain`) concludes
`b.Safe q k₀` from four links, each a hypothesis here:

1. **`p` reports no UB and has no consistent run with a fault of kind `unsupported`** under some
   judgement (`keep'`, `drop'`, `Mdl'`): what a proof of `p` in the pool's logic gives, for every
   model (no reachable fault of kind `ub` or `unsupported`).
2. **Race freedom of the SC executions** of the label functions of the logs the judgement judges
   (`SafeLogs`, `LogLabs`): given that `p`'s runs realize them (`ScRealized`, from `Realizes`,
   `FVM.Libraries.Memory.Binding.Sim`), the logic's race freedom gives `Free` of each (`ScFree`; the
   form of `PSpec.scRaceFreeA_modes` applied to its realizability hypothesis).
3. **DRF-SC for the binding's model over those logs** (`Binding.DrfSc`): race freedom of the SC
   executions gives every log consistent as a whole the property `RF` (race freedom, and SC).
4. **The simulation** (`SimUB` and `SimFault .unsupported`, `FVM.Libraries.Memory.Binding.Safe`):
   `q`'s runs that report UB, or end `unsupported`, consistent and `RF`, are matched by `p`'s.

Links 2 and 3 give that every consistent run of `q` satisfies `RF` (`Binding.consRF_of_drfSc`), and
the transfer (`Binding.safe_of_sim`) gives the judgement from links 1 and 4.

**From a proof of `p` in the pool's logic** (`Binding.safe_of_chain_pspec`): a `PSpec` of `p` whose
error assertion is `kindQE` and whose invariant holds at the start at every oracle gives link 1
(`PSpec.not_reportsJ_ubAlways`, and `PSpec.noFault` for `unsupported`). With the guard discipline
(`PSpec.Guarded`, `PSpec.AtomIn`, `NoReuse`) it also gives the race freedom of the SC executions
`p`'s runs realize (`PSpec.scRaceFreeA_modes`), so `Binding.safe_of_chain_guarded` asks only for the
realizability, DRF-SC and the simulations.

**Under the race rule** (`Binding.safe_of_chain_rule`): for a binding to RC11 under a convention for
the initial state (`InitConv`), judged under the rule (`Binding.raceVal`), DRF-SC over the judged
logs is `Binding.drf_sc_ruleAOf` (`Binding.consRF_of_ruleA`). It asks for the race freedom of the SC
executions under the rule with the judged logs' label functions (`ScRuleGateFreeA`), not of the
plain SC executions, and for the fragment's conditions on each judged log (`Binding.RuleFrag`): the
realizability of plain SC graphs does not give the first (`FVM.Libraries.Memory.Binding.Sim`, "Under
the race rule this route stops"), so that route takes it as a hypothesis.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

section Sc

variable {σ μ ε E C R X V Md O : Type}

/-- **The SC executions of the label functions `Labs` are realized by `p`'s runs** from `k₀`: every
well-formed graph with such labels that SC accepts (sources as `src` says) is realized by a run
(`Realizes`). -/
def ScRealized (p : Prog σ μ ε E C R (Access X V Md)) (k₀ : Cfg σ μ E C R) (obs : E → Option O)
    (Labs : (Eid → Option (Lab Md X V O)) → Prop) (src : Sourceless) : Prop :=
  ∀ H : Graph Md X V O, Labs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H →
    Realizes p k₀ obs H

/-- **The SC executions of the label functions `Labs` satisfy `Free`**: every well-formed graph
with such labels that SC accepts (sources as `src` says). -/
def ScFree (Labs : (Eid → Option (Lab Md X V O)) → Prop) (src : Sourceless)
    (Free : Graph Md X V O → Prop) : Prop :=
  ∀ H : Graph Md X V O, Labs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H → Free H

end Sc

/-! ## The sequential program's link from a proof in the pool's logic -/

section Reach

variable {σ μ ε E C R M : Type} {keep drop : Ev E M → Bool} {Mdl : RunModel (Ev E M)}
  {p : Prog σ μ ε E C R M} {k₀ : Cfg σ μ E C R}

/-- **Without a reachable fault of kind `ub` or `κ`, no consistent run has a fault of kind `κ`**:
a run with silenced threads silences none (`ReachJ.nil_of_reach`), so its only fault is the one
that ends it, taken from a configuration reached by `Reach`. -/
theorem NoFault.of_reach {κ : ErrKind}
    (hub : ∀ po l k i l' f k', Reach p po k₀ l k → MoveFault p po k i l' f k' →
      f.kind p.kind p.poolKinds ≠ .ub)
    (hκ : ∀ po l k i l' f k', Reach p po k₀ l k → MoveFault p po k i l' f k' →
      f.kind p.kind p.poolKinds ≠ κ) :
    NoFault κ keep drop Mdl p k₀ := by
  intro po L A hs _ x hx
  cases hs with
  | reach hr =>
    rw [ReachJ.nil_of_reach (hub po) hr] at hx
    cases hx
  | ends hr _ he _ =>
    have hA := ReachJ.nil_of_reach (hub po) hr
    subst hA
    rw [List.mem_singleton] at hx
    subst hx
    exact hκ po _ _ _ _ _ _ hr.reach he

end Reach

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory

section Logic

open MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type} {p : Prog σ μ ε E C R M}
  {K : PGhost X σ μ E C R Blk Loc Cell Info} {k₀ : Cfg σ μ E C R}

/-- **A program the logic proves safe has no consistent run with a fault of a kind it does not
allow** (`ub` or `unsupported`, `ErrKind.allowed`), for every filter and model, when its invariant
holds at the start at every oracle: every fault it reaches is a thread error of an allowed kind
(`fault_kind`). -/
theorem PSpec.noFault (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) (h₀ : ∀ po, ∃ g₀ : K.St, PInv sp po g₀ k₀)
    {κ : ErrKind} (hκ : κ.allowed = false) (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M)) :
    NoFault κ keep drop Mdl p k₀ :=
  NoFault.of_reach (fun po => let ⟨_, h⟩ := h₀ po; sp.fault_not_ub hQE h)
    fun po _ _ _ _ _ _ hr he hk => by
      obtain ⟨_, h⟩ := h₀ po
      obtain ⟨e, rfl, ha⟩ := fault_kind sp hQE h hr he
      have he' : p.kind e = κ := hk
      rw [he', hκ] at ha
      cases ha

end Logic

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X]
  (b : Binding Q Err E Md X V O)

/-- **The logs the safety judgement judges**: of a run of `q` from `k₀` with silenced threads, a
faulting move's writes optional and the accesses of a move that faults whatever its oracle optional
too (`RunJ (Judge.ubAlways notWrite notAccess)`), at some oracle. -/
def SafeLogs {σ μ ε C R : Type} (q : Prog σ μ ε E C R (Access X V b.AMd)) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∃ po A, RunJ (Judge.ubAlways notWrite notAccess q po) q po k₀ L A

/-- **DRF-SC for the binding's model over a set of logs**: when the SC executions of the label
functions of `Logs` satisfy `Free` (`ScFree`), every log of `Logs` consistent as a whole satisfies
`RF`. -/
def DrfSc (Logs : List (Ev E (Access X V b.AMd)) → Prop) (src : Sourceless)
    (Free : Graph Md X V O → Prop) (RF : List (Ev E (Access X V b.AMd)) → Prop) : Prop :=
  ScFree (b.LogLabs Logs) src Free → ∀ L, Logs L → b.WCons L → RF L

variable {b} {σ μ ε C R : Type} {q : Prog σ μ ε E C R (Access X V b.AMd)} {k₀ : Cfg σ μ E C R}
  {src : Sourceless} {Free : Graph Md X V O → Prop} {RF : List (Ev E (Access X V b.AMd)) → Prop}

/-- **Every consistent run satisfies `RF`**, from DRF-SC over the judged logs and the race freedom
of their SC executions. -/
theorem consRF_of_drfSc (hdrf : b.DrfSc (b.SafeLogs q k₀) src Free RF)
    (hsc : ScFree (b.LogLabs (b.SafeLogs q k₀)) src Free) :
    ConsRF notWrite notAccess b.wholeModel q k₀ RF :=
  fun po L A hr hm => hdrf hsc L ⟨po, A, hr⟩ hm

/-- **The chain**: `q` is safe for the binding, from
* `hseq`, `hseqU`: the sequential program `p` reports no UB under its judgement, and none of its
  consistent runs has a fault of kind `unsupported`;
* `hreal`: `p`'s runs realize the SC executions of the judged logs' label functions;
* `hfree`: race freedom of the SC executions that `p`'s runs realize;
* `hdrf`: DRF-SC for the binding's model over the judged logs;
* `hsim`, `hsimU`: the simulations of `q`'s consistent, `RF` runs that report UB, or have a fault
  of kind `unsupported`, by `p`'s;
* `herr`: no consistent run of `q` raises an error on its graph, a race's or a flag's, that is not
  allowed (`NoGraphErr`; `NoGraphErr.of_allowed` for a rule and flags that raise none). -/
theorem safe_of_chain {σ' μ' ε' E' C' R' : Type} {p : Prog σ' μ' ε' E' C' R' (Access X V Md)}
    {k₀' : Cfg σ' μ' E' C' R'} {keep' drop' : Ev E' (Access X V Md) → Bool}
    {Mdl' : RunModel (Ev E' (Access X V Md))} {obs : E' → Option O}
    (hseq : ∀ po, ¬ ReportsJ (Judge.ubAlways keep' drop' p po) Mdl' p po k₀')
    (hseqU : NoFault .unsupported keep' drop' Mdl' p k₀')
    (hreal : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src)
    (hfree : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src →
      ScFree (b.LogLabs (b.SafeLogs q k₀)) src Free)
    (hdrf : b.DrfSc (b.SafeLogs q k₀) src Free RF)
    (hsim : SimUB notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (hsimU : SimFault .unsupported notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (herr : b.NoGraphErr q k₀) : b.Safe q k₀ :=
  safe_of_sim hseq hseqU hsim hsimU (consRF_of_drfSc hdrf (hfree hreal)) herr

section Logic

open MemModel

variable {μ' Blk Cell Info Γ : Type} {Op : Type → Type} {Err' : Type}
  [MemModel μ' Blk X Cell Info Γ Op Err'] {σ' ε' E' C' R' X' : Type}
  {p : Prog σ' μ' ε' E' C' R' (Access X V Md)} {k₀' : Cfg σ' μ' E' C' R'}
  {keep' drop' : Ev E' (Access X V Md) → Bool} {Mdl' : RunModel (Ev E' (Access X V Md))}
  {obs : E' → Option O}

/-- **The chain from a proof of the sequential program in the pool's logic**: link 1 from a `PSpec`
of `p` whose error assertion is `kindQE` and whose invariant holds at the start at every oracle
(`PSpec.not_reportsJ_ubAlways`, `PSpec.noFault`); the realizability, the race freedom of the
realized SC executions, DRF-SC, the simulations and the graph errors as in `safe_of_chain`. -/
theorem safe_of_chain_pspec {K : PGhost X' σ' μ' E' C' R' Blk X Cell Info} (sp : PSpec p X' K)
    {tp : SEAssn Blk X Cell Info ε' σ' E'} (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp)
    (h₀ : ∀ po, ∃ g₀ : K.St, PInv sp po g₀ k₀')
    (hreal : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src)
    (hfree : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src →
      ScFree (b.LogLabs (b.SafeLogs q k₀)) src Free)
    (hdrf : b.DrfSc (b.SafeLogs q k₀) src Free RF)
    (hsim : SimUB notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (hsimU : SimFault .unsupported notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (herr : b.NoGraphErr q k₀) : b.Safe q k₀ :=
  safe_of_chain (fun po => let ⟨_, h⟩ := h₀ po; sp.not_reportsJ_ubAlways hQE h keep' drop' Mdl')
    (sp.noFault hQE h₀ rfl keep' drop' Mdl') hreal hfree hdrf hsim hsimU herr

/-- **And with the guard discipline**, the race freedom of the SC executions `p`'s runs realize
(`PSpec.scRaceFreeA_modes`): the ownership-transfer discipline (`PSpec.Guarded`: the accesses to
the shared cells atomic, every write to a guard an update, taking and depositing through acquiring
and releasing updates of the guard), the atomic accesses to each location in one class of modes no
two of which are apart (`PSpec.AtomIn`, which with the discipline writes the guards in modes that
act together, `PSpec.AtomIn.guardModes`), and no block reused (`NoReuse`), at the join
permissions. What is left: the realizability,
DRF-SC over the judged logs from that race freedom (`RaceFreeA rs`), the simulations and the
graph errors. -/
theorem safe_of_chain_guarded [ModeClass Md] (sp : PSpec p X')
    {tp : SEAssn Blk X Cell Info ε' σ' E'} (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp)
    (h₀ : ∀ po, ∃ g₀ : Ghost X', PInv sp po g₀ k₀') {Sh : X → Prop} {gd : X → X}
    (hG : sp.Guarded Sh gd) {ms : X → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (hA : sp.AtomIn ms)
    (hNR : ∀ po, NoReuse p po k₀') {rs : RE Md X V O} (hrs : RsChain rs)
    (hreal : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src)
    (hdrf : b.DrfSc (b.SafeLogs q k₀) src (fun H => H.RaceFreeA rs) RF)
    (hsim : SimUB notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (hsimU : SimFault .unsupported notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (herr : b.NoGraphErr q k₀) : b.Safe q k₀ :=
  safe_of_chain_pspec sp hQE h₀ hreal
    (fun hr => sp.scRaceFreeA_modes hG hms hA h₀ hNR obs hrs hr) hdrf hsim hsimU herr

end Logic

/-! ## Under the race rule -/

section Rule

variable [ModeClass Md] [ScLaws Md] {rs : RE Md X V O} {ok : Lab Md X V O → Prop}
  {ord : X → Bool}

variable (b) in
/-- **The fragment of DRF-SC under the race rule, on one log** (`drf_sc_ruleAOf`'s conditions on
the log's graph): every access or fence whose mode is atomic, releasing or acquiring is SC or of an
ordered location (`Graph.LockModes`); the atomic accesses to ordered locations are ordered when the
graph is consistent under the rule (`Graph.OrdFreeAtomic`); under `Sourceless.forbidden` each
racing read has a write that happens before it. -/
def RuleFrag (i : InitConv X V) (rs : RE Md X V O) (ok : Lab Md X V O → Prop) (ord : X → Bool)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (L : List (Ev E (Access X V b.AMd))) :
    Prop :=
  (b.graph L).LockModes ord (gate (b.graph L).lab) ∧
    ((b.graph L).Wf →
      (b.graph L).RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab)) ∧
    (i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r)

/-- **The race step under the race rule** (`drf_sc_ruleAOf` at the judged logs): for a binding to
RC11 under the convention `i`, judged under the rule, every consistent run of `q` is race-free
(races of either kind) and SC on its events that are not gate reads, from the race freedom of the
SC executions under the rule with the judged logs' label functions (`ScRuleGateFreeA`) and the
fragment's conditions on each judged log. -/
theorem consRF_of_ruleA (i : InitConv X V) (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : b.model = i.rc11 rs) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA (b.LogLabs ((b.raceVal rs ok).SafeLogs q k₀)) gate i rs ok
      (i.rc11 rs).cons)
    (hfrag : ∀ L, (b.raceVal rs ok).SafeLogs q k₀ L → (b.raceVal rs ok).WCons L →
      b.RuleFrag i rs ok ord gate L) :
    ConsRF notWrite notAccess (b.raceVal rs ok).wholeModel q k₀
      fun L => (b.graph L).RaceFreeA rs ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  fun po L A hr hw =>
    let ⟨hsync, hord, hsrc⟩ := hfrag L ⟨po, A, hr⟩ hw
    let h := drf_sc_ruleAOf i _ gate hm hrs hst hdrf ⟨po, A, hr⟩ hw hsync hord hsrc
    ⟨h.1, h.2.2.2.2⟩

/-- **The chain under the race rule**: `q` is safe for the binding to RC11 under the rule, from
the sequential program's freedom from UB and from `unsupported` ends, the race freedom of the SC
executions under the rule with the judged logs' label functions (`ScRuleGateFreeA`), the fragment's
conditions on each judged log (`RuleFrag`), and the simulations of `q`'s consistent runs, race-free
and SC on their events that are not gate reads, that report UB or end `unsupported` by `p`'s, and
flags of the binding that raise only allowed errors (`hflag`; the rule makes no race an error). It
needs no realizability: `ScRuleGateFreeA` takes its place. -/
theorem safe_of_chain_rule {σ' μ' ε' E' C' R' M' : Type} {p : Prog σ' μ' ε' E' C' R' M'}
    {k₀' : Cfg σ' μ' E' C' R'} {keep' drop' : Ev E' M' → Bool} {Mdl' : RunModel (Ev E' M')}
    (i : InitConv X V) (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : b.model = i.rc11 rs) (hrs : RsLock rs) (hst : RsRule rs)
    (hseq : ∀ po, ¬ ReportsJ (Judge.ubAlways keep' drop' p po) Mdl' p po k₀')
    (hseqU : NoFault .unsupported keep' drop' Mdl' p k₀')
    (hdrf : ScRuleGateFreeA (b.LogLabs ((b.raceVal rs ok).SafeLogs q k₀)) gate i rs ok
      (i.rc11 rs).cons)
    (hfrag : ∀ L, (b.raceVal rs ok).SafeLogs q k₀ L → (b.raceVal rs ok).WCons L →
      b.RuleFrag i rs ok ord gate L)
    (hsim : SimUB notWrite notAccess (b.raceVal rs ok).wholeModel
      (fun L => (b.graph L).RaceFreeA rs ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L))
      q k₀ keep' drop' Mdl' p k₀')
    (hsimU : SimFault .unsupported notWrite notAccess (b.raceVal rs ok).wholeModel
      (fun L => (b.graph L).RaceFreeA rs ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L))
      q k₀ keep' drop' Mdl' p k₀')
    (hflag : ∀ G k, b.flagErr G k → k.allowed = true) : (b.raceVal rs ok).Safe q k₀ :=
  safe_of_sim hseq hseqU hsim hsimU (consRF_of_ruleA i gate hm hrs hst hdrf hfrag)
    (NoGraphErr.of_allowed (fun _ _ _ h => nomatch h) hflag)

end Rule

end Binding

end FVM.Memory.Binding
