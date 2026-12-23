import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Libraries.Concurrency.Graph.Lin

/-!
# DRF-SC under the race rule: the SC revaluation and a binding's logs

The machinery of DRF-SC under the race rule; the theorems are in
`FVM.Libraries.Memory.Binding.DRF.Rule` (`drf_sc_ruleA`, `Binding.drf_sc_ruleAOf`). The rule is
`Graph.RaceValOk` (`FVM.Libraries.Memory.Binding.RaceVal`): a read that races under RC11's
happens-before names no source and carries the instance's label (poison), and the model judges the
graph once each racing read is given some value and source.

**What the hypothesis ranges over.** The program's SC executions judged with the same rule
(`ScRuleFree`, `ScRuleFreeA` with apart races counted): the well-formed graphs with the labels of
one of its runs, reads-from and coherence free, that SC accepts under the rule. Over SC executions
whose reads return the model's values (`GraphProg.ScRaceFree`,
`FVM.Libraries.Memory.Binding.DRF.Program`) the conclusion is false: a racing read whose value
depends on a later write can justify itself, which only the rule allows
(`FVM.Tests.Memory.Binding.DRF.Binding`, `selfJust_rejected`; the plain hypothesis holds of that
program, `FVM.Tests.Memory.Binding.DRF.Program`, `selfJustSc`).

**A binding's logs.** The hypothesis of a binding ranges over the label functions of a set of logs
(`Binding.LogLabs`), two of which are named:
* **the runs judged letter-first** (`Binding.RunLabsT`, the logs of `LetterFirst.Run`;
  docs: pool, "Letter-first"), the logs of the behaviours judged letter-first
  (`Binding.BehavesT.runLogT`). A thread makes no move after its UB, so the hypothesis holds of
  race-free programs where two threads read one location, unordered by happens-before, and use the
  value where poison is UB (a branch, a division): no run writes the location
  (`FVM.Tests.Memory.Binding.DRF.Binding`, `twoReaders_accepted`, `twoReaders_drf`);
* **the runs continued arbitrarily after UB** (`Binding.RunLabs`, the logs of `Binding.RunLog`,
  which takes `PostUB.FaultRun u` for both post-UB rules), the logs of the whole-run behaviours
  (`Binding.BehavesW.runLog`). Such a continuation may emit any event, so this hypothesis fails
  for the two readers: in a run where each read gets the rule's value, each thread has UB and then
  writes the location, each read races with the other thread's write, and SC under the rule
  accepts that execution (`twoReaders_rejected`; the two reads alone are race-free,
  `twoReaders_free`). It implies the first (`Binding.ScRuleFree.of_runLabs`).

**The SC revaluation.** The witness of a race needs no prefix argument, unlike the theorem without
the rule (`FVM.Libraries.Memory.Binding.DRF.Prefix`): it is the execution itself with another
coherence order. Under the rule the behaviours RC11 allows and SC does not come only from racing
reads, whose values and sources the rule leaves free, and from the coherence order of racing writes.
Given an order `l` extending happens-before and the partial SC order where it is acyclic (`RvCtx`,
built by `RvCtx.exists_lock`, `FVM.Libraries.Memory.Binding.DRF.LockRv`):
* in `l` no write to the location of a race-free read comes between its source and it, nor before
  it when it has no source (`RvCtx.between`): such a write would race with it or with its source,
  making it a racing read, or contradict RC11's coherence, or be ordered after it by the partial SC
  order;
* so the SC revaluation along `l` (`Graph.scRev`: each racing read reads from the last write to its
  location before it in `l`, coherence is the order of `l`) is SC-consistent on the kept events
  but for the causal axiom (`RvCtx.scRev_scOnO`), and the execution with that coherence order is
  accepted by SC under the rule, with the same races (happens-before reads no coherence,
  `RE.RfOnly`, `hb_setCo`), and keeps the causal axiom of its coherence-only revaluation
  (`Graph.RevalAt.causalAx`).
A release sequence with `RsRule` (C++11's and C++20's, `rs11_rule`, `rs20_rule`) goes on from an
atomic write after its head, which keeps happens-before between SC events a partial-SC path with
races (`sw_cut_psc_rule`, `FVM.Libraries.Memory.Binding.DRF.LockRv`).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## Labels up to the value a read returns -/

namespace Lab

/-- The label with the value it reads changed by `f`, which sees its location and that value; a
label that reads nothing is unchanged. -/
def mapRval (f : X → V → V) : Lab Md X V O → Lab Md X V O
  | .rd m x v => .rd m x (f x v)
  | .upd m x v w => .upd m x (f x v) w
  | l => l

theorem mapRval_eq {f : X → V → V} {l : Lab Md X V O} {x : X} {v : V} (hx : l.loc? = some x)
    (hv : l.rval? = some v) : l.mapRval f = l.setRval (f x v) := by
  cases l <;> simp_all [loc?, rval?, mapRval, setRval]

/-- **A test blind to the value read**: it gives the same answer once a read's value changes. -/
def RvalBlind {α : Type} (p : Lab Md X V O → α) : Prop := ∀ l v, p (l.setRval v) = p l

theorem rvalBlind_isR : RvalBlind (Lab.isR : Lab Md X V O → Bool) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_isW : RvalBlind (Lab.isW : Lab Md X V O → Bool) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_isU : RvalBlind (Lab.isU : Lab Md X V O → Bool) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_isF : RvalBlind (Lab.isF : Lab Md X V O → Bool) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_loc : RvalBlind (Lab.loc? : Lab Md X V O → Option X) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_md (p : Md → Bool) : RvalBlind (Lab.md p : Lab Md X V O → Bool) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_wval : RvalBlind (Lab.wval? : Lab Md X V O → Option V) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_spawned : RvalBlind (Lab.spawned? : Lab Md X V O → Option Nat) := by
  intro l v; cases l <;> rfl
theorem rvalBlind_joined : RvalBlind (Lab.joined? : Lab Md X V O → Option Nat) := by
  intro l v; cases l <;> rfl

theorem RvalBlind.and {p q : Lab Md X V O → Bool} (hp : RvalBlind p) (hq : RvalBlind q) :
    RvalBlind fun l => p l && q l := fun l v => by simp only [hp l v, hq l v]

theorem badEdge_setRval (la lb : Lab Md X V O) (v : V) :
    (la.setRval v).badEdge lb = la.badEdge lb ∧ la.badEdge (lb.setRval v) = la.badEdge lb := by
  cases la <;> cases lb <;> exact ⟨rfl, rfl⟩

theorem barEdge_setRval (la lb : Lab Md X V O) (v : V) :
    (la.setRval v).barEdge lb = la.barEdge lb ∧ la.barEdge (lb.setRval v) = la.barEdge lb := by
  cases la with
  | drop _ _ k => cases k <;> cases lb <;> exact ⟨rfl, rfl⟩
  | arrive _ _ k => cases k <;> cases lb <;> exact ⟨rfl, rfl⟩
  | _ => cases lb <;> exact ⟨rfl, rfl⟩

/-- A label's apartness is blind to the value it reads. -/
theorem apart_setRval [ModeClass Md] (la lb : Lab Md X V O) (v : V) :
    (la.setRval v).apart lb = la.apart lb ∧ la.apart (lb.setRval v) = la.apart lb := by
  cases la <;> cases lb <;> exact ⟨rfl, rfl⟩

/-- A read has a location and a value. -/
theorem read_cases {l : Lab Md X V O} (h : l.isR = true) :
    ∃ x v, l.loc? = some x ∧ l.rval? = some v := by
  cases l <;> simp_all [isR, loc?, rval?]

theorem rval_setRval {l : Lab Md X V O} (h : l.isR = true) (v : V) :
    (l.setRval v).rval? = some v := by
  cases l <;> simp_all [isR, rval?, setRval]

/-- A label that a value change turns into one that reads nothing was it. -/
theorem setRval_eq_of_isR {l l' : Lab Md X V O} {v : V} (h : l.setRval v = l')
    (hR : l'.isR = false) : l = l' := by
  subst h; cases l <;> simp_all [setRval, isR]

end Lab

/-! ## Graphs with the same events, up to the values reads return -/

namespace Graph

/-- **`G'` has the events of `G` with their labels, up to the values reads return.** -/
def SameButRval (G G' : Graph Md X V O) : Prop :=
  ∀ e, G'.lab e = G.lab e ∨ ∃ v, G'.lab e = (G.lab e).map (Lab.setRval v)

variable {G G' : Graph Md X V O}

theorem SameButRval.of_revalAt {S : Eid → Prop} (h : G.RevalAt S G') : G.SameButRval G' :=
  fun e => (h.2.2 e).imp_right fun ⟨_, h⟩ => h

/-- A test blind to the value read sees the same labels. -/
theorem SameButRval.lab_map {α : Type} {p : Lab Md X V O → α} (h : G.SameButRval G')
    (hp : Lab.RvalBlind p) (e : Eid) : (G'.lab e).map p = (G.lab e).map p := by
  rcases h e with h | ⟨v, h⟩
  · rw [h]
  · rw [h]
    cases G.lab e with
    | none => rfl
    | some l => exact congrArg some (hp l v)

theorem SameButRval.mem_iff (h : G.SameButRval G') (e : Eid) : G'.mem e ↔ G.mem e := by
  have := h.lab_map (p := fun _ => ()) (fun _ _ => rfl) e
  unfold Graph.mem
  cases h1 : G'.lab e <;> cases h2 : G.lab e <;> simp_all

theorem SameButRval.has_iff {p : Lab Md X V O → Bool} (h : G.SameButRval G') (hp : Lab.RvalBlind p)
    (e : Eid) : G'.has p e ↔ G.has p e := by
  have := h.lab_map hp e
  unfold Graph.has
  cases h1 : G'.lab e <;> cases h2 : G.lab e <;> simp_all

theorem SameButRval.loc_eq (h : G.SameButRval G') (e : Eid) : G'.loc? e = G.loc? e := by
  have := h.lab_map Lab.rvalBlind_loc e
  unfold Graph.loc?
  cases h1 : G'.lab e <;> cases h2 : G.lab e <;> simp_all

theorem SameButRval.isW_iff (h : G.SameButRval G') (e : Eid) : G'.isW e ↔ G.isW e :=
  h.has_iff Lab.rvalBlind_isW e

theorem SameButRval.isR_iff (h : G.SameButRval G') (e : Eid) : G'.isR e ↔ G.isR e :=
  h.has_iff Lab.rvalBlind_isR e

theorem SameButRval.sameLoc_iff (h : G.SameButRval G') (a b : Eid) :
    G'.sameLoc a b ↔ G.sameLoc a b := by
  unfold Graph.sameLoc; rw [h.loc_eq a, h.loc_eq b]

/-- A label that reads nothing is the same in both graphs. -/
theorem SameButRval.lab_iff (h : G.SameButRval G') {e : Eid} {l : Lab Md X V O}
    (hl : l.isR = false) : G'.lab e = some l ↔ G.lab e = some l := by
  rcases h e with h | ⟨v, h⟩
  · rw [h]
  · rw [h]
    constructor
    · intro h'
      cases hG : G.lab e with
      | none => rw [hG] at h'; cases h'
      | some l0 =>
        rw [hG] at h'
        exact congrArg some (Lab.setRval_eq_of_isR (Option.some.inj h') hl)
    · intro h'; rw [h']; cases l <;> simp_all [Lab.setRval, Lab.isR]

theorem SameButRval.poStep_iff (h : G.SameButRval G') (a b : Eid) :
    G'.poStep a b ↔ G.poStep a b := by
  have hsp : ∀ e u, G'.lab e = some (.spawn u) ↔ G.lab e = some (.spawn u) :=
    fun e u => h.lab_iff rfl
  have hjo : ∀ e u, G'.lab e = some (.join u) ↔ G.lab e = some (.join u) :=
    fun e u => h.lab_iff rfl
  have hea : ∀ e u, G'.lab e = some (.early u) ↔ G.lab e = some (.early u) :=
    fun e u => h.lab_iff rfl
  have hre : ∀ e u, G'.lab e = some (.rejoin u) ↔ G.lab e = some (.rejoin u) :=
    fun e u => h.lab_iff rfl
  have har : ∀ e β n, G'.lab e = some (.arrive β n) ↔ G.lab e = some (.arrive β n) :=
    fun e β n => h.lab_iff rfl
  have hle : ∀ e β n d, G'.lab e = some (.leave β n d) ↔ G.lab e = some (.leave β n d) :=
    fun e β n d => h.lab_iff rfl
  have hdr : ∀ e β n, G'.lab e = some (.drop β n .sync) ↔ G.lab e = some (.drop β n .sync) :=
    fun e β n => h.lab_iff rfl
  simp only [poStep_iff_union, Rel.union, sb, spawnE, joinE, sjE, badE, barE, h.mem_iff, hsp, hjo, hea, hre,
    har, hle, hdr]

theorem SameButRval.po_eq (h : G.SameButRval G') : G'.po = G.po := by
  have : G'.poStep = G.poStep := funext fun a => funext fun b => propext (h.poStep_iff a b)
  unfold Graph.po; rw [this]

/-- **The causal edges are the same in both graphs**: a causal edge is read off the labels' kinds
and threads, which a read's value does not change. -/
theorem SameButRval.cau_iff (h : G.SameButRval G') (a b : Eid) : G'.cau a b ↔ G.cau a b := by
  have hl : ∀ (t : Nat) (la lb : Lab Md X V O) (v : V),
      Lab.cauEdgeB (la.setRval v) t lb = Lab.cauEdgeB la t lb := by
    intro t la lb v; cases la <;> rfl
  have hr : ∀ (t : Nat) (la lb : Lab Md X V O) (v : V),
      Lab.cauEdgeB la t (lb.setRval v) = Lab.cauEdgeB la t lb := by
    intro t la lb v; cases lb <;> cases la <;> try rfl
    all_goals rename_i k; cases k <;> rfl
  rw [Graph.cau_iff (G := G'), Graph.cau_iff (G := G)]
  rcases h a with ha | ⟨v, ha⟩ <;> rcases h b with hb | ⟨w, hb⟩ <;> rw [ha, hb] <;>
    cases G.lab a <;> cases G.lab b <;>
      simp only [Option.map_some, Option.map_none, Option.any_some, Option.any_none, hl, hr]

theorem SameButRval.cau_eq (h : G.SameButRval G') : G'.cau = G.cau :=
  funext fun a => funext fun b => propext (h.cau_iff a b)

/-- **The causal axiom of a revaluation gives that of the graph**, when the revalued reads name no
source in the graph (as racing reads under the rule, `RaceValOk`): the graph has the
revaluation's program order and causal edges, and its sources are among the revaluation's. -/
theorem RevalAt.causalAx {S : Eid → Prop} (h : G.RevalAt S G') (hS : ∀ r, S r → G.rf r = none)
    (h' : (Cat.causalAx : Ax Md X V O).holds G') : (Cat.causalAx : Ax Md X V O).holds G := by
  have hsame := SameButRval.of_revalAt h
  have hsub : ∀ a b, G.porfc a b → G'.porfc a b := by
    rintro a b ((hpo | hrf) | hc)
    · exact .inl (.inl (hsame.po_eq ▸ hpo))
    · refine .inl (.inr ?_)
      by_cases hr : S b
      · simp only [Graph.rfE, hS b hr] at hrf; cases hrf
      · simp only [Graph.rfE] at hrf ⊢; rw [h.2.1 b hr]; exact hrf
    · exact .inr ((hsame.cau_iff a b).mpr hc)
  rw [causalAx_iff] at h' ⊢
  intro a b hab hba
  refine h' a b ((hsame.cau_iff a b).mpr hab) ?_
  rcases hba with rfl | hba
  · exact .inl rfl
  · refine .inr ?_
    clear hab
    induction hba with
    | single h1 => exact .single (hsub _ _ h1)
    | tail _ h2 ih => exact .tail ih (hsub _ _ h2)

/-- **The causal axiom of the graph gives that of a revaluation**, when no revalued read reaches
the source of a causal edge along `po ∪ rf` (`hS`): a cycle of the revaluation through a causal
edge either takes no revalued source, and is one of the graph, or leaves its last revalued read
along the graph's `po ∪ rf`, which reaches no causal edge. Free reads revalued in an SC order
(`Graph.ScOn.reval_free`) take it: a read before an unordered spawn may be left a write of the
spawned thread only (`FVM.Tests.Memory.Binding.DRF.Cau`). -/
theorem SameButRval.causalAx {S : Eid → Prop} (h : G.SameButRval G')
    (hrf : ∀ e, ¬ S e → G'.rf e = G.rf e) (hG : (Cat.causalAx : Ax Md X V O).holds G)
    (hS : ∀ r a b, S r → G.cau a b → ¬ (r = a ∨ Relation.TransGen G.porf r a)) :
    (Cat.causalAx : Ax Md X V O).holds G' := by
  rw [causalAx_iff] at hG ⊢
  intro a b hab hba
  have hab' : G.cau a b := (h.cau_iff a b).mp hab
  have ext : ∀ {R : Rel} {u x y : Eid}, (u = x ∨ Relation.TransGen R u x) → R x y →
      Relation.TransGen R u y := fun hx e => by
    rcases hx with rfl | hx
    · exact .single e
    · exact .tail hx e
  -- along a path of the revaluation from `b`: a path of `G`, or one of `po ∪ rf` of `G` from a
  -- revalued read
  have step : ∀ x y, ((b = x ∨ Relation.TransGen G.porfc b x) ∨
      ∃ r, S r ∧ (r = x ∨ Relation.TransGen G.porf r x)) → G'.porfc x y →
      (b = y ∨ Relation.TransGen G.porfc b y) ∨
        ∃ r, S r ∧ (r = y ∨ Relation.TransGen G.porf r y) := by
    intro x y hx hxy
    rcases hxy with (hpo | hrf') | hc
    · have hpo' : G.po x y := h.po_eq ▸ hpo
      rcases hx with hx | ⟨r, hr, hp⟩
      · exact .inl (.inr (ext hx (.inl (.inl hpo'))))
      · exact .inr ⟨r, hr, .inr (ext hp (.inl hpo'))⟩
    · by_cases hy : S y
      · exact .inr ⟨y, hy, .inl rfl⟩
      · have hrf'' : G.rfE x y := by
          simp only [Graph.rfE] at hrf' ⊢; rw [← hrf y hy]; exact hrf'
        rcases hx with hx | ⟨r, hr, hp⟩
        · exact .inl (.inr (ext hx (.inl (.inr hrf''))))
        · exact .inr ⟨r, hr, .inr (ext hp (.inr hrf''))⟩
    · have hc' : G.cau x y := (h.cau_iff x y).mp hc
      rcases hx with hx | ⟨r, hr, hp⟩
      · exact .inl (.inr (ext hx (.inr hc')))
      · exact absurd hp (hS r x y hr hc')
  have key : ∀ y, Relation.TransGen G'.porfc b y → (b = y ∨ Relation.TransGen G.porfc b y) ∨
      ∃ r, S r ∧ (r = y ∨ Relation.TransGen G.porf r y) := by
    intro y hy
    induction hy with
    | single h1 => exact step _ _ (.inl (.inl rfl)) h1
    | tail _ h2 ih => exact step _ _ ih h2
  rcases hba with hba | hba
  · exact hG a b hab' (.inl hba)
  · rcases key a hba with h1 | ⟨r, hr, hp⟩
    · exact hG a b hab' h1
    · exact hS r a b hr hab' hp

/-- The value an event writes is the same in both graphs. -/
theorem SameButRval.bind_wval (h : G.SameButRval G') (e : Eid) :
    (G'.lab e).bind Lab.wval? = (G.lab e).bind Lab.wval? := by
  rcases h e with h | ⟨v, h⟩
  · rw [h]
  · rw [h]
    cases G.lab e with
    | none => rfl
    | some l => exact Lab.rvalBlind_wval l v

theorem SameButRval.isAtomic_iff [ModeClass Md] (h : G.SameButRval G') (e : Eid) :
    G'.IsAtomic e ↔ G.IsAtomic e := h.has_iff (Lab.rvalBlind_md _) e

/-- A label of `G'` is one of `G`, up to the value it reads. -/
theorem SameButRval.lab_of (h : G.SameButRval G') {e : Eid} {l' : Lab Md X V O}
    (hl : G'.lab e = some l') : ∃ l, G.lab e = some l ∧ (l' = l ∨ ∃ v, l' = l.setRval v) := by
  rcases h e with h | ⟨v, h⟩
  · rw [h] at hl; exact ⟨l', hl, .inl rfl⟩
  · rw [h] at hl
    cases hG : G.lab e with
    | none => rw [hG] at hl; cases hl
    | some l => rw [hG] at hl; exact ⟨l, rfl, .inr ⟨v, (Option.some.inj hl).symm⟩⟩

end Graph

/-! ## Expressions that read neither coherence nor values -/

namespace RE

/-- **A static relation blind to the values reads return.** -/
def StatBlind (s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) : Prop :=
  ∀ a la b lb v, s a (la.setRval v) b lb = s a la b lb ∧ s a la b (lb.setRval v) = s a la b lb

/-- **An expression that reads labels up to the values reads return, and reads-from**: no
coherence, no from-reads. Happens-before is one (`rfOnly_hb`), so it does not change with the
coherence order (`den_setCo`) and only grows when sourceless reads get sources (`den_mono`). -/
def RfOnly : RE Md X V O → Prop
  | stat s => StatBlind s
  | rf => True
  | co | fr | frNone => False
  | union a b | inter a b | seq a b => a.RfOnly ∧ b.RfOnly
  | plus a | inv a => a.RfOnly

theorem rfOnly_filt {p : Lab Md X V O → Bool} (hp : Lab.RvalBlind p) : (filt p).RfOnly :=
  fun a la b lb v =>
    ⟨by show (decide (a = b) && p (la.setRval v)) = (decide (a = b) && p la); rw [hp], rfl⟩

theorem rfOnly_id : (id : RE Md X V O).RfOnly := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem rfOnly_sb : (sb : RE Md X V O).RfOnly := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem rfOnly_poStep : (poStep : RE Md X V O).RfOnly := fun a la b lb v => by
  refine ⟨?_, ?_⟩ <;> unfold poStepB <;> refine decide_eq_decide.mpr ?_
  · cases la <;> simp [Lab.setRval, Lab.poEdge]
  · cases lb <;> simp [Lab.setRval, Lab.poEdge]

theorem rfOnly_po : (po : RE Md X V O).RfOnly := rfOnly_poStep

theorem rfOnly_loc [DecidableEq X] : (loc : RE Md X V O).RfOnly := fun a la b lb v => by
  refine ⟨?_, ?_⟩ <;> simp only [locB, Lab.rvalBlind_loc _ v]

/-- Whether two modes are apart is blind to the values read. -/
theorem rfOnly_napart [ModeClass Md] : (napart : RE Md X V O).RfOnly := fun a la b lb v => by
  refine ⟨?_, ?_⟩ <;> simp only [(Lab.apart_setRval la lb v).1, (Lab.apart_setRval la lb v).2]

/-- Synchronising reads-from reads no coherence and no value. -/
theorem rfOnly_rfS [ModeClass Md] : (rfS : RE Md X V O).RfOnly := ⟨trivial, rfOnly_napart⟩

/-- Synchronises-with reads no coherence and no value, when its release sequence does not. -/
theorem rfOnly_sw [ModeClass Md] {rs : RE Md X V O} (h : rs.RfOnly) : (RC11.sw rs).RfOnly :=
  ⟨rfOnly_filt (Lab.rvalBlind_md _), ⟨rfOnly_id, rfOnly_filt Lab.rvalBlind_isF, rfOnly_sb⟩, h,
    rfOnly_rfS, rfOnly_filt (Lab.rvalBlind_isR.and (Lab.rvalBlind_md _)),
    ⟨rfOnly_id, rfOnly_sb, rfOnly_filt Lab.rvalBlind_isF⟩, rfOnly_filt (Lab.rvalBlind_md _)⟩

/-- Happens-before reads no coherence and no value, when its release sequence does not. -/
theorem rfOnly_hb [ModeClass Md] {rs : RE Md X V O} (h : rs.RfOnly) : (RC11.hb rs).RfOnly :=
  ⟨rfOnly_po, rfOnly_sw h⟩

theorem rfOnly_rs20 [ModeClass Md] : (RC11.rs20 : RE Md X V O).RfOnly :=
  ⟨rfOnly_filt (Lab.rvalBlind_isW.and (Lab.rvalBlind_md _)), rfOnly_id, rfOnly_rfS,
    rfOnly_filt Lab.rvalBlind_isU⟩

theorem rfOnly_rs11 [ModeClass Md] [DecidableEq X] : (RC11.rs11 : RE Md X V O).RfOnly :=
  ⟨rfOnly_filt Lab.rvalBlind_isW, ⟨rfOnly_id, rfOnly_sb, rfOnly_loc⟩,
    rfOnly_filt (Lab.rvalBlind_isW.and (Lab.rvalBlind_md _)), rfOnly_id, rfOnly_rfS,
    rfOnly_filt Lab.rvalBlind_isU⟩

/-- **Such an expression does not see the coherence order.** -/
theorem den_setCo (G : Graph Md X V O) (c : Rel) :
    ∀ e : RE Md X V O, e.RfOnly → e.den { G with co := c } = e.den G
  | stat _, _ => rfl
  | rf, _ => rfl
  | co, h | fr, h | frNone, h => h.elim
  | union a b, ⟨ha, hb⟩ => by
    show Rel.union _ _ = Rel.union _ _; rw [den_setCo G c a ha, den_setCo G c b hb]
  | inter a b, ⟨ha, hb⟩ => by
    show Rel.inter _ _ = Rel.inter _ _; rw [den_setCo G c a ha, den_setCo G c b hb]
  | seq a b, ⟨ha, hb⟩ => by
    show Rel.seq _ _ = Rel.seq _ _; rw [den_setCo G c a ha, den_setCo G c b hb]
  | plus a, ha => by show Rel.plus _ = Rel.plus _; rw [den_setCo G c a ha]
  | inv a, ha => by show Rel.inv _ = Rel.inv _; rw [den_setCo G c a ha]

/-- **Such an expression only grows** from a graph to one with the same labels up to the values
reads return and more reads-from edges. -/
theorem den_mono {G G' : Graph Md X V O} (hl : G.SameButRval G')
    (hrf : ∀ r w, G.rf r = some w → G'.rf r = some w) :
    ∀ e : RE Md X V O, e.RfOnly → ∀ a b, e.den G a b → e.den G' a b
  | stat s, hs, a, b, ⟨la, lb, ha, hb, h⟩ => by
    have lab' : ∀ {e l}, G.lab e = some l → ∃ l', G'.lab e = some l' ∧
        (l' = l ∨ ∃ v, l' = l.setRval v) := fun {e l} he => by
      rcases hl e with h | ⟨v, h⟩
      · exact ⟨l, by rw [h, he], .inl rfl⟩
      · exact ⟨l.setRval v, by rw [h, he]; rfl, .inr ⟨v, rfl⟩⟩
    obtain ⟨la', ha', hla⟩ := lab' ha
    obtain ⟨lb', hb', hlb⟩ := lab' hb
    refine ⟨la', lb', ha', hb', ?_⟩
    rcases hla with rfl | ⟨v, rfl⟩ <;> rcases hlb with rfl | ⟨w, rfl⟩
    · exact h
    · rw [(hs _ _ _ _ w).2]; exact h
    · rw [(hs _ _ _ _ v).1]; exact h
    · rw [(hs _ _ _ _ v).1, (hs _ _ _ _ w).2]; exact h
  | rf, _, a, b, h => hrf b a h
  | co, h, _, _, _ | fr, h, _, _, _ | frNone, h, _, _, _ => h.elim
  | union x y, ⟨hx, hy⟩, a, b, h =>
    h.imp (den_mono hl hrf x hx a b) (den_mono hl hrf y hy a b)
  | inter x y, ⟨hx, hy⟩, a, b, h => ⟨den_mono hl hrf x hx a b h.1, den_mono hl hrf y hy a b h.2⟩
  | seq x y, ⟨hx, hy⟩, a, b, ⟨c, h1, h2⟩ =>
    ⟨c, den_mono hl hrf x hx a c h1, den_mono hl hrf y hy c b h2⟩
  | plus x, hx, a, b, h => transGen_mono (den_mono hl hrf x hx) h
  | inv x, hx, a, b, h => den_mono hl hrf x hx b a h

end RE

/-! ## Changing the coherence order -/

namespace Graph

/-- **`G` with the coherence order `c`**: same labels, same reads-from. -/
def setCo (G : Graph Md X V O) (c : Rel) : Graph Md X V O := { G with co := c }

variable [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- **Happens-before does not see the coherence order.** -/
theorem hb_setCo (hrs : rs.RfOnly) (c : Rel) :
    (RC11.hb rs).den (G.setCo c) = (RC11.hb rs).den G :=
  RE.den_setCo G c _ (RE.rfOnly_hb hrs)

/-- **Races of either kind do not see the coherence order.** -/
theorem raceFreeA_setCo (hrs : rs.RfOnly) (c : Rel) :
    (G.setCo c).RaceFreeA rs ↔ G.RaceFreeA rs := by
  unfold RaceFreeA; rw [hb_setCo hrs c]; exact Iff.rfl

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## Happens-before between SC events, races or not -/

/-- **What DRF-SC under the race rule needs of a release sequence, besides `RsOk`**: it reads
no coherence and no value (`RE.RfOnly`), and from its head it reaches, in the head's thread, an
atomic write that starts the rest of it. Both of RC11's have it (`rs11_rule`, `rs20_rule`). -/
structure RsRule (rs : RE Md X V O) [ModeClass Md] : Prop where
  /-- the sequence reads no coherence and no value -/
  rfOnly : rs.RfOnly
  /-- the sequence goes on from an atomic write at or after its head in the head's thread -/
  start : ∀ (G : Graph Md X V O) c w, rs.den G c w → ∃ w', (c = w' ∨ G.sb c w') ∧
    G.has (fun l => l.isW && l.md ModeClass.atomic) w' ∧ rs.den G w' w

section Rule
variable [ModeClass Md]

theorem rs20_rule : RsRule (RC11.rs20 : RE Md X V O) where
  rfOnly := RE.rfOnly_rs20
  start G c w h := by
    obtain ⟨c1, h1, h2⟩ := h
    obtain ⟨rfl, hW⟩ := den_filt.mp h1
    exact ⟨c, .inl rfl, hW, c, den_filt.mpr ⟨rfl, hW⟩, h2⟩

theorem rs11_rule [DecidableEq X] : RsRule (RC11.rs11 : RE Md X V O) where
  rfOnly := RE.rfOnly_rs11
  start G c w h := by
    obtain ⟨c1, h1, c2, h2, c3, h3, h4⟩ := h
    obtain ⟨rfl, -⟩ := den_filt.mp h1
    obtain ⟨rfl, hW⟩ := den_filt.mp h3
    have hW' : G.has Lab.isW c2 := by
      obtain ⟨l, hl, hp⟩ := hW; exact ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).1⟩
    refine ⟨c2, ?_, hW, c2, den_filt.mpr ⟨rfl, hW'⟩, c2, .inl (den_id.mpr ⟨rfl, mem_of_has hW⟩),
      c2, den_filt.mpr ⟨rfl, hW⟩, h4⟩
    rcases h2 with h2 | ⟨h2, -⟩
    · exact .inl (den_id.mp h2).1
    · exact .inr (by rw [← den_sb]; exact h2)

end Rule

section Sw
variable [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- **A releasing event synchronises with an acquiring atomic read** that reads the end of a
release sequence from it. -/
theorem sw_of_rs {a w r : Eid} (hrel : G.has (Lab.md ModeClass.rel) a) (hrs : rs.den G a w)
    (hrf : (RE.rfS : RE Md X V O).den G w r)
    (hR : G.has (fun l => l.isR && l.md ModeClass.atomic) r)
    (hacq : G.has (Lab.md ModeClass.acq) r) : (RC11.sw rs).den G a r :=
  ⟨a, den_filt.mpr ⟨rfl, hrel⟩, a, .inl (den_id.mpr ⟨rfl, mem_of_has hrel⟩), w, hrs, r, hrf, r,
    den_filt.mpr ⟨rfl, hR⟩, r, .inl (den_id.mpr ⟨rfl, mem_of_has hR⟩), den_filt.mpr ⟨rfl, hacq⟩⟩

end Sw

/-! ## The last event of a list before a position that passes a test -/

/-- **The last of the first `n` events of `l` that passes `p`.** -/
def lastIn (l : List Eid) (p : Eid → Prop) [DecidablePred p] : Nat → Option Eid
  | 0 => none
  | n + 1 => match l[n]? with
    | some e => if p e then some e else lastIn l p n
    | none => lastIn l p n

section Last
variable {l : List Eid} {p : Eid → Prop} [DecidablePred p]

theorem lastIn_some : ∀ {n : Nat} {w : Eid}, lastIn l p n = some w →
    p w ∧ ∃ i, i < n ∧ l[i]? = some w ∧ ∀ j e, i < j → j < n → l[j]? = some e → ¬ p e
  | 0, _, h => by cases h
  | n + 1, w, h => by
    unfold lastIn at h
    cases hn : l[n]? with
    | none =>
      rw [hn] at h
      obtain ⟨hp, i, hi, hw, hlast⟩ := lastIn_some h
      refine ⟨hp, i, by omega, hw, fun j e hij hj he => ?_⟩
      by_cases hjn : j = n
      · subst hjn; rw [hn] at he; cases he
      · exact hlast j e hij (by omega) he
    | some e =>
      rw [hn] at h
      by_cases hpe : p e
      · simp only [hpe, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hpe, n, by omega, hn, fun j _ hij hj _ => absurd hj (by omega)⟩
      · simp only [hpe, ↓reduceIte] at h
        obtain ⟨hp, i, hi, hw, hlast⟩ := lastIn_some h
        refine ⟨hp, i, by omega, hw, fun j e' hij hj he => ?_⟩
        by_cases hjn : j = n
        · subst hjn; rw [hn] at he; cases he; exact hpe
        · exact hlast j e' hij (by omega) he

theorem lastIn_none : ∀ {n : Nat}, lastIn l p n = none → ∀ j e, j < n → l[j]? = some e → ¬ p e
  | 0, _, _, _, hj, _ => absurd hj (by omega)
  | n + 1, h, j, e, hj, he => by
    unfold lastIn at h
    cases hn : l[n]? with
    | none =>
      rw [hn] at h
      by_cases hjn : j = n
      · subst hjn; rw [hn] at he; cases he
      · exact lastIn_none h j e (by omega) he
    | some e' =>
      rw [hn] at h
      by_cases hpe : p e'
      · simp [hpe] at h
      · simp only [hpe, ↓reduceIte] at h
        by_cases hjn : j = n
        · subst hjn; rw [hn] at he; cases he; exact hpe
        · exact lastIn_none h j e (by omega) he

end Last

section Before
variable {l : List Eid}

theorem before_trans (hnd : l.Nodup) {a b c : Eid} (h1 : Before l a b) (h2 : Before l b c) :
    Before l a c := by
  obtain ⟨i, j, hij, hi, hj⟩ := h1
  obtain ⟨i', j', hij', hi', hj'⟩ := h2
  have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  have := (hnd.getElem?_inj hjl).mp (hj.trans hi'.symm)
  exact ⟨i, j', by omega, hi, hj'⟩

theorem before_total {a b : Eid} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    Before l a b ∨ Before l b a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact .inl ⟨i, j, h, hi, hj⟩
  · rw [hi] at hj; cases hj; exact absurd rfl hne
  · exact .inr ⟨j, i, h, hj, hi⟩

theorem before_of_transGen (hnd : l.Nodup) {r : Rel} (h : ∀ a b, r a b → Before l a b) {a b : Eid}
    (hab : Relation.TransGen r a b) : Before l a b := by
  induction hab with
  | single h1 => exact h _ _ h1
  | tail _ h2 ih => exact before_trans hnd ih (h _ _ h2)

/-- **The last event of `l` before `r` that passes `p`.** -/
noncomputable def lastBefore (l : List Eid) (p : Eid → Prop) (r : Eid) : Option Eid :=
  open Classical in lastIn l p (l.idxOf r)

variable {p : Eid → Prop}

theorem lastBefore_some (hnd : l.Nodup) {r w : Eid} (hr : r ∈ l)
    (h : lastBefore l p r = some w) :
    p w ∧ Before l w r ∧ ∀ w', p w' → Before l w' r → w' = w ∨ Before l w' w := by
  classical
  have hk : l[l.idxOf r]? = some r := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hr), List.getElem_idxOf]
  unfold lastBefore at h
  obtain ⟨hp, i, hi, hw, hlast⟩ := lastIn_some h
  refine ⟨hp, ⟨i, _, hi, hw, hk⟩, fun w' hp' ⟨i', j', hij, hi', hj'⟩ => ?_⟩
  have hj'l : j' < l.length := (List.getElem?_eq_some_iff.mp hj').1
  have hj : j' = l.idxOf r := (hnd.getElem?_inj hj'l).mp (hj'.trans hk.symm)
  rcases Nat.lt_trichotomy i' i with h' | rfl | h'
  · exact .inr ⟨i', i, h', hi', hw⟩
  · rw [hw] at hi'; cases hi'; exact .inl rfl
  · exact absurd hp' (hlast i' w' h' (by omega) hi')

theorem lastBefore_none {r : Eid} (hr : r ∈ l) (h : lastBefore l p r = none) (hnd : l.Nodup)
    {w : Eid} (hp : p w) : ¬ Before l w r := by
  classical
  have hk : l[l.idxOf r]? = some r := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hr), List.getElem_idxOf]
  unfold lastBefore at h
  rintro ⟨i, j, hij, hi, hj⟩
  have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  have := (hnd.getElem?_inj hjl).mp (hj.trans hk.symm)
  exact lastIn_none h i w (by omega) hi hp

/-- **A test some event of `l` passes has a last event in `l` passing it.** -/
theorem exists_last (hnd : l.Nodup) {e : Eid} (he : e ∈ l) (hp : p e) :
    ∃ m, m ∈ l ∧ p m ∧ ∀ m', p m' → ¬ Before l m m' := by
  classical
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  cases h : lastIn l p l.length with
  | none => exact absurd hp (lastIn_none h j e hjl hj)
  | some m =>
    obtain ⟨hpm, i, hi, hm, hlast⟩ := lastIn_some h
    refine ⟨m, List.mem_iff_getElem?.mpr ⟨i, hm⟩, hpm, fun m' hp' ⟨i', j', hij, hi', hj'⟩ => ?_⟩
    have := (hnd.getElem?_inj (List.getElem?_eq_some_iff.mp hm).1).mp (hm.trans hi'.symm)
    exact hlast j' m' (by omega) (List.getElem?_eq_some_iff.mp hj').1 hj' hp'

end Before

/-! ## The SC revaluation of a graph -/

/-- **The value the SC revaluation gives a racing read** `r` (of location `x`, reading `v`): that
of the last write to its location before it in `l`, or `d x v` when there is none. -/
noncomputable def scVal (G : Graph Md X V O) (l : List Eid) (d : X → V → V) (r : Eid) (x : X)
    (v : V) : V :=
  match lastBefore l (fun w => G.isW w ∧ G.sameLoc r w) r with
  | some w => ((G.lab w).bind Lab.wval?).getD v
  | none => d x v

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

open Classical in
/-- **The SC revaluation of `G` along `l`**: each event of `S` (the racing reads) reads from the
last write to its location before it in `l`, with that write's value (none and `d x v` if there is
none); the other events keep their labels and sources; coherence is the order of `l`. -/
noncomputable def Graph.scRev (G : Graph Md X V O) (S : Eid → Prop) (l : List Eid)
    (d : X → V → V) : Graph Md X V O where
  thr := G.thr.mapIdx fun t ls => ls.mapIdx fun i lb =>
    if S ⟨t, i⟩ then lb.mapRval (scVal G l d ⟨t, i⟩) else lb
  rf r := if S r then lastBefore l (fun w => G.isW w ∧ G.sameLoc r w) r else G.rf r
  co a b := G.isW a ∧ G.isW b ∧ G.sameLoc a b ∧ Before l a b

namespace Graph
variable {G : Graph Md X V O} {S : Eid → Prop} {l : List Eid} {d : X → V → V}

theorem scRev_lab (e : Eid) : (G.scRev S l d).lab e =
    open Classical in if S e then (G.lab e).map (Lab.mapRval (scVal G l d e)) else G.lab e := by
  obtain ⟨t, i⟩ := e
  simp only [Graph.lab, scRev, List.getElem?_mapIdx]
  cases G.thr[t]? with
  | none => split <;> rfl
  | some ls =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_mapIdx]
    split <;> cases ls[i]? <;> rfl

theorem scRev_lab_of {e : Eid} (h : S e) :
    (G.scRev S l d).lab e = (G.lab e).map (Lab.mapRval (scVal G l d e)) := by
  classical
  rw [scRev_lab]; exact ite_eq_left h

theorem scRev_lab_of_not {e : Eid} (h : ¬ S e) : (G.scRev S l d).lab e = G.lab e := by
  classical
  rw [scRev_lab]; exact ite_eq_right h

theorem scRev_rf_of {r : Eid} (h : S r) :
    (G.scRev S l d).rf r = lastBefore l (fun w => G.isW w ∧ G.sameLoc r w) r := by
  classical
  show (if S r then _ else _) = _; exact ite_eq_left h

theorem scRev_rf_of_not {r : Eid} (h : ¬ S r) : (G.scRev S l d).rf r = G.rf r := by
  classical
  show (if S r then _ else _) = _; exact ite_eq_right h

theorem scRev_same : G.SameButRval (G.scRev S l d) := by
  intro e
  by_cases h : S e
  · rw [scRev_lab_of h]
    cases G.lab e with
    | none => exact .inl rfl
    | some lb =>
      cases lb with
      | rd m x v => exact .inr ⟨scVal G l d e x v, rfl⟩
      | upd m x v w => exact .inr ⟨scVal G l d e x v, rfl⟩
      | _ => exact .inl rfl
  · exact .inl (scRev_lab_of_not h)

end Graph

theorem Graph.has_and {G : Graph Md X V O} {p q : Lab Md X V O → Bool} {e : Eid} (hp : G.has p e)
    (hq : G.has q e) : G.has (fun l => p l && q l) e := by
  obtain ⟨l, hl, h1⟩ := hp
  obtain ⟨l', hl', h2⟩ := hq
  rw [hl] at hl'; cases hl'
  exact ⟨l, hl, by simp [h1, h2]⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## A graph coherence-only accepts under the race rule, read by SC -/

section Core
variable [ModeClass Md] [DecidableEq X]

/-- **The setting of the SC revaluation**: `G` is well formed, its racing reads (under RC11's
happens-before over `rs`) have no source, and `G'` is a well-formed revaluation of them that
coherence-only accepts (RC11's revaluations among them); `l` lists the events once each, in an order
extending `G'`'s happens-before and its SC-before order between atomic events; reads-from between
atomic events is happens-before. `FVM.Libraries.Memory.Binding.DRF.LockRv` builds it, extending the
partial SC order between the events that access no ordered location, from the order of the atomic
accesses to ordered locations (`RvCtx.exists_lock`). -/
structure RvCtx (rs : RE Md X V O) (src : Sourceless) (keep : Eid → Prop) (G G' : Graph Md X V O)
    (l : List Eid) : Prop where
  /-- the release sequence is fit for DRF-SC -/
  rs_ok : RsOk rs
  /-- and for the race rule -/
  rs_rule : RsRule rs
  /-- `G` is well formed -/
  wf : G.Wf
  /-- a racing read has no source -/
  noSrc : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none
  /-- the revaluation is well formed -/
  wf' : G'.Wf
  /-- it revalues the racing reads -/
  rev : G.RevalAt (G.RacyRead ((RC11.hb rs).den G)) G'
  /-- coherence-only accepts it (an RC11-consistent revaluation is, `Coh.of_rc11`) -/
  cons' : (Coh.cat rs).cons src G'
  /-- `l` lists events once each -/
  nodup : l.Nodup
  /-- the revaluation's events -/
  mem_l : ∀ e, e ∈ l ↔ G'.mem e
  /-- in an order extending its happens-before -/
  hb_l : ∀ a b, (RC11.hb rs).den G' a b → Before l a b
  /-- the writes are kept -/
  kW : ∀ e, G.isW e → keep e
  /-- and its SC-before order between kept atomic events -/
  scb_l : ∀ a b, keep a → keep b → G.IsAtomic a → G.IsAtomic b → (RC11.scb rs).den G' a b →
    Before l a b
  /-- reads-from into a kept event between atomic events is happens-before -/
  rf_at : ∀ r w, keep r → G.rf r = some w → G.IsAtomic w → G.IsAtomic r →
    (RC11.hb rs).den G w r

omit [ModeClass Md] [DecidableEq X] in
/-- A write unordered with a read is one it may see. -/
theorem maySee_of_unordered {G : Graph Md X V O} {hb : Rel}
    (htr : ∀ a b c, hb a b → hb b c → hb a c) {r w : Eid} (hw : G.isW w) (hl : G.sameLoc r w)
    (h1 : ¬ hb r w) (h2 : ¬ hb w r) : G.MaySee hb r w :=
  ⟨hw, hl, h1, fun _ _ _ ha hb' => h2 (htr _ _ _ ha hb')⟩

omit [ModeClass Md] [DecidableEq X] in
/-- A graph whose coherence order is `l`'s order on the writes to each location is well formed,
given that its reads read from writes to their locations. -/
theorem wf_of_before {G₀ : Graph Md X V O} {l : List Eid} (hnd : l.Nodup)
    (hrf : ∀ r w, G₀.rf r = some w → G₀.isR r ∧ G₀.isW w ∧ G₀.sameLoc r w)
    (hco : ∀ a b, G₀.co a b ↔ G₀.isW a ∧ G₀.isW b ∧ G₀.sameLoc a b ∧ Before l a b)
    (hmem : ∀ e, G₀.isW e → e ∈ l) : G₀.Wf where
  rf_dom := hrf
  co_dom a b hab := let ⟨h1, h2, h3, _⟩ := (hco a b).mp hab; ⟨h1, h2, h3⟩
  co_irrefl a hab := before_irrefl hnd ((hco a a).mp hab).2.2.2
  co_trans a b c h1 h2 := by
    obtain ⟨ha, -, hab, h1⟩ := (hco a b).mp h1
    obtain ⟨-, hc, hbc, h2⟩ := (hco b c).mp h2
    exact (hco a c).mpr ⟨ha, hc, sameLoc_trans hab hbc, before_trans hnd h1 h2⟩
  co_total a b ha hb hl hne := (before_total (hmem a ha) (hmem b hb) hne).imp
    (fun h' => (hco a b).mpr ⟨ha, hb, hl, h'⟩)
    (fun h' => (hco b a).mpr ⟨hb, ha, sameLoc_symm hl, h'⟩)

namespace RvCtx
variable {rs : RE Md X V O} {src : Sourceless} {keep : Eid → Prop} {G G' : Graph Md X V O}
  {l : List Eid} (h : RvCtx rs src keep G G' l)
include h

theorem same : G.SameButRval G' := SameButRval.of_revalAt h.rev

/-- The revaluation has the sources of `G` and more. -/
theorem rf_ext {r w : Eid} (hrf : G.rf r = some w) : G'.rf r = some w := by
  by_cases hR : G.RacyRead ((RC11.hb rs).den G) r
  · rw [h.noSrc r hR] at hrf; cases hrf
  · rw [h.rev.2.1 r hR]; exact hrf

/-- Happens-before of `G` is happens-before of the revaluation. -/
theorem hb_mono {a b : Eid} (hab : (RC11.hb rs).den G a b) : (RC11.hb rs).den G' a b :=
  RE.den_mono h.same (fun _ _ => h.rf_ext) _ (RE.rfOnly_hb h.rs_rule.rfOnly) a b hab

theorem before_hb {a b : Eid} (hab : (RC11.hb rs).den G a b) : Before l a b :=
  h.hb_l a b (h.hb_mono hab)

theorem mem {e : Eid} (he : G.mem e) : e ∈ l :=
  (h.mem_l e).mpr ((h.same.mem_iff e).mpr he)

theorem hb_irrefl (a : Eid) : ¬ (RC11.hb rs).den G a a := fun ha =>
  hb_irrefl_coh h.rs_ok.back h.wf' h.cons' a (h.hb_mono ha)

/-- Coherence on the revaluation (coherence-only's axiom, RC11's): happens-before, then the
extended coherence order, is no loop. -/
theorem coh {a b : Eid} (h1 : (RC11.hb rs).den G a b) (h2 : (eco : RE Md X V O).den G' b a) :
    False :=
  Coh.irrefl_hb_eco h.cons' a ⟨b, h.hb_mono h1, .inr h2⟩

theorem co' {a b : Eid} (hab : G.co a b) : G'.co a b := by rw [h.rev.1]; exact hab

theorem eco_co {a b : Eid} (hab : G.co a b) : (eco : RE Md X V O).den G' a b :=
  .single (.inr (.inl (h.co' hab)))

/-- An SC-before edge of the revaluation between two atomic events is in `l`'s order. -/
theorem before_scb {a b : Eid} (ka : keep a) (kb : keep b) (ha : G.IsAtomic a) (hb : G.IsAtomic b)
    (hab : (RC11.scb rs).den G' a b) : Before l a b :=
  h.scb_l a b ka kb ha hb hab

theorem before_co {a b : Eid} (ha : G.IsAtomic a) (hb : G.IsAtomic b)
    (hab : G.co a b) : Before l a b :=
  h.before_scb (h.kW a (h.wf.co_dom a b hab).1) (h.kW b (h.wf.co_dom a b hab).2.1) ha hb
    (.inr (.inr (.inr (.inl (h.co' hab)))))

/-- **A read's source is a write it may see.** -/
theorem maySee_src {r w0 : Eid} (hrf : G.rf r = some w0) :
    G.MaySee ((RC11.hb rs).den G) r w0 := by
  have hrf' := h.rf_ext hrf
  obtain ⟨-, hw0, hl0⟩ := h.wf.rf_dom r w0 hrf
  refine ⟨hw0, hl0, fun h1 => h.coh h1 (.single (.inl hrf')), fun w' hw' hlw' h1 h2 => ?_⟩
  have hne : w0 ≠ w' := by rintro rfl; exact h.hb_irrefl _ h1
  have hrw : r ≠ w' := by rintro rfl; exact h.hb_irrefl _ h2
  rcases h.wf.co_total w0 w' hw0 hw' (sameLoc_trans (sameLoc_symm hl0) hlw') hne with hco | hco
  · exact h.coh h2 (.single (.inr (.inr (.inl ⟨hrw, w0, hrf', h.co' hco⟩))))
  · exact h.coh h1 (h.eco_co hco)

/-- **A read with no race reads from a write that happens before it.** -/
theorem rf_hb {r w0 : Eid} (hR : ¬ G.RacyRead ((RC11.hb rs).den G) r) (kr : keep r)
    (hrf : G.rf r = some w0) : (RC11.hb rs).den G w0 r := by
  have hrf' := h.rf_ext hrf
  obtain ⟨hr, hw, hl0⟩ := h.wf.rf_dom r w0 hrf
  by_cases hat : G.IsAtomic w0 ∧ G.IsAtomic r
  · exact h.rf_at r w0 kr hrf hat.1 hat.2
  · refine Classical.byContradiction fun hn =>
      hR ⟨hr, r, w0, .inl rfl, .inr (h.maySee_src hrf), .inl ?_⟩
    have hne : r ≠ w0 := by
      rintro rfl
      exact Coh.rf_irrefl h.wf' h.cons' r hrf'
    exact ⟨hne, hl0, .inr hw, fun ⟨h1, h2⟩ => hat ⟨h2, h1⟩, (h.maySee_src hrf).2.2.1, hn⟩

/-- **Above a write that happens before a read there is a write it may see.** -/
theorem exists_maySee {r w : Eid} (hw : G.isW w) (hlw : G.sameLoc r w)
    (hwr : (RC11.hb rs).den G w r) : ∃ w', G.MaySee ((RC11.hb rs).den G) r w' ∧
      (w' = w ∨ (RC11.hb rs).den G w w') ∧ (RC11.hb rs).den G w' r := by
  obtain ⟨m, -, ⟨hm, hlm, hwm, hmr⟩, hlast⟩ := exists_last (p := fun w' => G.isW w' ∧
      G.sameLoc r w' ∧ (w' = w ∨ (RC11.hb rs).den G w w') ∧ (RC11.hb rs).den G w' r)
    h.nodup (h.mem (mem_of_has hw)) ⟨hw, hlw, .inl rfl, hwr⟩
  refine ⟨m, ⟨hm, hlm, fun h1 => h.hb_irrefl _ (Relation.TransGen.trans h1 hmr),
    fun w' hw' hl' h1 h2 => ?_⟩, hwm, hmr⟩
  refine hlast w' ⟨hw', hl', .inr ?_, h2⟩ (h.before_hb h1)
  rcases hwm with rfl | hwm
  · exact h1
  · exact Relation.TransGen.trans hwm h1

/-- **No write to a race-free read's location comes between its source and it in `l`**, and none
comes before it if it has no source. A write it may see that races would make it a racing read;
one that happens before it is coherence-before its source (coherence on the revaluation);
two atomic ones are ordered by the partial SC order, which `l` extends. -/
theorem between {r w : Eid} (hR : ¬ G.RacyRead ((RC11.hb rs).den G) r) (kr : keep r)
    (hr : G.isR r) (hw : G.isW w) (hlw : G.sameLoc r w) (hne : w ≠ r) (hT : Before l w r) :
    (∀ w0, G.rf r = some w0 → w = w0 ∨ Before l w w0) ∧ (G.rf r = none → False) := by
  have hnd := h.nodup
  have hnrw : ¬ (RC11.hb rs).den G r w := fun h1 => before_asymm hnd (h.before_hb h1) hT
  have racy : ∀ a b, (a = r ∨ G.MaySee ((RC11.hb rs).den G) r a) →
      (b = r ∨ G.MaySee ((RC11.hb rs).den G) r b) → G.Race ((RC11.hb rs).den G) a b → False :=
    fun a b ha hb' hab => hR ⟨hr, a, b, ha, hb', .inl hab⟩
  by_cases hwr : (RC11.hb rs).den G w r
  · refine ⟨fun w0 hrf => ?_, fun hrf => ?_⟩
    · have hrf' := h.rf_ext hrf
      obtain ⟨-, hw0, hl0⟩ := h.wf.rf_dom r w0 hrf
      by_cases he : w = w0
      · exact .inl he
      right
      have hco : G.co w w0 := by
        rcases h.wf.co_total w w0 hw hw0 (sameLoc_trans (sameLoc_symm hlw) hl0) he with hco | hco
        · exact hco
        · exact (h.coh hwr (.single (.inr (.inr (.inl
            ⟨fun e => hne e.symm, w0, hrf', h.co' hco⟩))))).elim
      by_cases h1 : (RC11.hb rs).den G w w0
      · exact h.before_hb h1
      obtain ⟨ws, hms, hws, hwsr⟩ := h.exists_maySee hw hlw hwr
      have hws0 : ws ≠ w0 := by
        rintro rfl
        rcases hws with rfl | hws
        · exact he rfl
        · exact h1 hws
      have hlws0 : G.sameLoc ws w0 := sameLoc_trans (sameLoc_symm hms.2.1) hl0
      have hrws : r ≠ ws := by rintro rfl; exact h.hb_irrefl _ hwsr
      have hco' : G.co ws w0 := by
        rcases h.wf.co_total ws w0 hms.1 hw0 hlws0 hws0 with hco' | hco'
        · exact hco'
        · exact (h.coh hwsr (.single (.inr (.inr (.inl ⟨hrws, w0, hrf', h.co' hco'⟩))))).elim
      by_cases hat : G.IsAtomic ws ∧ G.IsAtomic w0
      · have hb0 := h.before_co hat.1 hat.2 hco'
        rcases hws with rfl | hws
        · exact hb0
        · exact before_trans hnd (h.before_hb hws) hb0
      · exfalso
        refine racy ws w0 (.inr hms) (.inr (h.maySee_src hrf))
          ⟨hws0, hlws0, .inl hms.1, hat, fun h3 => h1 ?_, fun h3 => h.coh h3 (h.eco_co hco')⟩
        rcases hws with rfl | hws
        · exact h3
        · exact Relation.TransGen.trans hws h3
    · have hrf' : G'.rf r = none := by rw [h.rev.2.1 r hR]; exact hrf
      exact h.coh hwr (.single (.inr (.inr (.inr ⟨fun e => hne e.symm, hrf',
        (h.same.isR_iff r).mpr hr, (h.same.isW_iff w).mpr hw, (h.same.sameLoc_iff r w).mpr hlw⟩))))
  · have hmw := maySee_of_unordered (G := G) (fun _ _ _ => Relation.TransGen.trans) hw hlw hnrw hwr
    have hat : G.IsAtomic r ∧ G.IsAtomic w := Classical.byContradiction fun hat =>
      racy r w (.inl rfl) (.inr hmw) ⟨fun e => hne e.symm, hlw, .inr hw, hat, hnrw, hwr⟩
    refine ⟨fun w0 hrf => ?_, fun hrf => ?_⟩
    · have hrf' := h.rf_ext hrf
      obtain ⟨-, hw0, hl0⟩ := h.wf.rf_dom r w0 hrf
      by_cases he : w = w0
      · exact .inl he
      right
      rcases h.wf.co_total w w0 hw hw0 (sameLoc_trans (sameLoc_symm hlw) hl0) he with hco | hco
      · by_cases at0 : G.IsAtomic w0
        · exact h.before_co hat.2 at0 hco
        · by_cases h1 : (RC11.hb rs).den G w w0
          · exact h.before_hb h1
          · exfalso
            exact racy w w0 (.inr hmw) (.inr (h.maySee_src hrf)) ⟨he,
              sameLoc_trans (sameLoc_symm hlw) hl0, .inl hw, fun hh => at0 hh.2, h1,
              fun h2 => h.coh h2 (h.eco_co hco)⟩
      · exact absurd (h.before_scb kr (h.kW w hw) hat.1 hat.2 (.inr (.inr (.inr (.inr (.inl
          ⟨fun e => hne e.symm, w0, hrf', h.co' hco⟩)))))) (before_asymm hnd hT)
    · have hrf' : G'.rf r = none := by rw [h.rev.2.1 r hR]; exact hrf
      exact before_asymm hnd hT (h.before_scb kr (h.kW w hw) hat.1 hat.2
        (.inr (.inr (.inr (.inr (.inr
          ⟨fun e => hne e.symm, hrf', (h.same.isR_iff r).mpr hr, (h.same.isW_iff w).mpr hw,
            (h.same.sameLoc_iff r w).mpr hlw⟩))))))

/-! ### The SC revaluation along `l` is SC-consistent -/

theorem mem_of_rfS {r w : Eid} {d : X → V → V}
    (hrf : (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).rf r = some w) : r ∈ l := by
  by_cases hS : G.RacyRead ((RC11.hb rs).den G) r
  · exact h.mem (mem_of_has hS.1)
  · rw [scRev_rf_of_not hS] at hrf; exact h.mem (mem_of_has (h.wf.rf_dom r w hrf).1)

/-- **Every edge of SC's acyclic relation on the SC revaluation is in `l`'s order.** -/
theorem before_ord {d : X → V → V} {a b : Eid} (ka : keep a) (kb : keep b)
    (hab : (SC.ord : RE Md X V O).den (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d) a b) :
    Before l a b := by
  have hnd := h.nodup
  have hsame := (scRev_same : G.SameButRval (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d))
  rcases hab with hab | hab | hab | hab
  · have hpo : G.po a b := by rw [← hsame.po_eq]; exact den_po ▸ hab
    exact h.before_hb (RC11.po_sub_hb rs _ _ hpo)
  · change (G.scRev _ l d).rf b = some a at hab
    by_cases hS : G.RacyRead ((RC11.hb rs).den G) b
    · rw [scRev_rf_of hS] at hab
      exact (lastBefore_some hnd (h.mem (mem_of_has hS.1)) hab).2.1
    · rw [scRev_rf_of_not hS] at hab; exact h.before_hb (h.rf_hb hS kb hab)
  · exact hab.2.2.2
  · rcases hab with ⟨hne, w0, hrf, hco⟩ | ⟨hne, hrf, hR'', hW, hl⟩
    · have ha := h.mem_of_rfS hrf
      have hb := h.mem (mem_of_has hco.2.1)
      rcases before_total ha hb hne with h1 | h1
      · exact h1
      exfalso
      by_cases hS : G.RacyRead ((RC11.hb rs).den G) a
      · rw [scRev_rf_of hS] at hrf
        obtain ⟨⟨-, hl0⟩, -, hmax⟩ := lastBefore_some hnd ha hrf
        rcases hmax b ⟨hco.2.1, sameLoc_trans hl0 hco.2.2.1⟩ h1 with rfl | h2
        · exact before_irrefl hnd hco.2.2.2
        · exact before_asymm hnd h2 hco.2.2.2
      · rw [scRev_rf_of_not hS] at hrf
        obtain ⟨hr, -, hl0⟩ := h.wf.rf_dom a w0 hrf
        rcases (h.between hS ka hr hco.2.1 (sameLoc_trans hl0 hco.2.2.1) (Ne.symm hne) h1).1 w0 hrf
          with rfl | h2
        · exact before_irrefl hnd hco.2.2.2
        · exact before_asymm hnd h2 hco.2.2.2
    · have hW' := (hsame.isW_iff b).mp hW
      have hl' := (hsame.sameLoc_iff a b).mp hl
      have hb := h.mem (mem_of_has hW')
      have ha := h.mem ((hsame.mem_iff a).mp (mem_of_has hR''))
      rcases before_total ha hb hne with h1 | h1
      · exact h1
      exfalso
      by_cases hS : G.RacyRead ((RC11.hb rs).den G) a
      · rw [scRev_rf_of hS] at hrf
        exact lastBefore_none ha hrf hnd ⟨hW', hl'⟩ h1
      · rw [scRev_rf_of_not hS] at hrf
        exact (h.between hS ka ((hsame.isR_iff a).mp hR'') hW' hl' (Ne.symm hne) h1).2 hrf

variable {d : X → V → V}

/-- **The SC revaluation is well formed.** -/
theorem scRev_wf : (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).Wf := by
  have hsame := (scRev_same : G.SameButRval (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d))
  refine wf_of_before h.nodup (fun r w hrf => ?_) (fun a b => ?_)
    (fun e he => h.mem (mem_of_has ((hsame.isW_iff e).mp he)))
  · rw [hsame.isR_iff, hsame.isW_iff, hsame.sameLoc_iff]
    by_cases hS : G.RacyRead ((RC11.hb rs).den G) r
    · rw [scRev_rf_of hS] at hrf
      obtain ⟨⟨hw, hl⟩, -⟩ := lastBefore_some h.nodup (h.mem (mem_of_has hS.1)) hrf
      exact ⟨hS.1, hw, hl⟩
    · rw [scRev_rf_of_not hS] at hrf; exact h.wf.rf_dom r w hrf
  · rw [hsame.isW_iff, hsame.isW_iff, hsame.sameLoc_iff]; exact Iff.rfl

/-- **`G` with the SC revaluation's coherence order is well formed.** -/
theorem setCo_wf : (G.setCo (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).co).Wf :=
  wf_of_before h.nodup h.wf.rf_dom (fun _ _ => Iff.rfl) (fun _ he => h.mem (mem_of_has he))

omit [DecidableEq X] h in
/-- **The SC revaluation revalues the racing reads of `G` with that coherence order.** -/
theorem setCo_revalAt :
    (G.setCo (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).co).RevalAt
      (G.RacyRead ((RC11.hb rs).den G)) (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d) := by
  refine ⟨rfl, fun e hS => scRev_rf_of_not hS, fun e => ?_⟩
  by_cases hS : G.RacyRead ((RC11.hb rs).den G) e
  · obtain ⟨lr, hlr, hR⟩ := hS.1
    obtain ⟨x, v, hx, hv⟩ := Lab.read_cases hR
    refine .inr ⟨hS, scVal G l d e x v, ?_⟩
    rw [scRev_lab_of hS]
    show _ = (G.lab e).map _
    rw [hlr, Option.map_some, Option.map_some, Lab.mapRval_eq hx hv]
  · exact .inl (scRev_lab_of_not hS)

/-- **Values along the SC revaluation's reads-from are right.** -/
theorem scRev_valOk : (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).ValOk := by
  have hsame := (scRev_same : G.SameButRval (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d))
  intro r w hrf
  rw [hsame.bind_wval]
  by_cases hS : G.RacyRead ((RC11.hb rs).den G) r
  · rw [scRev_rf_of hS] at hrf
    obtain ⟨⟨hw, -⟩, -⟩ := lastBefore_some h.nodup (h.mem (mem_of_has hS.1)) hrf
    obtain ⟨lr, hlr, hR⟩ := hS.1
    obtain ⟨x, v, hx, hv⟩ := Lab.read_cases hR
    obtain ⟨lw, hlw, hW⟩ := hw
    obtain ⟨vw, hvw⟩ := wval_isSome hW
    rw [scRev_lab_of hS, hlr, Option.map_some, Option.bind_some, Lab.mapRval_eq hx hv,
      Lab.rval_setRval hR, hlw, Option.bind_some, hvw]
    unfold scVal
    rw [hrf]; simp [hlw, hvw]
  · rw [scRev_rf_of_not hS] at hrf
    rw [scRev_lab_of_not hS]
    have hlab : G'.lab r = G.lab r := (h.rev.2.2 r).resolve_right fun ⟨hs, _⟩ => hS hs
    have := h.cons'.1 r w (h.rf_ext hrf)
    rwa [hlab, h.same.bind_wval] at this

/-- **The SC revaluation has the sources the rule for sourceless reads asks**, when a racing read
under the rule `forbidden` has a write before it. -/
theorem scRev_src (hsrc : src = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    src.ok (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d) := by
  have hsame := (scRev_same : G.SameButRval (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d))
  cases src with
  | anyValue => trivial
  | forbidden =>
    have hall := hsrc.resolve_left (by intro h'; cases h')
    intro r hr
    by_cases hS : G.RacyRead ((RC11.hb rs).den G) r
    · rw [scRev_rf_of hS]
      obtain ⟨w, hw, hl, hwr⟩ := hall r hS
      cases hlb : lastBefore l (fun w => G.isW w ∧ G.sameLoc r w) r with
      | none =>
        exact absurd (h.before_hb hwr)
          (lastBefore_none (h.mem (mem_of_has hS.1)) hlb h.nodup ⟨hw, hl⟩)
      | some _ => rfl
    · rw [scRev_rf_of_not hS, ← h.rev.2.1 r hS]
      exact h.cons'.2.1 r ((h.same.isR_iff r).mpr ((hsame.isR_iff r).mp hr))

/-- **The SC revaluation keeps initial values**, when a racing read with no write before it
gets its location's initial value. -/
theorem scRev_initVal {init : X → V} (hd : ∀ x v, d x v = init x) (hi : G'.InitVal init) :
    (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).InitVal init := by
  have hsame := (scRev_same : G.SameButRval (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d))
  intro r x v hrf hloc hv
  rw [hsame.loc_eq] at hloc
  by_cases hS : G.RacyRead ((RC11.hb rs).den G) r
  · rw [scRev_rf_of hS] at hrf
    obtain ⟨lr, hlr, hR⟩ := hS.1
    obtain ⟨x', v', hx', hv'⟩ := Lab.read_cases hR
    have hxx : x' = x := by
      unfold Graph.loc? at hloc; rw [hlr, Option.bind_some, hx'] at hloc; exact Option.some.inj hloc
    subst hxx
    rw [scRev_lab_of hS, hlr, Option.map_some, Option.bind_some, Lab.mapRval_eq hx' hv',
      Lab.rval_setRval hR] at hv
    unfold scVal at hv
    rw [hrf] at hv
    rw [← Option.some.inj hv, hd]
  · rw [scRev_rf_of_not hS, ← h.rev.2.1 r hS] at hrf
    rw [scRev_lab_of_not hS] at hv
    have hlab : G'.lab r = G.lab r := (h.rev.2.2 r).resolve_right fun ⟨hs, _⟩ => hS hs
    exact hi r x v hrf (by rw [h.same.loc_eq]; exact hloc) (by rw [hlab]; exact hv)

end RvCtx

end Core

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## The hypothesis: SC executions under the race rule are race-free -/

section DRF
variable [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}
  {ok : Lab Md X V O → Prop}

omit [ScLaws Md] [DecidableEq X] in
/-- A stronger model accepts what a weaker one does under the race rule. -/
theorem Graph.RaceValOk.mono {G : Graph Md X V O} {c₁ c₂ : Graph Md X V O → Prop} {hb : Rel}
    (h12 : ∀ H, c₁ H → c₂ H) (h : G.RaceValOk c₁ hb ok) : G.RaceValOk c₂ hb ok :=
  ⟨h.1, let ⟨G', hW, hr, hc⟩ := h.2; ⟨G', hW, hr, h12 G' hc⟩⟩

end DRF

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section DRF
variable [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}
  {ok : Lab Md X V O → Prop}

/-- **The SC executions of a program under the race rule are race-free**: every well-formed graph
with the labels of one of its runs (`P`) that `cons` accepts under the race rule and that keeps the
causal axiom, races measured with RC11's happens-before over `rs`, has no race. The axiom is asked
of the execution, whose racing reads take no write, rather than of the revaluation `cons` judges:
a racing read's revalued source only lets the model judge the rest of the graph, and SC's order
may leave it no source but a write of a thread spawned unordered after it
(`FVM.Tests.Memory.Binding.DRF.Cau`). For a model with the axiom (`cons`), the premise follows
from it (`Graph.RevalAt.causalAx`). -/
def ScRuleFree (P : (Eid → Option (Lab Md X V O)) → Prop) (cons : Graph Md X V O → Prop)
    (rs : RE Md X V O) (ok : Lab Md X V O → Prop) : Prop :=
  ∀ H : Graph Md X V O, P H.lab → H.Wf → H.RaceValOk cons ((RC11.hb rs).den H) ok →
    (Cat.causalAx : Ax Md X V O).holds H → H.RaceFree rs

/-- **The SC executions of a program under the race rule have no race of either kind**: `ScRuleFree`
with apart races counted. -/
def ScRuleFreeA (P : (Eid → Option (Lab Md X V O)) → Prop) (cons : Graph Md X V O → Prop)
    (rs : RE Md X V O) (ok : Lab Md X V O → Prop) : Prop :=
  ∀ H : Graph Md X V O, P H.lab → H.Wf → H.RaceValOk cons ((RC11.hb rs).den H) ok →
    (Cat.causalAx : Ax Md X V O).holds H → H.RaceFreeA rs

omit [ScLaws Md] [DecidableEq X] in
/-- **Race-free SC executions with no apart atomics have no race of either kind**: `ScRuleFree`
gives `ScRuleFreeA` over the label functions with no two atomic accesses to one location apart
(`RaceFree.raceFreeA`). -/
theorem ScRuleFree.noApart {P : (Eid → Option (Lab Md X V O)) → Prop}
    {cons : Graph Md X V O → Prop} (h : ScRuleFree P cons rs ok) :
    ScRuleFreeA (fun L => P L ∧ LabNoApartAtomics L) cons rs ok :=
  fun H hH hW hok hc => (h H hH.1 hW hok hc).raceFreeA hH.2

end DRF

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section DRF
variable [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}
  {ok : Lab Md X V O → Prop}

omit [ScLaws Md] in
/-- **SC under the race rule is inside RC11 under it**, for any graph. -/
theorem Graph.RaceValOk.rc11_of_sc {G : Graph Md X V O} {hb : Rel} (hrs : RsOk rs)
    (h : G.RaceValOk ((SC.cat : Cat Md X V O).cons src) hb ok) :
    G.RaceValOk ((RC11.cat rs).cons src) hb ok :=
  h.mono fun _ => FVM.Memory.Binding.rc11_of_sc hrs.back

end DRF

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## A binding's logs -/

theorem readsEvents_ofCat [DecidableEq X] (src : Sourceless) (c : Cat Md X V O) :
    ReadsEvents (SplitModel.ofCat src c trueFin).cons :=
  fun G H hl hr hc h => ⟨Cat.readsEvents src c G H hl hr hc h.1, trivial⟩

namespace Binding
variable {Q : Type → Type} {Err E : Type} [ModeClass Md] [DecidableEq X]
  (b : Binding Q Err E Md X V O) {C R : Type}

/-- **The label functions of a set of logs** `Logs`: what the graph of one of them labels its
events with; its reads-from and coherence are the model's to choose. -/
def LogLabs (Logs : List (Ev E (Access X V b.AMd)) → Prop) :
    (Eid → Option (Lab Md X V O)) → Prop :=
  fun lab => ∃ L, Logs L ∧ (b.graph L).lab = lab

/-- **The logs of a program's runs**: of a run that reaches a configuration, or of one with a
fault under either rule for what follows undefined behaviour, for some oracle. -/
def RunLog (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (c₀ : C)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∃ po, (∃ k, Reach (b.prog p pick) po (b.initCfg c₀) L k) ∨
    ∃ (u : PostUB) (i : Tid) (f : Fault Err), PostUB.FaultRun u (b.prog p pick) po (b.initCfg c₀) L i f

/-- **The label functions of a program's runs** (`LogLabs` of `RunLog`). The runs include those
that continue arbitrarily after UB, whose events may be any: a hypothesis over these label
functions (`ScRuleFree`) fails for race-free programs where two threads read one location and use
the value where poison is UB (module doc; `FVM.Tests.Memory.Binding.DRF.Binding`,
`twoReaders_rejected`). The hypothesis over the runs judged letter-first (`RunLabsT`) does not. -/
def RunLabs (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (c₀ : C) :
    (Eid → Option (Lab Md X V O)) → Prop :=
  b.LogLabs (b.RunLog p pick c₀)

/-- **The logs of a program's runs judged letter-first**: of a run with silenced threads
(`LetterFirst.Run`, `FVM.Libraries.Concurrency.Pool.LetterFirst`), for some oracle: a thread whose
move faults with UB makes no move after it, and the others go on, possibly to another thread's fault
of another kind (docs: pool, "Letter-first"). A run that reaches a configuration and one that ends
at its first fault are such runs (`Reach.toLetterFirst`, `PostUB.FaultRun.stop_letterFirst`); each is a run
of the program (`RunLogT.runLog`). -/
def RunLogT (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (c₀ : C)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∃ po A, LetterFirst.Run (b.prog p pick) po (b.initCfg c₀) L A

/-- **The label functions of a program's runs judged letter-first** (`LogLabs` of `RunLogT`): no
event a thread would log after its UB is among them, so a hypothesis over them (`ScRuleFree`) holds
of race-free programs where two threads read one location and use the value where poison is UB
(`FVM.Tests.Memory.Binding.DRF.Binding`, `twoReaders_accepted`). -/
def RunLabsT (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (c₀ : C) :
    (Eid → Option (Lab Md X V O)) → Prop :=
  b.LogLabs (b.RunLogT p pick c₀)

/-- **The logs of a program's runs with each faulting move judged by `J`** (`RunJ`,
`FVM.Libraries.Concurrency.Pool.LetterFirst`), for some oracle, the judge possibly depending on it:
those of the safety judgement's runs (`RunJ` at `Judge.ubAlways`, with `Judge.ubAlways`), of the
letter-first runs (`Judge.whole`: `RunLogT`, by definition), or of each faulting operation
unexecuted (`Judge.unexec`). -/
def RunLogJ (J : POrc → Judge b.TSt b.LMem Err E C R (Access X V b.AMd)) (p : RProg Q C R)
    (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (c₀ : C)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∃ po A, RunJ (J po) (b.prog p pick) po (b.initCfg c₀) L A

/-- **The label functions of a program's runs with each faulting move judged by `J`** (`LogLabs`
of `RunLogJ`). -/
def RunLabsJ (J : POrc → Judge b.TSt b.LMem Err E C R (Access X V b.AMd)) (p : RProg Q C R)
    (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (c₀ : C) :
    (Eid → Option (Lab Md X V O)) → Prop :=
  b.LogLabs (b.RunLogJ J p pick c₀)

variable {b} {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc}
  {c₀ : C} {L : List (Ev E (Access X V b.AMd))} {β : Behaviour Err} {rs : RE Md X V O}
  {ok : Lab Md X V O → Prop}

omit [ModeClass Md] [DecidableEq X] in
/-- **A log of a run judged letter-first is a log of a run** (`RunLog`): with no thread silenced a
run that reaches a configuration (`LetterFirst.Reach.reach`), otherwise a run of arbitrary
continuation with the first fault silenced (`LetterFirst.Run.arbRun`). -/
theorem RunLogT.runLog (h : b.RunLogT p pick c₀ L) : b.RunLog p pick c₀ L := by
  obtain ⟨po, A, hr⟩ := h
  refine ⟨po, ?_⟩
  cases A with
  | nil =>
    cases hr with
    | reach h => exact .inl ⟨_, h.reach⟩
  | cons a A => exact .inr ⟨.arb, a.1, a.2, a :: A, hr.arbRun, List.mem_cons_self ..⟩

omit [ModeClass Md] in
/-- **The label functions of the runs judged letter-first are among those of the runs.** -/
theorem runLabsT_sub {lab : Eid → Option (Lab Md X V O)} (h : b.RunLabsT p pick c₀ lab) :
    b.RunLabs p pick c₀ lab :=
  let ⟨L, hL, he⟩ := h; ⟨L, hL.runLog, he⟩

/-- **A behaviour of a program under the race rule is a log of one of its runs, consistent as a
whole**: a race, which the rule makes no error, or a raised flag ends a run that is one. -/
theorem BehavesW.runLog (h : (b.raceVal rs ok).BehavesW p pick po c₀ L β) :
    (b.raceVal rs ok).RunLog p pick c₀ L ∧ (b.raceVal rs ok).WCons L := by
  cases h with
  | run hr hm => exact ⟨⟨po, .inl ⟨_, hr⟩⟩, hm⟩
  | ub _ hf hm => exact ⟨⟨po, .inr ⟨.arb, _, _, hf⟩⟩, hm⟩
  | ends _ hf hm => exact ⟨⟨po, .inr ⟨.stop, _, _, hf⟩⟩, hm⟩
  | race hr hm _ => exact ⟨⟨po, .inl ⟨_, hr⟩⟩, hm⟩
  | flag hr hm _ => exact ⟨⟨po, .inl ⟨_, hr⟩⟩, hm⟩

/-- **A behaviour of a program under the race rule judged letter-first is a log of one of its runs
judged letter-first, consistent as a whole**: a run is a run with no thread silenced, a fault
judged letter-first is in such a run, and a run that ends at its first fault is one with that
fault (`PostUB.FaultRun.stop_letterFirst`). -/
theorem BehavesT.runLogT (h : (b.raceVal rs ok).BehavesT p pick po c₀ L β) :
    (b.raceVal rs ok).RunLogT p pick c₀ L ∧ (b.raceVal rs ok).WCons L := by
  cases h with
  | run hr hm => exact ⟨⟨po, [], .reach hr.toLetterFirst⟩, hm⟩
  | ub _ hf hm => obtain ⟨A, hr, -⟩ := hf; exact ⟨⟨po, A, hr⟩, hm⟩
  | ends _ hf hm => obtain ⟨A, hr, -⟩ := hf.stop_letterFirst; exact ⟨⟨po, A, hr⟩, hm⟩
  | race hr hm _ => exact ⟨⟨po, [], .reach hr.toLetterFirst⟩, hm⟩
  | flag hr hm _ => exact ⟨⟨po, [], .reach hr.toLetterFirst⟩, hm⟩

/-! ### The hypothesis over a set of logs

DRF-SC for a binding (`Binding.drf_sc_ruleAOf`, `FVM.Libraries.Memory.Binding.DRF.Rule`) is stated
once for a set of logs `Logs`, the hypothesis ranging over their label functions (`LogLabs`), and
instantiated over the runs judged letter-first (`RunLogT`) and over the runs continued arbitrarily
after UB (`RunLog`). The first hypothesis is the weaker (`ScRuleFree.of_runLabs`): it holds of the
two readers, which the second rejects. -/

/-- **Race-free SC executions over a set of logs have no race of either kind over its logs whose
graphs have no apart atomics** (`RaceFree.raceFreeA`). -/
theorem ScRuleFree.logLabsNoApart {Logs : List (Ev E (Access X V b.AMd)) → Prop}
    {cons : Graph Md X V O → Prop} (h : ScRuleFree (b.LogLabs Logs) cons rs ok) :
    ScRuleFreeA (b.LogLabs fun L => Logs L ∧ LabNoApartAtomics (b.graph L).lab) cons rs ok :=
  fun H ⟨L, ⟨hL, hn⟩, he⟩ hW hok hc =>
    (h H ⟨L, hL, he⟩ hW hok hc).raceFreeA (noApartAtomics_iff.mpr (he ▸ hn))

/-! ### Over the runs judged letter-first -/

/-- **The hypothesis over the runs judged letter-first is the weaker**: a program whose SC
executions under the rule, over the label functions of its runs, are race-free, has them race-free
over those of its runs judged letter-first (`runLabsT_sub`). The converse fails on the two readers
(`FVM.Tests.Memory.Binding.DRF.Binding`, `twoReaders_rejected`, `twoReaders_accepted`). -/
theorem ScRuleFree.of_runLabs {cons : Graph Md X V O → Prop}
    (h : ScRuleFree (b.RunLabs p pick c₀) cons rs ok) :
    ScRuleFree (b.RunLabsT p pick c₀) cons rs ok :=
  fun H hH => h H (runLabsT_sub hH)

/-- The same, races of either kind counted. -/
theorem ScRuleFreeA.of_runLabs {cons : Graph Md X V O → Prop}
    (h : ScRuleFreeA (b.RunLabs p pick c₀) cons rs ok) :
    ScRuleFreeA (b.RunLabsT p pick c₀) cons rs ok :=
  fun H hH => h H (runLabsT_sub hH)

end Binding

end FVM.Memory.Binding
