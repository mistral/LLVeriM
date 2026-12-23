import Equiv.Whole.VNormRunner

/-!
# An atomic-call runner with the library-call law

`LibCallStep.io`'s premise quantifies over runners with `LibCallLaw` (`Sim/VLibCall.lean`). The
existing ones (`VRunner`, `excRunner`, `bindRunner`) all run a call by entering its callee, so they
cannot tell a library call at the head from an output inside a defined callee's body. `NRunner`
(`VNormRunner.lean`) takes calls atomically, but halts at a call with only a `CallOutSpec` (it has
no `LibCallLaw`). This file builds `ORunner`: `NRunner`'s walk, which at such a call node emits
the call's `IO_stdout bs` and goes on with the caller's
continuation at the call's result.

* `runO` (generic, section `Gen`): the weighted walk of `nx`/`wt` as a tree, as `VNormRunner.runW`,
  plus output nodes `ox p = some (b, p')` at positions the walk does not move (`nx p = none`): the
  run there is `wt p` silent steps, then the event `oev b`, then the run from `p'`.
  - `runO_step` (★): a step of weight `wt p` is `wt p` silent steps;
  - `runO_out`: an output node is its weight in silent steps, then the event, then the run from `p'`;
  - `runO_stuck`: a node that neither steps nor outputs runs as its term.
* `ORunner ctx w` (section `Run`): `runO` on `VNormRunner`'s `nx ctx`/`wt ctx w`/`term`, with output
  nodes at stuck calls that have a `CallOutSpec` (`oxCall`).

-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Stack
open Equiv.Sim.VInstr
open Equiv.Whole.VNormRunner
open Vellvm.Semantics.Handlers.Memory (memM_interp)

namespace Equiv.Whole.VNormOutRunner
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## A deterministic weighted walk with output nodes, run as a tree -/

section Gen
variable {P : Type 1} {E : Type → Type} {O : Type} {B : Type}
variable (nx : P → Option P) (wt : P → Nat) (term : P → itree E O) (ox : P → Option (B × P))
  (oev : B → E Unit)

/-- What is owed after the silent steps: run from a position (`inl`), or emit an output and run
from a position (`inr`). -/
abbrev Act (P : Type 1) (B : Type) := P ⊕ (B × P)

/-- What the run does at a halting position `q`: `wt q` silent steps then run from `q'`
(`nx q = some q'`), `wt q` silent steps then the output (an output node), or the term. -/
def haltO (q : P) : (Nat × Act P B) ⊕ itree E O :=
  match nx q with
  | some q' => .inl (wt q, .inl q')
  | none =>
    match ox q with
    | some bq => .inl (wt q, .inr bq)
    | none => .inr (term q)

open Classical in
/-- The first halting position of the weight-`0` walk from `p`, and what happens there. -/
noncomputable def jumpO (p : P) : (Nat × Act P B) ⊕ itree E O :=
  if h : ∃ q, ZW nx wt p q ∧ Halt nx wt q then haltO nx wt term ox (Classical.choose h) else .inr spin

theorem jumpO_of {p q : P} (hq : ZW nx wt p q) (hh : Halt nx wt q) :
    jumpO nx wt term ox p = haltO nx wt term ox q := by
  have h : ∃ q, ZW nx wt p q ∧ Halt nx wt q := ⟨q, hq, hh⟩
  unfold jumpO; rw [dif_pos h]
  have := Classical.choose_spec h
  rw [zw_halt_unique nx wt this.1 this.2 hq hh]

theorem jumpO_none {p : P} (h : ¬ ∃ q, ZW nx wt p q ∧ Halt nx wt q) :
    jumpO nx wt term ox p = .inr spin := by
  unfold jumpO; rw [dif_neg h]

theorem jumpO_zero {p p' : P} (h1 : nx p = some p') (h2 : wt p = 0) :
    jumpO nx wt term ox p = jumpO nx wt term ox p' := by
  by_cases h : ∃ q, ZW nx wt p' q ∧ Halt nx wt q
  · obtain ⟨q, hq, hh⟩ := h
    rw [jumpO_of nx wt term ox hq hh, jumpO_of nx wt term ox (.step h1 h2 hq) hh]
  · rw [jumpO_none nx wt term ox h, jumpO_none nx wt term ox]
    rintro ⟨q, hq, hh⟩
    cases hq with
    | refl => rcases hh with h' | h' <;> simp_all
    | step h1' _ hq' => rw [h1] at h1'; cases h1'; exact h ⟨q, hq', hh⟩

/-- An owed action, after its silent steps. -/
def oweF : Nat × Act P B → itreeF E O ((Nat × Act P B) ⊕ itree E O)
  | (k + 1, a) => .TauF (.inl (k, a))
  | (0, .inr (b, q)) => .VisF (oev b) (fun _ => .inl (0, .inl q))
  | (0, .inl q) => .TauF (.inl (0, .inl q))

/-- The run's transition function: `inl (k, a)` owes `k` silent steps, then the action `a`; a
state `inr t` is the tree `t`. Running from `p` (`inl (0, inl p)`) jumps to the first halting
position of the walk from `p`. -/
noncomputable def runOF : (Nat × Act P B) ⊕ itree E O → itreeF E O ((Nat × Act P B) ⊕ itree E O)
  | .inr t => (observe t).map .inr
  | .inl (0, .inl p) =>
    match jumpO nx wt term ox p with
    | .inl x => oweF oev x
    | .inr t => (observe t).map .inr
  | .inl x => oweF oev x

/-- The run from `p`. -/
noncomputable def runO (p : P) : itree E O := corec (runOF nx wt term ox oev) (.inl (0, .inl p))

theorem corecO_inr (t : itree E O) : corec (runOF nx wt term ox oev) (.inr t) = t := by
  refine coinduct (fun a b => ∃ t, a = corec (runOF nx wt term ox oev) (.inr t) ∧ b = t) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, rfl, rfl⟩
  rw [observe_corec]
  simp only [runOF, itreeF.map_map]
  generalize observe b = o
  cases o with
  | RetF r => exact .ret r
  | TauF u => exact .tau ⟨u, rfl, rfl⟩
  | VisF e k => exact .vis e fun x => ⟨k x, rfl, rfl⟩

/-- The tree of an owed action `a` after its silent steps. -/
noncomputable def actT : Act P B → itree E O
  | .inl q => runO nx wt term ox oev q
  | .inr (b, q) => Vis (oev b) (fun _ => runO nx wt term ox oev q)

theorem runOF_owe (k : Nat) (a : Act P B) :
    runOF nx wt term ox oev (.inl (k + 1, a)) = oweF oev (k + 1, a) := rfl

theorem runOF_owe_out (b : B) (q : P) :
    runOF nx wt term ox oev (.inl (0, .inr (b, q))) = oweF oev (0, .inr (b, q)) := rfl

/-- An owed state runs as its silent steps, then its action. -/
theorem corecO_owe (k : Nat) (a : Act P B) :
    corec (runOF nx wt term ox oev) (.inl (k, a)) = taus k (actT nx wt term ox oev a) := by
  induction k with
  | zero =>
    rcases a with q | ⟨b, q⟩
    · rfl
    · apply observe_inj; rw [observe_corec, runOF_owe_out]; simp [oweF, actT, runO, taus]
  | succ k ih =>
    rw [taus, ← ih]; apply observe_inj; rw [observe_corec, runOF_owe]; simp [oweF]

/-- A jump to an owed state with at least one silent step, or to an output. -/
theorem runO_jump {p : P} {k : Nat} {a : Act P B} (hj : jumpO nx wt term ox p = .inl (k, a))
    (hk : 0 < k ∨ ∃ bq, a = .inr bq) : runO nx wt term ox oev p = taus k (actT nx wt term ox oev a) := by
  rw [← corecO_owe]
  apply observe_inj
  rw [runO, observe_corec, observe_corec]
  simp only [runOF, hj]
  rcases k with _ | k
  · obtain ⟨⟨b, q⟩, rfl⟩ := hk.resolve_left (Nat.lt_irrefl 0)
    rfl
  · rfl

/-- **(★)**: a step of weight `wt p` from `p` to `p'` is `wt p` silent steps of the run. -/
theorem runO_step {p p' : P} (h : nx p = some p') :
    runO nx wt term ox oev p = taus (wt p) (runO nx wt term ox oev p') := by
  rcases Nat.eq_zero_or_pos (wt p) with h0 | hpos
  · rw [h0, taus]
    apply observe_inj
    rw [runO, runO, observe_corec, observe_corec]
    simp only [runOF, jumpO_zero nx wt term ox h h0]
  · have hj : jumpO nx wt term ox p = .inl (wt p, .inl p') := by
      rw [jumpO_of nx wt term ox (.refl p) (.inr hpos)]; simp only [haltO, h]
    rw [runO_jump nx wt term ox oev hj (.inl hpos)]; rfl

/-- **An output node** runs as its weight in silent steps, then its event, then the run from `p'`. -/
theorem runO_out {p p' : P} {b : B} (h : nx p = none) (ho : ox p = some (b, p')) :
    runO nx wt term ox oev p = taus (wt p) (Vis (oev b) fun _ => runO nx wt term ox oev p') := by
  have hj : jumpO nx wt term ox p = .inl (wt p, .inr (b, p')) := by
    rw [jumpO_of nx wt term ox (.refl p) (.inl h)]; simp only [haltO, h, ho]
  rw [runO_jump nx wt term ox oev hj (.inr ⟨_, rfl⟩)]; rfl

/-- A position that neither steps nor outputs runs as its term. -/
theorem runO_stuck {p : P} (h : nx p = none) (ho : ox p = none) :
    runO nx wt term ox oev p = term p := by
  have hj : jumpO nx wt term ox p = .inr (term p) := by
    rw [jumpO_of nx wt term ox (.refl p) (.inl h)]; simp only [haltO, h, ho]
  apply observe_inj
  rw [runO, observe_corec]
  simp only [runOF, hj]
  conv => rhs; rw [← corecO_inr nx wt term ox oev (term p), observe_corec]
  simp only [runOF, itreeF.map_map]


/-- **A finite walk** reaches a position `q` that does not step, after silent steps whose number
`A` depends only on the weights of the walk's positions. -/
theorem runO_fin {p : P} (h : WFin nx p) :
    ∃ A q, Reach nx p q ∧ nx q = none ∧ ∀ wt' : P → Nat, (∀ r, Reach nx p r → wt' r = wt r) →
      runO nx wt' term ox oev p = taus A (runO nx wt' term ox oev q) := by
  induction h with
  | stop h => exact ⟨0, _, .refl _, h, fun _ _ => rfl⟩
  | @step p p' h _ ih =>
    obtain ⟨A, q, hr, hq, he⟩ := ih
    refine ⟨wt p + A, q, .step h hr, hq, fun wt' hw => ?_⟩
    rw [runO_step nx wt' term ox oev h, he wt' fun r hr' => hw r (.step h hr'), hw p (.refl _), taus_add]

end Gen

/-! ## Library calls: `CallSpec` and `CallOutSpec` -/

section Lib
variable (ctx : CallE ~> CFGtop)

theorem tauTo_eq_of_not_tau {E : Type → Type} {R : Type} {a b : itree E R} (h : TauTo a b)
    (ha : ∀ u, a ≠ Tau u) : a = b := by
  cases h with
  | refl => rfl
  | tau _ => exact absurd rfl (ha _)

theorem ret_ne_tau {E : Type → Type} {R : Type} (r : R) (u : itree E R) : (Ret r : itree E R) ≠ Tau u := by
  intro h; have := congrArg observe h; simp at this

theorem vis_ne_tau {E : Type → Type} {R X : Type} (e : E X) (k : X → itree E R) (u : itree E R) :
    Vis e k ≠ Tau u := by
  intro h; have := congrArg observe h; simp at this

theorem vis_ne_ret {E : Type → Type} {R X : Type} (e : E X) (k : X → itree E R) (r : R) :
    Vis e k ≠ Ret r := by
  intro h; have := congrArg observe h; simp at this

/-- **A call has no `CallSpec` and `CallOutSpec` at once**: at `k := Ret`, the run of its handler
would reach both a `Ret` and an `IO_stdout` event. -/
theorem callSpec_callOutSpec_excl {c : CallE (exc ⊕ dvalue)} {s : FusedS} {y0 : exc ⊕ dvalue}
    {s0 : FusedS} {bs : List Vellvm.Semantics.VellvmIntegers.int8} {y : exc ⊕ dvalue} {s' : FusedS}
    (h0 : CallSpec ctx c s y0 s0) (h1 : CallOutSpec ctx c s bs y s') : False := by
  have e0 := h0 (T := exc ⊕ dvalue) Ret
  obtain ⟨k', e1, -⟩ := h1 (T := exc ⊕ dvalue) Ret
  rw [VRun_ret] at e0
  rcases tauTo_cmp e0 e1 with h | h
  · exact vis_ne_ret _ _ _ (tauTo_eq_of_not_tau h (ret_ne_tau _)).symm
  · exact vis_ne_ret _ _ _ (tauTo_eq_of_not_tau h (vis_ne_tau _ _))

/-- **A call's `CallOutSpec` is unique**: its output, result and final state. -/
theorem callOutSpec_det {c : CallE (exc ⊕ dvalue)} {s : FusedS}
    {bs bs' : List Vellvm.Semantics.VellvmIntegers.int8} {y y' : exc ⊕ dvalue} {s' s'' : FusedS}
    (h : CallOutSpec ctx c s bs y s') (h' : CallOutSpec ctx c s bs' y' s'') :
    bs = bs' ∧ y = y' ∧ s' = s'' := by
  obtain ⟨k1, a1, b1⟩ := h (T := exc ⊕ dvalue) Ret
  obtain ⟨k2, a2, b2⟩ := h' (T := exc ⊕ dvalue) Ret
  have hv : (Vis (.inl1 (IO_stdout bs)) k1 : MCFGbot (FusedS × (exc ⊕ dvalue))) =
      Vis (.inl1 (IO_stdout bs')) k2 := by
    rcases tauTo_cmp a1 a2 with e | e
    · exact tauTo_eq_of_not_tau e (vis_ne_tau _ _)
    · exact (tauTo_eq_of_not_tau e (vis_ne_tau _ _)).symm
  have ho := congrArg observe hv
  simp only [observe_Vis, itreeF.VisF.injEq, heq_eq_eq, true_and] at ho
  obtain ⟨he, hk⟩ := ho
  cases he
  subst hk
  rw [VRun_ret] at b1 b2
  have := Equiv.Ops.MemInvInitF4.TauTo_ret_det b1 b2
  simp only [Prod.mk.injEq] at this
  exact ⟨rfl, this.2, this.1⟩

end Lib

/-! ## `ORunner` -/

section Run
variable (ctx : CallE ~> CFGtop) (w : CallD → FusedS → Nat) {R : Type}

/-- The output event of `ORunner`. -/
def oev (bs : List Vellvm.Semantics.VellvmIntegers.int8) : MCFGEbot Unit := .inl1 (IO_stdout bs)

/-- The output step at a call event with a `CallOutSpec`: its output, and the caller's
continuation at its result in its final state. -/
noncomputable def oxE : {X : Type} → CFGEtop X → (X → CFGtop R) → FusedS →
    Option (List Vellvm.Semantics.VellvmIntegers.int8 × (CFGtop R × FusedS))
  | _, .inl1 (Call dt cc fv args), k, s =>
      open Classical in
      if h : ∃ q : List Vellvm.Semantics.VellvmIntegers.int8 × (exc ⊕ dvalue) × FusedS,
          CallOutSpec ctx (Call dt cc fv args) s q.1 q.2.1 q.2.2 then
        some ((Classical.choose h).1, (k (Classical.choose h).2.1, (Classical.choose h).2.2))
      else none
  | _, _, _, _ => none

/-- The output step at a position. -/
noncomputable def oxCall (p : CFGtop R × FusedS) :
    Option (List Vellvm.Semantics.VellvmIntegers.int8 × (CFGtop R × FusedS)) :=
  match observe p.1 with
  | .VisF e k => oxE ctx e k p.2
  | _ => none

/-- The run of `ORunner` from `(t, s)`. -/
noncomputable def orun (t : CFGtop R) (s : FusedS) : MCFGbot NOut :=
  runO (nx ctx) (wt ctx w) term (oxCall ctx) oev (t, s)

theorem oxCall_vis {X : Type} (e : CFGEtop X) (k : X → CFGtop R) (s : FusedS) :
    oxCall ctx (Vis e k, s) = oxE ctx e k s := by simp [oxCall]

theorem oxCall_noncall {t : CFGtop R} {s : FusedS} (hc : callData t = none) : oxCall ctx (t, s) = none := by
  unfold oxCall callData at *
  simp only at *
  split
  · rename_i e k ho
    rw [ho] at hc
    cases e with
    | inl1 c => cases c; simp [callDataE] at hc
    | inr1 e => rfl
  · rfl

theorem orun_step {t t' : CFGtop R} {s s' : FusedS} {n : Nat} (h : nstep0 ctx (t, s) = some (n, (t', s')))
    (hc : callData t = none) : orun ctx w t s = taus n (orun ctx w t' s') := by
  unfold orun
  rw [runO_step (nx ctx) (wt ctx w) term (oxCall ctx) oev (p' := (t', s')) (by simp [nx, h])]
  simp [wt, h, hc]

theorem orun_stuck {t : CFGtop R} {s : FusedS} (h : nstep0 ctx (t, s) = none) (ho : oxCall ctx (t, s) = none) :
    orun ctx w t s = term (t, s) := by
  unfold orun; exact runO_stuck (nx ctx) (wt ctx w) term (oxCall ctx) oev (by simp [nx, h]) ho

theorem orun_ub (m : string) (s : FusedS) : orun ctx w (raiseUB m : CFGtop R) s = raiseUB m := by
  rw [← raiseUB_default m]
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  rw [orun_stuck ctx w (by rw [nstep0_vis]; rfl) (by rw [oxCall_vis]; rfl)]
  simp only [term, observe_Vis, termE, subevent, ReSum.resum]
  simp only [callDataE, isUBE, ite_true, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis,
    subevent, ReSum.resum]

theorem orun_call (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS) (h : CallSpec ctx c s y s') :
    TauTo (orun ctx w (Vis (.inl1 c) k) s) (orun ctx w (k y) s') := by
  cases c with
  | Call dt cc fv args =>
  have hex : ∃ p : (exc ⊕ dvalue) × FusedS, CallSpec ctx (Call dt cc fv args) s p.1 p.2 := ⟨(y, s'), h⟩
  have hst : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) k, s) = some (0, (k y, s')) := by
    rw [nstep0_vis]; simp only [evStep]; rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := callSpec_det ctx (Classical.choose_spec hex) h
    rw [h1, h2]
  unfold orun
  rw [runO_step (nx ctx) (wt ctx w) term (oxCall ctx) oev (p' := (k y, s')) (by simp [nx, hst])]
  exact tauTo_taus _ _

theorem orun_mem {X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) (σ' : state) (x : X)
    (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x)) :
    orun ctx w (Vis (memE e) k) s = orun ctx w (k x) (σ', s.2) := by
  refine (orun_step ctx w (n := 0) ?_ ?_)
  · rw [nstep0_vis]; simp only [evStep, memE]
    rw [dif_pos ⟨(σ', x), h⟩, choose_ret _ h]
  · rw [callData_vis]; rfl

theorem orun_stack {X : Type} (e : StackE X) (k : X → CFGtop R) (s : FusedS) (ls' : stack_frame × stack)
    (x : X) (h : handle_stack (E := MCFGEbot) e s.2.1 = Ret (ls', x)) :
    orun ctx w (Vis (stkE e) k) s = orun ctx w (k x) (s.1, (ls', s.2.2)) := by
  refine (orun_step ctx w (n := 0) ?_ ?_)
  · rw [nstep0_vis]; simp only [evStep, stkE]
    rw [dif_pos ⟨(ls', x), h⟩, choose_ret _ h]
  · rw [callData_vis]; rfl

theorem orun_intr (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam) (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (σ' : state) (x : exc ⊕ dvalue)
    (h : memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = Ret (σ', x)) :
    orun ctx w (Vis (intrE (Intrinsic t f args va)) k) s = orun ctx w (k x) (σ', s.2) := by
  refine (orun_step ctx w (n := 0) ?_ ?_)
  · rw [nstep0_vis]; simp only [evStep, intrE]
    rw [dif_pos ⟨(σ', x), ⟨fam, hf, hfam⟩, h⟩, choose_ret' _ h]
  · rw [callData_vis]; rfl

/-- **The output runner**: `NRunner`'s walk (`nstep0`, weight `w` on call steps), where a call with
no `CallSpec` but a `CallOutSpec` emits its output after its weight and goes on with the caller's
continuation at its result (`oxCall`). It meets the 11 `Runner` fields and `LibCallLaw`
(`libCallLaw_ORunner`). -/
noncomputable def ORunner : Runner R NOut where
  run := orun ctx w
  tau t s := orun_step ctx w (nstep0_tau ctx t s) (callData_tau t)
  read x k s v h := .of_eq (by
    refine (orun_step ctx w (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, lrE, h]
    · rw [callData_vis]; rfl)
  write x v k s := .of_eq (by
    refine (orun_step ctx w (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, lwE]
    · rw [callData_vis]; rfl)
  gread x k s v h := .of_eq (by
    refine (orun_step ctx w (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, glE, h]
    · rw [callData_vis]; rfl)
  ub m s := orun_ub ctx w m s
  ctx := ctx
  call c k s y s' h := orun_call ctx w c k s y s' h
  mem e k s σ' x h := .of_eq (orun_mem ctx w e k s σ' x h)
  intr t f args va fam hf hfam k s σ' x h := .of_eq (orun_intr ctx w t f args va fam hf hfam k s σ' x h)
  stack e k s ls' x h := .of_eq (orun_stack ctx w e k s ls' x h)

/-- At a call with a `CallOutSpec`, the walk does not step and the output node is that spec's. -/
theorem orun_out_node (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (y : exc ⊕ dvalue) (s' : FusedS)
    (h : CallOutSpec ctx c s bs y s') :
    nstep0 ctx (Vis (.inl1 c) k, s) = none ∧ oxCall ctx (Vis (.inl1 c) k, s) = some (bs, (k y, s')) := by
  cases c with
  | Call dt cc fv args =>
  constructor
  · rw [nstep0_vis]; simp only [evStep]
    rw [dif_neg]
    rintro ⟨⟨y0, s0⟩, h0⟩
    exact callSpec_callOutSpec_excl ctx h0 h
  · rw [oxCall_vis]; simp only [oxE]
    have hex : ∃ q : List Vellvm.Semantics.VellvmIntegers.int8 × (exc ⊕ dvalue) × FusedS,
        CallOutSpec ctx (Call dt cc fv args) s q.1 q.2.1 q.2.2 := ⟨(bs, y, s'), h⟩
    rw [dif_pos hex]
    obtain ⟨h1, h2, h3⟩ := callOutSpec_det ctx (Classical.choose_spec hex) h
    rw [h1, h2, h3]

/-- An output call runs as its weight in silent steps, then its output, then the caller's
continuation at its result. -/
theorem orun_out (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (y : exc ⊕ dvalue) (s' : FusedS)
    (h : CallOutSpec ctx c s bs y s') :
    orun ctx w (Vis (.inl1 c) k) s =
      taus (wt ctx w (Vis (.inl1 c) k, s)) (Vis (.inl1 (IO_stdout bs)) fun _ => orun ctx w (k y) s') := by
  obtain ⟨h1, h2⟩ := orun_out_node ctx c k s bs y s' h
  unfold orun
  exact runO_out (nx ctx) (wt ctx w) term (oxCall ctx) oev (by simp [nx, h1]) h2

/-- **`ORunner` has the library-call law.** -/
theorem libCallLaw_ORunner : LibCallLaw (ORunner ctx w (R := R)) := by
  intro c k s bs y s' h
  refine ⟨fun _ => orun ctx w (k y) s', ?_, .refl _⟩
  show TauTo (orun ctx w (Vis (.inl1 c) k) s) _
  rw [orun_out ctx w c k s bs y s' h]
  exact tauTo_taus _ _


/-! ## Ghost calls are on the walk -/

/-- **A ghost call is on the walk, under `ORunner`.** If, for every call weight `w`, the run of
`ORunner` from `(t, s)` passes (`TauTo`) through the run from a call node `Vis (Call dt cc fv args) K`
in state `s1`, and the walk from `(t, s)` is finite, then a call node with that data and that state is
on the walk. As `VNormRunner.ghost_on_walk` (weight `N + 1` on the ghost's call), where the walk may
end at an output node: its run is then `N` silent steps and an `IO_stdout` event. -/
theorem ghost_on_walk_O {t : CFGtop R} {s s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop R} (hfin : WFin (nx ctx) (t, s))
    (h : ∀ w, TauTo (orun ctx w t s) (orun ctx w (Vis (.inl1 (Call dt cc fv args)) K) s1)) :
    ∃ q, Reach (nx ctx) (t, s) q ∧ callData q.1 = some (dt, cc, fv, args) ∧ q.2 = s1 := by
  apply Classical.byContradiction
  intro hno
  let w0 : CallD → FusedS → Nat := fun _ _ => 0
  obtain ⟨A, q, hq, hqs, hrun⟩ := runO_fin (nx ctx) (wt ctx w0) term (oxCall ctx) oev hfin
  let N := A + wt ctx w0 q
  open Classical in
  let w : CallD → FusedS → Nat := fun d s' => if d = (dt, cc, fv, args) ∧ s' = s1 then N + 1 else 0
  have hagree : ∀ r, Reach (nx ctx) (t, s) r → wt ctx w r = wt ctx w0 r := by
    intro r hr
    unfold wt
    congr 1
    split
    · rename_i d hd
      simp only [w, w0]
      rw [if_neg]
      rintro ⟨rfl, hs⟩
      exact hno ⟨r, hr, hd, hs⟩
    · rfl
  -- the run of `w` from `(t, s)`: at most `N` silent steps, then a tree `X` that is not a `Tau`
  obtain ⟨j0, X, hj0, hX, hrw, hXr⟩ : ∃ j0 X, j0 ≤ N ∧ (∀ u, X ≠ Tau u) ∧ orun ctx w t s = taus j0 X ∧
      (∀ o, X = Ret o → X = term q) := by
    have e := hrun (wt ctx w) hagree
    cases ho : oxCall ctx q with
    | none =>
      refine ⟨A, term q, by omega, term_ne_tau q, ?_, fun _ _ => rfl⟩
      unfold orun; rw [e, runO_stuck (nx ctx) (wt ctx w) term (oxCall ctx) oev hqs ho]
    | some bq =>
      obtain ⟨b, q'⟩ := bq
      refine ⟨A + wt ctx w0 q, Vis (oev b) fun _ => runO (nx ctx) (wt ctx w) term (oxCall ctx) oev q',
        Nat.le_refl _, vis_ne_tau _ _, ?_, fun o ho' => absurd ho' (vis_ne_ret _ _ _)⟩
      unfold orun
      rw [e, runO_out (nx ctx) (wt ctx w) term (oxCall ctx) oev hqs ho, hagree q hq, taus_add]
  have hw := h w
  rw [hrw] at hw
  have hgw : wt ctx w (Vis (.inl1 (Call dt cc fv args)) K, s1) =
      (match nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) with | some (n, _) => n | none => 0) + (N + 1) := by
    unfold wt
    congr 1
    rw [callData_vis]
    simp [callDataE, w]
  cases hst : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) with
  | some a =>
    obtain ⟨n, q'⟩ := a
    have hn := nstep0_call_zero ctx hst
    rw [hst, hn, Nat.zero_add] at hgw
    have := runO_step (nx ctx) (wt ctx w) term (oxCall ctx) oev
      (p := (Vis (.inl1 (Call dt cc fv args)) K, s1)) (p' := q') (by simp [nx, hst])
    rw [← orun, hgw] at this
    rw [this] at hw
    obtain ⟨j, hj, e⟩ := tauTo_taus_inv hX hw
    exact taus_ne_taus_succ hX (Nat.le_trans hj hj0) e.symm
  | none =>
    rw [hst, Nat.zero_add] at hgw
    cases ho : oxCall ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) with
    | some bq =>
      obtain ⟨b, q'⟩ := bq
      have := runO_out (nx ctx) (wt ctx w) term (oxCall ctx) oev
        (p := (Vis (.inl1 (Call dt cc fv args)) K, s1)) (by simp [nx, hst]) ho
      rw [← orun, hgw] at this
      rw [this] at hw
      obtain ⟨j, hj, e⟩ := tauTo_taus_inv hX hw
      exact taus_ne_taus_succ hX (Nat.le_trans hj hj0) e.symm
    | none =>
      rw [orun_stuck ctx w hst ho] at hw
      obtain ⟨j, -, e⟩ := tauTo_taus_inv hX hw
      obtain ⟨-, e⟩ := taus_eq_ret e.symm
      have e' := hXr _ e
      rw [e'] at e
      obtain ⟨hd, hs⟩ := term_ret_some e
      exact hno ⟨q, hq, hd, hs⟩

end Run

end Equiv.Whole.VNormOutRunner
