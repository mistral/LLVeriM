import Equiv.Whole.RunHypF3
import Equiv.Whole.NWalkCall

/-!
# A discriminating runner, and no ghost `VStep.call`

`VStep.call`'s premise asks for a `TauTo` under **every** `Runner` whose call handler is
`mcfg_ctx F` (`CallPrem`). This file builds one such runner, `NRunner ctx w`, which runs a tree by
the `Runner` laws alone, deterministically (`nstep0`): a `Tau` has weight 1, a local/global read or
write, a memory, memory-intrinsic (`MemFam`) or stack event weight 0, each under exactly its law's
precondition, and a call is taken **atomically** through its `CallSpec` with weight `w c s`. A node no
law moves is *stuck*; the run ends there with its term (`term`): a stuck call returns
`some (call data, state)`, undefined behaviour is `raiseUB`, anything else `none`. A diverging walk
of finite weight runs as `spin`. `runW` is the generic weighted walk as a tree (`corec`), with (★)
`runW_step`: a step of weight `n` is `n` silent steps.

* `NRunner`: all 11 `Runner` fields, `tau` and `ub` as literal equations.
* `ghost_on_walk`: if every `NRunner` run from `(t, s)` passes through a call node with data `c` in
  state `s1`, and the walk from `(t, s)` is finite, then a call node with data `c` in state `s1` is
  on the walk (weight `A + 1` on the ghost's call).
* `vstep_call_real`: two `CallPrem`s from the same tree and state (a `VStep.call`'s and the real call
  point's) have the same call data and call-time state when the walk visits at most one call node
  (`NWalkOneCall`, given for every F4 call by `nwalkOneCall_call_instr` from
  `NWalkCall.nwalk_call_instr`).
* `vstep_call_kV_real` / `vstep_call_kV_runsTo`: the continuations then agree
  after the call (under every runner, and as `RunsTo` final states).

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
open Equiv.Whole.RunHypF3 (FTab)
open Vellvm.Semantics.Handlers.Memory (memM_interp)

namespace Equiv.Whole.VNormRunner
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false


/-- `n` silent steps before `t`. -/
def taus {E : Type → Type} {R : Type} : Nat → itree E R → itree E R
  | 0, t => t
  | n + 1, t => Tau (taus n t)

theorem taus_add {E : Type → Type} {R : Type} (a b : Nat) (t : itree E R) :
    taus (a + b) t = taus a (taus b t) := by
  induction a with
  | zero => simp [taus]
  | succ a ih => rw [Nat.add_right_comm]; simp only [taus, ih]

theorem tauTo_taus {E : Type → Type} {R : Type} (a : Nat) (t : itree E R) : TauTo (taus a t) t := by
  induction a with
  | zero => exact .refl _
  | succ a ih => exact .tau ih

theorem tau_ne_ret' {E : Type → Type} {R : Type} {t : itree E R} {r : R} : (Tau t : itree E R) ≠ Ret r := by
  intro h; have := congrArg observe h; simp at this

theorem tauTo_taus_inv {E : Type → Type} {R : Type} {X Z : itree E R} (hX : ∀ u, X ≠ Tau u) :
    ∀ {A : Nat}, TauTo (taus A X) Z → ∃ j, j ≤ A ∧ Z = taus j X
  | 0, h => by
    cases h with
    | refl => exact ⟨0, Nat.le_refl _, rfl⟩
    | tau _ => exact absurd rfl (hX _)
  | A + 1, h => by
    rcases Equiv.Ops.MemInvInitF4.TauTo_tau_inv h rfl with e | h'
    · exact ⟨A + 1, Nat.le_refl _, e⟩
    · obtain ⟨j, hj, e⟩ := tauTo_taus_inv hX h'
      exact ⟨j, Nat.le_succ_of_le hj, e⟩

theorem taus_ne_taus_succ {E : Type → Type} {R : Type} {X Y : itree E R} (hX : ∀ u, X ≠ Tau u) :
    ∀ {j A : Nat}, j ≤ A → taus j X ≠ taus (A + 1) Y
  | 0, A, _, h => hX _ h
  | j + 1, A + 1, hj, h => taus_ne_taus_succ hX (Nat.le_of_succ_le_succ hj)
      (Equiv.Ops.MemInvInitF4.tau_inj' h)
  | _ + 1, 0, hj, _ => absurd hj (by omega)

theorem taus_eq_ret {E : Type → Type} {R : Type} {X : itree E R} {r : R} :
    ∀ {j : Nat}, taus j X = Ret r → j = 0 ∧ X = Ret r
  | 0, h => ⟨rfl, h⟩
  | _ + 1, h => absurd h tau_ne_ret'

/-- Two `TauTo` descendants of one tree are `TauTo`-comparable. -/
theorem tauTo_cmp {E : Type → Type} {R : Type} {t a b : itree E R} (ha : TauTo t a) (hb : TauTo t b) :
    TauTo a b ∨ TauTo b a := by
  induction ha generalizing b with
  | refl => exact .inl hb
  | @tau t' _ h ih =>
    rcases Equiv.Ops.MemInvInitF4.TauTo_tau_inv hb rfl with e | h'
    · exact .inr (e ▸ .tau h)
    · exact ih h'

/-! ## A deterministic weighted walk, run as a tree -/

section Gen
variable {P : Type 1} {E : Type → Type} {O : Type}
variable (nx : P → Option P) (wt : P → Nat) (term : P → itree E O)

/-- `q` is reached from `p` by steps of weight `0`. -/
inductive ZW : P → P → Prop
  | refl (p : P) : ZW p p
  | step {p p' q : P} : nx p = some p' → wt p = 0 → ZW p' q → ZW p q

/-- `q` does not take a step of weight `0`: it is stuck or its step is weighted. -/
def Halt (q : P) : Prop := nx q = none ∨ 0 < wt q

theorem zw_halt_unique {p q r : P} (hq : ZW nx wt p q) (hhq : Halt nx wt q) (hr : ZW nx wt p r)
    (hhr : Halt nx wt r) : q = r := by
  induction hq generalizing r with
  | refl p =>
    cases hr with
    | refl => rfl
    | step h1 h2 _ => rcases hhq with h | h <;> simp_all
  | step h1 h2 _ ih =>
    cases hr with
    | refl => rcases hhr with h | h <;> simp_all
    | step h1' _ hr' => rw [h1] at h1'; cases h1'; exact ih hhq hr' hhr

/-- What the run does at a halting position: `w` more silent steps then `q'`, or the term. -/
def haltOut (q : P) : (Nat × P) ⊕ itree E O :=
  match nx q with
  | some q' => .inl (wt q - 1, q')
  | none => .inr (term q)

open Classical in
/-- The first halting position of the weight-`0` walk from `p`, and what happens there. -/
noncomputable def jump (p : P) : (Nat × P) ⊕ itree E O :=
  if h : ∃ q, ZW nx wt p q ∧ Halt nx wt q then haltOut nx wt term (Classical.choose h) else .inr spin

theorem jump_of {p q : P} (hq : ZW nx wt p q) (hh : Halt nx wt q) :
    jump nx wt term p = haltOut nx wt term q := by
  have h : ∃ q, ZW nx wt p q ∧ Halt nx wt q := ⟨q, hq, hh⟩
  unfold jump; rw [dif_pos h]
  have := Classical.choose_spec h
  rw [zw_halt_unique nx wt this.1 this.2 hq hh]

theorem jump_none {p : P} (h : ¬ ∃ q, ZW nx wt p q ∧ Halt nx wt q) : jump nx wt term p = .inr spin := by
  unfold jump; rw [dif_neg h]

theorem jump_zero {p p' : P} (h1 : nx p = some p') (h2 : wt p = 0) :
    jump nx wt term p = jump nx wt term p' := by
  by_cases h : ∃ q, ZW nx wt p' q ∧ Halt nx wt q
  · obtain ⟨q, hq, hh⟩ := h
    rw [jump_of nx wt term hq hh, jump_of nx wt term (.step h1 h2 hq) hh]
  · rw [jump_none nx wt term h, jump_none nx wt term]
    rintro ⟨q, hq, hh⟩
    cases hq with
    | refl => rcases hh with h' | h' <;> simp_all
    | step h1' _ hq' => rw [h1] at h1'; cases h1'; exact h ⟨q, hq', hh⟩

/-- The run's transition function: a state `inl (k, p)` owes `k` silent steps before running from
`p`; a state `inr t` is the tree `t`. -/
noncomputable def runF : (Nat × P) ⊕ itree E O → itreeF E O ((Nat × P) ⊕ itree E O)
  | .inr t => (observe t).map .inr
  | .inl (k + 1, p) => .TauF (.inl (k, p))
  | .inl (0, p) =>
    match jump nx wt term p with
    | .inl x => .TauF (.inl x)
    | .inr t => (observe t).map .inr

/-- The run from `p`: the walk's weights as silent steps, then the term of its last position. -/
noncomputable def runW (p : P) : itree E O := corec (runF nx wt term) (.inl (0, p))

theorem corec_inr (t : itree E O) : corec (runF nx wt term) (.inr t) = t := by
  refine coinduct (fun a b => ∃ t, a = corec (runF nx wt term) (.inr t) ∧ b = t) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, rfl, rfl⟩
  rw [observe_corec]
  simp only [runF, itreeF.map_map]
  generalize observe b = o
  cases o with
  | RetF r => exact .ret r
  | TauF u => exact .tau ⟨u, rfl, rfl⟩
  | VisF e k => exact .vis e fun x => ⟨k x, rfl, rfl⟩

theorem corec_owe (k : Nat) (p : P) : corec (runF nx wt term) (.inl (k, p)) = taus k (runW nx wt term p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [taus, ← ih]; apply observe_inj; rw [observe_corec]; simp [runF]

theorem runW_eq (p : P) : runW nx wt term p =
    match jump nx wt term p with
    | .inl (k, q) => Tau (taus k (runW nx wt term q))
    | .inr t => t := by
  apply observe_inj
  rw [runW, observe_corec]
  simp only [runF]
  rcases jump nx wt term p with ⟨k, q⟩ | t
  · simp only [itreeF.map_TauF, observe_Tau, corec_owe]
  · simp only
    conv => rhs; rw [← corec_inr nx wt term t, observe_corec]
    simp only [runF, itreeF.map_map]

/-- **(★)**: a step of weight `wt p` from `p` to `p'` is `wt p` silent steps of the run. -/
theorem runW_step {p p' : P} (h : nx p = some p') : runW nx wt term p = taus (wt p) (runW nx wt term p') := by
  rcases Nat.eq_zero_or_pos (wt p) with h0 | hpos
  · rw [h0, taus]
    rw [runW_eq, runW_eq, jump_zero nx wt term h h0]
  · rw [runW_eq, jump_of nx wt term (.refl p) (.inr hpos)]
    simp only [haltOut, h]
    obtain ⟨w, hw⟩ : ∃ w, wt p = w + 1 := ⟨wt p - 1, by omega⟩
    rw [hw, taus]; simp

/-- A stuck position runs as its term. -/
theorem runW_stuck {p : P} (h : nx p = none) : runW nx wt term p = term p := by
  rw [runW_eq, jump_of nx wt term (.refl p) (.inl h)]
  simp only [haltOut, h]

/-- `q` is on the walk from `p`. -/
inductive Reach : P → P → Prop
  | refl (p : P) : Reach p p
  | step {p p' q : P} : nx p = some p' → Reach p' q → Reach p q

/-- The walk is linear: two positions on the walk from `p` are on each other's walk. -/
theorem reach_cmp {p a b : P} (ha : Reach nx p a) (hb : Reach nx p b) : Reach nx a b ∨ Reach nx b a := by
  induction ha generalizing b with
  | refl => exact .inl hb
  | @step p p' q h _ ih =>
    cases hb with
    | refl => exact .inr (.step h ‹Reach nx p' q›)
    | step h' hb' => rw [h] at h'; cases h'; exact ih hb'

/-- The walk from `p` is finite. -/
inductive WFin : P → Prop
  | stop {p : P} : nx p = none → WFin p
  | step {p p' : P} : nx p = some p' → WFin p' → WFin p

/-- A finite walk runs as its total weight in silent steps, then the term of its last position. -/
theorem runW_fin {p : P} (h : WFin nx p) :
    ∃ A q, Reach nx p q ∧ nx q = none ∧ runW nx wt term p = taus A (term q) := by
  induction h with
  | stop h => exact ⟨0, _, .refl _, h, runW_stuck nx wt term h⟩
  | step h _ ih =>
    obtain ⟨A, q, hr, hq, he⟩ := ih
    exact ⟨wt _ + A, q, .step h hr, hq, by rw [runW_step nx wt term h, he, taus_add]⟩

/-- On a finite walk, the run depends on the weights of the walk's positions only. -/
theorem runW_congr (wt' : P → Nat) {p : P} (h : WFin nx p) (hw : ∀ r, Reach nx p r → wt r = wt' r) :
    runW nx wt term p = runW nx wt' term p := by
  induction h with
  | stop h => rw [runW_stuck nx wt term h, runW_stuck nx wt' term h]
  | step h _ ih =>
    rw [runW_step nx wt term h, runW_step nx wt' term h, hw _ (.refl _), ih fun r hr => hw r (.step h hr)]

end Gen

/-! ## The runner -/

/-- The data of a call event. -/
abbrev CallD := dtyp × cconv × dvalue × List (dtyp × dvalue)

/-- The runner's output: the call data and state of a stuck call, if it stopped at one. -/
abbrev NOut := Option (CallD × FusedS)

section Step
variable (ctx : CallE ~> CFGtop) {R : Type}

/-- One step on an event, by the Runner law for it (weight, next tree and state), or `none`. -/
noncomputable def evStep : {X : Type} → CFGEtop X → (X → CFGtop R) → FusedS →
    Option (Nat × (CFGtop R × FusedS))
  | _, .inl1 (Call dt cc fv args), k, s =>
      open Classical in
      if h : ∃ p : (exc ⊕ dvalue) × FusedS, CallSpec ctx (Call dt cc fv args) s p.1 p.2 then
        some (0, (k (Classical.choose h).1, (Classical.choose h).2))
      else none
  | _, .inr1 (.inr1 (.inl1 (Intrinsic t f args va))), k, s =>
      open Classical in
      if h : ∃ p : state × (exc ⊕ dvalue),
          (∃ fam, Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam ∧ MemFam fam) ∧
          memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = Ret p then
        some (0, (k (Classical.choose h).2, ((Classical.choose h).1, s.2)))
      else none
  | _, .inr1 (.inr1 (.inr1 (.inl1 (GlobalE.GlobalRead x)))), k, s =>
      match Maps.lookup x (globals s) with
      | some v => some (0, (k v, s))
      | none => none
  | _, .inr1 (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 (LocalE.LocalRead x)))))), k, s =>
      match Maps.lookup x (locals s) with
      | some v => some (0, (k v, s))
      | none => none
  | _, .inr1 (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 (LocalE.LocalWrite x v)))))), k, s =>
      some (0, (k (), withLocals s (Maps.add x v (locals s))))
  | X, .inr1 (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 e))))), k, s =>
      open Classical in
      if h : ∃ p : (stack_frame × stack) × X, handle_stack (E := MCFGEbot) e s.2.1 = Ret p then
        some (0, (k (Classical.choose h).2, (s.1, ((Classical.choose h).1, s.2.2))))
      else none
  | X, .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e))))), k, s =>
      open Classical in
      if h : ∃ p : state × X, memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret p then
        some (0, (k (Classical.choose h).2, ((Classical.choose h).1, s.2)))
      else none
  | _, _, _, _ => none

/-- One step of the walk, with call weight `0`. -/
noncomputable def nstep0 (x : CFGtop R × FusedS) : Option (Nat × (CFGtop R × FusedS)) :=
  match observe x.1 with
  | .RetF _ => none
  | .TauF t => some (1, (t, x.2))
  | .VisF e k => evStep ctx e k x.2



/-- The call data of a call event. -/
def callDataE : {X : Type} → CFGEtop X → Option CallD
  | _, .inl1 (Call dt cc fv args) => some (dt, cc, fv, args)
  | _, _ => none

/-- The call data of a call node. -/
def callData (t : CFGtop R) : Option CallD :=
  match observe t with
  | .VisF e _ => callDataE e
  | _ => none

/-- The event is undefined behaviour. -/
def isUBE : {X : Type} → CFGEtop X → Bool
  | _, .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 _))))))))) => true
  | _, _ => false

/-- The term of a stuck event node: a call (it has no specification) returns its data and state,
undefined behaviour stays undefined behaviour (with a constant message: `raiseUB_default`), anything
else returns `none`. -/
def termE (s : FusedS) {X : Type} (e : CFGEtop X) : MCFGbot NOut :=
  match callDataE e with
  | some d => Ret (some (d, s))
  | none => if isUBE e then raiseUB (default : string) else Ret none

/-- The term of a stuck position. -/
def term (p : CFGtop R × FusedS) : MCFGbot NOut :=
  match observe p.1 with
  | .VisF e _ => termE p.2 e
  | _ => Ret none

/-- The next position of the walk. -/
noncomputable def nx (p : CFGtop R × FusedS) : Option (CFGtop R × FusedS) := (nstep0 ctx p).map Prod.snd

/-- The weight of a step: `1` for a `Tau`, `w c s` for a call `c` in state `s`, `0` otherwise. -/
noncomputable def wt (w : CallD → FusedS → Nat) (p : CFGtop R × FusedS) : Nat :=
  (match nstep0 ctx p with | some (n, _) => n | none => 0) +
  (match callData p.1 with | some d => w d p.2 | none => 0)

/-- The step relation of the walk (weight `0` on calls), for `NWalkCall.WalkLe`. -/
def NStep (p : CFGtop R × FusedS) (n : Nat) (q : CFGtop R × FusedS) : Prop := nstep0 ctx p = some (n, q)

end Step

/-! ## Reduction lemmas -/

section Red
variable (ctx : CallE ~> CFGtop) {R : Type}

theorem nstep0_tau (t : CFGtop R) (s : FusedS) : nstep0 ctx (Tau t, s) = some (1, (t, s)) := by
  simp [nstep0]

theorem nstep0_vis {X : Type} (e : CFGEtop X) (k : X → CFGtop R) (s : FusedS) :
    nstep0 ctx (Vis e k, s) = evStep ctx e k s := by
  simp [nstep0]

theorem nstep0_ret (r : R) (s : FusedS) : nstep0 ctx (Ret r, s) = none := by
  simp [nstep0]

theorem callData_tau (t : CFGtop R) : callData (Tau t) = none := by simp [callData]
theorem callData_ret (r : R) : callData (Ret r : CFGtop R) = none := by simp [callData]
theorem callData_vis {X : Type} (e : CFGEtop X) (k : X → CFGtop R) :
    callData (Vis e k) = callDataE e := by simp [callData]

/-- The `(y, s')` of a call's specification is unique. -/
theorem callSpec_det {c : CallE (exc ⊕ dvalue)} {s : FusedS} {y y' : exc ⊕ dvalue} {s' s'' : FusedS}
    (h : CallSpec ctx c s y s') (h' : CallSpec ctx c s y' s'') : y = y' ∧ s' = s'' := by
  have h1 := h (T := exc ⊕ dvalue) (fun y => Ret y)
  have h2 := h' (T := exc ⊕ dvalue) (fun y => Ret y)
  rw [VRun_ret] at h1 h2
  have := Equiv.Ops.MemInvInitF4.TauTo_ret_det h1 h2
  simp only [Prod.mk.injEq] at this
  exact ⟨this.2, this.1⟩

end Red

/-! ## `NRunner` -/

section Run
variable (ctx : CallE ~> CFGtop) (w : CallD → FusedS → Nat) {R : Type}

/-- The run of the walk from `(t, s)`. -/
noncomputable def nrun (t : CFGtop R) (s : FusedS) : MCFGbot NOut :=
  runW (nx ctx) (wt ctx w) term (t, s)

/-- (★) for a step of `nstep0` from a non-call node: the run is the step's weight in `Tau`s. -/
theorem nrun_step {t t' : CFGtop R} {s s' : FusedS} {n : Nat} (h : nstep0 ctx (t, s) = some (n, (t', s')))
    (hc : callData t = none) : nrun ctx w t s = taus n (nrun ctx w t' s') := by
  unfold nrun
  rw [runW_step (nx ctx) (wt ctx w) term (p' := (t', s')) (by simp [nx, h])]
  simp [wt, h, hc]

theorem nrun_stuck {t : CFGtop R} {s : FusedS} (h : nstep0 ctx (t, s) = none) :
    nrun ctx w t s = term (t, s) := by
  unfold nrun; exact runW_stuck (nx ctx) (wt ctx w) term (by simp [nx, h])

theorem raiseUB_default {X : Type} (m : string) :
    (raiseUB (default : string) : MCFGbot X) = raiseUB m := by
  simp only [raiseUB]

theorem choose_ret {E : Type → Type} {A : Type} {t : itree E A} (h : ∃ p, t = Ret p) {p : A}
    (hp : t = Ret p) : Classical.choose h = p :=
  Equiv.Ops.MemInvInitF4.ret_inj' ((Classical.choose_spec h).symm.trans hp)

theorem choose_ret' {E : Type → Type} {A : Type} {Q : Prop} {t : itree E A} (h : ∃ p, Q ∧ t = Ret p)
    {p : A} (hp : t = Ret p) : Classical.choose h = p :=
  Equiv.Ops.MemInvInitF4.ret_inj' ((Classical.choose_spec h).2.symm.trans hp)

theorem nrun_ub (m : string) (s : FusedS) : nrun ctx w (raiseUB m : CFGtop R) s = raiseUB m := by
  rw [← raiseUB_default m]
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  rw [nrun_stuck ctx w (by rw [nstep0_vis]; rfl)]
  simp only [term, observe_Vis, termE, subevent, ReSum.resum]
  simp only [callDataE, isUBE, ite_true, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis,
    subevent, ReSum.resum]

theorem nrun_call (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS) (h : CallSpec ctx c s y s') :
    TauTo (nrun ctx w (Vis (.inl1 c) k) s) (nrun ctx w (k y) s') := by
  cases c with
  | Call dt cc fv args =>
  have hex : ∃ p : (exc ⊕ dvalue) × FusedS, CallSpec ctx (Call dt cc fv args) s p.1 p.2 := ⟨(y, s'), h⟩
  have hst : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) k, s) = some (0, (k y, s')) := by
    rw [nstep0_vis]; simp only [evStep]; rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := callSpec_det ctx (Classical.choose_spec hex) h
    rw [h1, h2]
  unfold nrun
  rw [runW_step (nx ctx) (wt ctx w) term (p' := (k y, s')) (by simp [nx, hst])]
  exact tauTo_taus _ _

theorem nrun_mem {X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) (σ' : state) (x : X)
    (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x)) :
    nrun ctx w (Vis (memE e) k) s = nrun ctx w (k x) (σ', s.2) := by
  refine (nrun_step ctx w (n := 0) ?_ ?_)
  · rw [nstep0_vis]; simp only [evStep, memE]
    rw [dif_pos ⟨(σ', x), h⟩, choose_ret _ h]
  · rw [callData_vis]; rfl

theorem nrun_stack {X : Type} (e : StackE X) (k : X → CFGtop R) (s : FusedS) (ls' : stack_frame × stack)
    (x : X) (h : handle_stack (E := MCFGEbot) e s.2.1 = Ret (ls', x)) :
    nrun ctx w (Vis (stkE e) k) s = nrun ctx w (k x) (s.1, (ls', s.2.2)) := by
  refine (nrun_step ctx w (n := 0) ?_ ?_)
  · rw [nstep0_vis]; simp only [evStep, stkE]
    rw [dif_pos ⟨(ls', x), h⟩, choose_ret _ h]
  · rw [callData_vis]; rfl

theorem nrun_intr (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam) (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (σ' : state) (x : exc ⊕ dvalue)
    (h : memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = Ret (σ', x)) :
    nrun ctx w (Vis (intrE (Intrinsic t f args va)) k) s = nrun ctx w (k x) (σ', s.2) := by
  refine (nrun_step ctx w (n := 0) ?_ ?_)
  · rw [nstep0_vis]; simp only [evStep, intrE]
    rw [dif_pos ⟨(σ', x), ⟨fam, hf, hfam⟩, h⟩, choose_ret' _ h]
  · rw [callData_vis]; rfl

/-- **The normal runner**: the walk of `nstep0` with weight `w` on call steps.

It meets the 11 `Runner` fields only. It does **not** satisfy `MemUbLaw`, `IntrUbLaw`, `CallUbLaw`
or `LibCallLaw` (a call with only a `CallUbSpec`/`CallOutSpec` is stuck at the marker
`Ret (some (call data, state))`); none is needed, since `VStep.call`'s premise (`CallPrem`)
quantifies over runners with `ctx = mcfg_ctx F` and no Prop law. -/
noncomputable def NRunner : Runner R NOut where
  run := nrun ctx w
  tau t s := nrun_step ctx w (nstep0_tau ctx t s) (callData_tau t)
  read x k s v h := .of_eq (by
    refine (nrun_step ctx w (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, lrE, h]
    · rw [callData_vis]; rfl)
  write x v k s := .of_eq (by
    refine (nrun_step ctx w (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, lwE]
    · rw [callData_vis]; rfl)
  gread x k s v h := .of_eq (by
    refine (nrun_step ctx w (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, glE, h]
    · rw [callData_vis]; rfl)
  ub m s := nrun_ub ctx w m s
  ctx := ctx
  call c k s y s' h := nrun_call ctx w c k s y s' h
  mem e k s σ' x h := .of_eq (nrun_mem ctx w e k s σ' x h)
  intr t f args va fam hf hfam k s σ' x h := .of_eq (nrun_intr ctx w t f args va fam hf hfam k s σ' x h)
  stack e k s ls' x h := .of_eq (nrun_stack ctx w e k s ls' x h)

end Run

/-! ## The walk: subtree steps, finiteness, one call node -/

section Walk
variable (ctx : CallE ~> CFGtop) {R : Type}
open Equiv.Whole.NWalkCall

theorem evStep_sub {X : Type} (e : CFGEtop X) (k : X → CFGtop R) (s : FusedS) {n : Nat}
    {q : CFGtop R × FusedS} (h : evStep ctx e k s = some (n, q)) : ∃ y, q.1 = k y := by
  unfold evStep at h
  split at h
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       first
         | (obtain ⟨-, rfl⟩ := h; exact ⟨_, rfl⟩)
         | (obtain ⟨-, _, rfl⟩ := h; exact ⟨_, rfl⟩)
         | (obtain ⟨-, ⟨_, rfl⟩⟩ := h; exact ⟨_, rfl⟩)
         | (obtain ⟨-, h⟩ := h; obtain ⟨_, rfl⟩ := h; exact ⟨_, rfl⟩))

/-- `NStep` moves to subtrees (the bridge to `NWalkCall.nwalk_call_instr`). -/
theorem subtreeStep_NStep : SubtreeStep (NStep ctx (R := R)) := by
  rintro ⟨t, s⟩ n q h
  unfold NStep nstep0 at h
  simp only at h
  generalize ho : observe t = o at h
  cases o with
  | RetF r => simp at h
  | TauF u =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inl (observe_eq_TauF ho)
  | VisF e k =>
    obtain ⟨y, hy⟩ := evStep_sub ctx e k s h
    exact .inr ⟨_, e, k, y, observe_inj (ho.trans (observe_Vis e k).symm), hy⟩

theorem nx_some {p q : CFGtop R × FusedS} (h : nx ctx p = some q) : ∃ n, NStep ctx p n q := by
  unfold nx at h
  cases hs : nstep0 ctx p with
  | none => simp [hs] at h
  | some a => rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨a.1, by
      unfold NStep; rw [hs, ← h]⟩

theorem wfin_of_walkLe {n : Nat} {p : CFGtop R × FusedS} (h : WalkLe (NStep ctx) n p) : WFin (nx ctx) p := by
  induction h with
  | @node n p _ _ ih =>
    cases hq : nx ctx p with
    | none => exact .stop hq
    | some q => obtain ⟨m, hm⟩ := nx_some ctx hq; exact .step hq (ih m q hm)

theorem walkLe_reach {n : Nat} {p q : CFGtop R × FusedS} (h : WalkLe (NStep ctx) n p) (hr : Reach (nx ctx) p q) :
    ∃ m, m ≤ n ∧ WalkLe (NStep ctx) m q := by
  induction hr generalizing n with
  | refl => exact ⟨n, Nat.le_refl _, h⟩
  | step hs _ ih =>
    obtain ⟨k, hk⟩ := nx_some ctx hs
    cases h with
    | node _ hw =>
      obtain ⟨m, hm, h'⟩ := ih (hw k _ hk)
      exact ⟨m, by split at hm <;> omega, h'⟩

theorem callData_isCall {t : CFGtop R} {d : CallD} (h : callData t = some d) : IsCall t := by
  unfold callData at h
  generalize ho : observe t = o at h
  cases o with
  | RetF r => simp at h
  | TauF u => simp at h
  | VisF e k =>
    have ht := observe_inj (ho.trans (observe_Vis e k).symm)
    cases e with
    | inl1 c => exact ⟨_, c, k, ht⟩
    | inr1 e' => simp [callDataE] at h

/-- **At most one call node**: on a walk with `WalkLe … 1`, two call positions are equal.
`WalkLe`'s `IsCall` test is on every node, so a stuck last call node (a call without `CallSpec`,
where `nx` stops) is counted too; this lemma relies on it. -/
theorem call_unique {p a b : CFGtop R × FusedS} (h : WalkLe (NStep ctx) 1 p) (ha : Reach (nx ctx) p a)
    (hb : Reach (nx ctx) p b) (hca : IsCall a.1) (hcb : IsCall b.1) : a = b := by
  have key : ∀ {a b : CFGtop R × FusedS}, Reach (nx ctx) p a → Reach (nx ctx) a b → IsCall a.1 → IsCall b.1 → a = b := by
    intro a b ha hab hca hcb
    obtain ⟨m, hm, hwa⟩ := walkLe_reach ctx h ha
    cases hab with
    | refl => rfl
    | @step _ a' _ hs hr =>
      obtain ⟨k, hk⟩ := nx_some ctx hs
      cases hwa with
      | node h1 hw =>
        have h0 := hw k a' hk
        rw [if_pos hca] at h0
        obtain ⟨m', hm', hwb⟩ := walkLe_reach ctx h0 hr
        cases hwb with
        | node h2 _ => have := h1 hca; have := h2 hcb; omega
  rcases reach_cmp (nx ctx) ha hb with hab | hba
  · exact key ha hab hca hcb
  · exact (key hb hba hcb hca).symm

end Walk

/-! ## Ghost calls are on the walk -/

section Ghost
variable (ctx : CallE ~> CFGtop) {R : Type}

theorem term_ne_tau (p : CFGtop R × FusedS) (u : MCFGbot NOut) : term p ≠ Tau u := by
  unfold term
  split
  · unfold termE
    split
    · exact fun h => tau_ne_ret' h.symm
    · split
      · simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
        intro h; have := congrArg observe h; simp at this
      · exact fun h => tau_ne_ret' h.symm
  · exact fun h => tau_ne_ret' h.symm

theorem term_ret_some {p : CFGtop R × FusedS} {d : CallD} {s' : FusedS} (h : term p = Ret (some (d, s'))) :
    callData p.1 = some d ∧ p.2 = s' := by
  unfold term at h
  unfold callData
  split at h
  · rename_i e k ho
    unfold termE at h
    split at h
    · rename_i d' hd
      have := Equiv.Ops.MemInvInitF4.ret_inj' h
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨hd, rfl⟩
    · split at h
      · simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
        have := congrArg observe h; simp at this
      · have := Equiv.Ops.MemInvInitF4.ret_inj' h; simp at this
  · have := Equiv.Ops.MemInvInitF4.ret_inj' h; simp at this

theorem nstep0_call_zero {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop R} {s : FusedS} {n : Nat} {q : CFGtop R × FusedS}
    (h : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) K, s) = some (n, q)) : n = 0 := by
  rw [nstep0_vis] at h
  simp only [evStep] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
  · simp at h

/-- **A ghost call is on the walk.** If, for every call weight `w`, the run of `NRunner` from
`(t, s)` passes (`TauTo`) through the run from a call node `Vis (Call dt cc fv args) K` in state
`s1`, and the walk from `(t, s)` is finite, then a call node with that data and that state is on
the walk. Proof: use weight `A + 1` on the ghost's call. -/
theorem ghost_on_walk {t : CFGtop R} {s s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop R} (hfin : WFin (nx ctx) (t, s))
    (h : ∀ w, TauTo (nrun ctx w t s) (nrun ctx w (Vis (.inl1 (Call dt cc fv args)) K) s1)) :
    ∃ q, Reach (nx ctx) (t, s) q ∧ callData q.1 = some (dt, cc, fv, args) ∧ q.2 = s1 := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨A, q, hq, hqs, hrun0⟩ := runW_fin (nx ctx) (wt ctx (fun _ _ => 0)) term hfin
  open Classical in
  let w : CallD → FusedS → Nat := fun d s' => if d = (dt, cc, fv, args) ∧ s' = s1 then A + 1 else 0
  have hcongr : nrun ctx w t s = nrun ctx (fun _ _ => 0) t s := by
    unfold nrun
    refine runW_congr (nx ctx) (wt ctx w) term _ hfin fun r hr => ?_
    unfold wt
    congr 1
    split
    · rename_i d hd
      simp only [w]
      rw [if_neg]
      rintro ⟨rfl, hs⟩
      exact hno ⟨r, hr, hd, hs⟩
    · rfl
  have hw := h w
  rw [hcongr, nrun, hrun0] at hw
  have hX := term_ne_tau q
  cases hst : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) with
  | none =>
    rw [nrun_stuck ctx w hst] at hw
    obtain ⟨j, -, e⟩ := tauTo_taus_inv hX hw
    obtain ⟨-, e⟩ := taus_eq_ret e.symm
    obtain ⟨hd, hs⟩ := term_ret_some e
    exact hno ⟨q, hq, hd, hs⟩
  | some a =>
    obtain ⟨n, q'⟩ := a
    have hn := nstep0_call_zero ctx hst
    have hwt : wt ctx w (Vis (.inl1 (Call dt cc fv args)) K, s1) = A + 1 := by
      simp only [wt, hst, callData_vis, callDataE, hn, w, and_self, ite_true, Nat.zero_add]
    have := runW_step (nx ctx) (wt ctx w) term (p := (Vis (.inl1 (Call dt cc fv args)) K, s1)) (p' := q')
      (by simp [nx, hst])
    rw [← nrun, hwt] at this
    rw [this] at hw
    obtain ⟨j, hj, e⟩ := tauTo_taus_inv hX hw
    exact taus_ne_taus_succ hX hj e.symm

end Ghost

/-! ## No ghost `VStep.call`: the real call point determines the call -/

/-- The walk of `t` from `s` under `mcfg_ctx F` is finite and visits at most one call node
(`NWalkCall.WalkLe` of `NStep`; `NWalkCall.nwalk_call_instr` with `subtreeStep_NStep` gives it for
every F4 call instruction). -/
def NWalkOneCall (F : FTab) (t : CFGtop Unit) (s : FusedS) : Prop :=
  Equiv.Whole.NWalkCall.WalkLe (NStep (mcfg_ctx F)) 1 (t, s)

/-- The premise of `VStep.call` (and of the real call point): for every runner with call handler
`mcfg_ctx F`, `t` from `s` passes through the call `Call dt cc fv args` in state `s1` with the
caller's continuation `K`. -/
def CallPrem (F : FTab) (t : CFGtop Unit) (s : FusedS) (dt : dtyp) (cc : cconv) (fv : dvalue)
    (args : List (dtyp × dvalue)) (K : exc ⊕ dvalue → CFGtop Unit) (s1 : FusedS) : Prop :=
  ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
    ∀ k : Unit → CFGtop T, TauTo (r.run (ITree.bind t k) s)
      (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (K y) k)) s1)

theorem ghost_on_walk_of_prem {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop Unit}
    (hfin : WFin (nx (mcfg_ctx F)) (t, s)) (h : CallPrem F t s dt cc fv args K s1) :
    ∃ q, Reach (nx (mcfg_ctx F)) (t, s) q ∧ callData q.1 = some (dt, cc, fv, args) ∧ q.2 = s1 := by
  refine ghost_on_walk (mcfg_ctx F) hfin (K := fun y => ITree.bind (K y) Ret) fun w => ?_
  have := h (NRunner (mcfg_ctx F) w) rfl Ret
  rwa [bind_ret_r] at this

/-- **The real call is on the walk**: a `CallPrem`'s call node
is a position of the walk from `(t, s)`, in state `s1`, when the walk visits at most one call node
(`NWalkOneCall`, discharged for every F4 call by `nwalkOneCall_call_instr`). The same statement holds
for the real call point and for a ghost `VStep.call` premise alike. -/
theorem callPrem_on_walk {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop Unit}
    (h : CallPrem F t s dt cc fv args K s1) (hfin : NWalkOneCall F t s) :
    ∃ q, Reach (nx (mcfg_ctx F)) (t, s) q ∧ callData q.1 = some (dt, cc, fv, args) ∧ q.2 = s1 :=
  ghost_on_walk_of_prem (wfin_of_walkLe (mcfg_ctx F) hfin) h

/-- **No ghost call**. Two call premises from the same
tree and state, one of them a `VStep.call`'s and one the real call point, have the same call data and
call-time state when the walk visits at most one call node. `dfg`/`b0` then follow from `fv` as in
`CallPin` (`lookup_defn` and the injectivity of the global environment), so the `VStep.call` target is
the real callee entry. -/
theorem vstep_call_real {F : FTab} {t : CFGtop Unit} {s s1 s1' : FusedS} {dt dt' : dtyp} {cc cc' : cconv}
    {fv fv' : dvalue} {args args' : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt' cc' fv' args' K' s1')
    (hfin : NWalkOneCall F t s) :
    dt = dt' ∧ cc = cc' ∧ fv = fv' ∧ args = args' ∧ s1 = s1' := by
  have hw := wfin_of_walkLe (mcfg_ctx F) hfin
  obtain ⟨a, ha, hda, hsa⟩ := ghost_on_walk_of_prem hw hg
  obtain ⟨b, hb, hdb, hsb⟩ := ghost_on_walk_of_prem hw hr
  have := call_unique (mcfg_ctx F) hfin ha hb (callData_isCall hda) (callData_isCall hdb)
  subst this
  rw [hda] at hdb
  simp only [Option.some.injEq, Prod.mk.injEq] at hdb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdb
  exact ⟨rfl, rfl, rfl, rfl, hsa.symm.trans hsb⟩

/-- **The caller's continuation**: once the call and its state are pinned, the
two continuations are `TauTo`-comparable after the call under every runner with call handler
`mcfg_ctx F`, for every result `y`, `s'` of the call's specification. The prefix lock's `.ret` case
uses it to replace a `VStep.call`'s `kV` by the real one. -/
theorem vstep_call_kV_real {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt cc fv args K' s1)
    {T O : Type} (r : Runner T O) (hc : @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F)) (k : Unit → CFGtop T)
    {y : exc ⊕ dvalue} {s' : FusedS} (hy : CallSpec r.ctx (Call dt cc fv args) s1 y s') :
    TauTo (r.run (ITree.bind (K y) k) s') (r.run (ITree.bind (K' y) k) s') ∨
      TauTo (r.run (ITree.bind (K' y) k) s') (r.run (ITree.bind (K y) k) s') := by
  have h1 := (hg r hc k).trans (r.call _ _ s1 y s' hy)
  have h2 := (hr r hc k).trans (r.call _ _ s1 y s' hy)
  exact tauTo_cmp h1 h2

/-- **The form the prefix lock's `.ret` case uses**: with the call and its state pinned, if the
callee returns `y` in `s'` (a `CallSpec` under `mcfg_ctx F`, e.g. from the callee's run to its `ret`),
the ghost's and the real caller's continuations run from `y`, `s'` to the same result and state.
At `VStep.ret` (`RunHypF3.lean:214`) the caller resumes from `retSt c.st s2 fm`; the `CallSpec` at that
state comes from the callee's run to its `ret` by `GlueF1.callee_spec` (as in `F1fr`'s `callRet` case),
which the prefix lock's `.ret` case cites. -/
theorem vstep_call_kV_runsTo {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt cc fv args K' s1)
    {y : exc ⊕ dvalue} {s' : FusedS} (hy : CallSpec (mcfg_ctx F) (Call dt cc fv args) s1 y s')
    {s3 s3' : FusedS} (h3 : Equiv.Whole.RunHypF3.RunsTo F (K y) s' () s3)
    (h3' : Equiv.Whole.RunHypF3.RunsTo F (K' y) s' () s3') : s3 = s3' := by
  have hc := vstep_call_kV_real hg hr (VRunner (mcfg_ctx F) Unit) rfl Ret hy
  simp only [bind_ret_r] at hc
  have e3 := h3 (VRunner (mcfg_ctx F) Unit) rfl Ret
  have e3' := h3' (VRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [bind_ret_r, VRunner, VRun_ret] at e3 e3' hc
  rcases hc with hc | hc
  · have := Equiv.Ops.MemInvInitF4.TauTo_ret_det (hc.trans e3') e3
    exact (congrArg Prod.fst this).symm
  · have := Equiv.Ops.MemInvInitF4.TauTo_ret_det (hc.trans e3) e3'
    exact congrArg Prod.fst this

/-- **The join form the `.ret` case uses**: with the call and its state pinned,
if the callee returns `y` in `s'`, the ghost's and the real caller's continuations under `VRun` reach a
common tree. -/
theorem vstep_call_kV_join {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt cc fv args K' s1)
    {y : exc ⊕ dvalue} {s' : FusedS} (hy : CallSpec (mcfg_ctx F) (Call dt cc fv args) s1 y s')
    {T : Type} (k : Unit → CFGtop T) :
    ∃ u, TauTo (VRun (mcfg_ctx F) (ITree.bind (K y) k) s') u ∧
      TauTo (VRun (mcfg_ctx F) (ITree.bind (K' y) k) s') u := by
  rcases vstep_call_kV_real hg hr (VRunner (mcfg_ctx F) T) rfl k hy with h | h
  · exact ⟨_, h, .refl _⟩
  · exact ⟨_, .refl _, h⟩

/-- **The callee's definition and entry block follow from `fv`**. If
the definitions' names are distinct (`hnd`, as in `GlueF1.e1_main0_F1`) and the global environment
`s.2.2` sends distinct definition names to distinct values (`hinj`), then two `VStep.call` targets
with the same `fv` have the same `dfg` and `b0`, so they enter the same `entryFrm`. On F4 both premises
are discharged at the entry, not left to the lock: `hnd` follows from `ModF4.nodup` (a sublist of
its name list),
and `hinj` is `EntryPinReal.genvInj_of_vpre` at the `VPre` state that
`Reach4`'s pin gives; the genv is fixed after entry (`GlueF4.Reach4.genv_eq`). -/
theorem call_target_unique {q : mcfg dtyp} {s : FusedS}
    (hnd : (q.m_definitions.map fun d => dc_name (df_prototype d)).Nodup)
    (hinj : ∀ d ∈ q.m_definitions, ∀ d' ∈ q.m_definitions, ∀ v,
      Maps.lookup (dc_name (df_prototype d)) s.2.2 = some v →
      Maps.lookup (dc_name (df_prototype d')) s.2.2 = some v →
      dc_name (df_prototype d) = dc_name (df_prototype d'))
    {fv : dvalue} {dfg dfg' : definition dtyp (cfg dtyp)} {b0 b0' : block dtyp}
    (hd : dfg ∈ q.m_definitions) (hd' : dfg' ∈ q.m_definitions)
    (hl : Maps.lookup (dc_name (df_prototype dfg)) s.2.2 = some fv)
    (hl' : Maps.lookup (dc_name (df_prototype dfg')) s.2.2 = some fv)
    (hb : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hb' : RM.find (init (df_instrs dfg')) (ocfg_map (blks (df_instrs dfg'))) = some b0') :
    dfg = dfg' ∧ b0 = b0' := by
  have e : dfg = dfg' := FVM.Concurrency.eq_of_nodup_map hnd hd hd' (hinj _ hd _ hd' _ hl hl')
  subst e
  rw [hb] at hb'
  exact ⟨rfl, Option.some.inj hb'⟩

/-- `NWalkOneCall` for every F4 call instruction (`NWalkCall.nwalk_call_instr`). -/
theorem nwalkOneCall_call_instr (F : FTab) {fr : Bool} {names libs : List function_id}
    {gl : List global_id} {ha : Bool} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)}
    (hok : Equiv.Corr.instrOkD4 fr names libs gl ha (id, INSTR_Call (dt, fe) args anns obs) = true)
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) :
    NWalkOneCall F (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) s :=
  Equiv.Whole.NWalkCall.nwalk_call_instr (subtreeStep_NStep (mcfg_ctx F)) hok md va s

end Equiv.Whole.VNormRunner
