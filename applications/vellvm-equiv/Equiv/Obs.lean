import VellvmDriver
import LLVM2Lean

/-!
# Observations

What a run shows, defined once and used by the tests and the theorems:

* the bytes written to **stdout**, and separately to **stderr**;
* the **end** of the run (`End`): a return value, UB, out of memory, a stack overflow, `exit code`,
  trap; or **no claim** (`End.noClaim`, with its cause `Scope`);
* or **divergence**, with the output stream so far (`Obs.div`). Divergence is an infinite run on
  both sides, never a run out of fuel: nothing here has fuel.

`ObsV` relates Vellvm's tree (`TopLevel.interpreter`'s, `VellvmDriver.Interpreter.Tree`) to its
observations; `ObsL` maps LLVM2Lean's run (`runAt`'s `T Event (Except Outcome Ret × St)`) to its
observation; `Agree VR oV oL` says that two observations agree, returned values being related by
`VR` (a value relation of the bridge, `ValRel ι t`). `Verdict` classifies a pair: agreement,
difference, or out of scope (class `scope`).

## The mapping of ends

The mapping lists Vellvm (`VellvmDriver.Interpreter.single_step`), LLVM2Lean (`Outcome`, `Ret`,
`Event`), and `End`, in that order:

* `RetF (_, v)`; `.ok (.ret v)`; `ret v`.
* `UBE`; `.error (.ub _)`; `ub`.
* `OOME`; `.error .oom`; `oom`.
* —; `.error .stackOverflow` (only with a stack budget in `SemCfg`); `stackOverflow`.
* — (Vellvm's `exit` is an uninterpreted external call); `.error (.exit c)`; `exit c`.
* `LLVMExcE` (an exception unwinding out of the entry function,
  `TopLevel.denote_vellvm`); `.error .trap`, and `.ok (.unwind _)` (which `run` already turns into
  `trap`); `trap`.
* `FailureE`; —; `noClaim .vFailure`.
* `ExternalCall`; `Event.extCall`; `noClaim .vExternalCall`, `noClaim .lExternalCall`.
* —; `.error (.unsupported w)`, `.error (.illFormed w)`, `.error (.cut w)`;
  `noClaim (.lUnsupported w)`, …
* `IO_stdout b`, `IO_stderr b`; `Event.out 1 b`, `Event.out 2 b`; output.
* `DebugE`; `Event.sideeffect`; nothing.
* —; `Event.out fd b`, `fd ∉ {1, 2}`; `noClaim (.lOtherFd fd)`.
* — (Vellvm has no input: a read is an uninterpreted external call there); `Event.inp fd b`;
  `noClaim (.lInput fd)`.

An out-of-scope event ends the observation where it occurs: the output before it is kept, the end
is `noClaim`.

Stdout and stderr are kept as two separate streams: how writes to the two interleave is
deliberately **not** observed.

Vellvm has no `llvm.trap` and no `exit` of its own: both are uninterpreted external calls there, so
programs that use them are out of scope (`noClaim .vExternalCall`), never an agreement on `trap` or
`exit`. LLVM2Lean's exception allocation may `trap` depending on the oracle (`IR/Sem/Eh.lean`); the
quantifier over oracles of E1–E3 takes care of it.

Concrete corpus programs cannot be observed in the kernel on Vellvm's side: the harness classifies
them with the executable `V.run` and `verdict?`, whose soundness is proved here (`V.run_sound`,
`verdict?_sound`); theorems use `ObsV` with symbolic execution (`Equiv/Sim/`). Vellvm's bytes are
`int8`s, read as `VellvmDriver.Interpreter.char_of_I8` does (the bytes the driver prints).
-/

namespace Equiv

open ITree
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory

/-! ## Observations -/

/-- Why a run makes no claim. -/
inductive Scope where
  /-- Vellvm: `FailureE` (a failure of the semantics, not of the program). -/
  | vFailure
  /-- Vellvm: an external call that the semantics does not interpret. -/
  | vExternalCall
  /-- LLVM2Lean: `Outcome.unsupported`. -/
  | lUnsupported (what : String)
  /-- LLVM2Lean: `Outcome.illFormed`. -/
  | lIllFormed (what : String)
  /-- LLVM2Lean: `Outcome.cut`. -/
  | lCut (why : String)
  /-- LLVM2Lean: an `Event.extCall` (external calls other than output are out of scope, 2.5). -/
  | lExternalCall
  /-- LLVM2Lean: output to a file descriptor other than 1 and 2. -/
  | lOtherFd (fd : Nat)
  /-- LLVM2Lean: input from the outside stream `fd` (`Event.inp fd _`, llvm2lean 0.4,
  `LLVM2Lean/IR/Sem/State.lean:73`). The bytes read are an environment answer that steers the rest
  of the run, and Vellvm has no input (a read is an uninterpreted external call there,
  `noClaim .vExternalCall`), so a run that reads input makes no claim from the read on. -/
  | lInput (fd : Nat)
  /-- LLVM2Lean: death by signal `n` (`Event.signaled n`, llvm2lean 0.4.1,
  `LLVM2Lean/IR/Sem/State.lean:77`), as `abort`, `std::terminate` and `__assert_fail` end. Vellvm
  does not interpret these calls (`noClaim .vExternalCall`), so a run that is killed makes no
  claim from the signal on. -/
  | lSignaled (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- How a finite run ends. `V` is the type of returned values (`dvalue`, `Val`). -/
inductive End (V : Type) where
  | ret (v : V)
  | ub
  | oom
  | stackOverflow
  | exit (code : BitVec 32)
  | trap
  | noClaim (cause : Scope)
  deriving DecidableEq, Repr, Inhabited

/-- Output so far: the bytes written to stdout and to stderr. -/
structure Out where
  out : List UInt8 := []
  err : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- `o₁` is a prefix of `o₂` on both streams. -/
def Out.Prefix (o₁ o₂ : Out) : Prop := o₁.out <+: o₂.out ∧ o₁.err <+: o₂.err

/-- `o₁` then `o₂`. -/
def Out.append (o₁ o₂ : Out) : Out := ⟨o₁.out ++ o₂.out, o₁.err ++ o₂.err⟩

instance : Append Out := ⟨Out.append⟩

@[simp] theorem Out.append_out (o₁ o₂ : Out) : (o₁ ++ o₂).out = o₁.out ++ o₂.out := rfl
@[simp] theorem Out.append_err (o₁ o₂ : Out) : (o₁ ++ o₂).err = o₁.err ++ o₂.err := rfl

/-- What a run shows.

* `fin o e`: the run ends (`e`), after writing `o`.
* `div c`: the run never ends. `c k` is what it has written after `k` steps of its semantics
  (`.error s` from the step on which it does something out of scope, `s`). Two such chains are
  compared by their limits (`Out.SameLimit`), not step by step: the two semantics take different
  numbers of steps. -/
inductive Obs (V : Type) where
  | fin (o : Out) (e : End V)
  | div (c : Nat → Except Scope Out)
  deriving Inhabited

/-- The output a chain has reached: the outputs below one of its elements. -/
def Out.Reached (c : Nat → Except Scope Out) (b : Out) : Prop :=
  ∃ k o, c k = .ok o ∧ b.Prefix o

/-- Two chains of outputs have the same limit. -/
def Out.SameLimit (c₁ c₂ : Nat → Except Scope Out) : Prop :=
  ∀ b, Out.Reached c₁ b ↔ Out.Reached c₂ b

/-! ## Out of scope -/

/-- The observation makes no claim, for the cause `s`. -/
inductive Obs.NoClaim {V : Type} : Obs V → Scope → Prop where
  | fin (o : Out) (s : Scope) : Obs.NoClaim (.fin o (.noClaim s)) s
  | div (c : Nat → Except Scope Out) (k : Nat) (s : Scope) (h : c k = .error s) :
      Obs.NoClaim (.div c) s

/-- The observation is in scope: it makes a claim. -/
def Obs.InScope {V : Type} (o : Obs V) : Prop := ∀ s, ¬ o.NoClaim s

/-! ## Agreement -/

/-- Two ends agree; returned values are related by `VR`. `noClaim` agrees with nothing. -/
def End.Agree {V W : Type} (VR : V → W → Prop) : End V → End W → Prop
  | .ret v, .ret w => VR v w
  | .ub, .ub | .oom, .oom | .stackOverflow, .stackOverflow | .trap, .trap => True
  | .exit c, .exit c' => c = c'
  | _, _ => False

/-- **Agreement** of a Vellvm observation and an LLVM2Lean observation: the same output, exactly,
and agreeing ends; or both diverge, in scope, with the same output stream. -/
def Agree {V W : Type} (VR : V → W → Prop) : Obs V → Obs W → Prop
  | .fin o e, .fin o' e' => o = o' ∧ End.Agree VR e e'
  | .div c, .div c' => (∀ k, ∃ o, c k = .ok o) ∧ (∀ k, ∃ o, c' k = .ok o) ∧ Out.SameLimit c c'
  | _, _ => False

/-- Agreement implies that both sides are in scope. -/
theorem Agree.inScope {V W : Type} {VR : V → W → Prop} {oV : Obs V} {oL : Obs W}
    (h : Agree VR oV oL) : oV.InScope ∧ oL.InScope := by
  constructor
  · intro s hs
    cases hs with
    | fin o s =>
      cases oL with
      | fin o' e' => cases e' <;> simp [Agree, End.Agree] at h
      | div c' => simp [Agree] at h
    | div c k s hk =>
      cases oL with
      | fin o' e' => simp [Agree] at h
      | div c' =>
        obtain ⟨o, ho⟩ := h.1 k
        rw [hk] at ho; cases ho
  · intro s hs
    cases hs with
    | fin o s =>
      cases oV with
      | fin o' e' => cases e' <;> simp [Agree, End.Agree] at h
      | div c' => simp [Agree] at h
    | div c k s hk =>
      cases oV with
      | fin o' e' => simp [Agree] at h
      | div c' =>
        obtain ⟨o, ho⟩ := h.2.1 k
        rw [hk] at ho; cases ho

/-- The classification of a pair. -/
inductive Verdict where
  | agree
  | differ
  | outOfScope (s : Scope)
  deriving DecidableEq, Repr, Inhabited

/-- `Classify VR oV oL v`: the pair `(oV, oL)` has verdict `v`. Out of scope when either side
makes no claim (the cause is the one of a side that makes none); otherwise agreement or a
difference. -/
inductive Classify {V W : Type} (VR : V → W → Prop) (oV : Obs V) (oL : Obs W) : Verdict → Prop where
  | scopeV (s : Scope) : oV.NoClaim s → Classify VR oV oL (.outOfScope s)
  | scopeL (s : Scope) : oL.NoClaim s → Classify VR oV oL (.outOfScope s)
  | agree : Agree VR oV oL → Classify VR oV oL .agree
  | differ : oV.InScope → oL.InScope → ¬ Agree VR oV oL → Classify VR oV oL .differ

/-- A pair's verdict is unique, except that a pair out of scope on both sides may be counted with
either side's cause. -/
theorem Classify.unique {V W : Type} {VR : V → W → Prop} {oV : Obs V} {oL : Obs W}
    {v v' : Verdict} (h : Classify VR oV oL v) (h' : Classify VR oV oL v') :
    v = v' ∨ ((∃ s, v = .outOfScope s) ∧ ∃ s, v' = .outOfScope s) := by
  cases h with
  | scopeV s hs =>
    cases h' with
    | scopeV s' _ | scopeL s' _ => exact .inr ⟨⟨s, rfl⟩, s', rfl⟩
    | agree ha => exact absurd hs ((Agree.inScope ha).1 s)
    | differ hV _ _ => exact absurd hs (hV s)
  | scopeL s hs =>
    cases h' with
    | scopeV s' _ | scopeL s' _ => exact .inr ⟨⟨s, rfl⟩, s', rfl⟩
    | agree ha => exact absurd hs ((Agree.inScope ha).2 s)
    | differ _ hL _ => exact absurd hs (hL s)
  | agree ha =>
    cases h' with
    | scopeV s' hs => exact absurd hs ((Agree.inScope ha).1 s')
    | scopeL s' hs => exact absurd hs ((Agree.inScope ha).2 s')
    | agree _ => exact .inl rfl
    | differ _ _ hn => exact absurd ha hn
  | differ hV hL hn =>
    cases h' with
    | scopeV s' hs => exact absurd hs (hV s')
    | scopeL s' hs => exact absurd hs (hL s')
    | agree ha => exact absurd ha hn
    | differ _ _ _ => exact .inl rfl

/-- Every pair has a verdict. -/
theorem Classify.exists {V W : Type} (VR : V → W → Prop) (oV : Obs V) (oL : Obs W) :
    ∃ v, Classify VR oV oL v := by
  by_cases hV : ∃ s, oV.NoClaim s
  · obtain ⟨s, hs⟩ := hV; exact ⟨_, .scopeV s hs⟩
  by_cases hL : ∃ s, oL.NoClaim s
  · obtain ⟨s, hs⟩ := hL; exact ⟨_, .scopeL s hs⟩
  have iV : oV.InScope := fun s hs => hV ⟨s, hs⟩
  have iL : oL.InScope := fun s hs => hL ⟨s, hs⟩
  by_cases ha : Agree VR oV oL
  · exact ⟨_, .agree ha⟩
  · exact ⟨_, .differ iV iL ha⟩

/-! ## Decidable checkers on finite runs (for the harness) -/

/-- Agreement of ends, with a Boolean value checker. -/
def End.agree? {V W : Type} (vr : V → W → Bool) : End V → End W → Bool
  | .ret v, .ret w => vr v w
  | .ub, .ub | .oom, .oom | .stackOverflow, .stackOverflow | .trap, .trap => true
  | .exit c, .exit c' => c == c'
  | _, _ => false

/-- The verdict of two observations of finite runs, with a Boolean value checker; `none` when
either side diverges (the harness, which runs with fuel, never sees a divergence). -/
def verdict? {V W : Type} (vr : V → W → Bool) : Obs V → Obs W → Option Verdict
  | .fin _ (.noClaim s), .fin _ _ => some (.outOfScope s)
  | .fin _ _, .fin _ (.noClaim s) => some (.outOfScope s)
  | .fin o e, .fin o' e' => some (if o == o' && e.agree? vr e' then .agree else .differ)
  | _, _ => none

theorem End.agree?_sound {V W : Type} {VR : V → W → Prop} {vr : V → W → Bool}
    (hvr : ∀ v w, vr v w = true → VR v w) {e : End V} {e' : End W}
    (h : e.agree? vr e' = true) : End.Agree VR e e' := by
  cases e <;> cases e' <;> simp_all [End.agree?, End.Agree]

theorem End.agree?_complete {V W : Type} {VR : V → W → Prop} {vr : V → W → Bool}
    (hvr : ∀ v w, VR v w → vr v w = true) {e : End V} {e' : End W}
    (h : End.Agree VR e e') : e.agree? vr e' = true := by
  cases e <;> cases e' <;> simp_all [End.agree?, End.Agree]

/-- **The checker is sound**: with a sound and complete value checker (`vr v w = true ↔ VR v w`),
`verdict?`'s answer is the verdict of the pair. -/
theorem verdict?_sound {V W : Type} {VR : V → W → Prop} {vr : V → W → Bool}
    (hvr : ∀ v w, vr v w = true ↔ VR v w) {oV : Obs V} {oL : Obs W} {v : Verdict}
    (h : verdict? vr oV oL = some v) : Classify VR oV oL v := by
  cases oV with
  | div c => simp [verdict?] at h
  | fin o e =>
    cases oL with
    | div c' => cases e <;> simp [verdict?] at h
    | fin o' e' =>
      cases e with
      | noClaim s =>
        simp only [verdict?, Option.some.injEq] at h; subst h
        exact .scopeV s (.fin o s)
      | _ =>
        cases e' with
        | noClaim s =>
          simp only [verdict?, Option.some.injEq] at h; subst h
          exact .scopeL s (.fin o' s)
        | _ =>
          simp only [verdict?, Option.some.injEq] at h
          subst h
          split
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact .agree ⟨hc.1, End.agree?_sound (fun v w => (hvr v w).1) hc.2⟩
          · next hc =>
            refine .differ ?_ ?_ ?_
            all_goals first
              | (intro s hs; cases hs)
              | (intro ⟨h1, h2⟩
                 exact hc (by simp [h1, End.agree?_complete (fun v w => (hvr v w).2) h2]))

/-! ## Vellvm: `ObsV` -/

namespace V

/-- Vellvm's tree at the interpreter's parameters (`TopLevel.interpreter`). -/
abbrev Tree := VellvmDriver.Interpreter.Tree

/-- The bytes of an `IO_stdout`/`IO_stderr` event, as the driver prints them. -/
def bytes (b : List Vellvm.Semantics.VellvmIntegers.int8) : List UInt8 :=
  b.map VellvmDriver.Interpreter.char_of_I8

/-- One node of the tree, as the driver reads it (`VellvmDriver.Interpreter.single_step`, the same
cases in the same order): continue with a tree after writing some output, or end. -/
def node (t : Tree) : (Out × Tree) ⊕ End dvalue :=
  match observe t with
  | .TauF x => .inl ({}, x)
  | .RetF (_, v) => .inr (.ret v)
  | .VisF (.inl1 (ExternalCall _ _ _)) _ => .inr (.noClaim .vExternalCall)
  | .VisF (.inl1 (IO_stdout b)) k => .inl ({ out := bytes b }, k ())
  | .VisF (.inl1 (IO_stderr b)) k => .inl ({ err := bytes b }, k ())
  | .VisF (.inr1 (.inl1 _)) _ => .inr .oom
  | .VisF (.inr1 (.inr1 (.inl1 _))) _ => .inr .trap
  | .VisF (.inr1 (.inr1 (.inr1 (.inl1 _)))) _ => .inr .ub
  | .VisF (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 (Debug _)))))) k => .inl ({}, k ())
  | .VisF (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 _))))) _ => .inr (.noClaim .vFailure)

/-- The output of the first `k` steps of an infinite path. -/
def pathOut (ws : Nat → Out) : Nat → Out
  | 0 => {}
  | k + 1 => pathOut ws k ++ ws k

end V

open V in
/-- **`ObsV t o`**: Vellvm's tree `t` shows `o`. Finite runs by induction along `observe`
(`node`), skipping `Tau` and `Debug` nodes and collecting output; divergence by an infinite path
of continuing nodes, whose output so far after `k` nodes is `pathOut ws k`. -/
inductive ObsV : Tree → Obs dvalue → Prop where
  | done {t : Tree} {e : End dvalue} : node t = .inr e → ObsV t (.fin {} e)
  | step {t t' : Tree} {w o : Out} {e : End dvalue} :
      node t = .inl (w, t') → ObsV t' (.fin o e) → ObsV t (.fin (w ++ o) e)
  | div {t : Tree} (ts : Nat → Tree) (ws : Nat → Out) :
      ts 0 = t → (∀ i, node (ts i) = .inl (ws i, ts (i + 1))) →
      ObsV t (.div fun k => .ok (pathOut ws k))

/-- Vellvm's observations are **deterministic**: a tree shows at most one observation. -/
theorem ObsV.unique {t : V.Tree} {o₁ o₂ : Obs dvalue} (h₁ : ObsV t o₁) (h₂ : ObsV t o₂) :
    o₁ = o₂ := by
  -- a finite observation excludes an infinite path
  have finNotDiv : ∀ {t o e}, ObsV t (.fin o e) → ∀ (ts : Nat → V.Tree) (ws : Nat → Out),
      ts 0 = t → (∀ i, V.node (ts i) = .inl (ws i, ts (i + 1))) → False := by
    intro t o e h
    generalize hx : (Obs.fin o e : Obs dvalue) = x at h
    induction h generalizing o e with
    | done hn =>
      intro ts ws h0 hs; have := hs 0; rw [h0, hn] at this; cases this
    | step hn _ ih =>
      intro ts ws h0 hs
      have := hs 0; rw [h0, hn] at this; cases this
      exact ih rfl (fun i => ts (i + 1)) (fun i => ws (i + 1)) rfl (fun i => hs (i + 1))
    | div => cases hx
  induction h₁ generalizing o₂ with
  | done hn =>
    cases h₂ with
    | done hn' => rw [hn] at hn'; cases hn'; rfl
    | step hn' _ => rw [hn] at hn'; cases hn'
    | div ts ws h0 hs => have := hs 0; rw [h0, hn] at this; cases this
  | step hn h ih =>
    cases h₂ with
    | done hn' => rw [hn] at hn'; cases hn'
    | step hn' h' =>
      rw [hn] at hn'; cases hn'
      cases ih h'; rfl
    | div ts ws h0 hs =>
      exact (finNotDiv (.step hn h) ts ws h0 hs).elim
  | div ts ws h0 hs =>
    cases h₂ with
    | done hn' => have := hs 0; rw [h0, hn'] at this; cases this
    | step hn' h' => exact (finNotDiv (.step hn' h') ts ws h0 hs).elim
    | div ts' ws' h0' hs' =>
      have key : ∀ i, ts i = ts' i ∧ ws i = ws' i := by
        intro i
        induction i with
        | zero =>
          have e0 : ts 0 = ts' 0 := h0.trans h0'.symm
          have a := hs 0; rw [e0, hs' 0] at a
          exact ⟨e0, (Prod.mk.inj (Sum.inl.inj a)).1.symm⟩
        | succ i ih =>
          have a := hs i; rw [ih.1, hs' i] at a
          have e1 : ts (i + 1) = ts' (i + 1) := (Prod.mk.inj (Sum.inl.inj a)).2.symm
          have b := hs (i + 1); rw [e1, hs' (i + 1)] at b
          exact ⟨e1, (Prod.mk.inj (Sum.inl.inj b)).1.symm⟩
      have hw : ws = ws' := funext fun i => (key i).2
      subst hw; rfl

/-- **Executable observation of a finite Vellvm run**, for the harness: walk at most `fuel` nodes.
`none` means that the fuel ran out; it is never read as divergence. Compiled code runs it on
`TopLevel.interpreter`'s tree (the kernel cannot). -/
def V.run : Nat → V.Tree → Option (Obs dvalue)
  | 0, _ => none
  | n + 1, t =>
    match V.node t with
    | .inr e => some (.fin {} e)
    | .inl (w, t') =>
      match V.run n t' with
      | some (.fin o e) => some (.fin (w ++ o) e)
      | _ => none

/-- `V.run` is sound: what it reports is the tree's observation. -/
theorem V.run_sound : ∀ (n : Nat) (t : V.Tree) (o : Obs dvalue), V.run n t = some o → ObsV t o
  | 0, _, _, h => by simp [V.run] at h
  | n + 1, t, o, h => by
    unfold V.run at h
    split at h
    · next e he => cases h; exact .done he
    · next w t' he =>
      split at h
      · next o' e h' => cases h; exact .step he (V.run_sound n t' _ h')
      · cases h

/-! ## LLVM2Lean: `ObsL` -/

namespace L

open LLVM2Lean.IR FVM

/-- What one event of LLVM2Lean's trace shows: output, nothing, or something out of scope. -/
def event : Event → Except Scope Out
  | .out 1 b => .ok { out := b }
  | .out 2 b => .ok { err := b }
  | .out fd _ => .error (.lOtherFd fd)
  | .extCall _ _ _ => .error .lExternalCall
  | .sideeffect => .ok {}
  | .inp fd _ => .error (.lInput fd)
  | .signaled n => .error (.lSignaled n)

/-- The output of a finite list of events, up to the first one out of scope. -/
def events : List Event → Out × Option Scope
  | [] => ({}, none)
  | e :: l =>
    match event e with
    | .error s => ({}, some s)
    | .ok w => let (o, s) := events l; (w ++ o, s)

/-- The end of a run that halted. -/
def finish : Except Outcome Ret → End Val
  | .ok (.ret v) => .ret v
  | .ok (.unwind _) => .trap
  | .error (.ub _) => .ub
  | .error (.unsupported w) => .noClaim (.lUnsupported w)
  | .error (.illFormed w) => .noClaim (.lIllFormed w)
  | .error .oom => .oom
  | .error .stackOverflow => .stackOverflow
  | .error (.exit c) => .exit c
  | .error .trap => .trap
  | .error (.cut w) => .noClaim (.lCut w)

/-- The known events among the first `k` indices of a stream, in order. An unknown index (a gap)
contributes nothing, so output after a gap is still read: `ObsL` needs no gap-freedom lemma about
`runAt` (FVM proves gap-freedom for loops of gap-free steps, `T.iter_gapFree`,
`FVM/Core/Trace/Classify.lean:170`; on a gap-free stream this is the usual prefix). -/
def streamPrefix (s : Str Event) : Nat → List Event
  | 0 => []
  | k + 1 => streamPrefix s k ++ (match s k with
    | none => []
    | some e => [e])

/-- The output after `k` events of a stream, `.error` once an event out of scope has occurred. -/
def streamOut (s : Str Event) (k : Nat) : Except Scope Out :=
  match events (streamPrefix s k) with
  | (o, none) => .ok o
  | (_, some sc) => .error sc

end L

open LLVM2Lean.IR in
/-- **`ObsL r`**: what LLVM2Lean's run `r` (`runAt cfg m f args o`) shows. -/
def ObsL : FVM.T Event (Except Outcome Ret × St) → Obs Val
  | .ret l (r, _) =>
    match L.events l with
    | (o, some s) => .fin o (.noClaim s)
    | (o, none) => .fin o (L.finish r)
  | .div s => .div (L.streamOut s)

/-! ## Non-vacuity -/

section examples
open LLVM2Lean.IR

/-- A Vellvm tree that returns `v` shows `fin {} (ret v)`. -/
example (st : Vellvm.Semantics.InterpretationStack.FusedS) (v : dvalue) :
    ObsV (Ret (st, v) : V.Tree) (.fin {} (.ret v)) :=
  .done (by simp [V.node, observe_Ret])

/-- A Tau is skipped. -/
example (st : Vellvm.Semantics.InterpretationStack.FusedS) (v : dvalue) :
    ObsV (Tau (Ret (st, v)) : V.Tree) (.fin {} (.ret v)) := by
  have h := ObsV.step (t := (Tau (Ret (st, v)) : V.Tree)) (w := {}) (t' := (Ret (st, v) : V.Tree))
    (o := {}) (e := .ret v) (by simp [V.node, observe_Tau]) (.done (by simp [V.node, observe_Ret]))
  have e : ({} : Out) ++ {} = {} := rfl
  rwa [e] at h

/-- An LLVM2Lean run that printed "hi" and returned `i32 42`. -/
example (s : St) :
    ObsL (.ret [.out 1 [104, 105]] (.ok (.ret (.int 32 (.val 42))), s)) =
      .fin { out := [104, 105] } (.ret (.int 32 (.val 42))) := rfl

/-- UB on both sides agrees, whatever the value relation; UB does not agree with a return. -/
example : Agree (fun (_ : dvalue) (_ : Val) => True) (.fin {} .ub) (.fin {} .ub) := ⟨rfl, trivial⟩
example (v : dvalue) :
    ¬ Agree (fun (_ : dvalue) (_ : Val) => True) (.fin {} (.ret v)) (.fin {} .ub) := fun h => h.2
/-- Different output does not agree. -/
example : ¬ Agree (fun (_ : dvalue) (_ : Val) => True) (.fin { out := [1] } .ub) (.fin {} .ub) :=
  fun h => by cases h.1
/-- An external call on LLVM2Lean's side is out of scope. -/
example (s : St) :
    verdict? (fun (_ : dvalue) (_ : Val) => true) (.fin {} .ub)
      (ObsL (.ret [.extCall 0 [] .unit] (.ok (.ret .unit), s))) = some (.outOfScope .lExternalCall) :=
  rfl

/-- Stdout and stderr are not interchangeable (mutation: the streams swapped). -/
example : ¬ Agree (fun (_ : dvalue) (_ : Val) => True) (.fin { out := [1] } .ub)
    (.fin { err := [1] } .ub) :=
  fun h => by cases h.1

/-- An exception escaping Vellvm's entry function (`LLVMExcE`) is a `trap`, as is an `unwind`
out of LLVM2Lean's entry function; the two agree. -/
example (v : dvalue) (w : Val) (s : St) :
    ObsV (Vis (.inr1 (.inr1 (.inl1 (LLVMExc v)))) (fun e => nomatch e) : V.Tree) (.fin {} .trap) ∧
      ObsL (.ret [] (.ok (.unwind w), s)) = .fin {} .trap ∧
      Agree (fun (_ : dvalue) (_ : Val) => False) (.fin {} .trap) (ObsL (.ret [] (.ok (.unwind w), s))) :=
  ⟨.done (by simp [V.node, observe_Vis]), rfl, ⟨rfl, trivial⟩⟩

/-- The output of a silent path is empty. -/
theorem V.pathOut_empty (k : Nat) : V.pathOut (fun _ => ({} : Out)) k = {} := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [V.pathOut, ih]; rfl

/-- A silent stream shows no output. -/
theorem L.streamOut_empty (k : Nat) : L.streamOut FVM.Str.empty k = .ok {} := by
  have : L.streamPrefix FVM.Str.empty k = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [L.streamPrefix, ih, FVM.Str.empty]
  simp [L.streamOut, this, L.events]

/-- Vellvm's silent divergence (`spin`, an infinite chain of `Tau`s). -/
theorem ObsV.spin :
    ObsV (ITree.spin : V.Tree) (.div fun k => .ok (V.pathOut (fun _ => {}) k)) :=
  .div (fun _ => ITree.spin) (fun _ => {}) rfl
    (fun _ => by
      have h : observe (ITree.spin : V.Tree) = .TauF ITree.spin := by
        conv => lhs; rw [unfold_spin]
        exact observe_Tau _
      unfold V.node; rw [h])

/-- **Divergence agrees with divergence**: Vellvm's `spin` against LLVM2Lean's silent divergence. -/
example : Agree (fun (_ : dvalue) (_ : Val) => False)
    (.div fun k => .ok (V.pathOut (fun _ => {}) k)) (ObsL (.div FVM.Str.empty)) := by
  refine ⟨fun k => ⟨_, rfl⟩, fun k => ⟨_, L.streamOut_empty k⟩, fun b => ?_⟩
  simp only [Out.Reached, V.pathOut_empty, L.streamOut_empty, Except.ok.injEq]

/-- A stream that writes one byte to stdout, then nothing more. -/
def L.oneByte : FVM.Str Event := fun n => if n = 0 then some (.out 1 [1]) else none

/-- Mutation: silent divergence does not agree with a divergence that writes a byte. -/
example : ¬ Agree (fun (_ : dvalue) (_ : Val) => False)
    (.div fun k => .ok (V.pathOut (fun _ => {}) k)) (ObsL (.div L.oneByte)) := by
  rintro ⟨-, -, h⟩
  have hL : Out.Reached (L.streamOut L.oneByte) { out := [1] } :=
    ⟨1, { out := [1] }, by decide, ⟨List.prefix_refl _, List.nil_prefix⟩⟩
  obtain ⟨k, o, hk, hp⟩ := (h _).2 hL
  simp only [V.pathOut_empty, Except.ok.injEq] at hk; subst hk
  exact absurd hp.1 (by simp)

/-- A run that reads input makes no claim from the read on: the output before it is kept. -/
example (s : St) :
    ObsL (.ret [.out 1 [104], .inp 0 [120], .out 1 [105]] (.ok (.ret .unit), s)) =
      .fin { out := [104] } (.noClaim (.lInput 0)) := rfl

/-- Mutation: input is not silent. Read like `sideeffect`, the same run would return in scope; it
makes no claim instead. -/
example (s : St) :
    ObsL (.ret [.sideeffect] (.ok (.ret .unit), s)) = .fin {} (.ret .unit) ∧
      (ObsL (.ret [.inp 0 [120]] (.ok (.ret .unit), s))).NoClaim (.lInput 0) :=
  ⟨rfl, .fin {} _⟩

/-- A divergence whose stream contains an external call makes no claim. -/
example : (ObsL (.div fun n => if n = 0 then some (.extCall 0 [] .unit) else none)).NoClaim
    .lExternalCall :=
  .div _ 1 _ rfl

end examples

end Equiv
