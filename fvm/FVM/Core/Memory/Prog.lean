import FVM.Core.Memory.ProgBare
import FVM.Core.Memory.ProgUnknown
import FVM.Core.Logic.Floyd
import FVM.Core.Logic.Jumps
import FVM.Core.Trace.Partial

/-!
# The local triple through a lens, and its rules

The program logic of the memory layer (docs: memory layer, "The program logic"). Programs live in
the semantic monad `SemM ε σ E` (`FVM.Core.Effects.Monad`: oracle reader, outcomes, state, trace).
The memory state `μ` is a component of the language state `σ`, reached through a lens, and memory
errors are injected into the language's outcomes. Its core is split in three modules; **this one
imports the other two, so `import FVM.Core.Memory.Prog` gives all three**, and `Thread` (threaded
accesses) and `VCGen` (the symbolic executor) build on it:

* `ProgBare`: ownership (`own`), `wp_mono`, and the program logic on the bare state (`memOpBare`,
  `LTripleBare`, whose errors do not keep the assertion beside it, its rules, `kindEPost`,
  `no_ubBare`);
* `ProgUnknown`: the lens `Lens`, `memOp`, `MemPres`, `MemIndep`, and unknown code (`ViaRun`,
  `ViaRunOk`, `keepsI`, `keeps_inv`/`keeps`, `rely_inv`/`rely`, `ViaRunOk.rely`);
* this module: the local triple, its rules and the error kinds.

This module holds:

1. **The local triple** `LTriple L x P Q QE D` (docs: memory layer, "The local triple").
   Assertions are assertions on owned memory that may also read the oracles, the state and the
   history (`SAssn`), so a global value (an address in `glob`) or a counter can be named in an
   owned assertion. Beside every assertion `R` (a plain memory assertion): from `Wf` and `R ∗ P`,
   a return ends in `Wf` and `R ∗ Q v`, **an error in `Wf` and `R ∗ QE e`** (the assertion beside
   the triple survives errors), a divergence in `D`.
2. **Rules**: `frame`, `bind`, `pure`, `throw`, `conseq`, `exists` (an existential precondition),
   `memOp` (from the request's `LocalG`; a failure that `fails` admits needs `pre ⊢ QE (ι e)`,
   since a failing request leaves the state as it was), `memOpF` (its form with a global fact and
   a fact `F` about the other fields: **a fact on the other fields needs `MemIndep L F`**, `F` kept
   by `L.set`), `ofSpec` (a request's rule from a spec that reads the state, through frame
   preservation), `ofPres` (a step that leaves the memory alone, under any plain triple),
   `andTriple` and `andTripleWf` (a plain triple's facts on the state, with any error, conjoined
   with a local triple as pure conjuncts `P ∧ ⌜Φ⌝`, `Q v ∧ ⌜Ψ v⌝`), `noErr` and `noErrWf` (a plain
   triple whose error assertion is `False` lets a local triple take any error assertion, with its
   precondition as a pure conjunct), `decode` (an oracle answer read
   at its index, decoded, the counter advanced, as `FVM.decode`), `emit` (a trace event), `iter_inv`
   (the loop rule: for each `R`, Floyd's partial rule `iter_partial`, for a divergence
   postcondition admissible after every history the invariant allows, so trace safety
   `DivPost.always G` passes with a safe history in the invariant, `always_adm_of_inv`), `iter`
   (its corollary for every history), `runBM` (a control-flow graph, `FVM.runBM`: a cut map on
   jumps, each block's run proved to return in the postcondition or jump into the cut map), `rec`
   (a recursive function, from its fixpoint induction principle: the body proved assuming the
   contract of every call, beside every assertion, as `rec_partial`), `tryCatch` (the error
   assertion of the guarded program is the error handler's precondition), `toTriple`;
   `LTriple.toLTripleBare` reads a local triple at the identity lens as an `LTripleBare` (docs:
   memory layer, "Loops, graphs and recursion"). Only the rules for requests (`memOp`, `memOpF`,
   `ofSpec`, `memOpK`) need the frame laws; the others need no law of the memory model. A
   declaration named `LTriple.x` sees the names of `LTriple`, which hide the enclosing ones: in the
   statements of the rules declared after `LTriple.memOp` (`memOpF`, `ofSpec`, `memOpK`, and
   `policed` in `Policy`), `memOp` is that rule, and the request is written `Memory.memOp`.
3. Error kinds (docs: memory layer, "Error kinds in triples"): `kindQE κ tp` (for the language's
   error classifier `κ : ε → ErrKind`) sends `ub` to `False` (and `unsupported` too), `exhausted` to
   `True` (so only the assertion beside the triple is kept), `trap` to `tp`; `no_ub`,
   `kindQE_exhausted`. Where `kindQE` meets a request, `hκ : ∀ e, κ (ι e) = kind e` ties the
   language's kinds to the memory's: `memOp_kindQE` derives the request rule's error hypothesis from
   it, with `hub` (every error that `fails` admits has an allowed kind) and `htrap` (every such
   error of kind `trap` meets the trap assertion `tp` where the precondition holds);
   `LTriple.memOpK` is the rule under `kindQE`, and `no_ub_mem` concludes that a memory error
   ending a run has an allowed kind (neither `ub` nor `unsupported`). They stay here because
   `memOpK` and `no_ub` need the triple.

Toy instances (a record `{mem, ticks}`, a trap whose error assertion owns what the program
stored, an oracle read, a loop, trace safety through a loop, an address in `glob`, a loop's owned
cell with the capacity it keeps, `LTriple.andTripleWf`, `LTriple.ofSpec`):
`FVM/Tests/Core/Memory/Prog.lean`. The toy's program of two requests on the bare state:
`FVM/Tests/Core/Memory/ProgBare.lean` (`store_then_load`). The rules used together over any lawful
memory: `FVM.Core.Memory.Integration` (`alloc_then_use_guarded`).

**Credits.** The frame rule `LTriple.frame` comes from separation logic (O'Hearn, Reynolds and
Yang, 2001) (docs: credits, "The memory layer").
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

variable (Blk Loc Cell Info) in
/-- An assertion: owned memory, which may also read the oracles, the state and the history (the
global part, the other fields, the counters). -/
abbrev SAssn (σ E : Type) := Orc → σ → List E → MProp Blk Loc Cell Info

variable (Blk Loc Cell Info) in
/-- An error assertion: owned memory at an error, which may read the error, state and history. -/
abbrev SEAssn (ε σ E : Type) := ε → σ → List E → MProp Blk Loc Cell Info

/-- **The local triple through a lens**, whose errors keep the assertion beside it. Beside every
assertion `R`: from an invariant state owning `R ∗ P`, a return `v` ends in an invariant state
owning `R ∗ Q v`, an error `e` in an invariant state owning `R ∗ QE e`, a divergence satisfies
`D`. -/
def LTriple (L : Lens σ μ) {α : Type} (x : SemM ε σ E α) (P : SAssn Blk Loc Cell Info σ E)
    (Q : α → SAssn Blk Loc Cell Info σ E) (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E) :
    Prop :=
  ∀ R : MProp Blk Loc Cell Info,
    Triple x (fun o s h => Wf (L.get s) ∧ own (R ∗ P o s h) (L.get s))
      (fun v o s h => Wf (L.get s) ∧ own (R ∗ Q v o s h) (L.get s))
      (fun e s h => Wf (L.get s) ∧ own (R ∗ QE e s h) (L.get s), D)

section RulesL

variable {L : Lens σ μ} {α β : Type} {P : SAssn Blk Loc Cell Info σ E}
  {Q : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **The frame rule**: an assertion `F` beside the precondition, the postcondition and the error
assertion, kept on return and on error. -/
theorem LTriple.frame {x : SemM ε σ E α} (F : MProp Blk Loc Cell Info)
    (h : LTriple L x P Q QE D) :
    LTriple L x (fun o s hi => F ∗ P o s hi) (fun v o s hi => F ∗ Q v o s hi)
      (fun e s hi => F ∗ QE e s hi) D := by
  intro R
  have := h (R ∗ F)
  simpa only [MProp.sep_assoc] using this

/-- **Sequencing.** -/
theorem LTriple.bind {x : SemM ε σ E α} {f : α → SemM ε σ E β}
    {Q' : β → SAssn Blk Loc Cell Info σ E} (hx : LTriple L x P Q QE D)
    (hf : ∀ a, LTriple L (f a) (Q a) Q' QE D) : LTriple L (x >>= f) P Q' QE D :=
  fun R => Triple.bind x f _ (hx R) (fun a => hf a R)

theorem LTriple.pure (a : α) : LTriple L (pure a : SemM ε σ E α) (Q a) Q QE D :=
  fun _ => Triple.pure a (fun _ _ _ h => h)

/-- **Raising an error**: the precondition must give the error assertion. -/
theorem LTriple.throw (e : ε) (h : ∀ o s hi r, P o s hi r → QE e s hi r) :
    LTriple L (throw e : SemM ε σ E α) P Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  rw [wp_eq, run_throw]
  show Wf (L.get s) ∧ own (R ∗ QE e s (hi ++ [])) (L.get s)
  rw [List.append_nil]
  exact ⟨hwf, own_mono (sep_mono (h o s hi)) hown⟩

/-- **Consequence.** -/
theorem LTriple.conseq {x : SemM ε σ E α} {P' : SAssn Blk Loc Cell Info σ E}
    {Q' : α → SAssn Blk Loc Cell Info σ E} {QE' : SEAssn Blk Loc Cell Info ε σ E}
    (h : LTriple L x P Q QE D) (hP : ∀ o s hi r, P' o s hi r → P o s hi r)
    (hQ : ∀ v o s hi r, Q v o s hi r → Q' v o s hi r)
    (hE : ∀ e s hi r, QE e s hi r → QE' e s hi r) : LTriple L x P' Q' QE' D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  have := (h R).le_wp o s hi ⟨hwf, own_mono (sep_mono (hP o s hi)) hown⟩
  exact wp_mono (fun v o s hi ⟨hw, ho⟩ => ⟨hw, own_mono (sep_mono (hQ v o s hi)) ho⟩)
    (fun e s hi ⟨hw, ho⟩ => ⟨hw, own_mono (sep_mono (hE e s hi)) ho⟩) this

/-- **Existential precondition**: a value shared by the facts on the state and the owned
memory (an address in `glob` and a cell at that address) may be existentially quantified. -/
theorem LTriple.exists {A : Type} {x : SemM ε σ E α} {P : A → SAssn Blk Loc Cell Info σ E}
    (h : ∀ a, LTriple L x (P a) Q QE D) :
    LTriple L x (fun o s hi r => ∃ a, P a o s hi r) Q QE D := by
  intro R
  exact ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, a, hPa⟩ =>
    (h a R).le_wp o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hPa⟩⟩

/-- A local triple read as a plain triple (with `emp` beside it). -/
theorem LTriple.toTriple {x : SemM ε σ E α} (h : LTriple L x P Q QE D) :
    Triple x (fun o s hi => Wf (L.get s) ∧ own (P o s hi) (L.get s))
      (fun v o s hi => Wf (L.get s) ∧ own (Q v o s hi) (L.get s))
      (fun e s hi => Wf (L.get s) ∧ own (QE e s hi) (L.get s), D) := by
  have := h MProp.emp
  simpa only [MProp.emp_sep] using this

/-- **A step that leaves the memory alone**, under any plain triple about the rest of the state:
the owned memory `F` passes it, on return and on error. -/
theorem LTriple.ofPres {x : SemM ε σ E α} (hx : MemPres L x) {Φ : Assn σ E}
    {Ψ : α → Assn σ E} {EΦ : ε → σ → List E → Prop} (ht : Triple x Φ Ψ (EΦ, D))
    (F : MProp Blk Loc Cell Info) :
    LTriple L x (fun o s hi r => Φ o s hi ∧ F r) (fun v o s hi r => Ψ v o s hi ∧ F r)
      (fun e s hi r => EΦ e s hi ∧ F r) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦ, hF⟩ => ?_⟩
  have hw := ht.le_wp o s hi hΦ
  rw [wp_eq] at hw ⊢
  revert hw
  cases hrun : x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    have hg := hx o s l res s' hrun
    cases res with
    | ok a => intro hΨ; dsimp only; rw [hg]; exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΨ, hF⟩
    | error e => intro hE; dsimp only; rw [hg]; exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hE, hF⟩
  | div t => exact id

/-- **A local triple conjoined with a plain triple.** A plain triple about the state (`Φ` before,
`Ψ v` at a return, with any error, any divergence postcondition `D'`) adds its facts to a local
triple as pure conjuncts, `P ∧ ⌜Φ⌝` before and `Q v ∧ ⌜Ψ v⌝` at a return. `Φ` and `Ψ` take no
resource argument, so they claim no owned resource: the assertion beside the triple and the owned
memory are the local triple's, and so are the errors and the divergence. They may still read the
whole memory through `L.get s`, which is sound: the plain triple holds of the run whatever the
assertion beside the local triple owns. The plain triple may assume the invariant `Wf`, which the
local triple's precondition carries (what `ViaRun.keeps` and `ViaRun.rely` ask). Proved on the
run (`wp_eq`): both triples speak of the same run. This is how a fact about the global part that a
whole program keeps, but that is not stable under the instance's rely, crosses a call proved with
a local triple (in a rule for calls that a language built on the layer states). -/
theorem LTriple.andTripleWf {x : SemM ε σ E α} (h : LTriple L x P Q QE D) {Φ : Assn σ E}
    {Ψ : α → Assn σ E} {D' : DivPost E}
    (ht : Triple x (fun o s hi => Wf (L.get s) ∧ Φ o s hi) Ψ (fun _ _ _ => True, D')) :
    LTriple L x (fun o s hi r => P o s hi r ∧ Φ o s hi)
      (fun v o s hi r => Q v o s hi r ∧ Ψ v o s hi) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP, hΦ⟩ => ?_⟩
  have h₁ := (h R).le_wp o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP⟩
  have h₂ := ht.le_wp o s hi ⟨hwf, hΦ⟩
  rw [wp_eq] at h₁ h₂ ⊢
  revert h₁ h₂
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a =>
      rintro ⟨hw, b, c, hj, r₁, r₂, hr, hR, hQ⟩ hΨ
      exact ⟨hw, b, c, hj, r₁, r₂, hr, hR, hQ, hΨ⟩
    | error e => exact fun h₁ _ => h₁
  | div t => exact fun h₁ _ => h₁

/-- `LTriple.andTripleWf`'s form for a plain triple that does not need the invariant. -/
theorem LTriple.andTriple {x : SemM ε σ E α} (h : LTriple L x P Q QE D) {Φ : Assn σ E}
    {Ψ : α → Assn σ E} {D' : DivPost E} (ht : Triple x Φ Ψ (fun _ _ _ => True, D')) :
    LTriple L x (fun o s hi r => P o s hi r ∧ Φ o s hi)
      (fun v o s hi r => Q v o s hi r ∧ Ψ v o s hi) QE D :=
  h.andTripleWf ⟨fun o s hi hp => ht.le_wp o s hi hp.2⟩

/-- **A run that raises no error, with any error assertion.** Provisional. A plain triple whose
error assertion is `False` (from the states of `Φ`, with any postcondition and divergence
postcondition) shows that the run never ends in an error, so a local triple whose precondition also
holds `Φ`, as a pure conjunct as in `LTriple.andTripleWf`, may take any error assertion `QE'`. The
plain triple may assume the invariant `Wf`. A step that cannot fail where its precondition holds,
such as an allocation with room left, then drops its error assertion. -/
theorem LTriple.noErrWf {QE' : SEAssn Blk Loc Cell Info ε σ E} {x : SemM ε σ E α}
    (h : LTriple L x P Q QE D) {Φ : Assn σ E} {Ψ : α → Assn σ E} {D' : DivPost E}
    (ht : Triple x (fun o s hi => Wf (L.get s) ∧ Φ o s hi) Ψ (fun _ _ _ => False, D')) :
    LTriple L x (fun o s hi r => P o s hi r ∧ Φ o s hi) Q QE' D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP, hΦ⟩ => ?_⟩
  have h₁ := (h R).le_wp o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP⟩
  have h₂ := ht.le_wp o s hi ⟨hwf, hΦ⟩
  rw [wp_eq] at h₁ h₂ ⊢
  revert h₁ h₂
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a => exact fun h₁ _ => h₁
    | error e => exact fun _ h₂ => h₂.elim
  | div t => exact fun h₁ _ => h₁

/-- Provisional: `LTriple.noErrWf`'s form for a plain triple that does not need the invariant. -/
theorem LTriple.noErr {QE' : SEAssn Blk Loc Cell Info ε σ E} {x : SemM ε σ E α}
    (h : LTriple L x P Q QE D) {Φ : Assn σ E} {Ψ : α → Assn σ E} {D' : DivPost E}
    (ht : Triple x Φ Ψ (fun _ _ _ => False, D')) :
    LTriple L x (fun o s hi r => P o s hi r ∧ Φ o s hi) Q QE' D :=
  h.noErrWf ⟨fun o s hi hp => ht.le_wp o s hi hp.2⟩

/-- **An oracle answer**, read at its index and decoded, the counter advanced (`FVM.decode`;
`decode k id` is `choose k`). The counters must lie outside the memory. -/
theorem LTriple.decode [HasTicks σ] (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    (k : ChoiceKind) (dec : Nat → α) :
    LTriple L (decode k dec : SemM ε σ E α)
      (fun o s hi => Q (dec (o.get k (HasTicks.tick s k))) o (HasTicks.bump s k) hi) Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  rw [wp_eq]
  show Wf (L.get (HasTicks.bump s k)) ∧
    own (R ∗ Q (dec (o.get k (HasTicks.tick s k))) o (HasTicks.bump s k) (hi ++ []))
      (L.get (HasTicks.bump s k))
  rw [List.append_nil, show L.get (HasTicks.bump s k) = L.get s from hT _ _]
  exact ⟨hwf, hown⟩

/-- **A trace event**: appended to the history. -/
theorem LTriple.emit (e : E) {Q : Unit → SAssn Blk Loc Cell Info σ E} :
    LTriple L (emit e : SemM ε σ E Unit) (fun o s hi => Q () o s (hi ++ [e])) Q QE D :=
  fun _ => ⟨fun _ _ _ h => h⟩

/-- **The loop rule**: an invariant `Inv` kept by the step proves `iter`, for a divergence
postcondition admissible after every history the invariant allows (asking it after *every*
history would exclude trace safety `DivPost.always G`). For each assertion `R` beside the triple
it is Floyd's partial rule `iter_partial` (`FVM/Core/Logic/Floyd.lean`), whose divergence side
condition on `SemM` is this one: the trace base's `PartialWP` instance
(`FVM/Core/Trace/Partial.lean`), lifted through the reader, exception and state layers. -/
theorem LTriple.iter_inv {S T' : Type} {step : S → SemM ε σ E (S ⊕ T')}
    (Inv : S → SAssn Blk Loc Cell Info σ E) (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ s o st hi r, Inv s o st hi r → admissible (fun t => D (Str.prepend hi t)))
    (hstep : ∀ s, LTriple L (step s) (Inv s)
      (fun r => match r with | .inl s' => Inv s' | .inr t => Post t) QE D) (s₀ : S) :
    LTriple L (FVM.iter step s₀) (Inv s₀) Post QE D := by
  intro R
  refine iter_partial (m := SemM ε σ E)
    (fun s o st hi => Wf (L.get st) ∧ own (R ∗ Inv s o st hi) (L.get st)) ?_
    (fun s => ⟨fun o st hi hpre => wp_mono (fun r _ _ _ h => by cases r <;> exact h)
      (fun _ _ _ h => h) ((hstep s R).le_wp o st hi hpre)⟩) s₀
  intro s o st hi h
  obtain ⟨_, _, _, _, _, r₂, _, _, hI⟩ := h
  exact hD s o st hi r₂ hI

/-- The loop rule with the divergence postcondition admissible after every history (partial
correctness): a corollary of `LTriple.iter_inv`. -/
theorem LTriple.iter {S T' : Type} {step : S → SemM ε σ E (S ⊕ T')}
    (Inv : S → SAssn Blk Loc Cell Info σ E) (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ hi, admissible (fun t => D (Str.prepend hi t)))
    (hstep : ∀ s, LTriple L (step s) (Inv s)
      (fun r => match r with | .inl s' => Inv s' | .inr t => Post t) QE D) (s₀ : S) :
    LTriple L (FVM.iter step s₀) (Inv s₀) Post QE D :=
  LTriple.iter_inv Inv Post (fun _ _ _ hi _ _ => hD hi) hstep s₀

/-- **Trace safety meets the side condition of `iter_inv`** when the invariant carries a safe
history. -/
theorem always_adm_of_inv {S : Type} (G : Nat → E → Prop)
    (I : S → SAssn Blk Loc Cell Info σ E) :
    ∀ s o st hi r, (fun s o st hi r => SafeHist G hi ∧ I s o st hi r) s o st hi r →
      admissible (fun t => DivPost.always G (Str.prepend hi t)) :=
  fun _ _ _ hi _ h => T.adm_always_prepend G hi h.1

/-- **An error handler**: the error assertion of the guarded program is the error handler's
precondition. -/
theorem LTriple.tryCatch {x : SemM ε σ E α} {h : ε → SemM ε σ E α}
    {QE' : SEAssn Blk Loc Cell Info ε σ E} (hx : LTriple L x P Q QE' D)
    (hh : ∀ e, LTriple L (h e) (fun _ s hi => QE' e s hi) Q QE D) :
    LTriple L (tryCatch x h) P Q QE D := fun R =>
  ⟨fun o s hi hpre => wp_tryCatch_of x h _ _ o s hi
    (wp_mono (fun _ _ _ _ hq => hq) (fun e s' hi' he => (hh e R).le_wp o s' hi' he)
      ((hx R).le_wp o s hi hpre))⟩

variable [LawfulMemModel μ]

/-- **A request's rule, from its `LocalG`, through the lens.** The guard follows from the fact `Φ`
on the state; facts reach the post-state only through the request's modifies relation `G'` and
`L.set`; the invariant through `wf_run`; a failure that `fails` admits leaves the state as it was,
so the precondition must give the error assertion of the injected error. -/
theorem LTriple.memOp {ι : Err → ε} {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    (hloc : LocalG μ o G pre post G' fails) (Φ : Assn σ E) (Ψ : β → Assn σ E)
    (hG : ∀ orc s hi, Φ orc s hi → G (glob (L.get s)))
    (hΨ : ∀ v orc s hi m', Φ orc s hi → G' v (glob (L.get s)) (glob m') → Ψ v orc (L.set m' s) hi)
    (hE : ∀ e, fails e → ∀ orc s hi r, Φ orc s hi → pre r → QE (ι e) s hi r) :
    LTriple L (memOp L ι o : SemM ε σ E β) (fun orc s hi r => Φ orc s hi ∧ pre r)
      (fun v orc s hi r => Ψ v orc s hi ∧ post v r) QE D := by
  intro R
  refine ⟨fun orc s hist ⟨hwf, r, c, hj, a, b, hab, hR, hΦ, hpre⟩ => ?_⟩
  rw [wp_memOp]
  -- the context of the request's owned part `b`: the part `a` that `R` holds, and the rest `c`
  obtain ⟨ac, hac, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  have := hloc (L.get s) b ac hwf (hG _ _ _ hΦ) hbac.comm hpre
  revert this
  cases hr : MemModel.run o (L.get s) with
  | error e =>
    intro hf
    exact ⟨hwf, r, c, hj, a, b, hab, hR, hE e hf orc s hist b hΦ hpre⟩
  | ok vs =>
    obtain ⟨v, m'⟩ := vs
    rintro ⟨hG', b', hpost, hj'⟩
    obtain ⟨ab', hab', hcab'⟩ := Res.Join.assoc hac.comm hj'
    dsimp only; rw [L.get_set]
    exact ⟨wf_run o _ m' v hwf hr, ab', c, hcab', a, b', hab', hR,
      hΨ v orc s hist m' hΦ hG', hpost⟩

/-- **The request rule with a global fact and a fact on the other fields.** The global fact moves
by `G'`; the fact `F` on the rest of the state passes because `L.set` keeps it (`MemIndep`): this
is all a fact on the other fields needs. -/
theorem LTriple.memOpF {ι : Err → ε} {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    (hloc : LocalG μ o G pre post G' fails) {φ : Γ → Prop} {ψ : β → Γ → Prop} {F : Assn σ E}
    (hF : MemIndep L F) (hG : ∀ g, φ g → G g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi r, pre r → QE (ι e) s hi r) :
    LTriple L (Memory.memOp L ι o : SemM ε σ E β)
      (fun orc s hi r => (φ (glob (L.get s)) ∧ F orc s hi) ∧ pre r)
      (fun v orc s hi r => (ψ v (glob (L.get s)) ∧ F orc s hi) ∧ post v r) QE D :=
  LTriple.memOp hloc _ _ (fun _ _ _ h => hG _ h.1)
    (fun v orc s hi m' h hg' => ⟨by rw [L.get_set]; exact hψ _ _ _ h.1 hg', hF _ _ _ _ h.2⟩)
    (fun e hf _ s hi r _ hp => hE e hf s hi r hp)

/-- **A request's rule from a state-dependent spec.** As `LTriple.memOp`, for a pre- and
postcondition that read the state (a resource indexed by the global part, such as the resource of
a free lock, which `LocalG`'s plain `MProp`s carry only through an existential over the global
value and a guard pinning it): at every invariant state and every owned part `b` of the view
satisfying `P'`, `b` holds in full every existing item the request writes, and the response is an
error satisfying `QE` with `b`, or an answer whose final state satisfies `Q' v` with the new owned
part `b.after`. Through frame preservation only. A shortcut, needed only for a spec that reads the
state beyond the global part and the owned part. -/
theorem LTriple.ofSpec {ι : Err → ε} {o : Op β} {P' : SAssn Blk Loc Cell Info σ E}
    {Q' : β → SAssn Blk Loc Cell Info σ E}
    (h : ∀ orc s hi b, Wf (L.get s) → ViewPart b (L.get s) → P' orc s hi b →
      (∀ l, (fp o (L.get s)).wcells l → (cell? (L.get s) l).isSome → Full (b.cells l)) ∧
      (∀ k, (fp o (L.get s)).wrecs k → (info? (L.get s) k).isSome → Full (b.recs k)) ∧
      match MemModel.run o (L.get s) with
      | .ok (v, m') => Q' v orc (L.set m' s) hi (b.after (L.get s) m')
      | .error e => QE (ι e) s hi b) :
    LTriple L (Memory.memOp L ι o : SemM ε σ E β) P' Q' QE D := by
  intro R
  refine ⟨fun orc s hist ⟨hwf, r, c, hj, a, b, hab, hR, hP⟩ => ?_⟩
  rw [wp_memOp]
  obtain ⟨ac, hac, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  obtain ⟨hw, hwr, hs⟩ := h orc s hist b hwf ⟨ac, hbac.comm⟩ hP
  revert hs
  cases hr : MemModel.run o (L.get s) with
  | error e => intro hE; exact ⟨hwf, r, c, hj, a, b, hab, hR, hE⟩
  | ok vs =>
    obtain ⟨v, m'⟩ := vs
    intro hQ
    have hj' := frame_preservation_w hwf hr hbac.comm hw hwr
    obtain ⟨ab', hab', hcab'⟩ := Res.Join.assoc hac.comm hj'
    dsimp only; rw [L.get_set]
    exact ⟨wf_run o _ m' v hwf hr, ab', c, hcab', a, _, hab', hR, hQ⟩

end RulesL

/-! ## Triple helpers

(`Pure.pure` is spelled out: inside a `LTriple.*` declaration, `pure` names `LTriple.pure`.)
A step that returns at once, a precondition that never holds, a pure fact of the precondition as a
hypothesis, the consequence rule on one side only, a step followed by a return. Like every rule
of this module but those for requests, they need no law of the memory model. -/

section Triples

variable {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} {P P' : SAssn Blk Loc Cell Info σ E}
  {Q Q' : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **A step that returns at once**, where the precondition gives the postcondition. -/
theorem LTriple.ret {a : α} (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (Pure.pure a : SemM ε σ E α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **A triple whose precondition never holds.** -/
theorem LTriple.of_false (h : ∀ o s hi r, P o s hi r → False) : LTriple L x P Q QE D :=
  fun _ => ⟨fun o s hi ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr (h o s hi)).elim⟩

/-- **A pure fact of the precondition becomes a hypothesis.** -/
theorem LTriple.pure_pre {φ : Prop} (h : φ → LTriple L x P Q QE D) :
    LTriple L x (fun o s hi r => φ ∧ P o s hi r) Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  have hφ : φ := own_elim hown fun _ hr => sep_elim_right hr fun _ hb => hb.1
  exact (h hφ R).le_wp o s hi ⟨hwf, own_mono (sep_mono fun _ hb => hb.2) hown⟩

/-- **Consequence on the precondition only.** -/
theorem LTriple.pre (h : LTriple L x P Q QE D) (hP : ∀ o s hi r, P' o s hi r → P o s hi r) :
    LTriple L x P' Q QE D :=
  h.conseq hP (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Consequence on the postcondition only.** -/
theorem LTriple.post (h : LTriple L x P Q QE D)
    (hQ : ∀ v o s hi r, Q v o s hi r → Q' v o s hi r) : LTriple L x P Q' QE D :=
  h.conseq (fun _ _ _ _ h => h) hQ (fun _ _ _ _ h => h)

/-- **A step followed by a return**: the step's triple, then its postcondition gives the
return's. -/
theorem LTriple.bind_ret {β : Type} {f : α → β} {Q'' : β → SAssn Blk Loc Cell Info σ E}
    (h : LTriple L x P Q QE D) (hQ : ∀ v o s hi r, Q v o s hi r → Q'' (f v) o s hi r) :
    LTriple L (x >>= fun v => Pure.pure (f v)) P Q'' QE D :=
  LTriple.bind h fun v => LTriple.ret (hQ v)

end Triples

/-! ## Control-flow graphs and recursive functions -/

section Structured

variable {L : Lens σ μ} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **A control-flow graph** (`FVM.runBM`, the loop of its blocks): a cut map `I` on jumps
such that every block entered in `I j` returns in `Q` or jumps into `I` gives the triple of the
graph from every jump in `I`, as `runBM_partial` (`FVM/Core/Logic/Jumps.lean`). A block's triple is
stated on its run, whose result is a jump (`.error j'`) or a return (`.ok v`); the divergence
postcondition is as `iter_inv`'s. -/
theorem LTriple.runBM {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ j o st hi r, I j o st hi r → admissible (fun t => D (Str.prepend hi t)))
    (hbody : ∀ j, LTriple L (body j).run (I j)
      (fun r => match r with | .error j' => I j' | .ok v => Q v) QE D) (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE D :=
  LTriple.iter_inv (step := fun j => blockStep (body j)) I Q hD
    (fun j => LTriple.bind_ret (hbody j) fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A recursive function** `f`, from its fixpoint induction principle `induct` with functional
`F` (`f.fixpoint_induct` for a `partial_fixpoint` definition): the body `F g` meets the contract
whenever every call through `g` does, as `rec_partial` (`FVM/Core/Logic/Calls.lean`). The assumed
contract is a local triple, so it holds beside every assertion `R`: a call inside the body runs
with whatever its caller owns beside it, so the induction is on the contract for all `R` together,
whose admissibility is `admissible_triple` for each. The divergence postcondition is as
`iter_inv`'s. -/
theorem LTriple.rec {C T' : Type} {f : C → SemM ε σ E T'}
    {F : (C → SemM ε σ E T') → C → SemM ε σ E T'}
    (induct : ∀ motive : (C → SemM ε σ E T') → Prop, admissible motive →
      (∀ g, motive g → motive (F g)) → motive f)
    (P : C → SAssn Blk Loc Cell Info σ E) (Q : C → T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ c o st hi r, P c o st hi r → admissible (fun t => D (Str.prepend hi t)))
    (hbody : ∀ g, (∀ c, LTriple L (g c) (P c) (Q c) QE D) →
      ∀ c, LTriple L (F g c) (P c) (Q c) QE D) :
    ∀ c, LTriple L (f c) (P c) (Q c) QE D := by
  refine induct (fun g => ∀ c, LTriple L (g c) (P c) (Q c) QE D) ?_ hbody
  refine admissible_pi_apply (β := fun _ => SemM ε σ E T')
    (fun c x => LTriple L x (P c) (Q c) QE D) fun c => ?_
  unfold LTriple
  refine admissible_pi _ fun R => admissible_triple (m := SemM ε σ E) _ _ _ ?_
  intro o st hi h
  obtain ⟨_, _, _, _, _, r₂, _, _, hP⟩ := h
  exact hD c o st hi r₂ hP

end Structured

/-! ## Error kinds -/

/-- The error assertion by kind, for the language's error classifier `κ : ε → ErrKind`: `ub` and
`unsupported` are excluded, `exhausted` asks nothing of the owned memory (so only the assertion
beside the triple is kept), `trap` goes to the trap assertion `tp`. -/
def kindQE (κ : ε → ErrKind) (tp : SEAssn Blk Loc Cell Info ε σ E) :
    SEAssn Blk Loc Cell Info ε σ E := fun e s hi => match κ e with
  | .ub | .unsupported => fun _ => False
  | .exhausted => fun _ => True
  | .trap => tp e s hi

/-- An error of kind `exhausted` meets `kindQE` with any owned memory. -/
theorem kindQE_exhausted {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E} {e : ε}
    (he : κ e = .exhausted) (s : σ) (h : List E) (r : Res Blk Loc Cell Info) :
    kindQE κ tp e s h r := by
  simp only [kindQE, he]

/-- **`kindQE` meets the failures a request admits**: when the injection keeps the memory's
kinds (`hκ`), every failure that `fails` admits has an allowed kind (`hub`: `trap` or
`exhausted`), and every trap failure meets the trap assertion `tp` under `Φ` and `pre` (`htrap`),
the request rule's error hypothesis holds; so a misclassifying `ι` cannot turn memory `ub` (or
`unsupported`) into an error that `kindQE` accepts. -/
theorem memOp_kindQE {ι : Err → ε} {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E}
    {fails : Err → Prop} {Φ : Assn σ E} {pre : MProp Blk Loc Cell Info}
    (hκ : ∀ e, κ (ι e) = kind (μ := μ) e) (hub : ∀ e, fails e → (kind (μ := μ) e).allowed = true)
    (htrap : ∀ e, fails e → kind (μ := μ) e = .trap →
      ∀ orc s hi r, Φ orc s hi → pre r → tp (ι e) s hi r) :
    ∀ e, fails e → ∀ orc s hi r, Φ orc s hi → pre r → kindQE κ tp (ι e) s hi r := by
  intro e hf orc s hi r hΦ hp
  have hk := hκ e
  cases hke : kind (μ := μ) e with
  | ub => have := hub e hf; rw [hke] at this; cases this
  | unsupported => have := hub e hf; rw [hke] at this; cases this
  | exhausted => rw [hke] at hk; simp only [kindQE, hk]
  | trap => rw [hke] at hk; simp only [kindQE, hk]; exact htrap e hf hke orc s hi r hΦ hp

/-- **The request rule under `kindQE`**, with the kind-preservation hypothesis `hκ`. -/
theorem LTriple.memOpK [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {β : Type}
    {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (hloc : LocalG μ o G pre post G' fails) (Φ : Assn σ E) (Ψ : β → Assn σ E)
    (hG : ∀ orc s hi, Φ orc s hi → G (glob (L.get s)))
    (hΨ : ∀ v orc s hi m', Φ orc s hi → G' v (glob (L.get s)) (glob m') → Ψ v orc (L.set m' s) hi)
    (hκ : ∀ e, κ (ι e) = kind (μ := μ) e) (hub : ∀ e, fails e → (kind (μ := μ) e).allowed = true)
    (htrap : ∀ e, fails e → kind (μ := μ) e = .trap →
      ∀ orc s hi r, Φ orc s hi → pre r → tp (ι e) s hi r) :
    LTriple L (Memory.memOp L ι o : SemM ε σ E β) (fun orc s hi r => Φ orc s hi ∧ pre r)
      (fun v orc s hi r => Ψ v orc s hi ∧ post v r) (kindQE κ tp) D :=
  LTriple.memOp hloc Φ Ψ hG hΨ (memOp_kindQE hκ hub htrap)

/-- **A triple with `kindQE` excludes `ub` and `unsupported`**: an error that ends a run has an
allowed kind (`trap` or `exhausted`). -/
theorem no_ub {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} {P : SAssn Blk Loc Cell Info σ E}
    {Q : α → SAssn Blk Loc Cell Info σ E} {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E}
    {D : DivPost E} (ht : LTriple L x P Q (kindQE κ tp) D) {o : Orc} {s s' : σ} {h l : List E}
    {e : ε} (hpre : Wf (L.get s) ∧ own (P o s h) (L.get s))
    (hrun : x.run o s = .ret l (.error e, s')) : (κ e).allowed = true := by
  have := ht.toTriple.le_wp o s h hpre
  rw [wp_eq, hrun] at this
  obtain ⟨-, b, -, -, hb⟩ := this
  cases hk : κ e <;> simp only [kindQE, hk] at hb <;> rfl

/-- **A memory error that ends a run has an allowed kind** (neither `ub` nor `unsupported`), when
the injection keeps kinds. -/
theorem no_ub_mem {L : Lens σ μ} {ι : Err → ε} {α : Type} {x : SemM ε σ E α}
    {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E} {κ : ε → ErrKind}
    {tp : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E} (ht : LTriple L x P Q (kindQE κ tp) D)
    (hκ : ∀ e, κ (ι e) = kind (μ := μ) e) {o : Orc} {s s' : σ} {h l : List E} {e : Err}
    (hpre : Wf (L.get s) ∧ own (P o s h) (L.get s))
    (hrun : x.run o s = .ret l (.error (ι e), s')) : (kind (μ := μ) e).allowed = true := by
  rw [← hκ e]; exact no_ub ht hpre hrun

/-- **A local triple at the identity lens gives the bare one**, whose outcome postcondition is any
consequence of the error assertion. -/
theorem LTriple.toLTripleBare {α : Type} {x : SemM Err μ E α} {Φ : Γ → Prop}
    {P : MProp Blk Loc Cell Info} {Ψ : α → Γ → Prop} {Q : α → MProp Blk Loc Cell Info}
    {QE : SEAssn Blk Loc Cell Info Err μ E} {EU : Err → μ → List E → Prop} {D : DivPost E}
    (h : LTriple (Lens.self μ) x (fun _ m _ r => Φ (glob m) ∧ P r)
      (fun v _ m _ r => Ψ v (glob m) ∧ Q v r) QE D)
    (hE : ∀ e m hi r, QE e m hi r → EU e m hi) : LTripleBare x Φ P Ψ Q (EU, D) := by
  intro R
  refine ⟨fun o m hi ⟨hwf, hΦ, b, c, hj, r₁, r₂, hr, hR, hP⟩ => ?_⟩
  exact wp_mono (fun v _ _ _ ⟨hw, b, c, hj, r₁, r₂, hr, hR, hΨ, hQ⟩ =>
      ⟨hw, hΨ, b, c, hj, r₁, r₂, hr, hR, hQ⟩)
    (fun e m hi ⟨_, _, _, _, _, r₂, _, _, hq⟩ => hE e m hi r₂ hq)
    ((h R).le_wp o m hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦ, hP⟩)

end FVM.Memory
