import LLVM2Lean.IR.Own.CallOfBody
import FVM.Core.Memory.ProgPartial
import FVM.Core.Choice.Partial
import FVM.Core.Memory.ProgTotal
import FVM.Core.Trace.Step

/-!
# Recursive functions and partial correctness over owned memory

The call-level rules for a function that calls itself (or functions that call each other), as
local triples through the lens `stL`, so that a recursive function's contract is proved once by a
rule rather than by an induction written by hand, and the forms a proof of partial correctness
takes. The rules are walker-independent: the body is proved by whatever proves a body
(`llvm_lvcgen` per block, or `llvm_bwalk` in body mode), the recursive calls through the contract
the rule assumes.

The contracts are indexed by a **logical call** `a : A` (the arguments and any ghost: the call
site's types, the elements an array holds, the caller's state), mapped to the call it makes by
`tgt : A → CallTarget`. Calls of several functions of one module are one family: mutual recursion
is a logical call type that covers them all.

* **Total correctness**, by a well-founded measure (`LTriple.rec_total_wf`,
  `FVM/Core/Memory/ProgTotal.lean`, at `Module.call`):
  `ltripleL_call_rec_total_wf` (a measure `meas a` into a type with a well-founded relation, the
  decrease a pure conjunct of the assumed call's precondition), `ltripleL_call_rec_total` at
  `Nat`, and `ltripleL_call_rec_total_wf'` (a ghost index in the precondition: a measure that
  reads the state, such as a list held in memory). Any divergence postcondition, `total` included.
  None of them unfolds the call: each is the case `Module.call cfg m` of a rule at any meaning of
  calls `call : CallTarget → M Ret` (`ltripleL_rec_total_wf`, `ltripleL_rec_total_wf'`,
  `ltripleL_rec_keep_wf`), which a harness whose semantics differs from `IR.sem` outside defined
  functions' frames uses at its own call.
* **Partial correctness**, by fixpoint induction on `callBig` (`callBig_induct_le`, the Core's
  `LTriple.rec_ghost`): `ltripleL_call_rec` (a divergence postcondition admissible after every
  history the precondition allows) and `ltripleL_call_rec_partial` (at `DivPost.partial`). The body
  runs at an approximant `X` of the meaning of calls (`ltripleL_init_of_body`,
  `IR/Own/CallOfBody.lean`), the body's calls going through `X`. The approximant is below
  `Module.call` (`X ⊑ Module.call cfg m`, a hypothesis of the body), so a callee outside the family
  keeps the contract it has at `Module.call` there, at `DivPost.partial`
  (`LTriple.of_le_partial`, `ltripleL_call_le`): a recursive function that also calls a function
  proved apart uses that function's contract as it is.
* **Call-site shaped families** (`CallSpec`: from a pinned caller state `s₀`, a fact `Pre` on it,
  owned `F`; the result's fact `B`, the caller relation `R s₀`, owned `F'`; no error): the shape
  `ltripleL_call_keep` (`IR/Own/CallBody.lean`) takes at a call site.
  `ltripleL_call_rec_keep_wf` (total) gives the body the contract of every call below the current
  one with the decrease as a conjunct of the call's fact (`rel (meas a') (meas a) ∧ Pre a' s`),
  so that the recursive call's specification is `ltripleL_call_keep` of it, the decrease a VC at
  the call site; `ltripleL_call_rec_keep` (partial) gives it the contract of every call at the
  approximant, and a callee outside the family its own contract there (`callSpec_le`).

The partial forms of a function body (`LTriple.runBM_partial_of`, blocks at `BlockTripleP`, whose
postcondition `blockPostP` the walk unfolds, `Config.make`) are the Core's
(`FVM/Core/Memory/ProgPartial.lean`).
-/

open Lean.Order Std.WP

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel MemInst MProp


section
variable {w : Who}

/-! ## Total correctness -/

/-- **Recursive functions at any meaning of calls, total correctness, by a well-founded measure**
(`LTriple.rec_total_wf`): a family of contracts on the logical calls `a` (the call `call (tgt a)`)
holds when each call meets its contract assuming the contract of every call `a'` whose measure is
below `meas a` in `rel`, the decrease a pure conjunct of its precondition. Nothing here unfolds
`call`: it is `Module.call cfg m` (`ltripleL_call_rec_total_wf`) or any other meaning of calls,
such as a harness's semantics that agrees with `IR.sem` on defined functions. Any divergence
postcondition. -/
theorem ltripleL_rec_total_wf {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (call : CallTarget → M Ret) (tgt : A → CallTarget) (meas : A → W)
    (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a, (∀ a', LTriple stL (call (tgt a'))
        (fun o s hi r => rel (meas a') (meas a) ∧ P a' o s hi r) (Q a') QE D) →
      LTriple stL (call (tgt a)) (P a) (Q a) QE D) :
    ∀ a, LTriple stL (call (tgt a)) (P a) (Q a) QE D :=
  LTriple.rec_total_wf (f := fun a => call (tgt a)) (F := fun g a => g a) hwf (fun _ => rfl) P Q
    meas hbody

/-- **Recursive functions at any meaning of calls, total correctness, by a ghost index**
(`LTriple.rec_total_ghostMeasure_wf`): the precondition `P a n` indexed by `n : W`, which it may
tie to the state; each call meets its contract at `n` assuming the contract of every call at an
index below `n`. Any divergence postcondition. -/
theorem ltripleL_rec_total_wf' {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (call : CallTarget → M Ret) (tgt : A → CallTarget)
    (P : A → W → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a n, (∀ a', LTriple stL (call (tgt a'))
        (fun o s hi r => ∃ n', rel n' n ∧ P a' n' o s hi r) (Q a') QE D) →
      LTriple stL (call (tgt a)) (P a n) (Q a) QE D) :
    ∀ a n, LTriple stL (call (tgt a)) (P a n) (Q a) QE D :=
  LTriple.rec_total_ghostMeasure_wf (f := fun a => call (tgt a)) (F := fun g a => g a) hwf
    (fun _ => rfl) P Q hbody

/-- **Recursive functions, total correctness, by a well-founded measure** (`ltripleL_rec_total_wf`
at `Module.call`). Any divergence postcondition. -/
theorem ltripleL_call_rec_total_wf {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (cfg : SemCfg) (m : Module) (tgt : A → CallTarget) (meas : A → W)
    (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a, (∀ a', LTriple stL (Module.call cfg m (tgt a'))
        (fun o s hi r => rel (meas a') (meas a) ∧ P a' o s hi r) (Q a') QE D) →
      LTriple stL (Module.call cfg m (tgt a)) (P a) (Q a) QE D) :
    ∀ a, LTriple stL (Module.call cfg m (tgt a)) (P a) (Q a) QE D :=
  ltripleL_rec_total_wf hwf (Module.call cfg m) tgt meas P Q hbody

/-- **Recursive functions, total correctness, by a `Nat` measure** (`ltripleL_call_rec_total_wf`
at `Nat`'s order). -/
theorem ltripleL_call_rec_total {A : Type} (cfg : SemCfg) (m : Module) (tgt : A → CallTarget)
    (meas : A → Nat) (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a, (∀ a', LTriple stL (Module.call cfg m (tgt a'))
        (fun o s hi r => meas a' < meas a ∧ P a' o s hi r) (Q a') QE D) →
      LTriple stL (Module.call cfg m (tgt a)) (P a) (Q a) QE D) :
    ∀ a, LTriple stL (Module.call cfg m (tgt a)) (P a) (Q a) QE D :=
  ltripleL_rec_total_wf Nat.lt_wfRel.wf (Module.call cfg m) tgt meas P Q hbody

/-- **Recursive functions, total correctness, by a ghost index** (`ltripleL_rec_total_wf'` at
`Module.call`): the precondition `P a n` indexed by `n : W`, which it may tie to the state (a
length held in memory, a counter in a global). Any divergence postcondition. -/
theorem ltripleL_call_rec_total_wf' {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (cfg : SemCfg) (m : Module) (tgt : A → CallTarget)
    (P : A → W → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a n, (∀ a', LTriple stL (Module.call cfg m (tgt a'))
        (fun o s hi r => ∃ n', rel n' n ∧ P a' n' o s hi r) (Q a') QE D) →
      LTriple stL (Module.call cfg m (tgt a)) (P a n) (Q a) QE D) :
    ∀ a n, LTriple stL (Module.call cfg m (tgt a)) (P a n) (Q a) QE D :=
  ltripleL_rec_total_wf' hwf (Module.call cfg m) tgt P Q hbody

/-! ## Partial correctness -/

/-- **A call through an approximant below `Module.call`** meets the call's partial-correctness
triple (`LTriple.of_le_partial`): a callee outside the family a recursion rule proves keeps, at
the approximant, the contract it has. -/
theorem ltripleL_call_le {cfg : SemCfg} {m : Module} {X : CallTarget → M Ret}
    (hX : X ⊑ Module.call cfg m) (c : CallTarget)
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    (h : LTriple stL (Module.call cfg m c) P Q QE DivPost.partial) :
    LTriple stL (X c) P Q QE DivPost.partial :=
  LTriple.of_le_partial (hX c) h

/-- **Recursive functions, by fixpoint induction** (`callBig_induct_le`, the motive
`LTriple.admissible_family`): a family of contracts on the logical calls `a` holds of
`Module.call` when, at every approximant `X` of the meaning of calls below `Module.call` that meets
them, every activation (its frame set up by `init`, run by the big step with the calls inside
through `X`) meets them. A call outside the family goes through `X` with its own contract
(`ltripleL_call_le`). The divergence postcondition must be admissible after every history the
precondition allows (`DivPost.partial`: `ltripleL_call_rec_partial`; trace safety with a safe
history in the precondition). -/
theorem ltripleL_call_rec {A : Type} (cfg : SemCfg) (m : Module) (tgt : A → CallTarget)
    (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hD : ∀ a o s hi r, P a o s hi r → admissible (fun t => D (Str.prepend hi t)))
    (hbody : ∀ X : CallTarget → M Ret, X ⊑ Module.call cfg m →
      (∀ a, LTriple stL (X (tgt a)) (P a) (Q a) QE D) →
      ∀ a, LTriple stL ((sem cfg m).init (tgt a) >>= iter (bigStep (sem cfg m) X))
        (P a) (Q a) QE D) :
    ∀ a, LTriple stL (Module.call cfg m (tgt a)) (P a) (Q a) QE D :=
  callBig_induct_le (sem cfg m) (fun X => ∀ a, LTriple stL (X (tgt a)) (P a) (Q a) QE D)
    (LTriple.admissible_family tgt P Q hD) hbody

/-- **Recursive functions, partial correctness** (`ltripleL_call_rec` at `DivPost.partial`). -/
theorem ltripleL_call_rec_partial {A : Type} (cfg : SemCfg) (m : Module) (tgt : A → CallTarget)
    (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    (hbody : ∀ X : CallTarget → M Ret, X ⊑ Module.call cfg m →
      (∀ a, LTriple stL (X (tgt a)) (P a) (Q a) QE DivPost.partial) →
      ∀ a, LTriple stL ((sem cfg m).init (tgt a) >>= iter (bigStep (sem cfg m) X))
        (P a) (Q a) QE DivPost.partial) :
    ∀ a, LTriple stL (Module.call cfg m (tgt a)) (P a) (Q a) QE DivPost.partial :=
  ltripleL_call_rec cfg m tgt P Q (fun _ _ _ hi _ _ => divOK_partial hi) hbody

/-! ## Call-site shaped families -/

/-- **A call contract relative to the caller's state**, the shape `ltripleL_call_keep` takes at a
call site: from every caller state `s₀` meeting `Pre`, owning `F`, the run returns a value `v`
with `B v`, its final state related to `s₀` by `R`, owning `F' v`; no error; divergence `D`. -/
abbrev CallSpec {α : Type} (x : M α) (Pre : St → Prop) (B : α → Prop) (R : St → St → Prop)
    (F : LProp) (F' : α → LProp) (D : DivPost Event) : Prop :=
  ∀ s₀, LTriple stL x (fun _ s _ r => (s = s₀ ∧ Pre s) ∧ F r)
    (fun v _ s _ r => (B v ∧ R s₀ s) ∧ F' v r) (fun _ _ _ _ => False) D

/-- **Recursive functions at any meaning of calls with call-site shaped contracts, total
correctness, by a well-founded measure**: each logical call's `CallSpec` holds when it does
assuming the `CallSpec` of every call `a'` with the decrease `rel (meas a') (meas a)` as a conjunct
of the call's fact, which a call site proves next to the callee's fact (`ltripleL_call_keep` with
`A := fun s => rel … ∧ Pre a' s`). Nothing here unfolds `call` (`ltripleL_call_rec_keep_wf` at
`Module.call`). Any divergence postcondition. -/
theorem ltripleL_rec_keep_wf {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (call : CallTarget → M Ret) (tgt : A → CallTarget) (meas : A → W) (Pre : A → St → Prop)
    (B : A → Ret → Prop) (R : A → St → St → Prop) (F : A → LProp) (F' : A → Ret → LProp)
    {D : DivPost Event}
    (hbody : ∀ a, (∀ a', CallSpec (call (tgt a'))
        (fun s => rel (meas a') (meas a) ∧ Pre a' s) (B a') (R a') (F a') (F' a') D) →
      CallSpec (call (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D) :
    ∀ a, CallSpec (call (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D := by
  intro a
  induction a using (InvImage.wf meas hwf).induction with
  | _ a ih =>
  refine hbody a fun a' s₁ => ?_
  by_cases h : rel (meas a') (meas a)
  · exact (ih a' h s₁).pre fun _ _ _ _ ⟨⟨hs, _, hp⟩, hf⟩ => ⟨⟨hs, hp⟩, hf⟩
  · exact LTriple.of_false fun _ _ _ _ hp => h hp.1.2.1

/-- **Recursive functions with call-site shaped contracts, total correctness, by a well-founded
measure** (`ltripleL_rec_keep_wf` at `Module.call`). Any divergence postcondition. -/
theorem ltripleL_call_rec_keep_wf {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (cfg : SemCfg) (m : Module) (tgt : A → CallTarget) (meas : A → W) (Pre : A → St → Prop)
    (B : A → Ret → Prop) (R : A → St → St → Prop) (F : A → LProp) (F' : A → Ret → LProp)
    {D : DivPost Event}
    (hbody : ∀ a, (∀ a', CallSpec (Module.call cfg m (tgt a'))
        (fun s => rel (meas a') (meas a) ∧ Pre a' s) (B a') (R a') (F a') (F' a') D) →
      CallSpec (Module.call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D) :
    ∀ a, CallSpec (Module.call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D :=
  ltripleL_rec_keep_wf hwf (Module.call cfg m) tgt meas Pre B R F F' hbody

/-- **Recursive functions with call-site shaped contracts, total correctness, by a `Nat`
measure** (`ltripleL_call_rec_keep_wf` at `Nat`'s order). -/
theorem ltripleL_call_rec_keep_total {A : Type} (cfg : SemCfg) (m : Module)
    (tgt : A → CallTarget) (meas : A → Nat) (Pre : A → St → Prop) (B : A → Ret → Prop)
    (R : A → St → St → Prop) (F : A → LProp) (F' : A → Ret → LProp) {D : DivPost Event}
    (hbody : ∀ a, (∀ a', CallSpec (Module.call cfg m (tgt a'))
        (fun s => meas a' < meas a ∧ Pre a' s) (B a') (R a') (F a') (F' a') D) →
      CallSpec (Module.call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D) :
    ∀ a, CallSpec (Module.call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D :=
  ltripleL_call_rec_keep_wf Nat.lt_wfRel.wf cfg m tgt meas Pre B R F F' hbody

/-- **A callee's call-site shaped contract at an approximant below `Module.call`**
(`ltripleL_call_le` at every pinned caller state), at `DivPost.partial`. -/
theorem callSpec_le {cfg : SemCfg} {m : Module} {X : CallTarget → M Ret}
    (hX : X ⊑ Module.call cfg m) (c : CallTarget) {Pre : St → Prop} {B : Ret → Prop}
    {R : St → St → Prop} {F : LProp} {F' : Ret → LProp}
    (h : CallSpec (Module.call cfg m c) Pre B R F F' DivPost.partial) :
    CallSpec (X c) Pre B R F F' DivPost.partial :=
  fun s₀ => ltripleL_call_le hX c (h s₀)

/-- **Recursive functions with call-site shaped contracts, partial correctness**
(`ltripleL_call_rec_partial` over the logical call and the pinned caller state): each activation
meets its `CallSpec` at every approximant `X` below `Module.call` whose calls meet theirs; a callee
outside the family through `callSpec_le`. -/
theorem ltripleL_call_rec_keep {A : Type} (cfg : SemCfg) (m : Module) (tgt : A → CallTarget)
    (Pre : A → St → Prop) (B : A → Ret → Prop) (R : A → St → St → Prop) (F : A → LProp)
    (F' : A → Ret → LProp)
    (hbody : ∀ X : CallTarget → M Ret, X ⊑ Module.call cfg m →
      (∀ a, CallSpec (X (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) DivPost.partial) →
      ∀ a, CallSpec ((sem cfg m).init (tgt a) >>= iter (bigStep (sem cfg m) X))
        (Pre a) (B a) (R a) (F a) (F' a) DivPost.partial) :
    ∀ a, CallSpec (Module.call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a)
      DivPost.partial :=
  fun a s₀ => ltripleL_call_rec_partial cfg m (fun p : A × St => tgt p.1)
    (fun p _ s _ r => (s = p.2 ∧ Pre p.1 s) ∧ F p.1 r)
    (fun p v _ s _ r => (B p.1 v ∧ R p.1 p.2 s) ∧ F' p.1 v r)
    (fun X hle ih p => hbody X hle (fun a s₁ => ih (a, s₁)) p.1 p.2) (a, s₀)

end

end LLVM2Lean.IR.Own
