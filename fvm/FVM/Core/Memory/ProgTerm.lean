import FVM.Core.Memory.ProgTotal

/-!
# Error kinds for termination

Provisional: a tool that may change in a minor release, without a deprecated alias.

The error assertion by kind of `FVM.Core.Memory.Prog`, `kindQE`, lets a run end in an exhausted
resource, as a safety claim should. A termination claim counts exhaustion bad (docs: effects
layer, "Proving termination"): else a loop that allocates at every round terminates by running out
of room. This module gives the error assertion that a termination claim asks, its request rule,
and the theorem that turns a total local triple under it into termination (docs: memory layer,
"Error kinds in triples"):

* **the error assertion** `termQE κ tp`, for the language's error classifier `κ : ε → ErrKind`:
  `ub`, `unsupported` and `exhausted` to `False`, `trap` to the trap assertion `tp`. An error that
  meets it has a kind that a termination claim allows (`termQE_allowedTerm`, `trap`;
  `ErrKind.allowedTerm`), and at a trap it is `tp` (`termQE_trap`). It entails `kindQE κ tp`
  (`termQE_kindQE`), so a triple under it is one under `kindQE` too
  (`LTriple.kindQE_of_termQE`): a termination proof is a safety proof;
* **the request rule** `LTriple.memOpTerm`, from `memOp_termQE`: `memOp_kindQE`'s hypotheses with
  `hterm` (every failure that `fails` admits has the kind `trap`) in place of `hub`. A request that
  may exhaust a resource admits that failure, so the rule asks a request specification whose
  guard on the global part leaves room: `LocalG.narrow` derives one from the request's
  specification and the fact that under the stronger guard every failure is one that a second
  predicate admits (for room, no exhaustion);
* **no bad end** (`no_badTerm`): an error that ends a run of a triple under `termQE`, from a state
  that meets the triple's precondition, has the kind `trap`, as `no_ub` for `kindQE`; a memory
  error that ends it, injected by an injection that keeps kinds, has the memory's kind `trap`
  (`no_badTerm_mem`, as `no_ub_mem`);
* **termination** (`LTriple.terminatesTerm`): with primitives that never diverge, a total local
  triple of a call under `termQE`, whose precondition holds of the start state's memory at every
  oracle, makes the machine's run from the call terminate at every oracle, with every outcome whose
  kind is not `trap` bad: `ub`, `unsupported` and `exhausted`. It is `LTriple.terminates` with the
  error assertion's side condition discharged.

`lvcgen` proves a program under `termQE` as under any error assertion: its specifications are
generic in the error assertion, and a request's failures meet it by `memOp_termQE` (a request that
admits no failure meets every error assertion).

Toy instances (a trap, an allocation with and without room, two allocations in sequence, a load
of a cell that is not owned, a counted loop through `lvcgen` and its termination, an allocating
loop that no triple under `termQE` proves):
`FVM/Tests/Core/Memory/ProgTerm.lean`.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-! ## The error assertion -/

/-- **The error assertion by kind for termination**, for the language's error classifier
`κ : ε → ErrKind`: `ub`, `unsupported` and `exhausted` are excluded, `trap` goes to the trap
assertion `tp`. `kindQE` with `exhausted` excluded too. -/
def termQE (κ : ε → ErrKind) (tp : SEAssn Blk Loc Cell Info ε σ E) :
    SEAssn Blk Loc Cell Info ε σ E := fun e s hi => match κ e with
  | .ub | .unsupported | .exhausted => fun _ => False
  | .trap => tp e s hi

section ErrorAssertion

variable {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E} {e : ε} {s : σ} {h : List E}
  {r : Res Blk Loc Cell Info}

/-- An error that meets `termQE` has a kind that a termination claim allows: `trap`. -/
theorem termQE_allowedTerm (ht : termQE κ tp e s h r) : (κ e).allowedTerm = true := by
  cases hk : κ e <;> simp only [termQE, hk] at ht <;> rfl

/-- At an error of kind `trap`, `termQE` is the trap assertion. -/
theorem termQE_trap (he : κ e = .trap) : termQE κ tp e s h r ↔ tp e s h r := by
  simp only [termQE, he]

/-- **`termQE` entails `kindQE`**: what a termination claim allows, a triple by kind allows. -/
theorem termQE_kindQE (ht : termQE κ tp e s h r) : kindQE κ tp e s h r := by
  have hk := ErrKind.allowedTerm_iff.1 (termQE_allowedTerm ht)
  simp only [termQE, kindQE, hk] at ht ⊢
  exact ht

end ErrorAssertion

/-- **A triple under `termQE` is one under `kindQE`**: a termination proof is a safety proof. -/
theorem LTriple.kindQE_of_termQE {L : Lens σ μ} {α : Type} {x : SemM ε σ E α}
    {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E} {κ : ε → ErrKind}
    {tp : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E} (h : LTriple L x P Q (termQE κ tp) D) :
    LTriple L x P Q (kindQE κ tp) D :=
  h.conseq (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) fun _ _ _ _ h => termQE_kindQE h

/-! ## The request rule -/

/-- **A guard that rules failures out**: a request's `LocalG` under a stronger guard `G₂`, under
which every failure of the request is one that `fails₂` admits, admits only the failures that both
`fails` and `fails₂` admit. For a request that may exhaust a resource, `G₂` leaves room and
`fails₂` admits no exhaustion, so the request rule under `termQE` applies when the request's
other failures are traps. -/
theorem LocalG.narrow {β : Type} {o : Op β} {G G₂ : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails fails₂ : Err → Prop}
    (h : LocalG μ o G pre post G' fails) (hG : ∀ g, G₂ g → G g)
    (hf : ∀ m : μ, Wf m → G₂ (glob m) → ∀ e, run o m = .error e → fails₂ e) :
    LocalG μ o G₂ pre post G' (fun e => fails e ∧ fails₂ e) := by
  intro m b c hwf hG₂ hj hpre
  have h₁ := h m b c hwf (hG _ hG₂) hj hpre
  have h₂ := hf m hwf hG₂
  revert h₁ h₂
  cases run o m with
  | ok r => obtain ⟨v, m'⟩ := r; exact fun h₁ _ => h₁
  | error e => exact fun h₁ h₂ => ⟨h₁, h₂ e rfl⟩

/-- **`termQE` meets the failures a request admits**: when the injection keeps the memory's kinds
(`hκ`), every failure that `fails` admits has the kind `trap` (`hterm`), and every trap failure
meets the trap assertion `tp` under `Φ` and `pre` (`htrap`, as for `memOp_kindQE`), the request
rule's error hypothesis holds. -/
theorem memOp_termQE {ι : Err → ε} {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E}
    {fails : Err → Prop} {Φ : Assn σ E} {pre : MProp Blk Loc Cell Info}
    (hκ : ∀ e, κ (ι e) = kind (μ := μ) e)
    (hterm : ∀ e, fails e → (kind (μ := μ) e).allowedTerm = true)
    (htrap : ∀ e, fails e → kind (μ := μ) e = .trap →
      ∀ orc s hi r, Φ orc s hi → pre r → tp (ι e) s hi r) :
    ∀ e, fails e → ∀ orc s hi r, Φ orc s hi → pre r → termQE κ tp (ι e) s hi r := by
  intro e hf orc s hi r hΦ hp
  have hk : kind (μ := μ) e = .trap := ErrKind.allowedTerm_iff.1 (hterm e hf)
  rw [termQE_trap (by rw [hκ e, hk])]
  exact htrap e hf hk orc s hi r hΦ hp

/-- **The request rule under `termQE`**, with the kind-preservation hypothesis `hκ`: `memOpK` with
every failure that the request admits a trap (`hterm`). -/
theorem LTriple.memOpTerm [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {β : Type}
    {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    {κ : ε → ErrKind} {tp : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (hloc : LocalG μ o G pre post G' fails) (Φ : Assn σ E) (Ψ : β → Assn σ E)
    (hG : ∀ orc s hi, Φ orc s hi → G (glob (L.get s)))
    (hΨ : ∀ v orc s hi m', Φ orc s hi → G' v (glob (L.get s)) (glob m') → Ψ v orc (L.set m' s) hi)
    (hκ : ∀ e, κ (ι e) = kind (μ := μ) e)
    (hterm : ∀ e, fails e → (kind (μ := μ) e).allowedTerm = true)
    (htrap : ∀ e, fails e → kind (μ := μ) e = .trap →
      ∀ orc s hi r, Φ orc s hi → pre r → tp (ι e) s hi r) :
    LTriple L (Memory.memOp L ι o : SemM ε σ E β) (fun orc s hi r => Φ orc s hi ∧ pre r)
      (fun v orc s hi r => Ψ v orc s hi ∧ post v r) (termQE κ tp) D :=
  LTriple.memOp hloc Φ Ψ hG hΨ (memOp_termQE hκ hterm htrap)

/-! ## No bad end, and termination -/

/-- **A triple under `termQE` lets a run end only in a trap**: an error that ends a run has a kind
that a termination claim allows. -/
theorem no_badTerm {L : Lens σ μ} {α : Type} {x : SemM ε σ E α}
    {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E} {κ : ε → ErrKind}
    {tp : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E} (ht : LTriple L x P Q (termQE κ tp) D)
    {o : Orc} {s s' : σ} {h l : List E} {e : ε}
    (hpre : Wf (L.get s) ∧ own (P o s h) (L.get s))
    (hrun : x.run o s = .ret l (.error e, s')) : (κ e).allowedTerm = true := by
  have := ht.toTriple.le_wp o s h hpre
  rw [wp_eq, hrun] at this
  obtain ⟨-, b, -, -, hb⟩ := this
  exact termQE_allowedTerm hb

/-- **A memory error that ends a run of a triple under `termQE` is a trap**, when the injection
keeps kinds (`hκ`): `no_badTerm` at the memory's kind, as `no_ub_mem` for `kindQE`. -/
theorem no_badTerm_mem {L : Lens σ μ} {ι : Err → ε} {α : Type} {x : SemM ε σ E α}
    {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E} {κ : ε → ErrKind}
    {tp : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E} (ht : LTriple L x P Q (termQE κ tp) D)
    (hκ : ∀ e, κ (ι e) = kind (μ := μ) e) {o : Orc} {s s' : σ} {h l : List E} {e : Err}
    (hpre : Wf (L.get s) ∧ own (P o s h) (L.get s))
    (hrun : x.run o s = .ret l (.error (ι e), s')) : (kind (μ := μ) e).allowedTerm = true := by
  rw [← hκ e]; exact no_badTerm ht hpre hrun

section Terminates

variable {L : Lens σ μ} {C Fr R : Type} {F : FrameSem (SemM ε σ E) C Fr R} {bad : ε → Prop}

/-- **Termination from a total local triple of a call under `termQE`**: with primitives that never
diverge, a local triple of the big-step call under `termQE` at the divergence postcondition
`DivPost.total`, whose precondition holds of the start state at every oracle, makes the machine's
run from the call on the empty stack halt at every oracle, with no bad outcome, where `bad` picks
only outcomes whose kind a termination claim does not allow (`hbad`): `ub`, `unsupported` and
`exhausted`. At `bad e := (κ e).allowedTerm = false`, `hbad` is `fun _ => id`. -/
theorem LTriple.terminatesTerm (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ}
    {P : SAssn Blk Loc Cell Info σ E} {Q : R → SAssn Blk Loc Cell Info σ E} {κ : ε → ErrKind}
    {tp : SEAssn Blk Loc Cell Info ε σ E}
    (h : LTriple L (callBig F c) P Q (termQE κ tp) DivPost.total)
    (hP : ∀ o, Wf (L.get s₀) ∧ own (P o s₀ []) (L.get s₀))
    (hbad : ∀ e, bad e → (κ e).allowedTerm = false) :
    Terminates F bad (.call c [], s₀) :=
  LTriple.terminates hF h hP fun e _ _ ⟨_, hown⟩ hb =>
    Bool.false_ne_true ((hbad e hb).symm.trans (own_elim hown fun _ => termQE_allowedTerm))

end Terminates

end FVM.Memory
