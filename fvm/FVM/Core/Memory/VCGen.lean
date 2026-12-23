import Lean
import FVM.Core.Memory.SepTactic
import FVM.Core.Memory.Prog
import FVM.Core.Memory.ProgTotal
import FVM.Core.Memory.ProgPartial
import FVM.Core.Memory.Pres
import FVM.Core.Memory.Measure

/-!
# A symbolic executor for local triples

Part of the memory layer's automation (docs: memory layer, "Automation"; memory layer,
"The symbolic executor"). A proof of a local triple `LTriple L x P Q QE D` for a program of
requests, sequences, conditionals and loops is the same walk every time: take the pure facts of the
precondition as hypotheses, unfold the program to the requests it makes, run each request through
its specification with the rest of the resources beside it, and close the end against the
postcondition. `lvcgen` does that walk; the separation tactics (`FVM/Core/Memory/SepTactic.lean`)
close the obligations it meets. A loop or a control-flow graph goes through a total rule of
`FVM.Core.Memory.ProgTotal`, with the invariant and the measure that the proof gives, or with an
invariant indexed by a ghost; a recursive function is proved by `LTriple.rec_total` (or
`LTriple.rec_total_ghost_wf`) by hand, the contract of its smaller calls given to `lvcgen` as a
specification. The partial rules of `FVM.Core.Memory.Prog` (`LTriple.iter_inv`,
`LTriple.runBM`, `LTriple.rec`) are applied by hand.

**The rules**, on the goal `LTriple L x P Q QE D`:

* *the precondition*: normalised (`sep_norm`, the given definitions unfolded); `False` closes the
  goal (`LTriple.of_false`), an existential is opened (`LTriple.exists`), a disjunction splits
  (`vc_or`), and the conjuncts that depend on neither the state nor the resource become hypotheses
  and leave the precondition (`vc_hyp_rest`, so that a step that keeps the precondition does not
  give them again), taken apart and substituted (`sep_elim`, through `elimCore`'s `substEqsSafe`): a
  loaded value `v = x` is substituted into the rest of the program, which removes the case split on
  it. Each hypothesis is taken apart once, at the first elimination after it appears, and the
  entailments skip it too (`elimStep`, the option `lvcgen.elimNew`, on by default): taking the
  whole context apart at every step costs a walk that has gathered many hypotheses at every step;
* *the program*: `pure a >>= f` steps to `f a` (`vc_pure_bind`), and `(x >>= g) >>= f` to
  `x >>= fun a => g a >>= f` (`vc_bind_assoc`); a `let` or `have` at the head (a `do` block's join
  point) is substituted; a program run out of an exception layer (`ExceptT.run`) is rewritten to
  the program underneath (`runRules`); `if` and `match` split, inside a bind too (`vc_ite`,
  `vc_dite`, `vc_bind_ite`, `vc_bind_dite`), and a branch whose new hypothesis normalises to
  `False` is closed (`simpSplit`); `throw e` ends the program, and the precondition must give the
  error assertion at `e` (`vc_throw`, and `vc_throw_bind`, the rest of the program never run); a
  program with a specification in the `@[lspec]` table (keyed on the program's head constant: a
  request, or a call of a specified function) runs through it (`vc_spec`, `vc_spec_bind`): the
  precondition must give the specification's (an assertion left open in it takes the rest;
  otherwise the specification is skipped), its hypotheses are proved from the context, and the rest
  of the program runs from its postcondition; `pure a` ends the program (`LTriple.ret`): the
  precondition must give the postcondition at `a`; any other head constant is unfolded one step;
* *the facts on the state across a step that keeps it*: the assertion beside a specification is a
  resource, so it holds no fact on the state (a conjunct `G s` of the precondition). When an
  `@[lkeeps]` lemma proves that the step keeps the state (`Fixes id x`,
  `FVM/Core/Effects/Fixes.lean`; its hypotheses proved from the context, as a specification's), the
  precondition's conjuncts that read the state only (`stateFacts`) pass the step beside the
  specification's postcondition (`vc_spec_keep`, `vc_spec_bind_keep`, from `LTriple.keepFact`): a
  specification states what it owns, and nothing on the rest of the state.

Each entailment goes to `sep_entail` with the definitions and lemmas given to `lvcgen`, and the
definitions tagged `@[lvcgen_unfold]` and a block's postcondition `blockPost` (or `blockPostWF`,
`blockPostG`, `blockPostP`) unfolded: a logic built on the local triple tags the assertion formers
its triples are stated with, so that every proof sees through them. A measure tagged
`@[lvcgen_measure]` (`FVM/Core/Memory/Measure.lean`) is rewritten by its equations in every walk, so
that a decrease at literal labels is arithmetic that the walk proves; it is irreducible elsewhere.
The normal form's simp context and the specification tables by head constant are built once per run
(`Config.make`). What `sep_entail` cannot prove at the end of the program, or in a specification's
hypotheses, is left to the caller, as are programs no rule applies to, and a pure leaf that `grind`
has not proved within its budget (`sep_entail.grindHeartbeats`). A specification whose precondition
`sep_entail` does not prove in full is not used: `lvcgen` tries the next one, then unfolds the
program one step (`trySpecs`), without a message. The assertion left open in a specification is a
metavariable fixed before the program's state is introduced: an atom left for it that mentions that
state (a resource read at the state, `S (L.get s)`) is unfolded one step, which drops the state when
the definition ignores it.

**The goals left** carry tags that a proof can address with `case`. An instance can tag the goals
left at the program's end by what the end is (`Config.endTag`, set on `Config.make`'s result as
`{ cfg with endTag }`): the entailment's leftovers keep that tag as their prefix. It can tag the
side conditions that a step's specification leaves (a hypothesis or a precondition the walk did not
prove) by the step (`Config.stepTag`), each goal's own tag after it. `uniqueTags` numbers the tags
met twice.

`@[lspec]` specifications take the assertion beside them as an argument (`F`) and are generic in
the error assertion and the divergence predicate (hypotheses on them are side conditions), so that
a program's `QE` and `D` pass through unchanged. A specification of the step's head constant whose
program has an argument with another constructor or literal than the step's (another command of one
step function) is skipped before it is unified with the step (`specMisses`; the option
`lvcgen.skipClashing`, on by default): the unifier would unfold both programs, comparing their
bodies bind by bind and retrying each failed comparison with the bind unfolded, a cost exponential
in the depth of the binds before the bodies differ.

**Besides the `@[lspec]` table**, in this order, for the head of a program:

* *specifications given to `lvcgen`*, `lvcgen … specs [h₁, …]`, before the table: a triple given
  as a term (a hypothesis, such as the assumed contract of the calls of smaller measure in a proof
  by `LTriple.rec_total`) is used like an `@[lspec]` for its program's head, a constant or a local.
  Its parameters that the program does not fix are fixed by the entailment of its precondition: the
  callee's ghost of a contract assumed by `LTriple.rec_total_ghost_wf`, found from the resources
  at the call. A substitution of the walk that reverts a hypothesis given here (an equation that
  eliminates a variable its type mentions) introduces it again under its name; the walk finds it
  again by that name, from the locals `Config.make` records (`Config.specNames`), so a language's
  own walk built by `Config.make` finds it too, and a local of that name of another shape is an
  error (`refreshSpec`);
* *loops*, total correctness, before the table: `iter step s` through `vc_iter_total_fr` and `runBM
  body j` through `vc_runBM_total_fr`. The invariant (a `LoopInv` on the loop states `.inl s` and
  the exits `.inr t`, whose exit part is the loop's postcondition) names only what the loop touches:
  the rest of the precondition is an assertion `F` beside the loop, fixed at the entry's entailment
  as the assertion left open in an `@[lspec]`, and carried through every round (`Inv ∗ F`) and past
  the exit. The invariant and the measure (`LoopMeasure`, `JumpMeasure`) come from `lvcgen …
  invariants [..]`, keyed by loop: an entry `step => (I, m)` serves every loop whose step (or body)
  unifies with `step`, wherever the walk meets it, so a loop after an `if`, met once per branch,
  needs one entry. Positional entries `I, m` are taken in pairs by the loops in the order the walk
  first meets them (depth first, the `then` branch before the `else` branch), a loop met again
  taking its pair again; keyed entries come first. A third component, `step => (I, m, hwf)`
  (positionally `(I, m, hwf)`), takes a measure into any type ordered by a well-founded relation,
  `hwf : WellFounded rel` (`Measure.lexNat_wf` for pairs of naturals in lexicographic order): the
  loop goes through `vc_iter_total_wf_fr` or `vc_runBM_total_wf_fr`, and its decrease is `rel (m s')
  (m s)` (`Measure.lexNat_rel_iff` makes a lexicographic one arithmetic). An entry `step => ghost I`
  (positionally `ghost I`) gives an invariant indexed by a ghost instead of a measure, `I x n`
  (`GhostLoopInv`, the logic layer's, at the loop states `.inl s` and the exits `.inr t`), whose
  index the invariant ties to whatever it reads, such as a counter kept in memory that no measure on
  the loop state or on jumps can read: the loop goes through `vc_iter_total_ghost_fr` or
  `vc_runBM_total_ghost_fr`, the entry's entailment chooses the first index (the precondition gives
  `∃ n, I (.inl s₀) n ∗ F`), and each back edge reaches the invariant at a smaller index (`∃ n', n'
  < n ∧ I (.inl s') n' ∗ F`); an exit gives `I (.inr t) n` at the round's index, and the loop's
  postcondition is `∃ n, I (.inr t) n ∗ F`. `step => ghost (I, hwf)` takes an index in a
  well-founded order (`vc_iter_total_ghost_wf_fr`, `vc_runBM_total_ghost_wf_fr`, the decrease `rel
  n' n`). The entailments fix the index by unification: as the argument of an atom they cancel
  (`cellPt l Perm.full n`), or as one side of an equation of the invariant (`∃ i, n = 10 - i ∧ …
  cellPt l Perm.full i`). An index under a function inside an atom (`cellPt l Perm.full (10 - n)`)
  is not found unless the cell holds a term of that form: at the loop's entry the walk then stops
  with the error that the rule's precondition is not entailed, and leaves no goal for the index. At
  a back edge the walk goes on: a pure solver may fix the index at a value that a fact of the
  context happens to fit (a bound `n' ≤ 10` of the invariant and the loop's guard `10 - n < 10` fix
  it at `(10 - n).succ`), and the walk leaves the atom's entailment and the decrease at that value,
  which can be false; when no fact fits, it leaves the existential as a goal. To have the walk find
  such an index, pin it by an equation of the invariant, as above, or let the cell hold the index
  itself. The step's triple is then walked like the rest of the program, and the decrease
  (`m s' < m s`, or the index's) is left with the side goals when `sep_entail` does not prove it. A
  loop with no invariant is an error, never unfolded;
* *plain triples* tagged `@[lspec_pres]` (`Std.WP.Triple`), after the table, when no local triple
  applies: for each of the head constant's whose program matches the step at reducible
  transparency (`presMatches`), in the table's order, four routes in this order (`tryPres`), the
  first that applies taken:
  1. *the `wp` of a smaller program*, `Triple x (wp y Q E) Q E` at every `Q` and `E` (the form of a
     language's per-step `@[spec]`s, stated as the program they run): `x` is replaced by `y`
     (`LTriple.ofWP`, `LTriple.ofWP_bind`), whose `pure`, `throw`, binds, `if`s and `match`es
     the walk takes apart, and whose requests go through their specifications; no `MemPres` is
     needed;
  2. *a deterministic step that keeps the state*, `Triple x (Q a) Q E` at every `Q` and `E`: the
     `wp` of `pure a` (`vc_det_wp`), so route 1 with `y := pure a`;
  3. *a guarded deterministic step*, `Triple x ((fun _ s _ => Rg s) ⊓ Q a) Q E` at every `Q` and
     `E`: the guard `Rg s` is entailed from the precondition and `x` replaced by `pure a`
     (`vc_guard_det`, `LTriple.ofWPGuard`, `LTriple.ofWPGuard_bind`); the precondition's facts
     on the state stay, as through an `@[lspec]` specification they do only with an `@[lkeeps]`
     lemma. When a specification
     given to `lvcgen` and stated for the same step (`specMatches`) failed there, a guard that the
     precondition does not give sends the walk to the next plain triple, and the walk reports that
     failure when no route is left;
  4. *the lift* (`vc_pres`, `vc_pres_bind`, `vc_pres_bind_sp`): the plain triple is applied at
     every owned part (`LTriple.ofPresR`), and the side goal `MemPres L x` goes to `mem_pres`
     (left to the caller when the walk does not close it). At the end of the program a
     plain triple of any shape is lifted: its precondition is taken at the program's
     postcondition, entailed, and what is left returned. Followed by more program, only a
     deterministic step applies, a plain triple whose precondition is its postcondition at one
     answer and one state (`Q a o s' h' r`); the rest runs from its strongest postcondition:
     `v = a ∧ P` when the step keeps the state and the history (`vc_pres_bind`; routes 2 and 3
     take such a triple first when it holds at every `E`, so this case serves one stated at a
     fixed error assertion or divergence predicate); otherwise the step runs from a ghost start
     `s₀`, `h₀` (`vc_pres_bind_sp`) and the rest from
     `L.get s' = L.get s₀ ∧ s' = … ∧ h' = … ∧ v = a ∧ P o s₀ h₀ r`, so that a request after it
     that reads the memory through the lens at the new state gets the old state's facts. Before
     more program, a plain triple of another shape (a branching precondition) does not apply,
     and the walk unfolds the definition.

**What the walk does not cover.** A loop or a graph without its invariant, and a recursive
function without its contract as a specification given to `lvcgen` (`LTriple.rec_total` by hand,
then `lvcgen specs [ih]`, or `LTriple.rec_total_ghost_wf` for contracts indexed by a ghost);
`MemPres` of `iter`, `runBM` or recursion, and of a `set` of a state read
by `get`, which `mem_pres` leaves to the caller (`MemPres.get_set`, `FVM/Core/Memory/Pres.lean`);
the state primitives `get`, `set`, `modify` in a smaller program that route 1 walks, which have no
rule (their plain triples, tagged `@[lspec_pres]`, would take the lift); a branching plain triple
before more program.

**Credits.** The walk is symbolic execution with separation logic: each program with a specification
(a request, or a call of a specified function) runs through it, and the assertion left open in the
specification receives the resources left over (Berdine, Calcagno and O'Hearn, 2005) (docs: credits,
"The memory layer").
-/

namespace FVM.Memory

open FVM.SemM MemModel MProp

/-! ## The rules -/

section Rules

open Lean.Order Std.WP

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}
  {L : Lens σ μ} {α β : Type} {x y : SemM ε σ E α} {P Ps P₁ P₂ : SAssn Blk Loc Cell Info σ E}
  {Q Qs : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- A fact the precondition gives becomes a hypothesis. -/
theorem vc_hyp {φ : Prop} (h : ∀ o s hi r, P o s hi r → φ) (k : φ → LTriple L x P Q QE D) :
    LTriple L x P Q QE D :=
  (LTriple.pure_pre (P := P) k).pre fun o s hi r hp => ⟨h o s hi r hp, hp⟩

/-- **A fact the precondition gives becomes a hypothesis and leaves it**: the walk carries on from
the rest `P'`, so a step that keeps the precondition (a `wp` specification, a guarded step) does not
extract the fact again. -/
theorem vc_hyp_rest {φ : Prop} {P' : SAssn Blk Loc Cell Info σ E}
    (h : ∀ o s hi r, P o s hi r → φ ∧ P' o s hi r) (k : φ → LTriple L x P' Q QE D) :
    LTriple L x P Q QE D :=
  (LTriple.pure_pre (P := P') k).pre h

/-- A disjunctive precondition, case by case. -/
theorem vc_or (h₁ : LTriple L x P₁ Q QE D) (h₂ : LTriple L x P₂ Q QE D) :
    LTriple L x (fun o s hi r => P₁ o s hi r ∨ P₂ o s hi r) Q QE D :=
  (LTriple.exists (A := Bool) (P := fun b => bif b then P₁ else P₂)
    fun b => by cases b <;> assumption).pre
    fun _ _ _ _ h => h.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)

/-- A program through its specification, at the end of the program. -/
theorem vc_spec (hx : LTriple L x Ps Qs QE D) (hP : ∀ o s hi r, P o s hi r → Ps o s hi r)
    (hQ : ∀ v o s hi r, Qs v o s hi r → Q v o s hi r) : LTriple L x P Q QE D :=
  hx.conseq hP hQ fun _ _ _ _ h => h

/-- A program through its specification, the rest of the program from its postcondition. -/
theorem vc_spec_bind {f : α → SemM ε σ E β} {Q' : β → SAssn Blk Loc Cell Info σ E}
    (hx : LTriple L x Ps Qs QE D) (hP : ∀ o s hi r, P o s hi r → Ps o s hi r)
    (hf : ∀ a, LTriple L (f a) (Qs a) Q' QE D) : LTriple L (x >>= f) P Q' QE D :=
  LTriple.bind (hx.pre hP) hf

/-- **A program through its specification, the facts on the state kept** (`LTriple.keepFact`):
the step keeps the state (`Fixes id x`), so the facts `Φ s` of the precondition hold after it,
beside the specification's postcondition. -/
theorem vc_spec_keep {Φ : σ → Prop} (hk : Fixes id x) (hx : LTriple L x Ps Qs QE D)
    (hP : ∀ o s hi r, P o s hi r → Ps o s hi r) (hΦ : ∀ o s hi r, P o s hi r → Φ s)
    (hQ : ∀ v o s hi r, Qs v o s hi r ∧ Φ s → Q v o s hi r) : LTriple L x P Q QE D :=
  (hx.keepFact hk Φ).conseq (fun o s hi r h => ⟨hP o s hi r h, hΦ o s hi r h⟩) hQ
    fun _ _ _ _ h => h

/-- `vc_spec_keep` followed by the rest of the program, which runs from the specification's
postcondition and the facts kept. -/
theorem vc_spec_bind_keep {Φ : σ → Prop} {f : α → SemM ε σ E β}
    {Q' : β → SAssn Blk Loc Cell Info σ E} (hk : Fixes id x) (hx : LTriple L x Ps Qs QE D)
    (hP : ∀ o s hi r, P o s hi r → Ps o s hi r) (hΦ : ∀ o s hi r, P o s hi r → Φ s)
    (hf : ∀ a, LTriple L (f a) (fun o s hi r => Qs a o s hi r ∧ Φ s) Q' QE D) :
    LTriple L (x >>= f) P Q' QE D :=
  LTriple.bind ((hx.keepFact hk Φ).pre fun o s hi r h => ⟨hP o s hi r h, hΦ o s hi r h⟩) hf

/-- A return followed by the rest of the program. -/
theorem vc_pure_bind {a : α} {f : α → SemM ε σ E β} {Q' : β → SAssn Blk Loc Cell Info σ E}
    (h : LTriple L (f a) P Q' QE D) : LTriple L (pure a >>= f) P Q' QE D :=
  LTriple.bind (Q := fun v o s hi r => v = a ∧ P o s hi r) (LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩)
    fun _ => LTriple.pure_pre fun e => e ▸ h

/-- **A bind on the left of a bind**, reassociated: the walk takes the first step of the inner
program first (a `wp`-style specification's program is often itself a `do` block). -/
theorem vc_bind_assoc {γ : Type} {g : α → SemM ε σ E γ} {f : γ → SemM ε σ E β}
    {Q' : β → SAssn Blk Loc Cell Info σ E}
    (h : LTriple L (x >>= fun a => g a >>= f) P Q' QE D) :
    LTriple L ((x >>= g) >>= f) P Q' QE D := by
  rwa [bind_assoc]

/-- A conditional, branch by branch. -/
theorem vc_ite {c : Prop} [Decidable c] (h₁ : c → LTriple L x P Q QE D)
    (h₂ : ¬c → LTriple L y P Q QE D) : LTriple L (if c then x else y) P Q QE D := by
  split <;> rename_i hc
  · exact h₁ hc
  · exact h₂ hc

/-- A dependent conditional, branch by branch. -/
theorem vc_dite {c : Prop} [Decidable c] {x : c → SemM ε σ E α} {y : ¬c → SemM ε σ E α}
    (h₁ : ∀ hc, LTriple L (x hc) P Q QE D) (h₂ : ∀ hc, LTriple L (y hc) P Q QE D) :
    LTriple L (if hc : c then x hc else y hc) P Q QE D := by
  split <;> rename_i hc
  · exact h₁ hc
  · exact h₂ hc

/-- A conditional followed by the rest of the program. -/
theorem vc_bind_ite {c : Prop} [Decidable c] {f : α → SemM ε σ E β}
    {Q' : β → SAssn Blk Loc Cell Info σ E} (h₁ : c → LTriple L (x >>= f) P Q' QE D)
    (h₂ : ¬c → LTriple L (y >>= f) P Q' QE D) :
    LTriple L ((if c then x else y) >>= f) P Q' QE D := by
  split <;> rename_i hc
  · exact h₁ hc
  · exact h₂ hc

/-- A dependent conditional followed by the rest of the program. -/
theorem vc_bind_dite {c : Prop} [Decidable c] {x : c → SemM ε σ E α} {y : ¬c → SemM ε σ E α}
    {f : α → SemM ε σ E β} {Q' : β → SAssn Blk Loc Cell Info σ E}
    (h₁ : ∀ hc, LTriple L (x hc >>= f) P Q' QE D) (h₂ : ∀ hc, LTriple L (y hc >>= f) P Q' QE D) :
    LTriple L ((if hc : c then x hc else y hc) >>= f) P Q' QE D := by
  split <;> rename_i hc
  · exact h₁ hc
  · exact h₂ hc

/-- **Raising an error**, at the end of the program: the precondition gives the error assertion. -/
theorem vc_throw {e : ε} (h : ∀ o s hi r, P o s hi r → QE e s hi r) :
    LTriple L (MonadExcept.throw e : SemM ε σ E α) P Q QE D :=
  LTriple.throw e h

/-- **Raising an error**, the rest of the program never run. -/
theorem vc_throw_bind {e : ε} {f : α → SemM ε σ E β} {Q' : β → SAssn Blk Loc Cell Info σ E}
    (h : ∀ o s hi r, P o s hi r → QE e s hi r) :
    LTriple L ((MonadExcept.throw e : SemM ε σ E α) >>= f) P Q' QE D :=
  LTriple.bind (Q := fun _ _ _ _ _ => False) (LTriple.throw e h)
    fun _ => LTriple.of_false fun _ _ _ _ h => h

/-- A plain triple from a stronger precondition. -/
theorem vc_triple_pre {pre pre' : Assn σ E} {post : α → Assn σ E} {EP : EPost ε σ E}
    (ht : Std.WP.Triple x pre' post EP) (hP : ∀ o s hi, pre o s hi → pre' o s hi) :
    Std.WP.Triple x pre post EP :=
  ⟨fun o s hi h => ht.le_wp o s hi (hP o s hi h)⟩

/-- **The lift, at the end of the program**: a step that leaves the memory alone, with a
plain triple at every owned part (`LTriple.ofPresR`). -/
theorem vc_pres (hpres : MemPres L x)
    (hx : ∀ r, Std.WP.Triple x (fun o s hi => P o s hi r) (fun v o s hi => Q v o s hi r)
      (fun e s hi => QE e s hi r, D)) : LTriple L x P Q QE D :=
  LTriple.ofPresR hpres hx

/-- **The lift, followed by the rest of the program**, which runs from the step's postcondition. -/
theorem vc_pres_bind {f : α → SemM ε σ E β} {Q' : β → SAssn Blk Loc Cell Info σ E}
    (hpres : MemPres L x)
    (hx : ∀ r, Std.WP.Triple x (fun o s hi => P o s hi r) (fun v o s hi => Qs v o s hi r)
      (fun e s hi => QE e s hi r, D))
    (hf : ∀ a, LTriple L (f a) (Qs a) Q' QE D) : LTriple L (x >>= f) P Q' QE D :=
  LTriple.bind (LTriple.ofPresR hpres hx) hf

/-- **A deterministic step that keeps the state is the `wp` of `pure`**: a plain triple
`Triple x (Q a) Q EP` at every postcondition (its precondition the postcondition at
one answer, at the state and history it starts from) is one whose precondition is
`wp (pure a) Q EP`, so `lvcgen` replaces `x` by `pure a` (`LTriple.ofWP`), with no `MemPres`. -/
theorem vc_det_wp {a : α} {Q' : α → Assn σ E} {EP : EPost ε σ E}
    (ht : Std.WP.Triple x (Q' a) Q' EP) :
    Std.WP.Triple x (wp (pure a : SemM ε σ E α) Q' EP) Q' EP := by
  obtain ⟨EU, D'⟩ := EP
  exact ⟨fun o s hi hw => ht.le_wp o s hi (by rw [SemM.wp_eq] at hw; simpa using hw)⟩

/-- **A guarded deterministic step that keeps the state is the `wp` of `pure` under its guard**:
a plain triple `Triple x ((fun _ s _ => Rg s) ⊓ Q a) Q EP` at every postcondition
(a side condition on the state, then the postcondition at one answer, at the state it starts
from). -/
theorem vc_guard_det {a : α} {Rg : σ → Prop} {Q' : α → Assn σ E} {EP : EPost ε σ E}
    (ht : Std.WP.Triple x ((fun _ s _ => Rg s) ⊓ Q' a) Q' EP) :
    Std.WP.Triple x ((fun _ s _ => Rg s) ⊓ wp (pure a : SemM ε σ E α) Q' EP) Q' EP := by
  obtain ⟨EU, D'⟩ := EP
  refine ⟨fun o s hi hw => ht.le_wp o s hi ?_⟩
  rw [FVM.meet_apply_3] at hw ⊢
  exact ⟨hw.1, by rw [SemM.wp_eq] at hw; simpa using hw.2⟩

/-- **A step through a guarded `wp` specification** (`Triple x (Rg ⊓ wp y Q E) Q E` at every
postcondition): where the precondition gives the guard on the state, a local triple of `y` is
one of `x`. The precondition's other facts stay as they are, so a step that keeps the state keeps
them all (unlike an `@[lspec]` specification, whose assertion beside it holds no fact on the
state). -/
theorem LTriple.ofWPGuard {x y : SemM ε σ E α} {Rg : σ → Prop}
    (hxy : ∀ (Q : α → Assn σ E) (EP : EPost ε σ E),
      Std.WP.Triple x ((fun _ s _ => Rg s) ⊓ wp y Q EP) Q EP)
    (hR : ∀ o s hi r, P o s hi r → Rg s) (h : LTriple L y P Q QE D) : LTriple L x P Q QE D :=
  fun R => ⟨fun o s hi hpre => (hxy _ _).le_wp o s hi (by
    rw [FVM.meet_apply_3]
    obtain ⟨_, _, _, _, _, r₂, _, _, hP⟩ := id hpre
    exact ⟨hR o s hi r₂ hP, (h R).le_wp o s hi hpre⟩)⟩

/-- `LTriple.ofWPGuard` followed by the rest of the program (`wp_bind_le`). -/
theorem LTriple.ofWPGuard_bind {x y : SemM ε σ E α} {f : α → SemM ε σ E β}
    {Q' : β → SAssn Blk Loc Cell Info σ E} {Rg : σ → Prop}
    (hxy : ∀ (Q : α → Assn σ E) (EP : EPost ε σ E),
      Std.WP.Triple x ((fun _ s _ => Rg s) ⊓ wp y Q EP) Q EP)
    (hR : ∀ o s hi r, P o s hi r → Rg s) (h : LTriple L (y >>= f) P Q' QE D) :
    LTriple L (x >>= f) P Q' QE D := by
  intro R
  refine ⟨fun o s hi hpre => ?_⟩
  have hy := wp_bind_le ((h R).le_wp o s hi hpre)
  refine WPMonad.bind_le_wp_bind (m := SemM ε σ E) x f _ _ o s hi
    ((hxy (fun a => wp (f a) _ _) _).le_wp o s hi ?_)
  rw [FVM.meet_apply_3]
  obtain ⟨_, _, _, _, _, r₂, _, _, hP⟩ := hpre
  exact ⟨hR o s hi r₂ hP, hy⟩

/-- **The lift followed by the rest of the program, the memory fact kept**: the step runs from a
ghost start, the state `s₀` and the history `h₀` (added to its precondition), and the rest also
knows that the memory at the step's end is `s₀`'s (`MemPres.triple_from`). `lvcgen` uses it after
a deterministic step that changes the state: its strongest postcondition is then stated at the
start (`s' = g s₀ ∧ … ∧ P o s₀ h₀ r`, no existential), so that the memory fact becomes
`L.get (g s₀) = L.get s₀`, and a request after the step that reads the memory through the lens
at the new state (`G (L.get s')`) gets it from the old one. -/
theorem vc_pres_bind_sp {f : α → SemM ε σ E β} {Q' : β → SAssn Blk Loc Cell Info σ E}
    {Qs : σ → List E → α → SAssn Blk Loc Cell Info σ E} (hpres : MemPres L x)
    (hx : ∀ s₀ h₀ r, Std.WP.Triple x (fun o s hi => s = s₀ ∧ hi = h₀ ∧ P o s hi r)
      (fun v o s hi => Qs s₀ h₀ v o s hi r) (fun e s hi => QE e s hi r, D))
    (hf : ∀ s₀ h₀ a, LTriple L (f a)
      (fun o s hi r => L.get s = L.get s₀ ∧ Qs s₀ h₀ a o s hi r) Q' QE D) :
    LTriple L (x >>= f) P Q' QE D :=
  (LTriple.exists (P := fun s₀ o s hi r => ∃ h₀, s = s₀ ∧ hi = h₀ ∧ P o s hi r) fun s₀ =>
    LTriple.exists (P := fun h₀ o s hi r => s = s₀ ∧ hi = h₀ ∧ P o s hi r) fun h₀ =>
      LTriple.bind (LTriple.ofPresR hpres fun r => hpres.triple_from (hx s₀ h₀ r))
        (hf s₀ h₀)).pre
    fun _ s hi _ h => ⟨s, hi, rfl, rfl, h⟩

/-- **A loop, total correctness, in `lvcgen`'s form** (`LTriple.iter_total`): one invariant on
the loop states `.inl s` and the exits `.inr t` (its exit part is the loop's postcondition), and a
measure that decreases along every back edge. `lvcgen` applies its form with an assertion beside
the invariant, `vc_iter_total_fr`. -/
theorem vc_iter_total {S T' : Type} (step : S → SemM ε σ E (S ⊕ T')) (s₀ : S)
    (Inv : LoopInv (S ⊕ T') (SAssn Blk Loc Cell Info σ E)) (m : LoopMeasure S)
    (hstep : ∀ s, LTriple L (step s) (Inv (.inl s))
      (fun r => match r with
        | .inl s' => fun o st hi res => m s' < m s ∧ Inv (.inl s') o st hi res
        | .inr t => Inv (.inr t)) QE D) :
    LTriple L (FVM.iter step s₀) (Inv (.inl s₀)) (fun t => Inv (.inr t)) QE D :=
  LTriple.iter_total (fun s => Inv (.inl s)) m (fun t => Inv (.inr t)) hstep s₀

/-- **A control-flow graph, total correctness, in `lvcgen`'s form** (`LTriple.runBM_total`):
one cut map on the jumps `.inl j` and the returns `.inr v` (its return part is the graph's
postcondition), and a measure that decreases along every jump. `lvcgen` applies its form with an
assertion beside the cut map, `vc_runBM_total_fr`. -/
theorem vc_runBM_total {Label Args T' : Type} (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (j : Label × Args) (I : LoopInv ((Label × Args) ⊕ T') (SAssn Blk Loc Cell Info σ E))
    (m : JumpMeasure Label Args)
    (hbody : ∀ j, LTriple L (body j).run (I (.inl j))
      (fun r => match r with
        | .error j' => fun o st hi res => m j' < m j ∧ I (.inl j') o st hi res
        | .ok v => I (.inr v)) QE D) :
    LTriple L (FVM.runBM body j) (I (.inl j)) (fun v => I (.inr v)) QE D :=
  LTriple.runBM_total (fun j => I (.inl j)) m (fun v => I (.inr v)) hbody j

/-- **A loop with an assertion beside it, total correctness: the loop rule `lvcgen` applies.**
`vc_iter_total` at the invariant `Inv x ∗ F`: `F` is what the precondition owns beyond the
invariant, carried through every round and past the exit. `lvcgen` fixes `F` at the entry's
entailment, as the assertion left open in an `@[lspec]` (nothing left gives `emp`), so an
invariant names only what the loop touches. The error assertion is the program's: a step that
raises proves it from `Inv ∗ F`. -/
theorem vc_iter_total_fr {S T' : Type} (step : S → SemM ε σ E (S ⊕ T')) (s₀ : S)
    (Inv : LoopInv (S ⊕ T') (SAssn Blk Loc Cell Info σ E)) (m : LoopMeasure S)
    (F : MProp Blk Loc Cell Info)
    (hstep : ∀ s, LTriple L (step s) (fun o st hi res => (Inv (.inl s) o st hi ∗ F) res)
      (fun r => match r with
        | .inl s' => fun o st hi res => m s' < m s ∧ (Inv (.inl s') o st hi ∗ F) res
        | .inr t => fun o st hi res => (Inv (.inr t) o st hi ∗ F) res) QE D) :
    LTriple L (FVM.iter step s₀) (fun o st hi res => (Inv (.inl s₀) o st hi ∗ F) res)
      (fun t o st hi res => (Inv (.inr t) o st hi ∗ F) res) QE D :=
  LTriple.iter_total (fun s o st hi res => (Inv (.inl s) o st hi ∗ F) res) m
    (fun t o st hi res => (Inv (.inr t) o st hi ∗ F) res)
    (fun s => (hstep s).post fun r _ _ _ _ h => by cases r <;> exact h) s₀

/-- **A control-flow graph with an assertion beside it, total correctness: the graph rule `lvcgen`
applies.** `vc_runBM_total` at the cut map `I x ∗ F`, the assertion `F` fixed at the entry's
entailment and carried through every block and past the return. -/
theorem vc_runBM_total_fr {Label Args T' : Type}
    (body : Label × Args → BM Label Args (SemM ε σ E) T') (j : Label × Args)
    (I : LoopInv ((Label × Args) ⊕ T') (SAssn Blk Loc Cell Info σ E))
    (m : JumpMeasure Label Args) (F : MProp Blk Loc Cell Info)
    (hbody : ∀ j, LTriple L (body j).run (fun o st hi res => (I (.inl j) o st hi ∗ F) res)
      (fun r => match r with
        | .error j' => fun o st hi res => m j' < m j ∧ (I (.inl j') o st hi ∗ F) res
        | .ok v => fun o st hi res => (I (.inr v) o st hi ∗ F) res) QE D) :
    LTriple L (FVM.runBM body j) (fun o st hi res => (I (.inl j) o st hi ∗ F) res)
      (fun v o st hi res => (I (.inr v) o st hi ∗ F) res) QE D :=
  LTriple.runBM_total (fun j o st hi res => (I (.inl j) o st hi ∗ F) res) m
    (fun v o st hi res => (I (.inr v) o st hi ∗ F) res)
    (fun j => (hbody j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A loop with an assertion beside it, total correctness, with a well-founded measure: the loop
rule `lvcgen` applies to an invariant with a third component.** `vc_iter_total_fr` with a measure
into a type with a well-founded relation `rel` (`LTriple.iter_total_wf`). -/
theorem vc_iter_total_wf_fr {S T' W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (step : S → SemM ε σ E (S ⊕ T')) (s₀ : S)
    (Inv : LoopInv (S ⊕ T') (SAssn Blk Loc Cell Info σ E)) (m : LoopMeasureWF S W)
    (F : MProp Blk Loc Cell Info)
    (hstep : ∀ s, LTriple L (step s) (fun o st hi res => (Inv (.inl s) o st hi ∗ F) res)
      (fun r => match r with
        | .inl s' => fun o st hi res => rel (m s') (m s) ∧ (Inv (.inl s') o st hi ∗ F) res
        | .inr t => fun o st hi res => (Inv (.inr t) o st hi ∗ F) res) QE D) :
    LTriple L (FVM.iter step s₀) (fun o st hi res => (Inv (.inl s₀) o st hi ∗ F) res)
      (fun t o st hi res => (Inv (.inr t) o st hi ∗ F) res) QE D :=
  LTriple.iter_total_wf hwf (fun s o st hi res => (Inv (.inl s) o st hi ∗ F) res) m
    (fun t o st hi res => (Inv (.inr t) o st hi ∗ F) res)
    (fun s => (hstep s).post fun r _ _ _ _ h => by cases r <;> exact h) s₀

/-- **A control-flow graph with an assertion beside it, total correctness, with a well-founded
measure.** `vc_runBM_total_fr` with a measure on jumps into a type with a well-founded relation
`rel` (`LTriple.runBM_total_wf`). -/
theorem vc_runBM_total_wf_fr {Label Args T' W : Type} {rel : W → W → Prop}
    (hwf : WellFounded rel) (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (j : Label × Args) (I : LoopInv ((Label × Args) ⊕ T') (SAssn Blk Loc Cell Info σ E))
    (m : JumpMeasureWF Label Args W) (F : MProp Blk Loc Cell Info)
    (hbody : ∀ j, LTriple L (body j).run (fun o st hi res => (I (.inl j) o st hi ∗ F) res)
      (fun r => match r with
        | .error j' => fun o st hi res => rel (m j') (m j) ∧ (I (.inl j') o st hi ∗ F) res
        | .ok v => fun o st hi res => (I (.inr v) o st hi ∗ F) res) QE D) :
    LTriple L (FVM.runBM body j) (fun o st hi res => (I (.inl j) o st hi ∗ F) res)
      (fun v o st hi res => (I (.inr v) o st hi ∗ F) res) QE D :=
  LTriple.runBM_total_wf hwf (fun j o st hi res => (I (.inl j) o st hi ∗ F) res) m
    (fun v o st hi res => (I (.inr v) o st hi ∗ F) res)
    (fun j => (hbody j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A loop with an assertion beside it, total correctness, with a well-founded ghost measure: the
loop rule `lvcgen` applies to an entry `ghost (I, hwf)`.** Provisional. The invariant `Inv x n` is
indexed by a ghost `n : W`, `W` a type with a well-founded relation `rel`; the loop starts at an
index that the precondition gives (the entry's entailment chooses it), every back edge reaches the
invariant at an index below the round's, and an exit gives `Inv (.inr t) n` at the round's index
(`LTriple.iter_total_ghost_wf`). `F` as in `vc_iter_total_fr`. -/
theorem vc_iter_total_ghost_wf_fr {S T' W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (step : S → SemM ε σ E (S ⊕ T')) (s₀ : S)
    (Inv : GhostLoopInv (S ⊕ T') W (SAssn Blk Loc Cell Info σ E)) (F : MProp Blk Loc Cell Info)
    (hstep : ∀ s n, LTriple L (step s) (fun o st hi res => (Inv (.inl s) n o st hi ∗ F) res)
      (fun r => match r with
        | .inl s' => fun o st hi res => ∃ n', rel n' n ∧ (Inv (.inl s') n' o st hi ∗ F) res
        | .inr t => fun o st hi res => (Inv (.inr t) n o st hi ∗ F) res) QE D) :
    LTriple L (FVM.iter step s₀) (fun o st hi res => ∃ n, (Inv (.inl s₀) n o st hi ∗ F) res)
      (fun t o st hi res => ∃ n, (Inv (.inr t) n o st hi ∗ F) res) QE D :=
  LTriple.exists fun n => LTriple.iter_total_ghost_wf hwf
    (fun s n o st hi res => (Inv (.inl s) n o st hi ∗ F) res)
    (fun t o st hi res => ∃ n, (Inv (.inr t) n o st hi ∗ F) res)
    (fun s n => (hstep s n).post fun r _ _ _ _ h => by
      cases r with
      | inl _ => exact h
      | inr _ => exact ⟨n, h⟩) s₀ n

/-- **A loop with an assertion beside it, total correctness, with a ghost measure: the loop rule
`lvcgen` applies to an entry `ghost I`.** Provisional. `vc_iter_total_ghost_wf_fr` at `Nat`'s order:
every back edge reaches the invariant at a smaller index. -/
theorem vc_iter_total_ghost_fr {S T' : Type} (step : S → SemM ε σ E (S ⊕ T')) (s₀ : S)
    (Inv : GhostLoopInv (S ⊕ T') Nat (SAssn Blk Loc Cell Info σ E)) (F : MProp Blk Loc Cell Info)
    (hstep : ∀ s n, LTriple L (step s) (fun o st hi res => (Inv (.inl s) n o st hi ∗ F) res)
      (fun r => match r with
        | .inl s' => fun o st hi res => ∃ n', n' < n ∧ (Inv (.inl s') n' o st hi ∗ F) res
        | .inr t => fun o st hi res => (Inv (.inr t) n o st hi ∗ F) res) QE D) :
    LTriple L (FVM.iter step s₀) (fun o st hi res => ∃ n, (Inv (.inl s₀) n o st hi ∗ F) res)
      (fun t o st hi res => ∃ n, (Inv (.inr t) n o st hi ∗ F) res) QE D :=
  vc_iter_total_ghost_wf_fr (rel := (· < ·)) Nat.lt_wfRel.wf step s₀ Inv F hstep

/-- **A control-flow graph with an assertion beside it, total correctness, with a well-founded
ghost measure: the graph rule `lvcgen` applies to an entry `ghost (I, hwf)`.** Provisional. The cut
map `I (.inl j) n` is indexed by a ghost `n : W`; the graph starts at an index that the precondition
gives (the entry's entailment chooses it), every jump reaches the cut map at an index below the
block's, and a return gives `I (.inr v) n` at the block's index (`LTriple.runBM_total_ghost_wf`). -/
theorem vc_runBM_total_ghost_wf_fr {Label Args T' W : Type} {rel : W → W → Prop}
    (hwf : WellFounded rel) (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (j : Label × Args) (I : GhostLoopInv ((Label × Args) ⊕ T') W (SAssn Blk Loc Cell Info σ E))
    (F : MProp Blk Loc Cell Info)
    (hbody : ∀ j n, LTriple L (body j).run (fun o st hi res => (I (.inl j) n o st hi ∗ F) res)
      (fun r => match r with
        | .error j' => fun o st hi res => ∃ n', rel n' n ∧ (I (.inl j') n' o st hi ∗ F) res
        | .ok v => fun o st hi res => (I (.inr v) n o st hi ∗ F) res) QE D) :
    LTriple L (FVM.runBM body j) (fun o st hi res => ∃ n, (I (.inl j) n o st hi ∗ F) res)
      (fun v o st hi res => ∃ n, (I (.inr v) n o st hi ∗ F) res) QE D :=
  LTriple.exists fun n => LTriple.runBM_total_ghost_wf hwf
    (fun j n o st hi res => (I (.inl j) n o st hi ∗ F) res)
    (fun v o st hi res => ∃ n, (I (.inr v) n o st hi ∗ F) res)
    (fun j n => (hbody j n).post fun r _ _ _ _ h => by
      cases r with
      | error _ => exact h
      | ok _ => exact ⟨n, h⟩) j n

/-- **A control-flow graph with an assertion beside it, total correctness, with a ghost measure:
the graph rule `lvcgen` applies to an entry `ghost I`.** Provisional. `vc_runBM_total_ghost_wf_fr`
at `Nat`'s order: every jump reaches the cut map at a smaller index. -/
theorem vc_runBM_total_ghost_fr {Label Args T' : Type}
    (body : Label × Args → BM Label Args (SemM ε σ E) T') (j : Label × Args)
    (I : GhostLoopInv ((Label × Args) ⊕ T') Nat (SAssn Blk Loc Cell Info σ E))
    (F : MProp Blk Loc Cell Info)
    (hbody : ∀ j n, LTriple L (body j).run (fun o st hi res => (I (.inl j) n o st hi ∗ F) res)
      (fun r => match r with
        | .error j' => fun o st hi res => ∃ n', n' < n ∧ (I (.inl j') n' o st hi ∗ F) res
        | .ok v => fun o st hi res => (I (.inr v) n o st hi ∗ F) res) QE D) :
    LTriple L (FVM.runBM body j) (fun o st hi res => ∃ n, (I (.inl j) n o st hi ∗ F) res)
      (fun v o st hi res => ∃ n, (I (.inr v) n o st hi ∗ F) res) QE D :=
  vc_runBM_total_ghost_wf_fr (rel := (· < ·)) Nat.lt_wfRel.wf body j I F hbody

/-- `ExceptT.run` through a conditional (a program in an exception layer, run by the walk). -/
theorem vc_run_ite {m : Type → Type} {ε' γ : Type} [Monad m] {c : Prop} [Decidable c]
    (x y : ExceptT ε' m γ) : (if c then x else y).run = if c then x.run else y.run := by
  split <;> rfl

/-- `ExceptT.run` through a dependent conditional. -/
theorem vc_run_dite {m : Type → Type} {ε' γ : Type} [Monad m] {c : Prop} [Decidable c]
    (x : c → ExceptT ε' m γ) (y : ¬c → ExceptT ε' m γ) :
    (if h : c then x h else y h).run = if h : c then (x h).run else (y h).run := by
  split <;> rfl

end Rules

/-! ## The executor -/

namespace VCGen

open Lean Meta Elab Tactic
open FVM.Memory.SepTactic

/-- `@[lspec]`: the specification of a program (a request, or a call), used by `lvcgen` for its
head constant. -/
register_label_attr lspec

/-- `@[lvcgen_unfold]`: a definition `lvcgen` unfolds in every entailment, as if given to it in
`lvcgen [d₁, …]` (an assertion former a logic states its triples with). -/
register_label_attr lvcgen_unfold

/-- `@[lspec_pres]`: a plain triple of a step, used by `lvcgen` when no local triple of the step's
head constant applies: as the `wp` of a smaller program (`LTriple.ofWP`), of `pure a`
(`vc_det_wp`), of `pure a` under a guard (`vc_guard_det`), or, for a step that leaves the memory
alone, lifted to a local triple at every owned part (`vc_pres`, `vc_pres_bind`, `vc_pres_bind_sp`),
in this order (`tryPres`). -/
register_label_attr lspec_pres

/-- `@[lkeeps]`: a step that keeps the state, `Fixes f x`, keyed on its program's head constant.
Through an `@[lspec]` specification of such a step, `lvcgen` carries the facts on the state of the
precondition (`vc_spec_keep`, `vc_spec_bind_keep`). The lemma is used at `f := id`: it is generic
in the projection `f`, or stated at `id` (one stated at another projection keeps less than the
whole state, and is not used). Its hypotheses are proved from the walk's context at the step, as a
specification's are (`entail`); where one is not proved the lemma is not used at that step, and
the facts on the state do not pass it. -/
register_label_attr lkeeps

/-- **What `lvcgen … invariants …` gives a loop**: its invariant and its measure and, for a measure
into another order than `Nat`'s, the proof that the order is well founded (`(I, m, hwf)`), which
selects the loop's well-founded rule (`loopRule?`); or an invariant indexed by a ghost, with no
measure (`ghost I`, `ghost (I, hwf)`), which selects the loop's ghost rule. -/
structure LoopSpec where
  /-- the invariant, a `LoopInv` on the loop states and the exits (a `GhostLoopInv` with `ghost`) -/
  inv : Syntax
  /-- the measure: into `Nat` (`LoopMeasure`, `JumpMeasure`), or into the order of `wf?`
  (`LoopMeasureWF`, `JumpMeasureWF`); missing with `ghost` -/
  measure : Syntax
  /-- `hwf : WellFounded rel`, for a measure (or a ghost index) into `rel`'s type -/
  wf? : Option Syntax := none
  /-- the invariant is indexed by a ghost, which stands for the measure -/
  ghost : Bool := false

/-- What `lvcgen` is given: definitions to unfold and lemmas, for the entailments; local
specifications; the loops' invariants and measures, keyed by loop or positional. Build it with
`Config.make`, then `{ cfg with … }` for the optional fields (`endTag`): the simp context and the
three specification tables have no default, so a structure literal must give them, and cannot
silently walk with empty tables. -/
structure Config where
  /-- the definitions unfolded in the entailments -/
  names : Array Name
  /-- the facts (proofs, such as local hypotheses) the normal form rewrites with, as `names`'s
  theorems -/
  facts : Array Expr := #[]
  /-- the lemmas for the cancellations and the pure side goals -/
  lemmas : Array FVM.Memory.SepTactic.Lemma
  /-- the normal form's simp context with `names` unfolded and `facts` (`normCtx`), built once
  per run by `Config.make`: every precondition, split and entailment of the walk normalises with
  it -/
  ctx : Simp.Context
  /-- the `@[lspec]` specifications by their program's head constant, indexed once per run by
  `Config.make` (`headIndex`) -/
  specIdx : Std.HashMap Name (Array Name)
  /-- the `@[lspec_pres]` specifications by their program's head constant (`Config.make`) -/
  presIdx : Std.HashMap Name (Array Name)
  /-- the `@[lkeeps]` lemmas by their program's head constant (`Config.make`) -/
  keepIdx : Std.HashMap Name (Array Name)
  /-- the local triples used as specifications, before the `@[lspec]` table, each elaborated once
  with its unassigned metavariables abstracted, and opened afresh at every use -/
  specs : Array AbstractMVarsResult := #[]
  /-- the locals the specifications given as terms mention (a hypothesis `ih`), each with its name
  and its type, by which a use finds them again after a substitution of the walk has reverted and
  introduced them anew (`refreshSpec`); filled by `Config.make`, in the context of the walk's
  goal -/
  specNames : Std.HashMap FVarId (Name × Expr) := {}
  /-- the invariants keyed by loop: the loop's step (or body), and what the loop is given -/
  keyed : Array (Syntax × LoopSpec) := #[]
  /-- the positional entries not given to a loop yet -/
  invs : IO.Ref (List LoopSpec)
  /-- the loops already given a positional entry, by step (or body): met again in another branch,
  a loop takes the same entry -/
  seen : IO.Ref (Array (Expr × LoopSpec))
  /-- a tag for the goals of the program's end, given the end (`pure a`, `throw e`): an instance
  names them after what the end is (a jump's target, a return), and its naming pass reads the tag
  through the entailment's leftovers, which append their own components; `none` keeps the rule's
  tag -/
  endTag : Expr → MetaM (Option Name) := fun _ => pure none
  /-- a tag for the goals a step's specification leaves (a hypothesis or a precondition the walk
  did not prove), given the step's program: an instance names them after the step (the
  command it runs); the goal's own tag follows it, and `none` keeps the goal's tag -/
  stepTag : Expr → MetaM (Option Name) := fun _ => pure none
  /-- the first specification given to `lvcgen` and stated for a step (`specMatches`) that failed
  to apply there, with the goal it was tried on and its error: reported when the guarded route of
  the same step is not taken either (`tryPres`) -/
  localFail : IO.Ref (Option (MVarId × MessageData))
  /-- the hypotheses the walk has taken apart (`lvcgen.elimNew`), which a step's elimination and the
  entailments skip (`elimStep`) -/
  elimDone : IO.Ref (Std.HashSet FVarId)

/-- The arguments of a local triple: the program, the precondition, the postcondition. -/
def tripleArgs? (ty : Expr) : Option (Expr × Expr × Expr) :=
  if ty.isAppOf ``LTriple && ty.getAppNumArgs ≥ 5 then
    let n := ty.getAppNumArgs
    some (ty.getArg! (n - 5), ty.getArg! (n - 4), ty.getArg! (n - 3))
  else none

/-- The goal's type with the program replaced. -/
def setProg (ty x : Expr) : Expr :=
  let n := ty.getAppNumArgs
  mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 5) x)

/-- The goal's type with the precondition replaced. -/
def setPre (ty P : Expr) : Expr :=
  let n := ty.getAppNumArgs
  mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 4) P)

/-- The head constant of a specification's program. -/
def specHead (n : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo n).type fun _ body => do
    let some (x, _, _) := tripleArgs? (← whnfR body) | return none
    return x.getAppFn.constName?

/-- The `@[lspec]` specifications of the head constant `c`. -/
def specsFor (c : Name) : MetaM (Array Name) := do
  (← labelled `lspec).filterM fun n => do return (← specHead n) == some c

/-- The head of the program of a local triple's type, under its binders. -/
def specHeadOfType (ty : Expr) : MetaM (Option Expr) := do
  let outer ← getLCtx
  forallTelescope ty fun _ body => do
    let some (x, _, _) := tripleArgs? (← whnfR body) | return none
    let h := x.getAppFn
    -- a head bound by the triple's own binders is not a head the goal can share
    if h.isFVar && !outer.contains h.fvarId! then return none
    return some h

/-- Two program heads are the same constant or the same local. -/
def sameHead (a b : Expr) : Bool :=
  match a.constName?, b.constName? with
  | some m, some n => m == n
  | _, _ => a.isFVar && a == b

/-- A type (under binders) that is a local triple: a premise the walk proves as a program. -/
def isTripleType (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun _ body => return (← whnfR body).isAppOf ``LTriple

/-- The two loop forms are the same loop: the same step (or body), syntactically or by
unification at a new depth (a loop met in another branch, whose locals may differ). -/
def sameLoop (a b : Expr) : MetaM Bool := do
  if a == b then return true
  try withNewMCtxDepth (isDefEq a b) catch _ => return false

/-- An invariant or a measure of a loop rule, filled from `lvcgen … invariants …`: a measure into
`Nat`, or into a well-founded order for the `_wf` rules; an invariant indexed by a ghost for the
ghost rules. -/
def isInvType (ty : Expr) : Bool :=
  match ty.getAppFn.constName? with
  | some n => n == ``FVM.LoopInv || n == ``FVM.LoopMeasure || n == ``FVM.JumpMeasure
      || n == ``FVM.LoopMeasureWF || n == ``FVM.JumpMeasureWF || n == ``FVM.GhostLoopInv
  | none => false

/-- The loop rules of the executor, by the loop's head constant: the forms with an assertion
beside the loop, so that an invariant names only what the loop touches; with `wf`, for a loop given
`(I, m, hwf)`, their forms with a measure into a well-founded order; with `ghost`, for a loop given
`ghost I` (`ghost (I, hwf)` with `wf`), their forms with an invariant indexed by a ghost. -/
def loopRule? (c : Name) (wf : Bool := false) (ghost : Bool := false) : Option Name :=
  if c == ``FVM.iter then
    some <| match ghost, wf with
      | false, false => ``vc_iter_total_fr
      | false, true => ``vc_iter_total_wf_fr
      | true, false => ``vc_iter_total_ghost_fr
      | true, true => ``vc_iter_total_ghost_wf_fr
  else if c == ``FVM.runBM then
    some <| match ghost, wf with
      | false, false => ``vc_runBM_total_fr
      | false, true => ``vc_runBM_total_wf_fr
      | true, false => ``vc_runBM_total_ghost_fr
      | true, true => ``vc_runBM_total_ghost_wf_fr
  else none

/-- The head constant of a plain triple's program. -/
def wholeHead (n : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo n).type fun _ body => do
    let body ← whnfR body
    unless body.isAppOf ``Std.WP.Triple && body.getAppNumArgs ≥ 5 do return none
    return (body.getArg! (body.getAppNumArgs - 5)).getAppFn.constName?

/-- The `@[lspec_pres]` plain triples of the head constant `c`. -/
def presFor (c : Name) : MetaM (Array Name) := do
  (← labelled `lspec_pres).filterM fun n => do return (← wholeHead n) == some c

/-- The head constant of an `@[lkeeps]` lemma's program (`Fixes f x`, `Fixes` irreducible). -/
def keepsHead (n : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo n).type fun _ body => do
    unless body.isAppOf ``FVM.Fixes && body.getAppNumArgs ≥ 2 do return none
    return body.appArg!.getAppFn.constName?

/-- **The specifications labelled `label`, by head constant** (`head`), in the label's order:
`specsFor` and `presFor` for every head at once, so that a run reads each specification's type
once instead of at every step. -/
def headIndex (label : Name) (head : Name → MetaM (Option Name)) :
    MetaM (Std.HashMap Name (Array Name)) := do
  let mut idx : Std.HashMap Name (Array Name) := {}
  for n in ← labelled label do
    if let some c ← head n then idx := idx.insert c ((idx.getD c #[]).push n)
  return idx

/-- **A run's configuration**: the definitions (with a block's postcondition `blockPost`,
`blockPostWF`, `blockPostG` or `blockPostP`, and the measures in scope, `measureNames`) and the
facts, the lemmas, the specifications given as terms and the invariants given, with the simp
context and the specification tables built once, and the locals the specifications mention
(`Config.specNames`), read in the current context: a walk, `lvcgen` or a language's own, calls it
in the context of the goal it walks. -/
def Config.make (names : Array Name) (lemmas : Array FVM.Memory.SepTactic.Lemma)
    (specs : Array AbstractMVarsResult) (keyed : Array (Syntax × LoopSpec))
    (pairs : List LoopSpec) (facts : Array Expr := #[]) : MetaM Config := do
  let names :=
    (names ++ (← measureNames)) ++ #[``blockPost, ``blockPostWF, ``blockPostG, ``blockPostP]
  -- the locals the specifications mention, to find them again after a substitution
  let lctx ← getLCtx
  let mut specNames : Std.HashMap FVarId (Name × Expr) := {}
  for a in specs do
    for f in (collectFVars {} a.expr).fvarIds do
      if let some d := lctx.find? f then specNames := specNames.insert f (d.userName, d.type)
  return {
    names, facts, lemmas, specs, keyed, specNames
    ctx := ← normCtx names facts
    specIdx := ← headIndex `lspec specHead
    presIdx := ← headIndex `lspec_pres wholeHead
    keepIdx := ← headIndex `lkeeps keepsHead
    invs := ← IO.mkRef pairs
    seen := ← IO.mkRef #[]
    localFail := ← IO.mkRef none
    elimDone := ← IO.mkRef {} }

/-- **Whether the program of the plain triple `n` matches the goal's step**, at
reducible transparency: a specification keyed on another literal argument (another constructor of
a command type) is skipped before `apply`, whose unifier would unfold both definitions to compare
their bodies (minutes on a large interpreter's step function). -/
def presMatches (g : MVarId) (n : Name) (bindPos : Bool) : MetaM Bool := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (x, _, _) := tripleArgs? ty | return false
  let x := x.headBeta
  let x₁ := if bindPos && x.isAppOfArity ``Bind.bind 6 then (x.getArg! 4).headBeta else x
  let s ← saveState
  let (_, _, body) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels n))
  let body ← whnfR body
  let r ← if body.isAppOf ``Std.WP.Triple && body.getAppNumArgs ≥ 5 then
      withReducible <| isDefEq x₁ (body.getArg! (body.getAppNumArgs - 5))
    else pure false
  s.restore
  return r

/-- The step of the goal `g`'s program: the program, or with `bindPos` the first step of a bind. -/
def stepOf? (g : MVarId) (bindPos : Bool) : MetaM (Option Expr) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (x, _, _) := tripleArgs? ty | return none
  let x := x.headBeta
  return some (if bindPos && x.isAppOfArity ``Bind.bind 6 then (x.getArg! 4).headBeta else x)

/-- Tags the goals `gs` that the specification of `g`'s step left with the step's tag
(`Config.stepTag`), each goal's own tag after it. -/
def tagStep (cfg : Config) (g : MVarId) (bindPos : Bool) (gs : List MVarId) : MetaM Unit := do
  if gs.isEmpty then return
  let some x ← stepOf? g bindPos | return
  let some t ← g.withContext (cfg.stepTag x) | return
  for sg in gs do
    unless ← sg.isAssigned do sg.setTag (t ++ (← sg.getTag).eraseMacroScopes)

/-- Numbers the goals that share a tag, in order: `t`, `t_2`, `t_3`, …, so that `case` addresses
each. -/
def uniqueTags (gs : List MVarId) : MetaM Unit := do
  let mut seen : Std.HashMap Name Nat := {}
  for g in gs do
    let t := (← g.getTag).eraseMacroScopes
    if t.isAnonymous then continue
    let k := seen.getD t 0
    seen := seen.insert t (k + 1)
    if k > 0 then g.setTag (t.appendIndexAfter (k + 1))

/-- Whether `lvcgen` skips a specification whose program clashes with the step's (`specMisses`). -/
register_option lvcgen.skipClashing : Bool := {
  defValue := true
  descr := "lvcgen skips a specification whose program has the step's head constant and an \
    argument with another constructor or literal than the step's, before unifying them (which \
    unfolds both programs)" }

/-- **Two terms that differ by their constructors**, at reducible transparency: two different
literals, applications of two different constructors, or of the same constructor with fields that
differ so (to `depth`). A literal is a raw one or a numeral at `Nat` or `Int`, whose value is its
literal; a numeral at another type is not compared (two numerals at `Fin 3` or `BitVec 8` can be
equal, `(5 : Fin 3) = 2`). Proofs are not compared (two proofs of a proposition are equal).
`false` when unsure: a term that is not a constructor application or a literal. -/
partial def ctorClash (a b : Expr) (depth : Nat := 3) : MetaM Bool := do
  let a ← whnfR a
  let b ← whnfR b
  -- a literal with its type: raw, or a numeral at `Nat` or `Int`
  let lit? (e : Expr) : Option (Name × Literal) :=
    if let .lit l := e then some (if l matches .natVal _ then ``Nat else ``String, l)
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 0).constName?, e.nat? with
      | some t, some n => if t == ``Nat || t == ``Int then some (t, Literal.natVal n) else none
      | _, _ => none
    else none
  match lit? a, lit? b with
  | some (t, l), some (t', l') => return t == t' && l != l'
  | _, _ => pure ()
  if ← isProp (← inferType a) then return false
  let some ca ← isConstructorApp? a | return false
  let some cb ← isConstructorApp? b | return false
  if ca.name != cb.name then return true
  if depth == 0 then return false
  let as := (← litToCtor a).getAppArgs
  let bs := (← litToCtor b).getAppArgs
  unless as.size == bs.size do return false
  for i in [ca.numParams:as.size] do
    if ← ctorClash as[i]! bs[i]! (depth - 1) then return true
  return false

/-- **The local triple a specification's type states**, its parameters fresh metavariables: the
type's binders opened, with those a reducible abbreviation hides, down to the triple's
arguments (program, precondition, postcondition). The telescope stops at the triple: `LTriple`
is itself a `∀` over the assertion beside it, which a telescope reducing at default transparency
(`forallMetaTelescopeReducing`) would open, missing the triple. `none` for another type. -/
partial def specTriple? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (_, _, body) ← forallMetaTelescope ty
  let body ← whnfR body
  if let some r := tripleArgs? body then return some r
  if body.isForall then specTriple? body else return none

/-- **Whether a specification's program clearly misses the goal's step** (the program, or with
`bindPos` the first step of a bind): the same head constant, with a pair of arguments that differ
by their constructors (`ctorClash`; for example two commands of one interpreter's step function).
The walk skips such a specification before `useSpec`, whose unifier would unfold both programs to
compare their bodies (an interpreter's step at two commands: both bodies, bind by bind, each
failed comparison retried with the bind unfolded). `false` when unsure, or when
`lvcgen.skipClashing` is off. -/
def specMisses (g : MVarId) (specTy : Expr) (bindPos : Bool) : MetaM Bool := g.withContext do
  unless lvcgen.skipClashing.get (← getOptions) do return false
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (x, _, _) := tripleArgs? ty | return false
  let x := x.headBeta
  let x₁ := if bindPos && x.isAppOfArity ``Bind.bind 6 then (x.getArg! 4).headBeta else x
  let s ← saveState
  let r ← tryCatch (do
      let some (y, _, _) ← specTriple? specTy | return false
      let y := y.headBeta
      if !sameHead x₁.getAppFn y.getAppFn || x₁.getAppNumArgs != y.getAppNumArgs then
        return false
      (x₁.getAppArgs.zip y.getAppArgs).anyM fun (a, b) => ctorClash a b)
    fun _ => pure false
  s.restore
  return r

/-- **Whether a specification given to `lvcgen` is stated for the goal's step**: its program
(`specTy`'s, its parameters fresh metavariables) matches the step (the program, or with `bindPos`
the first step of a bind) at reducible transparency, as `presMatches` reads a plain triple. A
failure of such a specification is the step's (`tryLocal`, `tryPres`); one stated for another step
of the same step function (another argument) is not. -/
def specMatches (g : MVarId) (specTy : Expr) (bindPos : Bool) : MetaM Bool := g.withContext do
  let some x₁ ← stepOf? g bindPos | return false
  let s ← saveState
  let r ← tryCatch (do
      let some (y, _, _) ← specTriple? specTy | return false
      withReducible <| isDefEq x₁ y.headBeta)
    fun _ => pure false
  s.restore
  return r

/-- `Exists.intro w h` for the predicate `p`. -/
def mkExistsIntroP (p w h : Expr) : MetaM Expr := do
  let α ← inferType w
  return mkApp4 (mkConst ``Exists.intro [← getLevel α]) α p w h

/-- **The strongest postcondition of a deterministic step**, for the rest of the program: the
premise `hP : ∀ o s hi, P o s hi r → Qs a o s' h' r` of the lift, whose postcondition `Qs` is
still open (possibly applied to locals first, `Qs s₀` under `vc_pres_bind_sp`'s ghost), fixes `Qs`
and is proved. `Qs v o s' h' r` is `v = a ∧ P o s h r` when the step keeps the state and the
history (`s' = s`, `h' = h`), `∃ s h, s' = … ∧ h' = … ∧ v = a ∧ P o s h r` otherwise. Returns
whether the step keeps them. Fails when the premise has another shape. -/
def solveSp (hP : MVarId) (r P : Expr) : MetaM Bool := do
  let ty ← instantiateMVars (← hP.getType)
  let stateKept ← forallTelescope ty fun ys body => do
    let #[o, s, hi, _] := ys | throwError "lvcgen: the lift's premise has another shape"
    let body ← whnfR body
    let args := body.getAppArgs
    unless body.getAppFn.isMVar && args.size ≥ 5 do
      throwError "lvcgen: not a deterministic step"
    -- `Qs` applied to the locals it was abstracted over, then to the answer, oracle, state,
    -- history and owned part
    let k := args.size - 5
    let qs := mkAppN body.getAppFn args[:k]
    let a := args[k:].toArray
    unless a[1]! == o && a[4]! == r do throwError "lvcgen: not a deterministic step"
    let stateKept := a[2]! == s && a[3]! == hi
    let pr := (mkAppN P #[o, s, hi, r]).headBeta
    let vTy ← inferType a[0]!
    let sTy ← inferType s
    let hiTy ← inferType hi
    let val ← withLocalDeclD `v vTy fun v => do
      if stateKept then
        mkLambdaFVars #[v, o, s, hi, r] (mkAnd (← mkEq v a[0]!) pr)
      else
        withLocalDeclD `s' sTy fun s' => withLocalDeclD `h' hiTy fun h' => do
          let body := mkAnd (← mkEq s' a[2]!) (mkAnd (← mkEq h' a[3]!) (mkAnd (← mkEq v a[0]!) pr))
          let e₁ ← mkAppM ``Exists #[← mkLambdaFVars #[hi] body]
          let e₂ ← mkAppM ``Exists #[← mkLambdaFVars #[s] e₁]
          mkLambdaFVars #[v, o, s', h', r] e₂
    unless ← isDefEq qs val do throwError "lvcgen: the step's postcondition is fixed"
    return stateKept
  -- the premise, proved: `⟨rfl, h⟩` or `⟨s, h, rfl, rfl, rfl, h⟩`
  let ty ← instantiateMVars (← hP.getType)
  let pf ← forallTelescope ty fun ys body => do
    let #[_, s, hi, h] := ys | throwError "lvcgen: the lift's premise has another shape"
    let body ← whnfR body
    let refl (eq : Expr) : MetaM Expr := mkEqRefl (eq.getArg! 1)
    let pf ← if stateKept then
        mkAppM ``And.intro #[← refl (body.getArg! 0), h]
      else
        let p₁ := body.appArg!
        let b₁ ← whnfR (p₁.beta #[s])
        let p₂ := b₁.appArg!
        let b₂ ← whnfR (p₂.beta #[hi])
        let c₃ := b₂.getArg! 1
        let c₄ := c₃.getArg! 1
        let inner ← mkAppM ``And.intro #[← refl (b₂.getArg! 0),
          ← mkAppM ``And.intro #[← refl (c₃.getArg! 0),
            ← mkAppM ``And.intro #[← refl (c₄.getArg! 0), h]]]
        mkExistsIntroP p₁ s (← mkExistsIntroP p₂ hi inner)
    mkLambdaFVars ys pf
  unless ← isDefEq (.mvar hP) pf do throwError "lvcgen: the strongest postcondition"
  return stateKept

/-- **The strongest postcondition of a deterministic step from a known start** (the ghosts `s₀`,
`h₀` of `vc_pres_bind_sp`): the premise `hP : ∀ o s hi, s = s₀ ∧ hi = h₀ ∧ P o s hi r →
Qs s₀ h₀ a o s' h' r` fixes `Qs s₀ h₀ v o s' h' r` as `s' = … ∧ h' = … ∧ v = a ∧ P o s₀ h₀ r`, the
start substituted into `a`, `s'` and `h'`, and is proved. Fails when the premise has another
shape. -/
def solveSpPinned (hP : MVarId) (r P s₀ h₀ : Expr) : TacticM Unit := do
  let ty ← instantiateMVars (← hP.getType)
  forallTelescope ty fun ys body => do
    let #[o, s, hi, _] := ys | throwError "lvcgen: the lift's premise has another shape"
    let body ← whnfR body
    let args := body.getAppArgs
    unless body.getAppFn.isMVar && args.size ≥ 5 do
      throwError "lvcgen: not a deterministic step"
    let k := args.size - 5
    let qs := mkAppN body.getAppFn args[:k]
    let a := args[k:].toArray
    unless a[1]! == o && a[4]! == r do throwError "lvcgen: not a deterministic step"
    let pin (e : Expr) : Expr := e.replaceFVars #[s, hi] #[s₀, h₀]
    let pr := (mkAppN P #[o, s₀, h₀, r]).headBeta
    let vTy ← inferType a[0]!
    let sTy ← inferType s
    let hiTy ← inferType hi
    let val ← withLocalDeclD `v vTy fun v =>
      withLocalDeclD `s' sTy fun s' => withLocalDeclD `h' hiTy fun h' => do
        let e := mkAnd (← mkEq s' (pin a[2]!))
          (mkAnd (← mkEq h' (pin a[3]!)) (mkAnd (← mkEq v (pin a[0]!)) pr))
        mkLambdaFVars #[v, o, s', h', r] e
    unless ← isDefEq qs val do throwError "lvcgen: the step's postcondition is fixed"
  setGoals [hP]
  evalTactic (← `(tactic| (intro _ _ _ h; obtain ⟨hs, hh, _⟩ := h; subst hs; subst hh)))
  evalTactic (← `(tactic| exact ⟨rfl, rfl, rfl, by assumption⟩))
  unless (← getGoals).isEmpty do throwError "lvcgen: the strongest postcondition"

/-- One step of unfolding of a program: its head constant's definition, then beta, `match` and
projections. -/
def unfoldProg (x : Expr) : MetaM (Option Expr) := do
  let some x' ← unfoldDefinition? x | return none
  let mut x' ← whnfCore x'
  -- a projection of a structure constant (`prog.step`): the constant unfolded
  if let .proj n i s := x'.getAppFn then
    x' ← whnfCore (mkAppN (.proj n i (← whnf s)) x'.getAppArgs)
  match ← reduceMatcher? x' with
  | .reduced e => return some (← whnfCore e)
  | _ => return some x'

/-- The rules that take `ExceptT.run` through a program of the exception layer, so that the walk
meets the program of the monad underneath: `pure`, `throw`, `lift`, binds, conditionals. -/
def runRules : Array Name :=
  #[``ExceptT.run_pure, ``ExceptT.run_throw, ``ExceptT.run_lift, ``ExceptT.run_bind_lift,
    ``ExceptT.run_bind, ``vc_run_ite, ``vc_run_dite, ``map_eq_pure_bind]

/-- **A program run out of an exception layer** (`ExceptT.run x`): the goal's program rewritten by
`runRules`; `none` when they do not apply. -/
def rewriteRun (g : MVarId) (ty x : Expr) : MetaM (Option MVarId) := g.withContext do
  let mut thms : SimpTheorems := {}
  for n in runRules do thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  let (r, _) ← simp x ctx
  if r.expr == x then return none
  let some pf := r.proof? | return some (← g.replaceTargetDefEq (setProg ty r.expr))
  let motive ← withLocalDeclD `y (← inferType x) fun y => do mkLambdaFVars #[y] (setProg ty y)
  return some (← g.replaceTargetEq (setProg ty r.expr) (← mkCongrArg motive pf))

/-- A `let` or `have` at the head of a program (a `do` block's join point), substituted. -/
def zetaProg? (x : Expr) : Option Expr :=
  if x.isLet then some (x.letBody!.instantiate1 x.letValue!).headBeta
  else if x.isAppOfArity ``letFun 4 then some ((x.getArg! 3).beta #[x.getArg! 2])
  else none

/-- Rewrites the goal's program by a definitional step. -/
def changeProg (g : MVarId) (ty x : Expr) : MetaM MVarId :=
  g.replaceTargetDefEq (setProg ty x)

/-- Whether the walk takes apart only the hypotheses that each step introduces (`elimStep`), not
the whole context at every step. -/
register_option lvcgen.elimNew : Bool := {
  defValue := true
  descr := "lvcgen's steps and entailments take apart (cases, constant extraction, substitution) \
    only the hypotheses they introduce, not the whole context (off: elimCore at every step)" }

/-- The hypotheses that the walk's eliminations skip: with `lvcgen.elimNew`, those it has taken
apart (`Config.elimDone`); otherwise none. -/
def Config.isOld (cfg : Config) : MetaM (FVarId → Bool) := do
  unless lvcgen.elimNew.get (← getOptions) do return fun _ => false
  let done ← cfg.elimDone.get
  return (done.contains ·)

/-- **A step's elimination**: with `lvcgen.elimNew`, of the hypotheses the walk has not taken apart
yet (`elimCore` skipping `Config.elimDone`), whose results are then recorded as taken apart; so each
hypothesis is taken apart once, at the first elimination after it appears. Otherwise of the whole
context. -/
def elimStep (cfg : Config) (g : MVarId) : MetaM (List MVarId) := do
  let gs ← elimCore g (← cfg.isOld)
  unless lvcgen.elimNew.get (← getOptions) do return gs
  -- a hypothesis whose type still has a metavariable (an assertion left open) can take a new shape
  -- once it is assigned: it stays to be looked at again
  for g' in gs do
    let mut s ← cfg.elimDone.get
    for d in (← g'.getDecl).lctx do
      unless s.contains d.fvarId do
        unless (← instantiateMVars d.type).hasExprMVar do s := s.insert d.fvarId
    cfg.elimDone.set s
  return gs

/-- The entailment obligations: proved by `sep_entail`, what is left returned; with
`lvcgen.elimNew`, the entailment skips the hypotheses the walk already took apart. -/
def entail (cfg : Config) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  entailCtx cfg.ctx cfg.lemmas g (← cfg.isOld)

/-- **The hypotheses a split introduced**, those of `g`'s context not in `orig`, normalised with
the walk's simp context (`cfg.ctx`, as the precondition: the normal form, the definitions and the
facts given) and the default simprocs: a branch whose hypothesis becomes `False` is closed
(`none`). An instance whose literals decide its conditions (a value read from a literal
environment, a record of flags) passes the rewrite rules that decide them, and the impossible
branch never reaches the walk; an equation that becomes `y = v` with `v` the split's new variable
is substituted by `elimStep` next. -/
def simpSplit (cfg : Config) (orig : LocalContext) (g : MVarId) : MetaM (Option MVarId) :=
  g.withContext do
    let news ← (← getLCtx).getFVarIds.filterM fun f => do
      return !orig.contains f && !(← f.getDecl).isImplementationDetail &&
        (← isProp (← f.getType))
    if news.isEmpty then return some g
    let (r, _) ← simpGoal g cfg.ctx (simprocs := #[← Simp.getSimprocs])
      (simplifyTarget := false)
      (fvarIdsToSimp := news)
    return r.map (·.2)

/-- The conjuncts of a right-nested conjunction. -/
partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then e.getArg! 0 :: conjuncts (e.getArg! 1) else [e]

/-- A proof of conjunct `i` of the `n` conjuncts of `h`. -/
def projConj (h : Expr) : Nat → Nat → MetaM Expr
  | 0, 1 => return h
  | 0, _ => mkAppM ``And.left #[h]
  | i + 1, n => do projConj (← mkAppM ``And.right #[h]) i (n - 1)

/-- The conjunction of `es` (`True` when empty) and its proof from the proofs `ps`. -/
def mkConj : List Expr → List Expr → MetaM (Expr × Expr)
  | [e], [p] => return (e, p)
  | e :: es, p :: ps => do
    let (e', p') ← mkConj es ps
    return (mkAnd e e', ← mkAppM ``And.intro #[p, p'])
  | _, _ => return (mkConst ``True, mkConst ``True.intro)

/-- The shape of a precondition `P` once normalised, every part closed. -/
inductive Shape where
  /-- nothing to take apart -/
  | none
  /-- never holds: the proof `∀ o s hi r, P o s hi r → False` -/
  | false (hP : Expr)
  /-- `∃ y : yTy, P' y o s hi r`, with the proof that `P` gives it -/
  | ex (n : Name) (yTy P' hP : Expr)
  /-- `P₁ ∨ P₂`, with the proof that `P` gives it -/
  | or (P₁ P₂ hP : Expr)
  /-- facts `φ` independent of the state and the resource, and the rest `P'` of the precondition,
  with `∀ o s hi r, P o s hi r → φ ∧ P' o s hi r` -/
  | facts (φ P' hφ : Expr)

/-- Normalises the precondition `P` (under its binders) and reads its shape. -/
def shape (ctx : Simp.Context) (P : Expr) : MetaM Shape := do
  forallTelescopeReducing (← inferType P) fun locals _ => do
    let e := (mkAppN P locals).headBeta
    let (res, _) ← simp e ctx
    let e' := res.expr
    -- a proof of `∀ o s hi r, P o s hi r → body` from one of `e' → body`
    let lift (k : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `h e fun h => do
      let pf ← match res.proof? with
        | some p => mkEqMP p h
        | none => pure h
      mkLambdaFVars (locals.push h) (← k pf)
    if e'.isFalse then return .false (← lift pure)
    if e'.isAppOfArity ``Exists 2 then
      let lam := e'.getArg! 1
      if let .lam n yTy _ _ := lam then
        unless locals.any (fun l => yTy.containsFVar l.fvarId!) do
          let P' ← withLocalDeclD n yTy fun y => do
            mkLambdaFVars #[y] (← mkLambdaFVars locals (lam.beta #[y]))
          return .ex n yTy P' (← lift pure)
    if e'.isAppOfArity ``Or 2 then
      return .or (← mkLambdaFVars locals (e'.getArg! 0)) (← mkLambdaFVars locals (e'.getArg! 1))
        (← lift pure)
    let cs := conjuncts e'
    let n := cs.length
    let idx := (List.range n).filter fun i => !locals.any (fun l => cs[i]!.containsFVar l.fvarId!)
    if idx.isEmpty then return .none
    let φ := (← mkConj (idx.map (cs[·]!)) (idx.map fun _ => mkConst ``True.intro)).1
    let rest := (List.range n).filter (!idx.contains ·)
    let restE := (← mkConj (rest.map (cs[·]!)) (rest.map fun _ => mkConst ``True.intro)).1
    let P' ← mkLambdaFVars locals restE
    let hφ ← lift fun h => do
      let ps ← idx.mapM fun i => projConj h i n
      let qs ← rest.mapM fun i => projConj h i n
      mkAppM ``And.intro #[(← mkConj (idx.map (cs[·]!)) ps).2, (← mkConj (rest.map (cs[·]!)) qs).2]
    return .facts φ P' hφ

/-- **The facts on the state of a precondition** `P`: its conjuncts (normalised) that read the
state and nothing else of `o s hi r`, as `Φ := fun s => …`, with the proof of
`∀ o s hi r, P o s hi r → Φ s`; `none` when there is none. -/
def stateFacts (ctx : Simp.Context) (P : Expr) : MetaM (Option (Expr × Expr)) := do
  forallTelescopeReducing (← inferType P) fun locals _ => do
    let #[o, s, hi, r] := locals | return none
    let e := (mkAppN P locals).headBeta
    let (res, _) ← simp e ctx
    let cs := conjuncts res.expr
    let n := cs.length
    let onState (c : Expr) : Bool := c.containsFVar s.fvarId! && !c.containsFVar o.fvarId! &&
      !c.containsFVar hi.fvarId! && !c.containsFVar r.fvarId!
    let idx := (List.range n).filter fun i => onState cs[i]!
    if idx.isEmpty then return none
    let φ := (← mkConj (idx.map (cs[·]!)) (idx.map fun _ => mkConst ``True.intro)).1
    let Φ ← mkLambdaFVars #[s] φ
    let hΦ ← withLocalDeclD `h e fun h => do
      let pf ← match res.proof? with
        | some p => mkEqMP p h
        | none => pure h
      let ps ← idx.mapM fun i => projConj pf i n
      mkLambdaFVars (locals.push h) (← mkConj (idx.map (cs[·]!)) ps).2
    return some (Φ, hΦ)

/-- **The facts to keep across the step of the goal `g`** (the program, or with `bindPos` the first
step of a bind): when an `@[lkeeps]` lemma proves that the step keeps the state (`Fixes id x`, its
hypotheses proved from `g`'s context by `entail`, as a specification's), the precondition's facts
on the state (`stateFacts`, `Φ` and the proof that `P` gives them) and that proof; `none`
otherwise. A lemma whose hypotheses are not all proved is skipped. -/
def keepsFacts? (cfg : Config) (g : MVarId) (bindPos : Bool) :
    TacticM (Option (Expr × Expr × Expr)) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (x, P, _) := tripleArgs? ty | return none
  let x := x.headBeta
  let x₁ := if bindPos && x.isAppOfArity ``Bind.bind 6 then (x.getArg! 4).headBeta else x
  let some c := x₁.getAppFn.constName? | return none
  let lemmas := cfg.keepIdx.getD c #[]
  if lemmas.isEmpty then return none
  let some (Φ, hΦ) ← stateFacts cfg.ctx P | return none
  let σ ← forallTelescope (← inferType Φ) fun xs _ => inferType xs[0]!
  let goal ← mkAppM ``FVM.Fixes #[mkApp (mkConst ``id [← getLevel σ]) σ, x₁]
  for n in lemmas do
    let st ← saveState
    let e ← mkConstWithFreshMVarLevels n
    let (ms, _, body) ← forallMetaTelescope (← inferType e)
    if ← isDefEq body goal then
      -- the lemma's hypotheses, in order: each proved, or the lemma skipped
      let mut proved := true
      for m in ms do
        let m ← instantiateMVars m
        unless m.isMVar do continue
        unless ← isProp (← inferType m) do continue
        let left ← tryCatch (entail cfg m.mvarId!) fun _ => pure [m.mvarId!]
        unless left.isEmpty do
          proved := false
          break
      if proved then
        let pf ← instantiateMVars (mkAppN e ms)
        unless pf.hasExprMVar do return some (Φ, hΦ, pf)
    st.restore
  return none

/-- Two types of the same shape, read as written: as many leading binders, and the same head
constant after them (the types of a local before and after a substitution that replaced a variable
in it). -/
def sameShape (a b : Expr) : Bool :=
  let shape (t : Expr) : Nat × Option Name :=
    (t.getForallArity, t.getForallBody.getAppFn.constName?)
  shape a == shape b

/-- **A specification given as a term, its locals found again in the goal's context**: a
substitution of the walk (an equation `v = g` from a load, `g` a ghost the hypothesis `ih` mentions)
reverts the hypotheses that mention the variable it eliminates and introduces them again, under
their names and with the variable replaced; the specification's locals that the goal's context no
longer has are replaced by the latest locals of the same name (`Config.specNames`). A local found
again must have the shape of the one it replaces (as many binders, and the same head constant
after them: a triple for a triple); another local of that name is an error, not a skipped
specification. -/
def refreshSpec (cfg : Config) (p : Expr) : MetaM Expr := do
  unless p.hasFVar do return p
  let lctx ← getLCtx
  let stale := (collectFVars {} p).fvarIds.filter (!lctx.contains ·)
  let mut xs := #[]
  let mut ys := #[]
  for f in stale do
    let some (n, ty) := cfg.specNames.get? f | continue
    let some d := lctx.findFromUserName? n | continue
    unless sameShape ty d.type do
      throwError "lvcgen: the specification's local {n}, reintroduced by a substitution, is not \
        found again: the local {n} now has the type{indentExpr d.type}\nnot of the shape \
        of{indentExpr ty}"
    xs := xs.push (Expr.fvar f)
    ys := ys.push d.toExpr
  return p.replaceFVars xs ys

mutual

/-- **The precondition's rules**: `False`, an existential, a disjunction, the pure conjuncts. -/
partial def extract (cfg : Config) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (_, P, _) := tripleArgs? ty | return [g]
  match ← shape cfg.ctx P with
  | .none => exec cfg g
  | .false hP =>
    for g' in ← g.apply (← mkConstWithFreshMVarLevels ``LTriple.of_false) do
      unless ← g'.isAssigned do
        unless ← isDefEq (.mvar g') hP do throwError "lvcgen: the precondition does not refute"
    return []
  | .ex n yTy P' hP =>
    -- `(LTriple.exists (P := P') k).pre hP`
    let k ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD n yTy fun y => do
      mkForallFVars #[y] (setPre ty (P'.beta #[y])))
    g.assign (← mkAppM ``LTriple.pre #[← mkAppM ``LTriple.exists #[k], hP])
    let (_, gk) ← k.mvarId!.intro1P
    extract cfg gk
  | .or P₁ P₂ hP =>
    let k₁ ← mkFreshExprSyntheticOpaqueMVar (setPre ty P₁)
    let k₂ ← mkFreshExprSyntheticOpaqueMVar (setPre ty P₂)
    g.assign (← mkAppM ``LTriple.pre #[← mkAppM ``vc_or #[k₁, k₂], hP])
    return (← extract cfg k₁.mvarId!) ++ (← extract cfg k₂.mvarId!)
  | .facts φ P' hφ =>
    let k ← mkFreshExprSyntheticOpaqueMVar (← mkArrow φ (setPre ty P'))
    g.assign (← mkAppM ``vc_hyp_rest #[hφ, k])
    let (_, gk) ← k.mvarId!.intro1P
    let mut out := []
    for g' in ← elimStep cfg gk do
      out := out ++ (← exec cfg g')
    return out

/-- **The program's rules.** -/
partial def exec (cfg : Config) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (x, _, _) := tripleArgs? ty | return [g]
  let x := x.headBeta
  -- a join point, substituted
  if let some x' := zetaProg? x then return ← exec cfg (← changeProg g ty x')
  -- a program run out of an exception layer
  if x.isAppOf ``ExceptT.run then
    if let some g' ← rewriteRun g ty x then return ← exec cfg g'
  -- `x₁ >>= f`
  if x.isAppOfArity ``Bind.bind 6 then
    let x₁ := (x.getArg! 4).headBeta
    if let some x₁' := zetaProg? x₁ then
      return ← exec cfg (← changeProg g ty (mkAppN x.getAppFn (x.getAppArgs.set! 4 x₁')))
    if x₁.isAppOf ``ExceptT.run then
      if let some g' ← rewriteRun g ty x then return ← exec cfg g'
    if x₁.isAppOfArity ``Bind.bind 6 then
      match ← g.apply (← mkConstWithFreshMVarLevels ``vc_bind_assoc) with
      | [h] => return ← exec cfg h
      | gs => return ← continueWith cfg gs
    if x₁.isAppOfArity ``Pure.pure 4 then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``vc_pure_bind)
      return ← continueWith cfg gs
    if x₁.isAppOf ``MonadExcept.throw then
      return ← throwWith cfg g ``vc_throw_bind x₁
    if x₁.isAppOfArity ``ite 5 then
      return ← splitWith cfg g ``vc_bind_ite
    if x₁.isAppOfArity ``dite 5 then
      return ← splitWith cfg g ``vc_bind_dite
    if let some c := x₁.getAppFn.constName? then
      if ← isMatcher c then return ← splitMatch cfg g
      if let some out ← trySpecs cfg g x₁ c ``vc_spec_bind then return out
      if let some out ← tryPres cfg g c true then return out
    else if x₁.getAppFn.isFVar then
      if let some out ← tryLocal cfg g x₁.getAppFn ``vc_spec_bind then return out
    let some x₁' ← unfoldProg x₁ | return [g]
    let x' := mkAppN x.getAppFn (x.getAppArgs.set! 4 x₁')
    return ← exec cfg (← changeProg g ty x')
  if x.isAppOfArity ``Pure.pure 4 then
    let tag? ← cfg.endTag x
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``LTriple.ret)
    let mut out := []
    for g' in gs do
      if let some t := tag? then g'.setTag t
      out := out ++ (← entail cfg g')
    return out
  if x.isAppOf ``MonadExcept.throw then return ← throwWith cfg g ``vc_throw x
  if x.isAppOfArity ``ite 5 then return ← splitWith cfg g ``vc_ite
  if x.isAppOfArity ``dite 5 then return ← splitWith cfg g ``vc_dite
  if let some c := x.getAppFn.constName? then
    if ← isMatcher c then return ← splitMatch cfg g
    if let some out ← trySpecs cfg g x c ``vc_spec then return out
    if let some out ← tryPres cfg g c false then return out
  else if x.getAppFn.isFVar then
    if let some out ← tryLocal cfg g x.getAppFn ``vc_spec then return out
  let some x' ← unfoldProg x | return [g]
  exec cfg (← changeProg g ty x')

/-- Continues on the goals a rule produced (each a triple, possibly under binders). -/
partial def continueWith (cfg : Config) (gs : List MVarId) : TacticM (List MVarId) := do
  let mut out := []
  for g in gs do
    if ← g.isAssigned then continue
    let (_, g) ← g.intros
    out := out ++ (← extract cfg g)
  return out

/-- An error raised (`x`, a `throw`): its entailment into the error assertion. -/
partial def throwWith (cfg : Config) (g : MVarId) (rule : Name) (x : Expr) :
    TacticM (List MVarId) := do
  let tag? ← cfg.endTag x
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let mut out := []
  for g in gs do
    unless ← g.isAssigned do
      if let some t := tag? then g.setTag t
      out := out ++ (← entail cfg g)
  return out

/-- A conditional: both branches, the condition as a hypothesis (normalised, `simpSplit`). -/
partial def splitWith (cfg : Config) (g : MVarId) (rule : Name) : TacticM (List MVarId) := do
  let orig ← g.withContext getLCtx
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let mut out := []
  for g in gs do
    if ← g.isAssigned then continue
    let (_, g) ← g.intros
    let some g ← simpSplit cfg orig g | continue
    for g in ← elimStep cfg g do
      out := out ++ (← extract cfg g)
  return out

/-- A `match`: split by the `split` tactic, the equations as hypotheses (normalised,
`simpSplit`). -/
partial def splitMatch (cfg : Config) (g : MVarId) : TacticM (List MVarId) := do
  let orig ← g.withContext getLCtx
  setGoals [g]
  evalTactic (← `(tactic| split))
  let gs ← getGoals
  let mut out := []
  for g in gs do
    let some g ← simpSplit cfg orig g | continue
    for g in ← elimStep cfg g do
      out := out ++ (← extract cfg g)
  return out

/-- Runs a specification that applied at the goal `g`: what it left of its hypotheses tagged with
the step's tag (`tagStep`), its triple premises walked as programs (a loop's step), then the
rest. -/
partial def finishSpec (cfg : Config) (g : MVarId) (rule : Name)
    (r : List MVarId × List MVarId × MVarId) : TacticM (List MVarId) := do
  let (side, prems, hk) := r
  tagStep cfg g (rule == ``vc_spec_bind) side
  let walked ← continueWith cfg prems
  let rest ← if rule == ``vc_spec then entail cfg hk else continueWith cfg [hk]
  return side ++ walked ++ rest

/-- **A program through the first specification given to `lvcgen` (`specs [..]`) that applies**
(`useSpec`), by `rule`. Only applying the specification is backtracked. `none` when none
applies. The first failure of a specification stated for the step (`specMatches`) is kept for
`tryPres` (`Config.localFail`). -/
partial def tryLocal (cfg : Config) (g : MVarId) (hd : Expr) (rule : Name) :
    TacticM (Option (List MVarId)) := do
  for a in cfg.specs do
    let s ← saveState
    -- fresh metavariables for the specification's own (a lemma's leading implicits) at every use
    let (_, _, p) ← openAbstractMVarsResult a
    let p ← refreshSpec cfg p
    let some h ← specHeadOfType (← inferType p) | s.restore; continue
    unless sameHead h hd do s.restore; continue
    if ← specMisses g (← inferType p) (rule == ``vc_spec_bind) then s.restore; continue
    let invs ← cfg.invs.get
    let seen ← cfg.seen.get
    let r? ← tryCatch (some <$> useSpec cfg g p m!"{p}" rule) fun e => do
      -- the first failure on this goal of a specification stated for its step, read before the
      -- state that opened the specification is restored
      let first := (← cfg.localFail.get).all (·.1 != g)
      let mine ← if first then do specMatches g (← inferType p) (rule == ``vc_spec_bind)
        else pure false
      s.restore; cfg.invs.set invs; cfg.seen.set seen
      if mine then cfg.localFail.set (some (g, m!"{p}: {e.toMessageData}"))
      pure none
    if let some r := r? then return some (← finishSpec cfg g rule r)
  return none

/-- **A program through the first of its specifications that applies** (`useSpec`), by `rule`,
then the rest: the postcondition's entailment (`vc_spec`) or the rest of the program
(`vc_spec_bind`), `x` the program. The specifications given to `lvcgen` come first, then a loop's
rule (not backtracked: a loop with no invariant is an error; its `_wf` form when the loop's entry
has a proof that its order is well founded), then the `@[lspec]` table; a specification whose
program clashes with the step's is skipped (`specMisses`). Only applying a specification is
backtracked; a failure in the rest is reported as it is. `none` when no specification applies. -/
partial def trySpecs (cfg : Config) (g : MVarId) (x : Expr) (c : Name) (rule : Name) :
    TacticM (Option (List MVarId)) := do
  if let some out ← tryLocal cfg g x.getAppFn rule then return some out
  if let some n := loopRule? c then
    -- the loop's entry first: a ghost index, and a proof that its order is well founded, select
    -- the rule
    let spec ← loopInv cfg x m!"{n}"
    let n := (loopRule? c spec.wf?.isSome spec.ghost).getD n
    let r ← useSpec cfg g (← mkConstWithFreshMVarLevels n) m!"{n}" rule (keep := false)
      (loop? := some spec)
    return some (← finishSpec cfg g rule r)
  for n in cfg.specIdx.getD c #[] do
    if ← specMisses g (← inferType (← mkConstWithFreshMVarLevels n)) (rule == ``vc_spec_bind) then
      continue
    let s ← saveState
    let invs ← cfg.invs.get
    let seen ← cfg.seen.get
    let r? ← tryCatch (some <$> useSpec cfg g (← mkConstWithFreshMVarLevels n) m!"{n}" rule)
      fun _ => do s.restore; cfg.invs.set invs; cfg.seen.set seen; pure none
    if let some r := r? then return some (← finishSpec cfg g rule r)
  return none

/-- **What a loop is given** (`LoopSpec`), the loop's program `prog` (`iter step s` or
`runBM body j`): the entry keyed by a term that unifies with the loop's step (or body); else the
positional entry this loop took before (the same loop met in another branch); else the next
positional entry. An error when none is left. -/
partial def loopInv (cfg : Config) (prog : Expr) (what : MessageData) : TacticM LoopSpec := do
  let args := prog.getAppArgs
  unless args.size ≥ 2 do throwError "lvcgen: {what} is not applied to a loop"
  let step := args[args.size - 2]!
  for (k, spec) in cfg.keyed do
    let s ← saveState
    let ok ← try
        let e ← withoutRecover <| Term.withoutErrToSorry <|
          elabTermEnsuringType k (← inferType step)
        isDefEq e step
      catch _ => pure false
    if ok then return spec
    s.restore
  for (e, spec) in ← cfg.seen.get do
    if ← sameLoop e step then return spec
  match ← cfg.invs.get with
  | [] => throwError "lvcgen: the loop of {what} has no invariant and measure; key them by its \
      step,{indentExpr step}\nas `lvcgen … invariants [step => (I, m)]` (`(I, m, hwf)` for a \
      measure into a well-founded order, `ghost I` or `ghost (I, hwf)` for an invariant indexed \
      by a ghost)"
  | spec :: rest =>
    cfg.invs.set rest
    cfg.seen.modify (·.push (step, spec))
    return spec

/-- **A program through its specification `c`** (a constant, or a triple given to `lvcgen`), by
`rule` (`vc_spec` or `vc_spec_bind`): a loop's invariant and measure first (`loopInv`); the
precondition's entailment (it assigns the assertion left open and the specification's
parameters; it must be proved in full, or the specification fails); then the specification's
hypotheses. Returns what is left of these, the premises that are triples (a loop's step, walked
after), and the goal of the rest (`hQ` or `hf`), which the caller proves outside the
backtracking. -/
partial def useSpec (cfg : Config) (g : MVarId) (c : Expr) (what : MessageData) (rule : Name)
    (keep : Bool := true) (loop? : Option LoopSpec := none) :
    TacticM (List MVarId × List MVarId × MVarId) := do
  let (xs, _, _) ← forallMetaTelescope (← inferType c)
  let spec := mkAppN c xs
  let atEnd := rule == ``vc_spec
  -- a step that keeps the state (`@[lkeeps]`) carries the precondition's facts on the state
  let kept? ← if keep then keepsFacts? cfg g (!atEnd) else pure none
  let rule := match kept? with
    | some _ => if atEnd then ``vc_spec_keep else ``vc_spec_bind_keep
    | none => rule
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  -- a premise by its binder name: `apply` appends it to the goal's own tag (`hf.hx` for the
  -- request after another), so the name is the tag's last component, macro scopes aside
  let byTag (t : Name) : MetaM MVarId := do
    let some m ← gs.findM? (fun m => return t.isSuffixOf (← m.getTag).eraseMacroScopes)
      | throwError "lvcgen: {rule} did not apply"
    return m
  let hx ← byTag `hx
  let hP ← byTag `hP
  let hk ← byTag (if atEnd then `hQ else `hf)
  unless ← isDefEq (← hx.getType) (← inferType spec) do
    throwError "lvcgen: the specification {what} does not match"
  hx.assign spec
  if let some (_, hΦpf, hkpf) := kept? then
    let hkG ← byTag `hk
    let hΦG ← byTag `hΦ
    unless ← isDefEq (← hkG.getType) (← inferType hkpf) do
      throwError "lvcgen: {what}'s step does not keep the state"
    hkG.assign hkpf
    unless ← isDefEq (← hΦG.getType) (← inferType hΦpf) do
      throwError "lvcgen: the facts on the state before {what}"
    hΦG.assign hΦpf
  -- a loop's invariant and measure (`loop?`, read by `trySpecs`, else `loopInv`): the rule's two
  -- invariant-typed parameters, after a `_wf` rule's proof of well-foundedness, which fixes the
  -- measure's type
  let invXs ← xs.filterM fun x => do
    let x ← instantiateMVars x
    unless x.isMVar do return false
    return isInvType (← instantiateMVars (← inferType x))
  unless invXs.isEmpty do
    let spec ← match loop? with
      | some spec => pure spec
      | none => do
        let some (prog, _, _) := tripleArgs? (← whnfR (← instantiateMVars (← hx.getType)))
          | throwError "lvcgen: {what} is not a local triple"
        loopInv cfg prog what
    -- a ghost rule takes the invariant alone: its index stands for the measure
    let want := if spec.ghost then 1 else 2
    unless invXs.size == want do
      throwError "lvcgen: {what} takes {invXs.size} invariants and measures, not {want}"
    if let some w := spec.wf? then
      let some h ← xs.findM? (fun x => do
          let x ← instantiateMVars x
          unless x.isMVar do return false
          return (← instantiateMVars (← inferType x)).isAppOf ``WellFounded)
        | throwError "lvcgen: {what} takes no proof of well-foundedness"
      let ty ← instantiateMVars (← inferType h)
      let pf ← elabTermEnsuringType w ty
      unless ← isDefEq h (← instantiateMVars pf) do
        throwError "lvcgen: {w} is not a proof of{indentExpr ty}"
    let fills := if spec.ghost then [(invXs[0]!, spec.inv)]
      else [(invXs[0]!, spec.inv), (invXs[1]!, spec.measure)]
    for (x, stx) in fills do
      let ty ← instantiateMVars (← inferType x)
      let e ← elabTermEnsuringType stx ty
      unless ← isDefEq x (← instantiateMVars e) do
        throwError "lvcgen: {stx} is not an invariant or a measure of type{indentExpr ty}"
  -- a precondition the specification leaves open is the program's own
  let hPty ← instantiateMVars (← hP.getType)
  let isOpen ← forallTelescope hPty fun _ body => return body.getAppFn.isMVar
  if isOpen then
    let idPf ← forallTelescope hPty fun ys _ => mkLambdaFVars ys ys.back!
    if ← isDefEq (← inferType idPf) hPty then hP.assign idPf
  let left ← entail cfg hP
  unless left.isEmpty do
    throwError "lvcgen: the precondition of {what} is not entailed; left:{goalsToMessageData left}"
  let mut out := []
  let mut prems := []
  for x in xs do
    let x ← instantiateMVars x
    unless x.isMVar do continue
    let ty ← inferType x
    unless ← isProp ty do continue
    if ← isTripleType ty then prems := prems ++ [x.mvarId!]
    else out := out ++ (← entail cfg x.mvarId!)
  return (out, prems, hk)

/-- `MemPres L x` by `mem_pres`, or the goal itself when the walk does not close it. -/
partial def proveMemPres (g : MVarId) : TacticM (List MVarId) := do
  let s ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| mem_pres))
    if (← getGoals).isEmpty then return []
    s.restore; return [g]
  catch _ => s.restore; return [g]

/-- **A step through a plain triple** (`@[lspec_pres]`): for each plain triple of the head
constant `c`, in the table's order, the routes in this order, the first that applies taken (the
module doc): the `wp` of a smaller program (`useWP`); a deterministic step that keeps
the state, as the `wp` of `pure a` (`useWP … (det := true)`, `vc_det_wp`); a guarded
deterministic step (`useWPGuard`, `vc_guard_det`), its guard entailed from the precondition; the
lift (`usePres`), `vc_pres` at the end of the program, `vc_pres_bind` or `vc_pres_bind_sp` before
more program, then `MemPres` (`mem_pres`). Only applying a specification is backtracked; then the
rest. One exception: when a specification given to `lvcgen` and stated for the same step failed
(`tryLocal`, `specMatches`), a guarded route whose guard the precondition does not give is
backtracked too (the walk goes on to the next plain triple), and if no route is left the walk
reports the first such failure, rather than leaving the guard as a goal that points away from it.
A failed specification stated for another step leaves the guard as a goal. -/
partial def tryPres (cfg : Config) (g : MVarId) (c : Name) (bindPos : Bool) :
    TacticM (Option (List MVarId)) := do
  -- a specification given to `lvcgen` and stated for this step failed (`tryLocal`): its error,
  -- reported when a guarded route whose guard is not entailed was the only one left
  let localFail ← do
    match ← cfg.localFail.get with
    | some (g', msg) => pure (if g' == g then some msg else none)
    | none => pure none
  let mut guardMiss : Option Name := none
  for n in cfg.presIdx.getD c #[] do
    unless ← presMatches g n bindPos do continue
    -- a specification that is the `wp` of a smaller program: walk that program
    let s ← saveState
    let w? ← tryCatch (some <$> useWP g n bindPos) fun _ => do s.restore; pure none
    if let some (side, h) := w? then
      let mut out := []
      for sg in side do out := out ++ (← entail cfg sg)
      tagStep cfg g bindPos out
      return some (out ++ (← continueWith cfg [h]))
    -- a deterministic specification that keeps the state: the `wp` of `pure a` (`vc_det_wp`)
    let s ← saveState
    let d? ← tryCatch (some <$> useWP g n bindPos (det := true)) fun _ => do
      s.restore; pure none
    if let some (side, h) := d? then
      let mut out := []
      for sg in side do out := out ++ (← entail cfg sg)
      tagStep cfg g bindPos out
      return some (out ++ (← continueWith cfg [h]))
    -- a guarded deterministic specification that keeps the state (`vc_guard_det`)
    let s ← saveState
    let gd? ← tryCatch (some <$> useWPGuard g n bindPos) fun _ => do s.restore; pure none
    if let some (side, hR, h) := gd? then
      let mut out := []
      for sg in side do out := out ++ (← entail cfg sg)
      let guard ← entail cfg hR
      -- the guard not entailed while a specification given to `lvcgen` failed: backtrack, so that
      -- the failure is reported rather than the guard left as a goal
      if !guard.isEmpty && localFail.isSome then
        s.restore
        guardMiss := some n
        continue
      out := out ++ guard
      tagStep cfg g bindPos out
      return some (out ++ (← continueWith cfg [h]))
    let s ← saveState
    let r? ← tryCatch (some <$> usePres cfg g n bindPos) fun _ => do s.restore; pure none
    if let some (side, hpres, hf?) := r? then
      let pres ← proveMemPres hpres
      tagStep cfg g bindPos (side ++ pres)
      let rest ← match hf? with
        | some hf => continueWith cfg [hf]
        | none => pure []
      return some (side ++ pres ++ rest)
  if let (some n, some msg) := (guardMiss, localFail) then
    throwError "lvcgen: no specification applies to the step. The specification given to lvcgen \
      {msg}\nThe guarded specification {n} needs a guard the precondition does not give."
  return none

/-- A plain triple `n` that is the `wp` of a smaller program `y`
(`Triple x (wp y Q E) Q E`): the goal becomes `y`'s (`LTriple.ofWP`, `LTriple.ofWP_bind`).
Returns the specification's side goals and the goal of `y`. Fails when `n`'s precondition is not
a `wp`. With `det`, a deterministic specification `Triple x (Q a) Q E` as the `wp` of `pure a`
(`vc_det_wp`). -/
partial def useWP (g : MVarId) (n : Name) (bindPos : Bool) (det : Bool := false) :
    TacticM (List MVarId × MVarId) := do
  let rule := if bindPos then ``LTriple.ofWP_bind else ``LTriple.ofWP
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let byTag (t : Name) : MetaM MVarId := do
    let some m ← gs.findM? (fun m => return t.isSuffixOf (← m.getTag).eraseMacroScopes)
      | throwError "lvcgen: {rule} did not apply"
    return m
  let hxy ← byTag `hxy
  let h ← byTag `h
  let (_, hxy) ← hxy.introN 2
  let hxy ← if det then do
      let gs' ← hxy.apply (← mkConstWithFreshMVarLevels ``vc_det_wp)
      -- the premise `ht` (one new goal takes the parent's tag, so it is found by its type)
      let some g' ← gs'.findM? (fun m => do
          return (← instantiateMVars (← m.getType)).isAppOf ``Std.WP.Triple)
        | throwError "lvcgen: {n} is not deterministic"
      pure g'
    else pure hxy
  let side ← hxy.withContext do
    let side ← hxy.apply (← mkConstWithFreshMVarLevels n)
    for sg in side do
      unless ← sg.isAssigned do
        unless ← isProp (← sg.getType) do throwError "lvcgen: {n} leaves a parameter open"
    side.filterM fun sg => return !(← sg.isAssigned)
  if (← instantiateMVars (← h.getType)).hasExprMVar then
    throwError "lvcgen: the smaller program of {n} is not fixed"
  return (side, h)

/-- A guarded deterministic specification `n` (`Triple x ((fun _ s _ => Rg s) ⊓ Q a) Q E`): the
goal becomes `pure a`'s (`LTriple.ofWPGuard`, `vc_guard_det`), the guard entailed from the
precondition. Returns the specification's side goals, the guard's entailment and the goal of
`pure a`. -/
partial def useWPGuard (g : MVarId) (n : Name) (bindPos : Bool) :
    TacticM (List MVarId × MVarId × MVarId) := do
  let rule := if bindPos then ``LTriple.ofWPGuard_bind else ``LTriple.ofWPGuard
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let byTag (t : Name) : MetaM MVarId := do
    let some m ← gs.findM? (fun m => return t.isSuffixOf (← m.getTag).eraseMacroScopes)
      | throwError "lvcgen: {rule} did not apply"
    return m
  let hxy ← byTag `hxy
  let hR ← byTag `hR
  let h ← byTag `h
  let (_, hxy) ← hxy.introN 2
  let gs' ← hxy.apply (← mkConstWithFreshMVarLevels ``vc_guard_det)
  let some hxy ← gs'.findM? (fun m => do
      return (← instantiateMVars (← m.getType)).isAppOf ``Std.WP.Triple)
    | throwError "lvcgen: {n} is not a guarded deterministic step"
  let side ← hxy.withContext do
    let side ← hxy.apply (← mkConstWithFreshMVarLevels n)
    for sg in side do
      unless ← sg.isAssigned do
        unless ← isProp (← sg.getType) do throwError "lvcgen: {n} leaves a parameter open"
    side.filterM fun sg => return !(← sg.isAssigned)
  if (← instantiateMVars (← h.getType)).hasExprMVar then
    throwError "lvcgen: the answer of {n} is not fixed"
  return (side, hR, h)

/-- Applies the lift with the plain triple `n`; see `tryPres`. Returns the side
goals, the `MemPres` goal, and the rest of the program before more program. Before more program,
a step that changes the state is lifted again by `vc_pres_bind_sp`, so that the rest also knows
the memory is unchanged. A deterministic specification of a step that keeps the state and the
history reaches `vc_pres_bind` only when the earlier routes did not take it: one stated at a fixed
error assertion or divergence predicate, not at every `E`. -/
partial def usePres (cfg : Config) (g : MVarId) (n : Name) (bindPos : Bool) :
    TacticM (List MVarId × MVarId × Option MVarId) := do
  unless bindPos do return (← usePresWith cfg g n ``vc_pres).1
  let s ← saveState
  let (out, stateKept) ← usePresWith cfg g n ``vc_pres_bind
  if stateKept then return out
  s.restore
  return (← usePresWith cfg g n ``vc_pres_bind_sp).1

/-- The lift by `rule` (`vc_pres`, `vc_pres_bind` or `vc_pres_bind_sp`); see `usePres`. Also
returns whether the step keeps the state and the history (`solveSp`). -/
partial def usePresWith (cfg : Config) (g : MVarId) (n : Name) (rule : Name) :
    TacticM ((List MVarId × MVarId × Option MVarId) × Bool) := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (_, P, _) := tripleArgs? ty | throwError "lvcgen: not a local triple"
  let bindPos := rule != ``vc_pres
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let byTag (gs : List MVarId) (t : Name) : MetaM MVarId := do
    let some m ← gs.findM? (fun m => return t.isSuffixOf (← m.getTag).eraseMacroScopes)
      | throwError "lvcgen: {rule} did not apply"
    return m
  let hpres ← byTag gs `hpres
  let hx ← byTag gs `hx
  let hf? ← if bindPos then some <$> byTag gs `hf else pure none
  -- `vc_pres_bind_sp`'s ghost start: the state `s₀` and the history `h₀`
  let pinned := rule == ``vc_pres_bind_sp
  let (ghosts, hx) ← if pinned then hx.introNP 2 else pure (#[], hx)
  let (r, hx) ← hx.intro1P
  let (side, left, stateKept) ← hx.withContext do
    let gs' ← hx.apply (← mkConstWithFreshMVarLevels ``vc_triple_pre)
    let ht ← byTag gs' `ht
    let hP ← byTag gs' `hP
    let sideS ← ht.apply (← mkConstWithFreshMVarLevels n)
    for s in sideS do
      unless ← s.isAssigned do
        unless ← isProp (← s.getType) do throwError "lvcgen: {n} leaves a parameter open"
    let mut left := []
    let mut stateKept := false
    if pinned then solveSpPinned hP (.fvar r) P (.fvar ghosts[0]!) (.fvar ghosts[1]!)
    else if bindPos then stateKept ← solveSp hP (.fvar r) P
    else left ← entail cfg hP
    let mut side := []
    for s in sideS do
      unless ← s.isAssigned do side := side ++ (← entail cfg s)
    return (side, left, stateKept)
  return ((side ++ left, hpres, hf?), stateKept)

end

/-- A ghost entry of `lvcgen … invariants [..]`: `ghost I`, an invariant indexed by a ghost in
`Nat` (`GhostLoopInv`), or `ghost (I, hwf)`, by a ghost in the order of `hwf : WellFounded rel`. -/
syntax lvcgenGhost := &"ghost" term

/-- An entry of `lvcgen … invariants [..]`: `step => (I, m)`, the invariant and the measure of
the loop whose step (or body) unifies with `step`, or `step => (I, m, hwf)` for a measure into a
well-founded order (`hwf : WellFounded rel`), or `step => ghost I` and `step => ghost (I, hwf)`
for an invariant indexed by a ghost; or a positional term, a positional `(I, m, hwf)`, or a
positional ghost entry. `ghost` is a keyword here: a term whose first token is the identifier
`ghost` (`ghost x`, for a function `ghost`) is written in parentheses, `(ghost x)`. -/
syntax lvcgenInv := (atomic(term " => "))? (lvcgenGhost <|> term)

/-- `lvcgen [d₁, …] specs [h₁, …] invariants [step₁ => (I₁, m₁), …] using l₁, …`: runs the
executor on a local triple; see the module doc. The definitions `dᵢ` are unfolded in the
entailments, with those tagged `@[lvcgen_unfold]` (a theorem or a local fact `dᵢ` rewrites the
precondition, the splits' hypotheses and the entailments); the triples `hᵢ` are used as
specifications of their programs' heads before the `@[lspec]` table; a loop takes the invariant
and measure keyed by its step (`iter step s`) or body (`runBM body j`), or, positionally
(`invariants [I₁, m₁, …]`), the next pair when the walk first meets it; a third component
`(I, m, hwf)`, keyed or positional, takes a measure into a well-founded order, and `ghost I` or
`ghost (I, hwf)` an invariant indexed by a ghost instead of a measure; the lemmas `lᵢ` serve the
entailments. Every clause is optional. -/
syntax (name := lvcgen) "lvcgen" (" [" term,* "]")? (ppSpace &"specs" " [" term,* "]")?
  (ppSpace &"invariants" " [" lvcgenInv,* "]")? (" using " term,+)? : tactic

/-- The terms of an optional bracketed clause `kw [t₁, …]`. -/
def clauseArgs (s : Syntax) : Array Syntax :=
  if s.getNumArgs ≥ 3 then s[2].getSepArgs else #[]

/-- A ghost entry's `LoopSpec`: `ghost (I, hwf)` or `ghost I`. -/
def ghostSpec (t : Syntax) : LoopSpec :=
  match t with
  | `(($i, $w)) => { inv := i.raw, measure := .missing, wf? := some w.raw, ghost := true }
  | t => { inv := t, measure := .missing, ghost := true }

/-- The `invariants` clause: the keyed entries `step => (I, m)`, `step => (I, m, hwf)`,
`step => ghost I` and `step => ghost (I, hwf)`, and the positional entries, terms in pairs `I, m`,
a triple `(I, m, hwf)`, or a ghost entry. -/
def invEntries (es : Array Syntax) : MetaM (Array (Syntax × LoopSpec) × List LoopSpec) := do
  let mut keyed := #[]
  let mut pos := #[]
  let mut inv? : Option Syntax := none
  for e in es do
    if e[1].getKind == ``lvcgenGhost then
      if inv?.isSome then
        throwErrorAt e[1] "lvcgen: a ghost entry where the measure of the invariant before it \
          was due"
      let spec := ghostSpec e[1][1]
      if e[0].getNumArgs == 2 then keyed := keyed.push (e[0][0], spec)
      else pos := pos.push spec
    else if e[0].getNumArgs == 2 then
      match e[1] with
      | `(($i, $m)) => keyed := keyed.push (e[0][0], { inv := i.raw, measure := m.raw })
      | `(($i, $m, $w)) =>
        keyed := keyed.push (e[0][0], { inv := i.raw, measure := m.raw, wf? := some w.raw })
      | v => throwErrorAt v
        "lvcgen: a keyed invariant is `step => (I, m)` or `step => (I, m, hwf)`"
    else
      match inv? with
      | some i => pos := pos.push { inv := i, measure := e[1] }; inv? := none
      | none =>
        match e[1] with
        | `(($i, $m, $w)) =>
          pos := pos.push { inv := i.raw, measure := m.raw, wf? := some w.raw }
        | t => inv? := some t
  if inv?.isSome then
    throwError "lvcgen: positional invariants come in pairs `I, m`, or as a triple `(I, m, hwf)`"
  return (keyed, pos.toList)

/-- The elaborator of `lvcgen`. -/
@[tactic lvcgen] def evalLvcgen : Tactic := fun stx => withMainContext do
  let (keyed, pairs) ← invEntries (clauseArgs stx[3])
  let (names, facts) ← argTerms (optSepArgs stx[1])
  let specs ← elabLemmas (clauseArgs stx[2])
  let cfg ← Config.make ((← labelled `lvcgen_unfold) ++ names)
    (← elabLemmas (optSepArgs stx[4])) specs keyed pairs facts
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let (_, g) ← g.intros
  let left ← extract cfg g
  setGoals (left ++ rest)

end VCGen

end FVM.Memory
