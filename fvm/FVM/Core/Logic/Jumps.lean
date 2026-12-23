import FVM.Core.Logic.Floyd

/-!
# Jumps as exceptions (docs: program-logic layer, "FVM.Core.Logic.Jumps"; program-logic layer, "Jumps as exceptions")

A block of a control-flow graph is a computation in the block monad
`BM Label Args m := ExceptT (Label × Args) m`: returning `v` is `pure v` and jumping to `l` with
`args` is `jump l args := throw (l, args)`. Std.WP's stock `ExceptT` rule gives a block triple an
exception postcondition indexed by the jump, `Label × Args → Pred`, which *is* a cut map, an
assertion at the entry of every block: `vcgen` emits `I (l', args')` at every jump with a literal
target and never unfolds the target block, so there is one verification condition per edge and
VCs are linear in the CFG.

`runBM body` runs a CFG given as one block function `body : Label × Args → BM Label Args m R`: it
is `iter` of `blockStep ∘ body`, where `blockStep` turns a jump into "continue at the target" and a
return into "stop". The Floyd rules then read:

* `runBM_partial` — a cut map `I : Label × Args → Pred` such that every block, entered in `I j`,
  satisfies `Q` on return and `I` at every jump gives the triple of the whole CFG (fixpoint
  induction; the divergence postcondition must accept divergence);
* `runBM_total_wf` — the same with a measure on jumps that decreases along every jump, into a type
  with a well-founded relation (well-founded induction; any divergence postcondition), and
  `runBM_total`, its case with a `Nat` measure;
* `runBM_total_ghost_wf` — the total rule with a cut map indexed by a ghost measure, every jump
  landing at a smaller index, for a measure that the jumps do not carry, such as a counter held in
  the monad's state (`iter_total_ghost_wf` on the blocks), and `runBM_total_ghost`, its case at
  `Nat`;
* `runBM_total_variant` — the total rule with a measure that reads the assertions, a
  `Std.WP.Variant` on jumps (`iter_total_variant` on the blocks): the ghost index pinned by the
  measure, so each jump asks a decrease rather than an index.

`Label` and `Args` are parameters, chosen by the language. `runBM` passes only the jump
`(l, args)` from one block to the next, so `Args` carries everything a block needs from the blocks
before it that the monad does not hold: the values passed along the edge, and any data of the
activation that outlives one block. In the tests, `Label` is `Nat` and `Args` the variables passed
along the edges.

**Specs for `vcgen`.** `Spec.jump` (a jump meets the cut map at its literal target),
`Spec.blockStep` (a block step is its block, with the jump postcondition read off the step's
postcondition) and `Spec.runBM_partial` (the partial Floyd rule as a spec whose cut map is an
invariant hole, filled by `vcgen invariants | inv1 => …`) let `vcgen` walk these combinators without
unfolding them. `Spec.runBM_partial` has low priority, so a proved contract of a particular CFG (a
`@[spec]` on `runBM body j`) is preferred at call sites. `Spec.runBM_total` and
`Spec.runBM_total_wf` (cut map and measure as holes) are passed explicitly when wanted, and so are
the ghost forms: `Spec.runBM_total_variant` (the cut map and a `Variant` as holes, the measure
reading the state, its VCs a decrease that `grind` reads) and `Spec.runBM_total_ghost_wf` /
`Spec.runBM_total_ghost` (the indexed cut map as a hole, from the cut map at some index, its VCs
joins over indices, which the proof unfolds as for `Spec.iter_total_ghost_wf` and whose witnesses
it gives).

With these, `vcgen` on `runBM body j`, where `body` is a `match` on the label whose arms are the
blocks, needs no `simp only` pre-pass: it splits the `match`, walks each block and stops at each
`jump` with the cut map at the literal target. A pre-pass is needed when the blocks are not written
out but computed from a program's syntax, through structure projections and list lookups (an
interpreter that looks a block up and runs its commands with `List.mapM`). Specs for the
constructs of that syntax belong to the language that defines it, not to FVM.

**Credits.** The proof rule for jumps is Floyd's (1967) and Clint and Hoare's (1972); jumps as
exceptions whose postcondition is the target's assertion are those of Kraken's x64 `vcgen` (pull
request 166) (docs: credits, "The program-logic layer"). A control-flow graph as one `iter` is
Vellvm's (docs: credits, "The base and iteration layers"); as one `iter` over jumps as exceptions it
is FVM's own (docs: credits, "Original to FVM").
-/

open Lean.Order Std.WP

namespace FVM

/-- The block monad: a block either returns a value of the function (`pure`) or jumps to a block
`Label` with arguments `Args` (an exception, `jump`). -/
abbrev BM (Label Args : Type) (m : Type → Type) := ExceptT (Label × Args) m

/-- A jump to block `l` with arguments `args`: an exception of the block monad. -/
def jump {Label Args : Type} {m : Type → Type} [Monad m] {α : Type} (l : Label) (args : Args) :
    BM Label Args m α :=
  throw (l, args)

/-- A block's result as a loop state: a jump continues at its target, a return stops. -/
def jumpOrRet {J R : Type} : Except J R → J ⊕ R
  | .error j => .inl j
  | .ok r => .inr r

@[simp] theorem jumpOrRet_error {J R : Type} (j : J) :
    jumpOrRet (.error j : Except J R) = .inl j := rfl
@[simp] theorem jumpOrRet_ok {J R : Type} (r : R) : jumpOrRet (.ok r : Except J R) = .inr r := rfl

section Defs
variable {Label Args : Type} {m : Type → Type} [Monad m]

/-- One step of the CFG loop: run a block and read its result with `jumpOrRet`. -/
def blockStep {R : Type} (x : BM Label Args m R) : m ((Label × Args) ⊕ R) :=
  x.run >>= fun r => pure (jumpOrRet r)

/-- Run a CFG given as a block function from the jump `j` (its entry block and arguments): the
least fixpoint `iter` of `blockStep ∘ body`, so a run that jumps forever diverges. -/
def runBM [∀ α, CCPO (m α)] [MonoBind m] {R : Type} (body : Label × Args → BM Label Args m R) :
    Label × Args → m R :=
  iter fun j => blockStep (body j)

theorem runBM_unfold [∀ α, CCPO (m α)] [MonoBind m] {R : Type}
    (body : Label × Args → BM Label Args m R) (j : Label × Args) :
    runBM body j = (blockStep (body j) >>= kont (runBM body)) :=
  iter_unfold _ j

theorem blockStep_mono [∀ α, CCPO (m α)] [MonoBind m] {R : Type} {x y : BM Label Args m R}
    (h : x ⊑ y) : blockStep x ⊑ blockStep y :=
  MonoBind.bind_mono_left (m := m) h

/-- Lets `partial_fixpoint` see through `runBM`: a recursive function whose body is a CFG, with
the recursive call inside a block, is monotone in the call (as `monotone_iter` for `iter`). -/
@[partial_fixpoint_monotone]
theorem monotone_runBM [∀ α, CCPO (m α)] [MonoBind m] {γ : Sort _} [PartialOrder γ] {R : Type}
    (body : γ → Label × Args → BM Label Args m R) (hbody : monotone body) (j : Label × Args) :
    monotone (fun x => runBM (body x) j) :=
  monotone_iter (fun x j => blockStep (body x j)) (fun _ _ h j => blockStep_mono (hbody _ _ h j)) j

/-- Lets `partial_fixpoint` see through a call lifted into a block: a block that runs a recursive
call of the function being defined (`liftM (call args) : BM …`) is monotone in it. Core registers
monotonicity of `ExceptT.run` but not of the lift. With `monotone_runBM`, a function whose body is
a CFG with mid-block recursive calls, its blocks written inline, is accepted by `partial_fixpoint`
with no per-program lemma; blocks given by a separate function need its monotonicity lemma
(docs: program-logic layer, "Contracts of recursive functions"). -/
@[partial_fixpoint_monotone]
theorem monotone_liftM_BM [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] {γ : Sort _}
    [PartialOrder γ] {α : Type} (f : γ → m α) (hf : monotone f) :
    monotone (fun x => (liftM (f x) : BM Label Args m α)) := by
  intro x y h
  show ExceptT.lift (f x) ⊑ ExceptT.lift (f y)
  simp only [ExceptT.lift, ExceptT.mk, ← bind_pure_comp]
  exact MonoBind.bind_mono_left (m := m) (hf x y h)

/-! ### `blockStep` on the shapes of a block body

Rewrite lemmas, one per shape of block body, that turn `blockStep` of a block written in `BM` into
a step of the base monad, for `simp`. -/

variable [LawfulMonad m] {R : Type}

/-- A block that returns `r` is a loop step that stops with `r`. With the other `blockStep_*`
lemmas, `simp` turns `blockStep` of a block written in `BM` into a step of the base monad. -/
@[simp] theorem blockStep_pure (r : R) :
    blockStep (pure r : BM Label Args m R) = pure (.inr r) := by
  simp [blockStep]

/-- A block that jumps to `l` with `args` is a loop step that continues at `(l, args)`. -/
@[simp] theorem blockStep_jump (l : Label) (args : Args) :
    blockStep (jump l args : BM Label Args m R) = pure (.inl (l, args)) := by
  simp [blockStep, jump, throw, throwThe, MonadExceptOf.throw, ExceptT.run, ExceptT.mk]

/-- A block that starts with a lifted computation of the base monad runs it in the base, then
`blockStep` of the rest: `simp` walks a block one lifted computation at a time. -/
@[simp] theorem blockStep_lift_bind {α : Type} (x : m α) (k : α → BM Label Args m R) :
    blockStep (liftM x >>= k : BM Label Args m R) = (x >>= fun a => blockStep (k a)) := by
  simp [blockStep, liftM, monadLift, MonadLift.monadLift]

/-- A block that is one lifted computation of the base monad stops with its result. -/
@[simp] theorem blockStep_lift (x : m R) :
    blockStep (liftM x : BM Label Args m R) = (x >>= fun r => pure (.inr r)) := by
  simp [blockStep, liftM, monadLift, MonadLift.monadLift]

end Defs

/-! ## Specs for `vcgen` -/

section Specs
variable {Label Args : Type} {m : Type → Type} [Monad m]
  {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

/-- Provisional: a jump meets the jump postcondition (the cut map) at its literal target and
arguments. -/
@[spec] theorem Spec.jump {α : Type} (l : Label) (args : Args) (Q : α → Pred)
    (E : ((Label × Args) → Pred) × EPred) :
    Triple (jump l args : BM Label Args m α) (E.1 (l, args)) Q E :=
  Spec.throw_ExceptT (l, args) Q E

-- `WP.wp_consequence` is deprecated from Lean v4.36 (for `WP.wp_monotone_post`, absent from
-- v4.35): no name serves both, so the proof keeps the old one. At the bump to v4.36, switch to the
-- new name and remove this option: it would also hide any later deprecation here.
set_option linter.deprecated false in
/-- Provisional: a block step is its block, whose jump and return postconditions are the step's
postcondition at `.inl` and `.inr` (transformer style, so it needs no frame lemma). -/
@[spec] theorem Spec.blockStep {R : Type} (x : BM Label Args m R)
    (Q : (Label × Args) ⊕ R → Pred) (E : EPred) :
    Triple (blockStep x) (wp x (fun r => Q (.inr r)) (fun j => Q (.inl j), E)) Q E := by
  refine Triple.bind _ _ _ ⟨?_⟩ fun r => Triple.pure _ PartialOrder.rel_refl
  rw [ExceptT.wp_apply_eq]
  refine WP.wp_consequence _ _ _ E (fun r => ?_)
  cases r <;> exact PartialOrder.rel_refl

/-- A block triple whose jumps meet the cut map `I` is a loop-step triple with invariant `I`. -/
theorem triple_blockStep {R : Type} {x : BM Label Args m R} {P : Pred}
    {I : Label × Args → Pred} {Q : R → Pred} {E : EPred} (h : Triple x P Q (I, E))
    {post : (Label × Args) ⊕ R → Pred} (hinl : ∀ j, post (.inl j) = I j)
    (hinr : ∀ r, post (.inr r) = Q r) :
    Triple (blockStep x) P post E := by
  refine ⟨PartialOrder.rel_trans ?_ (Spec.blockStep x post E).le_wp⟩
  simp only [hinl, hinr]
  exact h.le_wp

end Specs

/-! ## Floyd rules for a CFG -/

section Floyd
variable {Label Args : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m]
  {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

/-- **Floyd rule for a CFG, partial correctness, jumps as exceptions.** A cut map `I` on jumps,
such that each block entered in `I j` returns in `Q` and jumps only into `I`, gives the triple of
the CFG from every jump in `I`. The block premise is the block's own triple with `I` as its jump
postcondition, so `vcgen` proves it with one VC per out-edge. -/
theorem runBM_partial {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] {R : Type}
    {body : Label × Args → BM Label Args m R} (I : Label × Args → Pred) {Q : R → Pred}
    {E : EPred} (hdiv : ∀ j, divOK (I j) E) (hbody : ∀ j, Triple (body j) (I j) Q (I, E)) :
    ∀ j, Triple (runBM body j) (I j) Q E :=
  iter_partial I hdiv fun j => triple_blockStep (hbody j) (fun _ => rfl) (fun _ => rfl)

/-- **Floyd rule for a CFG, total correctness, with a well-founded measure.** As
`runBM_partial`, plus a measure on jumps into a type with a well-founded relation `rel`, that
decreases along every jump: the jump postcondition of the block entered at `j` is
`⌜rel (μ j') (μ j)⌝ ⊓ I j'`, so `vcgen` emits the decrease at each edge next to the invariant.
Any divergence postcondition. -/
theorem runBM_total_wf {R W : Type} {body : Label × Args → BM Label Args m R}
    {rel : W → W → Prop} (hwf : WellFounded rel) (I : Label × Args → Pred)
    (μ : Label × Args → W) {Q : R → Pred} {E : EPred}
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => ⌜rel (μ j') (μ j)⌝ ⊓ I j', E)) :
    ∀ j, Triple (runBM body j) (I j) Q E :=
  iter_total_wf hwf I μ fun j => triple_blockStep (hbody j) (fun _ => rfl) (fun _ => rfl)

/-- **Floyd rule for a CFG, total correctness.** `runBM_total_wf` with a `Nat` measure on jumps:
the jump postcondition of the block entered at `j` is `⌜μ j' < μ j⌝ ⊓ I j'`. Any divergence
postcondition. -/
theorem runBM_total {R : Type} {body : Label × Args → BM Label Args m R}
    (I : Label × Args → Pred) (μ : Label × Args → Nat) {Q : R → Pred} {E : EPred}
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => ⌜μ j' < μ j⌝ ⊓ I j', E)) :
    ∀ j, Triple (runBM body j) (I j) Q E :=
  runBM_total_wf Nat.lt_wfRel.wf I μ hbody

/-- **Floyd rule for a CFG, total correctness, with a well-founded ghost measure.** Provisional. A
cut map `I j n` indexed by `n : W`, `W` a type with a well-founded relation `rel`: every block
entered in `I j n` returns in `Q` or jumps into the cut map at an index smaller than `n`, the join
`⨆ n', ⌜rel n' n⌝ ⊓ I j' n'`. The index is a ghost: it may depend on anything the assertions read,
such as a counter that the blocks keep in the monad's state, which a measure on jumps cannot read.
Any divergence postcondition (`iter_total_ghost_wf` on `blockStep`). -/
theorem runBM_total_ghost_wf {R W : Type} {body : Label × Args → BM Label Args m R}
    {rel : W → W → Prop} (hwf : WellFounded rel) (I : Label × Args → W → Pred) {Q : R → Pred}
    {E : EPred}
    (hbody : ∀ j n, Triple (body j) (I j n) Q (fun j' => ⨆ n', ⌜rel n' n⌝ ⊓ I j' n', E)) :
    ∀ j n, Triple (runBM body j) (I j n) Q E :=
  iter_total_ghost_wf hwf I fun j n => triple_blockStep (hbody j n) (fun _ => rfl) (fun _ => rfl)

/-- **Floyd rule for a CFG, total correctness, with a ghost `Nat` measure**:
`runBM_total_ghost_wf` at `Nat`'s order, every jump into the cut map at a smaller index.
Provisional. -/
theorem runBM_total_ghost {R : Type} {body : Label × Args → BM Label Args m R}
    (I : Label × Args → Nat → Pred) {Q : R → Pred} {E : EPred}
    (hbody : ∀ j n, Triple (body j) (I j n) Q (fun j' => ⨆ n', ⌜n' < n⌝ ⊓ I j' n', E)) :
    ∀ j n, Triple (runBM body j) (I j n) Q E :=
  runBM_total_ghost_wf Nat.lt_wfRel.wf I hbody

/-- A cut map, as the invariant type `vcgen invariants` fills (`@[spec_invariant_type]`). -/
@[spec_invariant_type] def CutMap (Label Args Pred : Type) := Label × Args → Pred

/-- Provisional: `runBM_partial` as a `vcgen` spec: applying it to `runBM body j` leaves the cut map
as an invariant hole (`vcgen invariants | inv1 => fun j => …`), the entry VC `pre ⊑ I j`, the
divergence side condition and the block premise. Low priority: a proved contract of a particular
CFG wins at call sites. -/
@[spec low] theorem Spec.runBM_partial {divOK : Pred → EPred → Prop}
    [PartialWP m Pred EPred divOK] {R : Type} (body : Label × Args → BM Label Args m R)
    (j : Label × Args) (Q : R → Pred) (E : EPred) (I : CutMap Label Args Pred)
    (hdiv : ∀ j, divOK (I j) E)
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => I j', E)) :
    Triple (runBM body j) (I j) Q E :=
  FVM.runBM_partial I hdiv hbody j

/-- A measure on jumps, as the invariant type `vcgen invariants` fills. -/
@[spec_invariant_type] def JumpMeasure (Label Args : Type) := Label × Args → Nat

/-- `runBM_total` as a `vcgen` spec, with the cut map and the measure as holes; pass it
explicitly (`vcgen [Spec.runBM_total]`), since `Spec.runBM_partial` is the registered one. -/
theorem Spec.runBM_total {R : Type} (body : Label × Args → BM Label Args m R) (j : Label × Args)
    (Q : R → Pred) (E : EPred) (I : CutMap Label Args Pred) (μ : JumpMeasure Label Args)
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => ⌜μ j' < μ j⌝ ⊓ I j', E)) :
    Triple (runBM body j) (I j) Q E :=
  FVM.runBM_total I μ hbody j

/-- A measure on jumps into a type with a well-founded relation, as the invariant type
`vcgen invariants` fills. -/
@[spec_invariant_type] def JumpMeasureWF (Label Args W : Type) := Label × Args → W

/-- `runBM_total_wf` as a `vcgen` spec, with the cut map and the measure as holes; pass it
explicitly with the relation's well-foundedness (`vcgen [Spec.runBM_total_wf hwf]`). -/
theorem Spec.runBM_total_wf {R W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (body : Label × Args → BM Label Args m R) (j : Label × Args) (Q : R → Pred) (E : EPred)
    (I : CutMap Label Args Pred) (μ : JumpMeasureWF Label Args W)
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => ⌜rel (μ j') (μ j)⌝ ⊓ I j', E)) :
    Triple (runBM body j) (I j) Q E :=
  FVM.runBM_total_wf hwf I μ hbody j

/-- Provisional: a cut map indexed by a ghost, as the invariant type `vcgen invariants` fills. -/
@[spec_invariant_type] def GhostCutMap (Label Args W Pred : Type) := Label × Args → W → Pred

/-- Provisional: `runBM_total_ghost_wf` as a `vcgen` spec, with the indexed cut map as a hole. Its
precondition is the cut map at the entry jump at some index, `⨆ n, I j n`, so it is also the spec
form of `runBM_total_entry_ghost_wf`: `vcgen` leaves the entry VC `P ⊑ ⨆ n, I j n`, and at each jump
the join `⨆ n', ⌜rel n' n⌝ ⊓ I j' n'`, which neither `vcgen` nor `grind` opens.
`simp only [iSup_apply, iSup_prop_eq_exists, meet_apply_2, CompleteLattice.ofProp_apply_2] at *`
(for assertions over two state arguments; over another number, the lemmas of that number) unfolds
them to existentials over indices, whose witnesses the proof gives (`exists_eq_right` when the cut
map pins the index by an equation). Pass it explicitly (`vcgen [Spec.runBM_total_ghost_wf hwf]`). -/
theorem Spec.runBM_total_ghost_wf {R W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (body : Label × Args → BM Label Args m R) (j : Label × Args) (Q : R → Pred) (E : EPred)
    (I : GhostCutMap Label Args W Pred)
    (hbody : ∀ j n, Triple (body j) (I j n) Q (fun j' => ⨆ n', ⌜rel n' n⌝ ⊓ I j' n', E)) :
    Triple (runBM body j) (⨆ n, I j n) Q E :=
  ⟨iSup_le _ _ fun n => (FVM.runBM_total_ghost_wf hwf I hbody j n).le_wp⟩

/-- Provisional: `runBM_total_ghost` as a `vcgen` spec: `Spec.runBM_total_ghost_wf` at `Nat`'s
order. -/
theorem Spec.runBM_total_ghost {R : Type} (body : Label × Args → BM Label Args m R)
    (j : Label × Args) (Q : R → Pred) (E : EPred) (I : GhostCutMap Label Args Nat Pred)
    (hbody : ∀ j n, Triple (body j) (I j n) Q (fun j' => ⨆ n', ⌜n' < n⌝ ⊓ I j' n', E)) :
    Triple (runBM body j) (⨆ n, I j n) Q E :=
  Spec.runBM_total_ghost_wf Nat.lt_wfRel.wf body j Q E I hbody

/-- **Floyd rule for a CFG, total correctness, with a measure that reads the assertions.** As
`runBM_total_wf`, with the measure a `Std.WP.Variant` on jumps, which may read the monad's state
(`Variant.ofMeasure fun (j : Label × Args) (o : O) (s : St) => …`): the block entered at `j` with
the measure at `n` jumps into the cut map at a smaller value, `μ.EvalsBelow j' n ⊓ I j'`
(`iter_total_variant` on `blockStep`). For a counter that the blocks keep in the state, the ghost
measure of `runBM_total_ghost_wf` with the index pinned, so each jump asks a decrease and no
witness. -/
theorem runBM_total_variant [∀ P : Pred, PreservesSup (meet P)] {R : Type}
    {body : Label × Args → BM Label Args m R} (I : Label × Args → Pred)
    (μ : Variant.{0, 0, 0} (Label × Args) Pred) {Q : R → Pred} {E : EPred}
    (hbody : ∀ j (n : μ.γ), Triple (body j) (μ.EvalsTo j n ⊓ I j) Q
      (fun j' => μ.EvalsBelow j' n ⊓ I j', E)) :
    ∀ j, Triple (runBM body j) (I j) Q E :=
  iter_total_variant I μ fun j n => triple_blockStep (hbody j n) (fun _ => rfl) (fun _ => rfl)

/-- `runBM_total_variant` as a `vcgen` spec, with the cut map and the `Variant` as holes:
`vcgen [Spec.runBM_total_variant] invariants | inv1 => I | inv2 => .ofMeasure fun j … => …`; at each
jump `vcgen` leaves the cut map and the decrease, which `grind` reads through the lemmas on
`Variant.ofMeasure`, `Std.WP`'s and `evalsTo_ofMeasure_eq_1` to `evalsTo_ofMeasure_eq_4` and
`evalsBelow_ofMeasure_eq_1` to `evalsBelow_ofMeasure_eq_4`. The binders of the measure's function
need their types written out (`fun (j : Label × Args) (o : O) (st : St) => …`). -/
theorem Spec.runBM_total_variant [∀ P : Pred, PreservesSup (meet P)] {R : Type}
    (body : Label × Args → BM Label Args m R) (j : Label × Args) (Q : R → Pred) (E : EPred)
    (I : CutMap Label Args Pred) (μ : Variant.{0, 0, 0} (Label × Args) Pred)
    (hbody : ∀ j (n : μ.γ), Triple (body j) (μ.EvalsTo j n ⊓ I j) Q
      (fun j' => μ.EvalsBelow j' n ⊓ I j', E)) :
    Triple (runBM body j) (I j) Q E :=
  FVM.runBM_total_variant I μ hbody j

end Floyd

end FVM
