import FVM.Core.Choice.Congruence

/-!
# Tests for `FVM.Core.Choice.Refine`

Refinement at concrete programs over `SemM Out Ticks Nat` (outcomes `Out`, counters only, events
`Nat`). Two local refinements (`refines_chooseIfNone`; `dropK_refinedBy` with `refinedBy_dropK`)
are lifted into a loop that emits (`chooseIfNone_resolve`, `drop_loop`), through the congruences of
`FVM.Core.Choice.Congruence`, which `FVM.Tests.Core.Choice.Congruence` tests on their own:

* an internal choice may be resolved (`choose_refinedBy_const`), an environment answer may not be
  fixed (`env_not_refinedBy_const`); the choices among computations (`either`, `chooseDef`) may be
  resolved too, and a choice among relocatable definitions is relocatable (`reloc_chooseDef`); the
  behaviour-set view, both ways;
* environment answers cannot be re-aligned: two of them read in the other order
  (`envSwap_not_refinedBy`), or one unused answer more, in either direction
  (`dropEnv_not_refinedBy`, `not_refinedBy_dropEnv`), give no refinement;
* a missing value resolved to a constant inside the loop (`chooseIfNone_resolve`);
* dropping an unused internal choice, both directions, inside the loop (`drop_loop`), and
  transitivity (`RefinedBy.trans`);
* an internal choice and an environment answer taken in the other order: the runs are equal at
  every oracle (`bump_comm`), and the two programs refine each other (`swap_ie`, `swap_ei`);
* a frame semantics with relocatable primitives refines itself call by call (`callBig_refl`);
* safety along a refinement (`triple_of_refines`);
* the strength of a refinement: every target refines a source that, from every start state and
  under every environment oracle, reaches an outcome of the class `U` under some resolution of its
  internal choices (`reachesUB_refinedBy_any`), so what a refinement says depends on the class
  (`trap_not_refinedBy_const`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Choice.Refine

open FVM FVM.SemM FVM.HasTicks

inductive Out where
  | ub
  | trap
  deriving DecidableEq

/-- The class of outcomes read as any behaviour: `ub` only. -/
abbrev U : Out → Prop := (· = .ub)

abbrev M := SemM Out Ticks Nat

/-! ## Internal choices may be resolved; environment answers may not -/

/-- An internal choice may be resolved to a constant: the source picks the oracle that answers 7. -/
theorem choose_refinedBy_const : RefinedBy U Eq IntEqv (chooseInt : M Nat) (pure 7) := by
  intro env ss st hst i
  refine ⟨fun _ => 7, .inr ?_⟩
  rw [chooseInt, run_choose, run_pure]
  exact ⟨rfl, rfl, intEqv_bump_int_left.mpr hst⟩

/-- An environment answer may not be fixed: the environment oracle is shared, so under the
environment oracle that answers 0 the source returns 0 whatever its internal oracle. -/
theorem env_not_refinedBy_const : ¬ RefinedBy U Eq IntEqv (chooseEnv : M Nat) (pure 7) := by
  intro h
  obtain ⟨i', h'⟩ := h (fun _ => 0) {} {} (IntEqv.refl _) (fun _ => 0)
  rw [chooseEnv, run_choose, run_pure] at h'
  rcases h' with h' | h'
  · exact h'
  · exact absurd h'.2.1 (by simp [Orc.get])

/-- Two environment answers, returned in the order they are read. -/
def envInOrder : M (Nat × Nat) := chooseEnv >>= fun x => chooseEnv >>= fun y => pure (x, y)

/-- The same two answers, read in the other order. -/
def envSwapped : M (Nat × Nat) := chooseEnv >>= fun y => chooseEnv >>= fun x => pure (x, y)

/-- Environment answers cannot be re-aligned: read in the other order, the two answers give no
refinement. Under the environment oracle that answers `0` and then `1`, the source returns `(0, 1)`
and the target `(1, 0)`, whatever the internal oracles. -/
theorem envSwap_not_refinedBy : ¬ RefinedBy U Eq IntEqv envInOrder envSwapped := by
  intro h
  obtain ⟨i', h'⟩ := h (fun j => j) {} {} (IntEqv.refl _) (fun _ => 0)
  rw [envInOrder, envSwapped, run_bind_ok (run_choose _ _ _), T.prepend_nil,
    run_bind_ok (run_choose _ _ _), T.prepend_nil, run_pure, run_bind_ok (run_choose _ _ _),
    T.prepend_nil, run_bind_ok (run_choose _ _ _), T.prepend_nil, run_pure] at h'
  rcases h' with h' | h'
  · exact h'
  · simp [Match, Orc.get] at h'

/-- An unused environment answer before `k`. -/
def dropEnv (k : M Nat) : M Nat := chooseEnv >>= fun _ => k

/-- A program with one unused environment answer more is not refined by the program without it:
under the environment oracle that answers `0` and then `1`, the target returns `0` and the source
`1`, since its answer comes one index later. Dropping an unused internal choice is a refinement
(`dropK_refinedBy`). -/
theorem dropEnv_not_refinedBy : ¬ RefinedBy U Eq IntEqv (dropEnv chooseEnv) chooseEnv := by
  intro h
  obtain ⟨i', h'⟩ := h (fun j => j) {} {} (IntEqv.refl _) (fun _ => 0)
  rw [dropEnv, run_bind_ok (run_choose _ _ _), T.prepend_nil, run_choose, run_choose] at h'
  rcases h' with h' | h'
  · exact h'
  · simp [Match, Orc.get] at h'

/-- Nor the other way round: the program without the unused environment answer is not refined by
the one with it (`refinedBy_dropK` for the internal choice). -/
theorem not_refinedBy_dropEnv : ¬ RefinedBy U Eq IntEqv chooseEnv (dropEnv chooseEnv) := by
  intro h
  obtain ⟨i', h'⟩ := h (fun j => j) {} {} (IntEqv.refl _) (fun _ => 0)
  rw [dropEnv, run_bind_ok (run_choose _ _ _), T.prepend_nil, run_choose, run_choose] at h'
  rcases h' with h' | h'
  · exact h'
  · simp [Match, Orc.get] at h'

/-- The behaviour-set view of `choose_refinedBy_const`. -/
example (env : Oracle) (s : Ticks) (b : Res Out Ticks Nat Nat) :
    Beh U (pure 7 : M Nat) env s b → Beh U (chooseInt : M Nat) env s b :=
  beh_of_refines choose_refinedBy_const env s b

/-- The converse, for a relocatable source (`refines_of_beh`): the two views give the same
refinement. -/
example : RefinedBy U Eq IntEqv (chooseInt : M Nat) (pure 7) :=
  refines_of_beh (reloc_choose .int) fun env s b => beh_of_refines choose_refinedBy_const env s b

/-- The internal bit of `either` may be resolved: the oracle that answers `0` takes the second
branch. -/
example : RefinedBy U Eq IntEqv (either .int (pure 1) (pure 2) : M Nat) (pure 2) := by
  intro env ss st hst i
  exact ⟨fun _ => 0, .inr ⟨rfl, rfl, intEqv_bump_int_left.mpr hst⟩⟩

/-- So may the choice among definitions of `chooseDef`: the oracle that answers `1` runs the second
one. -/
example : RefinedBy U Eq IntEqv (chooseDef .int [pure 1, pure 2] (by simp) : M Nat) (pure 2) := by
  intro env ss st hst i
  exact ⟨fun _ => 1, .inr ⟨rfl, rfl, intEqv_bump_int_left.mpr hst⟩⟩

/-- A choice among relocatable definitions is relocatable (`reloc_chooseDef`), even when one of
them chooses. -/
example : Reloc (chooseDef .int [pure 1, chooseInt] (by simp) : M Nat) :=
  reloc_chooseDef .int _ _ fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact reloc_pure _
    · exact reloc_choose .int

/-! ## A loop context that emits -/

/-- One block: run `op`, emit its result, count down. -/
def blockCtx (op : M Nat) (n : Nat) : M (Nat ⊕ Unit) :=
  op >>= fun x => emit x >>= fun _ => pure (if n = 0 then .inr () else .inl (n - 1))

/-- `n + 1` iterations of the block. -/
def loopCtx (op : M Nat) (n : Nat) : M Unit := iter (blockCtx op) n

theorem reloc_tail (x : Nat) (n : Nat) :
    Reloc (emit x >>= fun _ => pure (if n = 0 then .inr () else .inl (n - 1)) : M (Nat ⊕ Unit)) :=
  reloc_bind (reloc_emit _) fun _ => reloc_pure _

theorem reloc_blockCtx {op : M Nat} (hop : Reloc op) (n : Nat) : Reloc (blockCtx op n) :=
  reloc_bind hop fun x => reloc_tail x n

theorem sumRel_refl {S R : Type} (a : S ⊕ R) : SumRel (@Eq S) (@Eq R) a a := by
  cases a <;> rfl

/-- **Context congruence**: a local refinement lifts through bind and the loop. -/
theorem ctx_congr {op op' : M Nat} (hop : Reloc op) (h : RefinedBy U Eq IntEqv op op') (n : Nat) :
    RefinedBy U Eq IntEqv (loopCtx op n) (loopCtx op' n) := by
  refine refines_iter (reloc_blockCtx hop) (fun a b hab => ?_) n n rfl
  subst hab
  refine refines_bind hop (fun x => reloc_tail x a) h fun x x' hx => ?_
  subst hx
  exact refines_refl sumRel_refl (reloc_tail x a)

/-! ## A missing value resolved to a constant -/

/-- `chooseIfNone`: a missing value (`none`) becomes an internal choice. -/
def chooseIfNone : Option Nat → M Nat
  | none => chooseInt
  | some v => pure v

theorem reloc_chooseIfNone (a : Option Nat) : Reloc (chooseIfNone a) := by
  cases a
  · exact reloc_choose .int
  · exact reloc_pure _

/-- `chooseIfNone` is monotone in the order where a missing value is below every value
(`none ⊑ some v`). -/
theorem refines_chooseIfNone {a b : Option Nat} (h : a = none ∨ a = b) :
    RefinedBy U Eq IntEqv (chooseIfNone a) (chooseIfNone b) := by
  rcases h with rfl | rfl
  · cases b with
    | none => exact refines_refl (fun _ => rfl) (reloc_chooseIfNone none)
    | some v =>
      intro env ss st hst i
      refine ⟨fun _ => v, .inr ?_⟩
      rw [chooseIfNone, chooseIfNone, chooseInt, run_choose, run_pure]
      exact ⟨rfl, rfl, intEqv_bump_int_left.mpr hst⟩
  · exact refines_refl (fun _ => rfl) (reloc_chooseIfNone _)

/-- A missing value resolved to `7`, inside the emitting loop. -/
theorem chooseIfNone_resolve (n : Nat) :
    RefinedBy U Eq IntEqv (loopCtx (chooseIfNone none) n) (loopCtx (pure 7) n) :=
  ctx_congr (reloc_chooseIfNone none) (refines_chooseIfNone (b := some 7) (.inl rfl)) n

/-! ## Dropping an unused internal choice -/

def dropK (k : M Nat) : M Nat := chooseInt >>= fun _ => k

theorem run_dropK (k : M Nat) (o : Orc) (s : Ticks) :
    (dropK k).run o s = k.run o (bump s .int) := by
  rw [dropK, run_bind_ok (run_choose _ _ _), T.prepend_nil]

theorem dropK_refinedBy {k : M Nat} (hk : Reloc k) : RefinedBy U Eq IntEqv (dropK k) k := by
  intro env ss st hst i
  refine ⟨fun j => i (tick st .int + (j - (tick ss .int + 1))), .inr ?_⟩
  rw [run_dropK]
  exact hk.match_shift (fun _ => rfl) (intEqv_bump_int_left.mpr hst) (fun j => by
    simp only [tick_bump_self]; congr 2; omega)

theorem refinedBy_dropK {k : M Nat} (hk : Reloc k) : RefinedBy U Eq IntEqv k (dropK k) := by
  intro env ss st hst i
  refine ⟨fun j => i (tick st .int + 1 + (j - tick ss .int)), .inr ?_⟩
  rw [run_dropK]
  exact hk.match_shift (fun _ => rfl) (intEqv_bump_int_right.mpr hst) (fun j => by
    simp only [tick_bump_self]; congr 1; omega)

theorem reloc_dropK {k : M Nat} (hk : Reloc k) : Reloc (dropK k) :=
  reloc_bind (reloc_choose .int) fun _ => hk

/-- Transitivity (`RefinedBy.trans`): dropping the unused choice and then resolving the remaining
one to `7`. -/
example : RefinedBy U Eq IntEqv (dropK chooseInt) (pure 7) :=
  RefinedBy.trans (Rv := Eq) (Rs := IntEqv) (fun _ _ _ => Eq.trans) IntEqv.refl
    (fun _ _ _ => IntEqv.trans) (dropK_refinedBy (reloc_choose .int)) choose_refinedBy_const

/-- Dropping an unused choice inside the loop, both directions: equal behaviour sets. -/
theorem drop_loop (n : Nat) :
    RefinedBy U Eq IntEqv (loopCtx (dropK chooseInt) n) (loopCtx chooseInt n) ∧
    RefinedBy U Eq IntEqv (loopCtx chooseInt n) (loopCtx (dropK chooseInt) n) :=
  ⟨ctx_congr (reloc_dropK (reloc_choose .int)) (dropK_refinedBy (reloc_choose .int)) n,
   ctx_congr (reloc_choose .int) (refinedBy_dropK (reloc_choose .int)) n⟩

/-! ## An internal choice and an environment answer in the other order -/

/-- Internal choice first, then the environment answer. -/
def swapIE (f : Nat → Nat → M Nat) : M Nat :=
  chooseInt >>= fun x => chooseEnv >>= fun y => f x y

/-- Environment answer first, then the internal choice. -/
def swapEI (f : Nat → Nat → M Nat) : M Nat :=
  chooseEnv >>= fun y => chooseInt >>= fun x => f x y

theorem run_swapIE (f : Nat → Nat → M Nat) (o : Orc) (s : Ticks) :
    (swapIE f).run o s =
      (f (o.int (tick s .int)) (o.env (tick s .env))).run o (bump (bump s .int) .env) := by
  rw [swapIE, run_bind_ok (run_choose _ _ _), T.prepend_nil, run_bind_ok (run_choose _ _ _),
    T.prepend_nil]
  simp

theorem run_swapEI (f : Nat → Nat → M Nat) (o : Orc) (s : Ticks) :
    (swapEI f).run o s =
      (f (o.int (tick s .int)) (o.env (tick s .env))).run o (bump (bump s .int) .env) := by
  rw [swapEI, run_bind_ok (run_choose _ _ _), T.prepend_nil, run_bind_ok (run_choose _ _ _),
    T.prepend_nil, bump_comm]
  simp

/-- The two orders read the same answers and reach counters equal by `bump_comm`, so they refine
each other once the source re-aligns its internal oracle. -/
theorem swap_ref {f : Nat → Nat → M Nat} (hf : ∀ x y, Reloc (f x y)) (src tgt : M Nat)
    (hs : ∀ o s, src.run o s =
      (f (o.int (tick s .int)) (o.env (tick s .env))).run o (bump (bump s .int) .env))
    (ht : ∀ o s, tgt.run o s =
      (f (o.int (tick s .int)) (o.env (tick s .env))).run o (bump (bump s .int) .env)) :
    RefinedBy U Eq IntEqv src tgt := by
  intro env ss st hst i
  refine ⟨fun j => i (tick st .int + (j - tick ss .int)), .inr ?_⟩
  rw [hs, ht]
  simp only [Nat.sub_self, Nat.add_zero, hst.tick_env]
  refine (hf _ _).match_shift (fun _ => rfl) ((intEqv_bump_int_left.mpr
    (intEqv_bump_int_right.mpr hst)).bump_env) (fun j => ?_)
  simp only [tick_bump_env_int, tick_bump_self]
  congr 1; omega

theorem swap_ie {f : Nat → Nat → M Nat} (hf : ∀ x y, Reloc (f x y)) :
    RefinedBy U Eq IntEqv (swapIE f) (swapEI f) :=
  swap_ref hf _ _ (run_swapIE f) (run_swapEI f)

theorem swap_ei {f : Nat → Nat → M Nat} (hf : ∀ x y, Reloc (f x y)) :
    RefinedBy U Eq IntEqv (swapEI f) (swapIE f) :=
  swap_ref hf _ _ (run_swapEI f) (run_swapIE f)

/-- At fixed oracles and counters the two orders read each oracle at the same index, so their runs
agree; they differ only in the order of the two reads. -/
example (f : Nat → Nat → M Nat) (o : Orc) (s : Ticks) :
    (swapIE f).run o s = (swapEI f).run o s := by
  rw [run_swapIE, run_swapEI]

/-! ## Calls -/

/-- Any frame semantics with relocatable primitives refines itself call-wise. -/
theorem callBig_refl {C Fr R : Type} (F : FrameSem M C Fr R) (hi : ∀ c, Reloc (F.init c))
    (hf : ∀ f, Reloc (F.fstep f)) (hr : ∀ f r, Reloc (F.resume f r)) (c : C) :
    RefinedBy U Eq IntEqv (callBig F c) (callBig F c) := by
  refine refines_callBig (RC := Eq) (RF := Eq) (Rv := Eq) ⟨?_, ?_, ?_, hi, hf, hr⟩ c c rfl
  · rintro c _ rfl; exact refines_refl (fun _ => rfl) (hi c)
  · rintro f _ rfl
    refine refines_refl (fun x => ?_) (hf f)
    rcases x with _ | _ | ⟨_, _⟩ <;> simp [FrameStepRel]
  · rintro f _ r _ rfl rfl; exact refines_refl sumRel_refl (hr f r)

/-! ## Safety along a refinement -/

/-- A safety property proved on the source: at every oracle, the missing value resolved by an
internal choice never ends with `ub`, and terminates. -/
theorem chooseIfNone_safe : Triple (chooseIfNone none) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (((fun e _ _ => e ≠ .ub), DivPost.total) : SemM.EPost Out Ticks Nat) :=
  (triple_iff _ _ _ _).mpr fun o s h _ => by
    rw [wp_eq, chooseIfNone, chooseInt, run_choose]; trivial

/-- `triple_of_refines`: the same property holds of the target `pure 7`, which refines the
source. -/
example : Triple (pure 7 : M Nat) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (((fun e _ _ => e ≠ .ub), DivPost.total) : SemM.EPost Out Ticks Nat) :=
  triple_of_refines (refines_chooseIfNone (b := some 7) (.inl rfl)) (fun _ _ _ h => h)
    (fun _ _ st _ _ => ⟨st, IntEqv.refl st, fun _ => trivial⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) chooseIfNone_safe

/-! ## The strength of a refinement

Every target refines a source that, from every start state and under every environment oracle,
reaches an outcome of the class `U` under some resolution of its internal choices: such a source
admits every behaviour. So how much a refinement says depends on
which outcomes the class holds; a class that holds more outcomes makes refinements weaker. -/

/-- A source that ends with `ub` when its internal choice answers `0`. -/
def reachesUB : M Nat := chooseInt >>= fun x => if x = 0 then throw .ub else pure x

/-- **The limit**: every target refines `reachesUB`, for any relation on values. The source picks
the oracle that answers `0`. -/
theorem reachesUB_refinedBy_any {β : Type} (Rv : Nat → β → Prop) (tgt : M β) :
    RefinedBy U Rv IntEqv reachesUB tgt :=
  fun _ _ _ _ _ => ⟨fun _ => 0, .inl rfl⟩

/-- An unrelated target, which emits `42` and never ends, refines it. -/
example : RefinedBy U Eq IntEqv reachesUB (emit 42 >>= fun _ => SemM.bot : M Nat) :=
  reachesUB_refinedBy_any Eq _

/-- A source that ends with `trap`, outside the class `U`, is not refined by `pure 7`: its outcome
must be matched. -/
theorem trap_not_refinedBy_const : ¬ RefinedBy U Eq IntEqv (throw .trap : M Nat) (pure 7) := by
  intro h
  obtain ⟨_, h'⟩ := h (fun _ => 0) {} {} (IntEqv.refl _) (fun _ => 0)
  rcases h' with h' | h'
  · exact Out.noConfusion (h' : Out.trap = Out.ub)
  · exact (h' : False)

/-- With a class of outcomes that also holds `trap`, the same source is refined by every target. -/
example {β : Type} (tgt : M β) : RefinedBy (fun _ => True) (fun (_ : Nat) (_ : β) => True) IntEqv
    (throw .trap : M Nat) tgt :=
  fun _ _ _ _ i => ⟨i, .inl trivial⟩

end FVM.Tests.Core.Choice.Refine
