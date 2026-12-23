import FVM.Core.Choice.Congruence

/-!
# Tests for `FVM.Core.Choice.Congruence`

Refinement through bind, loops and calls, at concrete programs over `SemM Out Ticks Nat`. The
sources make internal choices where most targets use `7`. Every test discharges the side condition
on the source (`Reloc`) and none on the target:

* bind (`refines_bind`, `refines_map`): a choice and then an event; a target that is not
  relocatable (`readTick`) still refines through bind;
* loops (`refines_iter`): two loops over different loop states that go round in lockstep, related
  by a relation that is not equality; and two loops that never exit;
* calls (`refines_callBig`, `reloc_callBig`): a recursive frame semantics, at every depth;
* a loop whose body makes a call: the three congruences together;
* runs at concrete oracles (`#guard`): the source, at the oracles that answer `7`, runs as the
  target does; at other oracles it emits other events.
-/

namespace FVM.Tests.Core.Choice.Congruence

open FVM FVM.SemM FVM.HasTicks

inductive Out where
  | ub
  | trap
  deriving DecidableEq, Repr

/-- The class of outcomes read as any behaviour. -/
abbrev U : Out → Prop := (· = .ub)

abbrev M := SemM Out Ticks Nat

/-- What a test observes of a terminated run from the zero counters: the events, and the outcome
or the result. -/
def observe {α : Type} (x : M α) (o : Orc) : Option (List Nat × (Out ⊕ α)) :=
  (x.run o {}).toOption.map fun (l, r, _) =>
    (l, match r with | .ok a => .inr a | .error e => .inl e)

/-- The oracles that answer `7` to every internal choice. -/
def sevens : Orc := ⟨fun _ => 7, fun _ => 0⟩

/-- The oracles that answer the index to every internal choice. -/
def indices : Orc := ⟨fun j => j, fun _ => 0⟩

/-- An internal choice may be resolved to `7`. -/
theorem chooseInt_refinedBy_seven : RefinedBy U Eq IntEqv (chooseInt : M Nat) (pure 7) := by
  intro env ss st hst i
  refine ⟨fun _ => 7, .inr ?_⟩
  rw [chooseInt, run_choose, run_pure]
  exact ⟨rfl, rfl, intEqv_bump_int_left.mpr hst⟩

theorem sumRel_refl {S R : Type} (a : S ⊕ R) : SumRel (@Eq S) (@Eq R) a a := by
  cases a <;> rfl

/-! ## Bind -/

/-- Source: choose a value internally, then emit it. -/
def emitChosen : M Unit := chooseInt >>= fun x => emit x

theorem reloc_emitChosen : Reloc emitChosen :=
  reloc_bind (reloc_choose .int) fun x => reloc_emit x

/-- `refines_bind`: the first parts refine, the continuations are the same. -/
theorem emitChosen_refinedBy_emit : RefinedBy U Eq IntEqv emitChosen (emit 7) := by
  rw [show (emit 7 : M Unit) = pure 7 >>= fun x => emit x from (pure_bind _ _).symm]
  exact refines_bind (reloc_choose .int) (fun x => reloc_emit x) chooseInt_refinedBy_seven
    fun a _ hab => hab ▸ refines_refl (fun _ => rfl) (reloc_emit a)

#guard observe emitChosen sevens == some ([7], .inr ())
#guard observe emitChosen indices == some ([0], .inr ())
#guard observe (emit 7 : M Unit) Orc.zero == some ([7], .inr ())

/-- `refines_map`: related values, mapped by related functions. -/
example : RefinedBy U Eq IntEqv ((· * 2) <$> (chooseInt : M Nat)) ((· * 2) <$> pure 7) :=
  refines_map (reloc_choose .int) chooseInt_refinedBy_seven fun _ _ h => congrArg (· * 2) h

/-- The internal counter as a value: a target that is not relocatable (`not_reloc_readTick`). It
refines a source choice, since the source may pick the answer that equals the target's counter. -/
theorem chooseInt_refinedBy_readTick : RefinedBy U Eq IntEqv (chooseInt : M Nat) readTick := by
  intro env ss st hst i
  refine ⟨fun _ => st.int, .inr ?_⟩
  rw [chooseInt, run_choose, readTick_run]
  exact ⟨rfl, rfl, intEqv_bump_int_left.mpr hst⟩

/-- Bind asks nothing of the target: the target `readTick >>= emit` is not relocatable. -/
example : RefinedBy U Eq IntEqv emitChosen (readTick >>= fun x => emit x) :=
  refines_bind (reloc_choose .int) (fun x => reloc_emit x) chooseInt_refinedBy_readTick
    fun a _ hab => hab ▸ refines_refl (fun _ => rfl) (reloc_emit a)

/-- A run that reaches the class `U` still reaches it after any continuation (`isUB_bind`). -/
example (f : Nat → M Nat) (o : Orc) (s : Ticks) :
    isUB U (((throw .ub : M Nat) >>= f).run o s) :=
  isUB_bind (U := U) (x := (throw Out.ub : M Nat)) (f := f) (o := o) (s := s) rfl

/-! ## Loops -/

/-- Source loop: counts down from `a`, emitting the answer of an internal choice at each
iteration, and exits after the iteration at `0`. -/
def downStep (a : Nat) : M (Nat ⊕ Unit) :=
  emitChosen >>= fun _ => pure (if a = 0 then .inr () else .inl (a - 1))

/-- Target loop: counts up from `b`, emitting `7` at each iteration, and exits with `n` after the
iteration at `n`. -/
def upStep (n b : Nat) : M (Nat ⊕ Nat) :=
  emit 7 >>= fun _ => pure (if b = n then .inr b else .inl (b + 1))

theorem reloc_downStep (a : Nat) : Reloc (downStep a) :=
  reloc_bind reloc_emitChosen fun _ => reloc_pure _

/-- One iteration refines, from loop states whose sum is `n`: both continue, with states whose sum
is `n`, or both exit. -/
theorem downStep_refinedBy_upStep {n a b : Nat} (hab : a + b = n) :
    RefinedBy U (SumRel (fun a b => a + b = n) (fun _ r => r = n)) IntEqv (downStep a)
      (upStep n b) :=
  refines_bind reloc_emitChosen (fun _ => reloc_pure _) emitChosen_refinedBy_emit fun _ _ _ =>
    refines_pure (by
      by_cases ha : a = 0 <;> by_cases hb : b = n <;> simp only [ha, hb, ite_true, ite_false,
        SumRel] <;> omega)

/-- **`refines_iter`** at two loops over different states: the source counts down from `n`, the
target counts up from `0`, and the target's result is `n`. -/
theorem down_refinedBy_up (n : Nat) :
    RefinedBy U (fun _ r => r = n) IntEqv (iter downStep n) (iter (upStep n) 0) :=
  refines_iter (RL := fun a b => a + b = n) reloc_downStep
    (fun _ _ hab => downStep_refinedBy_upStep hab) n 0 (Nat.add_zero n)

#guard observe (iter downStep 2) sevens == some ([7, 7, 7], .inr ())
#guard observe (iter downStep 2) indices == some ([0, 1, 2], .inr ())
#guard observe (iter (upStep 2) 0) Orc.zero == some ([7, 7, 7], .inr 2)

/-- Source loop that never exits, emitting the answer of an internal choice at each iteration. -/
def spinChosen (_ : Unit) : M (Unit ⊕ Empty) := emitChosen >>= fun _ => pure (.inl ())

/-- Target loop that never exits, emitting `7` at each iteration. -/
def spinSeven (_ : Unit) : M (Unit ⊕ Empty) := emit 7 >>= fun _ => pure (.inl ())

/-- Two loops that never exit: the internal oracle that `refines_iter` picks for the source gives
it the target's infinite trace. -/
example : RefinedBy U (fun (_ _ : Empty) => True) IntEqv (iter spinChosen ()) (iter spinSeven ()) :=
  refines_iter (RL := fun _ _ => True)
    (fun _ => reloc_bind reloc_emitChosen fun _ => reloc_pure _)
    (fun _ _ _ => refines_bind reloc_emitChosen (fun _ => reloc_pure _) emitChosen_refinedBy_emit
      fun _ _ _ => by exact refines_pure trivial) () () trivial

/-! ## Calls -/

/-- A recursive frame semantics: the call `n + 1` emits the value `pick` gives, calls `n`, and
returns `n + 1` plus the callee's result; the call `0` returns `0`. -/
def sumCalls (pick : M Nat) : FrameSem M Nat Nat Nat where
  init n := pure n
  fstep
    | 0 => pure (.inr (.inl 0))
    | f + 1 => pick >>= fun x => emit x >>= fun _ => pure (.inr (.inr (f, f + 1)))
  resume f r := pure (.inr (f + r))

theorem reloc_fstep {pick : M Nat} (hp : Reloc pick) (f : Nat) : Reloc ((sumCalls pick).fstep f) :=
  match f with
  | 0 => reloc_pure _
  | _ + 1 => reloc_bind hp fun x => reloc_bind (reloc_emit x) fun _ => reloc_pure _

theorem rStep_refl (x : Nat ⊕ (Nat ⊕ (Nat × Nat))) :
    FrameStepRel (@Eq Nat) (@Eq Nat) (@Eq Nat) x x := by
  rcases x with _ | _ | ⟨_, _⟩ <;> simp [FrameStepRel]

/-- The frame-wise refinement: `init` and `resume` are the same, `fstep` refines by
`refines_bind`. -/
theorem sumCalls_frameRefinedBy :
    FrameRefinedBy (@Eq Nat) (@Eq Nat) (@Eq Nat) U IntEqv (sumCalls chooseInt)
      (sumCalls (pure 7)) where
  init := by rintro c _ rfl; exact refines_refl (fun _ => rfl) (reloc_pure _)
  fstep := by
    rintro f _ rfl
    match f with
    | 0 => exact refines_refl rStep_refl (reloc_pure _)
    | f + 1 =>
      exact refines_bind (reloc_choose .int)
        (fun x => reloc_bind (reloc_emit x) fun _ => reloc_pure _) chooseInt_refinedBy_seven
        fun a _ hab => hab ▸ refines_refl rStep_refl
          (reloc_bind (reloc_emit a) fun _ => reloc_pure _)
  resume := by rintro f _ r _ rfl rfl; exact refines_refl sumRel_refl (reloc_pure _)
  reloc_init _ := reloc_pure _
  reloc_fstep := reloc_fstep (reloc_choose .int)
  reloc_resume _ _ := reloc_pure _

/-- **`refines_callBig`**: every call refines, through any depth of recursion. -/
theorem sumCalls_refinedBy (n : Nat) :
    RefinedBy U Eq IntEqv (callBig (sumCalls chooseInt) n) (callBig (sumCalls (pure 7)) n) :=
  refines_callBig sumCalls_frameRefinedBy n n rfl

/-- **`reloc_callBig`**: every source call is relocatable, as the loop of the next section needs. -/
theorem reloc_sumCalls (n : Nat) : Reloc (callBig (sumCalls chooseInt) n) :=
  reloc_callBig (fun _ => reloc_pure _) (reloc_fstep (reloc_choose .int))
    (fun _ _ => reloc_pure _) n

#guard observe (callBig (sumCalls chooseInt) 3) sevens == some ([7, 7, 7], .inr 6)
#guard observe (callBig (sumCalls chooseInt) 3) indices == some ([0, 1, 2], .inr 6)
#guard observe (callBig (sumCalls (pure 7)) 3) Orc.zero == some ([7, 7, 7], .inr 6)

/-! ## A loop whose body makes a call -/

/-- One iteration: call `sumCalls pick` on the loop counter, emit the result, count down. -/
def callLoopStep (pick : M Nat) (k : Nat) : M (Nat ⊕ Unit) :=
  callBig (sumCalls pick) k >>= fun r =>
    emit r >>= fun _ => pure (if k = 0 then .inr () else .inl (k - 1))

theorem reloc_tail (r k : Nat) :
    Reloc (emit r >>= fun _ => pure (if k = 0 then .inr () else .inl (k - 1)) : M (Nat ⊕ Unit)) :=
  reloc_bind (reloc_emit r) fun _ => reloc_pure _

/-- **Through a loop and a call**: `refines_iter` on the loop, `refines_bind` on its body,
`refines_callBig` on the call in the body; `reloc_callBig` gives the source body's side
condition. -/
theorem callLoop_refinedBy (n : Nat) :
    RefinedBy U Eq IntEqv (iter (callLoopStep chooseInt) n) (iter (callLoopStep (pure 7)) n) :=
  refines_iter (RL := Eq) (fun k => reloc_bind (reloc_sumCalls k) fun r => reloc_tail r k)
    (fun k _ hk => hk ▸ refines_bind (reloc_sumCalls k) (fun r => reloc_tail r k)
      (sumCalls_refinedBy k) fun r _ hr => hr ▸ refines_refl sumRel_refl (reloc_tail r k))
    n n rfl

-- `2`: two internal choices and the result `3`; `1`: one choice and `1`; `0`: the result `0`.
#guard observe (iter (callLoopStep chooseInt) 2) sevens == some ([7, 7, 3, 7, 1, 0], .inr ())
#guard observe (iter (callLoopStep chooseInt) 2) indices == some ([0, 1, 3, 2, 1, 0], .inr ())
#guard observe (iter (callLoopStep (pure 7)) 2) Orc.zero == some ([7, 7, 3, 7, 1, 0], .inr ())

end FVM.Tests.Core.Choice.Congruence
