import FVM.Core.Trace.Adequacy
import FVM.Core.Machine.SmallStep
import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Trace.Adequacy`

On the monad `SemT` over the trace base, with no oracle reader (`TT := SemT String Unit Nat`):
* the big step and the machine are the run of the machine's step sequence (`SemT.callBig_run_eq`,
  `SemT.runM_run_eq`); checked by evaluation (`#guard`): the big step and the step sequence agree
  on halting and aborting calls;
* the toy language's primitives never diverge (`toy_primsNoDiv`), the part of rule 2 that adequacy
  uses, and so do those of a small frame semantics, through total-correctness triples
  (`FrameSem.primsNoDiv_of_triples`);
* every call is classified; `spin` reaches a silent divergence (finite trace), `fact` does not,
  which `SemT.callBig_not_reachesSilentDiv_iff_wp` and
  `SemT.callBig_not_reachesSilentDiv_of_total` read off the big step's `wp`, and a total `wp` makes
  the step sequence halt (`SemT.callBig_halts_of_wp_total`);
* a machine step read off its primitive's run (`SemT.machineStep_eq_of_run`,
  `SemT.machineStep_exec_eq`) and its depth change (`SemT.machineStep_depth`, `UpByOne`);
* rule 2 cannot be left out: a frame semantics whose `fstep` runs its own emitting loop makes the
  machine's step on pairs diverge, which the step sequence reads as a silent self-loop (it reaches
  a silent divergence) while the run has an infinite trace;
* on `SemT`, the fixpoint of a step whose runs have no gap has none (`SemT.iter_gapFree`);
* the fixpoint of a step on `T` halts exactly when the event step read off it does
  (`iter_of_halts_toTStep`, `halts_toTStep_of_iter`, `iter_eq_ret_iff_halts`), also for a step
  that diverges, from which neither halts.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Trace.Adequacy

open FVM FVM.Tests.Core.Machine.Toy

/-- The monad `SemT` over the trace base, with no oracle reader: abort is an outcome, `tick v`
emits `v`. -/
abbrev TT := SemT String Unit Nat

instance : ToyEff TT where
  fail w := throw w
  tick v := SemT.emit v
  fail_bind _ _ := rfl

/-- The toy language over `TT`. -/
abbrev F : FrameSem TT Call Frame Nat := sem prog

/-- A halted run, observed: its events and its result or outcome (the state is `()`). -/
def obsT (x : T Nat (Except String Nat × Unit)) : Option (List Nat × (String ⊕ Nat)) :=
  x.toOption.map fun (l, r, _) => (l, match r with | .ok v => .inr v | .error e => .inl e)

/-- A big-step call, observed. -/
def obsCall (c : Call) : Option (List Nat × (String ⊕ Nat)) := obsT ((callBig F c).run ())

/-- The same call as the run of the machine's step sequence. -/
def obsSteps (c : Call) : Option (List Nat × (String ⊕ Nat)) :=
  obsT ((SemT.machineStep F).run (.call c [], ()))

/-! ## Adequacy on concrete runs -/

#guard obsCall (0, [3]) == some ([1, 1, 2], .inr 6)
#guard obsSteps (0, [3]) == some ([1, 1, 2], .inr 6)
#guard obsSteps (3, [3]) == obsCall (3, [3])
#guard obsCall (5, []) == some ([], .inl "no block")
#guard obsSteps (5, []) == some ([], .inl "no block")
#guard obsSteps (9, []) == some ([], .inl "no function")

-- The first machine step of `fact 2` is silent and enters its frame.
#guard match SemT.machineStep F (.call (0, [2]) [], ()) with
  | ([], .inl (.exec fr [], ())) => fr.fn == 0 && fr.blk == 0 && fr.pc == 0
  | _ => false

/-! ## Rule 2 for the toy language -/

theorem noDiv_fstep (fr : Frame) : (fstep prog fr : TT _).NoDiv := by
  unfold fstep
  split
  · exact SemT.noDiv_throw _
  · split
    · rename_i i _
      cases i with
      | op => exact SemT.noDiv_pure _
      | tick => exact SemT.noDiv_bind (SemT.noDiv_emit _) fun _ => SemT.noDiv_pure _
      | call => exact SemT.noDiv_pure _
    · exact SemT.noDiv_pure _

theorem noDiv_init (c : Call) : (init prog c : TT _).NoDiv := by
  unfold init
  split
  · exact SemT.noDiv_throw _
  · exact SemT.noDiv_pure _

/-- **Rule 2 holds**: the toy's primitives are call-free and loop-free, so they never diverge. -/
theorem toy_primsNoDiv : F.PrimsNoDiv where
  init c := noDiv_init c
  fstep fr := noDiv_fstep fr
  resume _ _ := SemT.noDiv_pure _

example (c : Call) (s₀ : Unit) :
    (callBig F c).run s₀ = (SemT.machineStep F).run (.call c [], s₀) :=
  SemT.callBig_run_eq toy_primsNoDiv c s₀

example (s : MState Call Frame Nat) (s₀ : Unit) :
    (runM F s).run s₀ = (SemT.machineStep F).run (s, s₀) :=
  SemT.runM_run_eq toy_primsNoDiv s s₀

example (c : Call) :
    (∃ u, (callBig F c).run () = .div u) ↔ (SemT.machineStep F).Diverges (.call c [], ()) :=
  SemT.callBig_div_iff toy_primsNoDiv c ()

example (s : MState Call Frame Nat) :
    (∃ u, (runM F s).run () = .div u) ↔ (SemT.machineStep F).Diverges (s, ()) :=
  SemT.runM_div_iff toy_primsNoDiv s ()

example (c : Call) := SemT.callBig_classify toy_primsNoDiv c ()
example (s : MState Call Frame Nat) := SemT.runM_classify toy_primsNoDiv s ()

/-- `fact 2` halts, and its step sequence is a finite `Halts` with the run's trace: read off the
fixpoint, which a finite prefix computes. -/
theorem fact2_halts :
    (SemT.machineStep F).Halts (.call (0, [2]) [], ()) [1, 1] (.ok 2, ()) := by
  refine (SemT.callBig_ret_iff toy_primsNoDiv _ _ _ _).mp ?_
  -- the run is a finished machine prefix: no fixpoint is unfolded by evaluation
  have : (runM F (.call (0, [2]) [])) =
      (iterN (mstep F) 40 (.call (0, [2]) []) >>= kont (runM F)) :=
    iter_eq_iterN _ 40 _
  rw [← runM_call_nil, this]
  rfl

/-- **`spin` reaches a silent divergence**: its step sequence ends in a silent self-loop. -/
theorem spin_reachesSilentDiv : (SemT.machineStep F).ReachesSilentDiv (.call (4, []) [], ()) := by
  let fr : Frame := ⟨4, 0, 0, initRegs [], 0⟩
  have h₀ : SemT.machineStep F (.call (4, []) [], ()) = ([], .inl (.exec fr [], ())) := rfl
  have h₁ : SemT.machineStep F (.exec fr [], ()) = ([], .inl (.exec fr [], ())) := rfl
  refine ⟨[], (.exec fr [], ()), .next _ _ _ [] [] h₀ (.refl _), ?_⟩
  exact TStep.SilentForever.coinduct _ (fun p => p = (.exec fr [], ())) (fun p hp => by
    subst hp; exact ⟨_, h₁, rfl⟩) _ rfl

/-- ... so its big-step call diverges with a finite trace. -/
example : ∃ t, (callBig F (4, [])).run () = .div (Str.ofList t) :=
  (SemT.callBig_reachesSilentDiv_iff_finite toy_primsNoDiv _ ()).mp spin_reachesSilentDiv

/-- `fact 2` reaches none: it halts. -/
example : ¬ (SemT.machineStep F).ReachesSilentDiv (.call (0, [2]) [], ()) := by
  rw [SemT.callBig_not_reachesSilentDiv_iff_wp toy_primsNoDiv, SemT.wp_true_iff]
  rw [(SemT.callBig_ret_iff toy_primsNoDiv _ _ _ _).mpr fact2_halts]
  trivial

/-- ... which a total-correctness `wp` on the big step also shows. -/
example : ¬ (SemT.machineStep F).ReachesSilentDiv (.call (0, [2]) [], ()) := by
  refine SemT.callBig_not_reachesSilentDiv_of_total toy_primsNoDiv _ () (Q := fun _ _ _ => True)
    (EU := fun _ _ _ => True) ?_
  rw [SemT.wp_eq, (SemT.callBig_ret_iff toy_primsNoDiv _ _ _ _).mpr fact2_halts]
  trivial

/-- ... and makes the step sequence halt, with no outcome, since the outcome postcondition is
`False` (`SemT.callBig_halts_of_wp_total`). -/
example : ∃ t r, (SemT.machineStep F).Halts (.call (0, [2]) [], ()) t r ∧
    ∀ e s, r = (.error e, s) → False := by
  refine SemT.callBig_halts_of_wp_total toy_primsNoDiv (EU := fun _ _ _ => False) ?_
  rw [SemT.wp_eq, (SemT.callBig_ret_iff toy_primsNoDiv _ _ _ _).mpr fact2_halts]
  trivial

/-! ## Rule 2 from total-correctness triples -/

/-- A frame semantics whose call emits its argument and returns it. -/
def Femit : FrameSem TT Nat Nat Nat where
  init c := do SemT.emit c; pure c
  fstep fr := pure (.inr (.inl fr))
  resume _ r := pure (.inr r)

/-- The trivial total-correctness triple of a computation that never diverges. -/
theorem triple_true {α : Type} (x : TT α) (hx : SemT.NoDiv x) :
    Triple x (fun _ _ => True) (fun _ _ _ => True) ((fun _ _ _ => True), DivPost.total) :=
  (SemT.triple_iff _ _ _ _).mpr fun s _ _ => by
    rw [SemT.wp_eq]
    obtain ⟨l, ⟨r, s'⟩, h⟩ := hx s
    rw [h]; cases r <;> trivial

theorem Femit_primsNoDiv : Femit.PrimsNoDiv :=
  FrameSem.primsNoDiv_of_triples Femit (fun _ => triple_true _ fun _ => ⟨_, _, rfl⟩)
    (fun _ => triple_true _ fun _ => ⟨_, _, rfl⟩) (fun _ _ => triple_true _ fun _ => ⟨_, _, rfl⟩)

/-- `noDiv_of_triple` turns the triple back into `NoDiv`. -/
example : SemT.NoDiv (Femit.init 3) :=
  SemT.noDiv_of_triple (triple_true _ fun _ => ⟨_, _, rfl⟩)

#guard obsT ((callBig Femit 5).run ()) == some ([5], .inr 5)
#guard obsT ((SemT.machineStep Femit).run (.call 5 [], ())) == some ([5], .inr 5)

example (c : Nat) : (callBig Femit c).run () = (SemT.machineStep Femit).run (.call c [], ()) :=
  SemT.callBig_run_eq Femit_primsNoDiv c ()

/-! ## A machine step read off its primitive's run -/

/-- The `tick 2` of `fact`'s recursive block, with `fact 1` in register 2. -/
def frTick : Frame := ⟨0, 2, 2, fun r => if r = 2 then 1 else 0, 2⟩

example (st : List Frame) :
    SemT.machineStep F (.exec frTick st, ()) =
      ([1], route ((Except.ok (Sum.inl frTick.next) : Except String _).map (execK st), ())) :=
  SemT.machineStep_exec_eq rfl

/-- Entering `fact 2`: a silent step from the call to its first frame. -/
theorem enter_step : SemT.machineStep F (.call (0, [2]) [], ()) =
    ([], .inl (.exec ⟨0, 0, 0, initRegs [2], 0⟩ [], ())) :=
  SemT.machineStep_eq_of_run (l := [])
    (r := .ok (.inl (.exec (⟨0, 0, 0, initRegs [2], 0⟩ : Frame) []))) (σ' := ()) rfl

/-- ... which changes the depth by at most one. -/
example := SemT.machineStep_depth F enter_step

example : (SemT.machineStep F).UpByOne (·.1.depth) := SemT.machineStep_upByOne F

/-! ## Rule 2 cannot be left out -/

/-- An unbounded loop that emits `0` forever. `Fbad`'s `fstep` runs it, which rule 2 forbids, so
that `fstep` never returns. -/
def serverLoop : TT Unit := do SemT.emit 0; serverLoop
partial_fixpoint

def Fbad : FrameSem TT Unit Unit Unit where
  init _ := pure ()
  fstep _ := do serverLoop; pure (.inr (.inl ()))
  resume _ _ := pure (.inl ())

theorem serverLoop_run (s : Unit) : serverLoop.run s = T.prepend [0] (serverLoop.run s) := by
  conv => lhs; rw [serverLoop]
  rfl

/-- The loop's run is a `div` whose trace is `0` at every index. -/
theorem serverLoop_div (s : Unit) : ∃ u, serverLoop.run s = .div u ∧ ∀ n, u n = some 0 := by
  have h := serverLoop_run s
  cases hr : serverLoop.run s with
  | ret l a => rw [hr] at h; simp at h
  | div u =>
    refine ⟨u, rfl, ?_⟩
    rw [hr] at h
    simp only [T.prepend_div, T.div.injEq] at h
    intro n
    induction n with
    | zero => rw [h]; rfl
    | succ k ih => rw [h]; simpa [Str.prepend_apply] using ih

/-- **Rule 2 cannot be left out**: the step sequence of `Fbad` (a diverging step read as a silent
self-loop) reaches a silent divergence, but the run's trace is infinite, so it is not "divergence
with a finite trace". -/
theorem primsNoDiv_cannot_be_left_out :
    (SemT.machineStep Fbad).ReachesSilentDiv (.call () [], ()) ∧
      ¬ ∃ t, (runM Fbad (.call () [])).run () = .div (Str.ofList t) := by
  obtain ⟨u, hu, hall⟩ := serverLoop_div ()
  have hstep : SemB.cstep (mstep Fbad) (.exec () [], ()) = .div u := by
    show route <$> ((serverLoop >>= fun _ => pure _) >>= fun x => pure _).run () = _
    rw [SemB.run_bind, SemB.run_bind, hu]; rfl
  have h₀ : SemT.machineStep Fbad (.call () [], ()) = ([], .inl (.exec () [], ())) := rfl
  have h₁ : SemT.machineStep Fbad (.exec () [], ()) = ([], .inl (.exec () [], ())) := by
    simp only [SemT.machineStep, toTStep, hstep]
  refine ⟨⟨[], _, .next _ _ _ [] [] h₀ (.refl _),
    TStep.SilentForever.coinduct _ (fun p => p = (.exec () [], ())) (fun p hp => by
      subst hp; exact ⟨_, h₁, rfl⟩) _ rfl⟩, ?_⟩
  rintro ⟨t, ht⟩
  have hrun : (runM Fbad (.call () [])).run () = .div u := by
    rw [runM, SemB.run_iter, iter_unfold]
    show (T.ret [] (Sum.inl ((MState.exec () [] : MState Unit Unit Unit), ())) >>= _) = _
    rw [T.ret_bind, T.prepend_nil, kont_inl, iter_unfold, hstep]; rfl
  rw [hrun] at ht; cases ht
  have := hall t.length
  rw [show Str.ofList t t.length = none by simp [Str.ofList, Str.prepend_apply]] at this
  cases this

/-! ## On `SemT`, the fixpoint of a step without gaps has none -/

/-- A loop whose step emits, or is `stuck` at `0` (a divergence with no event). -/
def stepS (n : Nat) : TT (Nat ⊕ Nat) :=
  if n = 0 then stuck else do SemT.emit n; pure (.inl (n - 1))

example (n : Nat) : (iter stepS n).GapFree := by
  refine SemT.iter_gapFree stepS (fun n s => ?_) n
  unfold stepS
  split
  · exact Str.GapFree.prepend [] (fun _ _ => rfl)
  · exact T.gapFree_ret _ _

/-! ## The fixpoint of a step halts exactly when its event step does -/

/-- A countdown on `T`: from `n > 0` it emits `n` and moves to `n - 1`; at `0` it ends with `0`. -/
def countdown (n : Nat) : T Nat (Nat ⊕ Nat) :=
  if n = 0 then .ret [] (.inr 0) else .ret [n] (.inl (n - 1))

/-- The event step read off `countdown` halts from `2` with the trace `[2, 1]`. -/
theorem countdown_halts : TStep.Halts (toTStep countdown) 2 [2, 1] 0 :=
  .next 2 1 [2] [1] 0 rfl (.next 1 0 [1] [] 0 rfl (.ret 0 [] 0 rfl))

-- The halt of the event step gives the fixpoint's value, which `iter` does not compute.
example : iter countdown 2 = .ret [2, 1] 0 := iter_of_halts_toTStep countdown_halts

-- The fixpoint's value, unfolded once, gives a halt of the event step.
example : TStep.Halts (toTStep countdown) 0 [] 0 :=
  halts_toTStep_of_iter (by rw [iter_unfold]; simp [countdown])

/-- A step that diverges at `0` (no `StepNoDiv`), which the event step reads as a silent step to the
same state. -/
def divAt0 (n : Nat) : T Nat (Nat ⊕ Nat) :=
  if n = 0 then .div (Str.ofList []) else .ret [n] (.inl (n - 1))

example : ¬ StepNoDiv divAt0 := fun h => by
  obtain ⟨l, y, hy⟩ := h 0
  simp [divAt0] at hy

example : toTStep divAt0 0 = ([], .inl 0) := rfl

-- Neither the fixpoint nor the event step halts from `1`: the iff needs no `StepNoDiv`.
example (t : List Nat) (y : Nat) : ¬ TStep.Halts (toTStep divAt0) 1 t y := by
  rw [← iter_eq_ret_iff_halts, iter_unfold]
  simp only [divAt0, Nat.one_ne_zero, ite_false, T.ret_bind, kont_inl]
  rw [iter_unfold]
  simp [divAt0]

end FVM.Tests.Core.Trace.Adequacy
