import LLVM2Lean.IR.Concurrency.Bind.StepShape
import Equiv.Whole.StartLinkActsUWalk
import Equiv.Whole.StartLinkActsUPieces

/-!
# The frame's end for `activeActsU`

The `leave` / `fnStep` / `fnResume` piece of `ActsU_stmt` (StartLinkStepCtl; invariant and assembly;
the push-free walk `shapeP`/`sk_*`: StartLinkActsUWalk; the pushes:
StartLinkActsUPush). What a returning run of a defined function's step does to
`shapeP s = (s.active.length, s.acts.map (·.nofree))`:

* `leave_shape`: `leave` returns `.inr (.inl r)` and pops one active function and one activation
  (`popShape`: `(n - 1, bs.tail)`). It is `vaExit`, the `exitParams` of the exit, `popFrame`
  (`StartLinkActsUPieces.popFrame_ok`), and reads.
* `fnStep_shape`: a step that ends the frame (`.inr (.inl _)`, i.e. `leave`) pops; every other
  result (`.inl`: the frame goes on; `.inr (.inr _)`: a call suspends it) keeps `shapeP` (`StepQ`).
* `fnResume_shape`: a resume that goes on (`.inl`) keeps `shapeP`; one that unwinds past the frame
  (`.inr`) pops (`ResQ`).
* `fnStep_ok`, `fnResume_ok`: the same, as lengths of `active` and `acts`.

`exitParams` keeps `shapeP` on its ok runs only (`sk_exitParams : OkFixes shapeP`,
StartLinkActsUWalk: an outcome thrown inside `checkFinalize` ends in the viewed state), which is
enough here: `ShapeRun` reads ok runs only (`ShapeRun.exitParams_bind`). No premise; nothing about
the result's frame is claimed.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkActsUWalk

namespace Equiv.Whole.StartLinkActsULeave
set_option autoImplicit false

/-- The shape after the pop of one function frame (`popFrame`). -/
def popShape (p : Nat × List Bool) : Nat × List Bool := (p.1 - 1, p.2.tail)

/-- **Every returning run of `x` relates its value, its start shape and its end shape by `Q`.** -/
def ShapeRun {α : Type} (Q : α → Nat × List Bool → Nat × List Bool → Prop) (x : M α) : Prop :=
  ∀ o s l a s', x.run o s = .ret l (.ok a, s') → Q a (shapeP s) (shapeP s')

namespace ShapeRun
variable {α β : Type} {Q : β → Nat × List Bool → Nat × List Bool → Prop}

theorem fixes_bind {x : M α} {g : α → M β} (hx : Fixes shapeP x) (hg : ∀ a, ShapeRun Q (g a)) :
    ShapeRun Q (x >>= g) := by
  intro o s l b s' h
  obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  rw [← hx.run h1]; exact hg a o s1 l2 b s' h2

/-- The parameters' exit keeps `shapeP` on its ok runs (`sk_exitParams`), so on an ok run of the
bind the continuation starts from the shape the exit started from. -/
theorem exitParams_bind [Who] {fin u : Bool} {arg : Nat → Option Val} {ps : List ParamAttrs}
    {i : Nat} {g : Unit → M β} (hg : ∀ a, ShapeRun Q (g a)) :
    ShapeRun Q ((exitParams fin u arg ps i : M Unit) >>= g) := by
  intro o s l b s' h
  obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  rw [← sk_exitParams fin u arg ps i o s l1 a s1 h1]; exact hg a o s1 l2 b s' h2

theorem pure' {a : β} (h : ∀ p, Q a p p) : ShapeRun Q (pure a : M β) := by
  intro o s l b s' hr; cases hr; exact h _

theorem throw' (e : Outcome) : ShapeRun Q (throw e : M β) := by
  intro o s l b s' hr; cases hr

theorem popFrame_bind [Who] {g : Unit → M β}
    (hg : ∀ u, ShapeRun (fun a p0 p' => ∀ p, p0 = popShape p → Q a p p') (g u)) :
    ShapeRun Q ((popFrame : M Unit) >>= g) := by
  intro o s l b s' h
  obtain ⟨l1, u, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  obtain ⟨ha, hb⟩ := StartLinkActsUPieces.popFrame_ok h1
  refine hg u o s1 l2 b s' h2 _ ?_
  simp [shapeP, popShape, ha, hb, List.map_tail]

theorem ub' (why : String) : ShapeRun Q (ub why : M β) := throw' _
theorem unsupported' (why : String) : ShapeRun Q (unsupported why : M β) := throw' _
theorem throwIllFormed' (why : String) : ShapeRun Q (throwIllFormed why : M β) := throw' _

theorem imp {x : M β} {Q' : β → Nat × List Bool → Nat × List Bool → Prop} (h : ShapeRun Q x)
    (hQ : ∀ a p p', Q a p p' → Q' a p p') : ShapeRun Q' x :=
  fun o s l a s' hr => hQ _ _ _ (h o s l a s' hr)

end ShapeRun

attribute [local semwalk] ShapeRun.fixes_bind ShapeRun.exitParams_bind ShapeRun.pure'
  ShapeRun.throw' ShapeRun.popFrame_bind ShapeRun.ub' ShapeRun.unsupported' ShapeRun.throwIllFormed'

variable [Who]

theorem leave_shape (fn : Func) (ρ : Env) (r : Ret) :
    ShapeRun (fun a p p' => a = .inr (.inl r) ∧ p' = popShape p) (leave fn ρ r : M StepRes) := by
  unfold leave
  semwalk (disch := first | shape_disch | (intros; subst_vars; exact ⟨rfl, rfl⟩))

/-- What a step of a frame does to `shapeP`: a pop when it ends the frame (`leave`), nothing
otherwise. -/
def StepQ : StepRes → Nat × List Bool → Nat × List Bool → Prop
  | .inr (.inl _), p, p' => p' = popShape p
  | _, p, p' => p' = p

theorem leave_step
    (fn : Func) (ρ : Env) (r : Ret) : ShapeRun StepQ (leave fn ρ r : M StepRes) :=
  (leave_shape fn ρ r).imp fun a p p' ⟨ha, hp⟩ => by subst ha; exact hp

attribute [local semwalk] leave_step

theorem fnStep_shape
    (cfg : SemCfg) (m : Module) (fr : FnFrame) : ShapeRun StepQ (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  semwalk (disch := first | shape_disch | (intros; exact rfl))

/-- What a resume of a suspended frame does to `shapeP`: nothing when the frame goes on, a pop
when the unwinding passes it. -/
def ResQ : CallFrame ⊕ Ret → Nat × List Bool → Nat × List Bool → Prop
  | .inl _, p, p' => p' = p
  | .inr _, p, p' => p' = popShape p

theorem fnResume_shape
    (m : Module) (fr : FnFrame) (r : Ret) :
    ShapeRun ResQ (fnResume m fr r : M (CallFrame ⊕ Ret)) := by
  unfold fnResume
  semwalk (disch := first | shape_disch | (intros; exact rfl))


omit [Who] in
theorem popShape_eq {s s' : St} (h : shapeP s' = popShape (shapeP s)) :
    s'.active.length = s.active.length - 1 ∧ s'.acts.length = s.acts.length - 1 := by
  simp only [shapeP, popShape, Prod.mk.injEq] at h
  refine ⟨h.1, ?_⟩
  have := congrArg List.length h.2
  simpa [List.length_tail] using this

omit [Who] in
theorem shapeP_eq {s s' : St} (h : shapeP s' = shapeP s) :
    s'.active.length = s.active.length ∧ s'.acts.length = s.acts.length := by
  simp only [shapeP, Prod.mk.injEq] at h
  exact ⟨h.1, by simpa using congrArg List.length h.2⟩

/-- **A step of a defined function's frame, in lengths**: a step that ends the frame (`leave`)
drops one active function and one activation; any other step keeps both lengths. -/
theorem fnStep_ok {cfg : SemCfg} {m : Module} {fr : FnFrame} {o : Orc}
    {s s' : St} {l : List Event} {a : StepRes}
    (h : (fnStep cfg m fr : M StepRes).run o s = .ret l (.ok a, s')) :
    (∀ r, a = .inr (.inl r) →
      s'.active.length = s.active.length - 1 ∧ s'.acts.length = s.acts.length - 1) ∧
    ((∀ r, a ≠ .inr (.inl r)) →
      s'.active.length = s.active.length ∧ s'.acts.length = s.acts.length) := by
  have hq := fnStep_shape cfg m fr o s l a s' h
  refine ⟨fun r hr => ?_, fun hn => ?_⟩
  · subst hr; exact popShape_eq hq
  · rcases a with a | (r | a)
    · exact shapeP_eq hq
    · exact absurd rfl (hn r)
    · exact shapeP_eq hq

/-- **A resume of a suspended frame, in lengths**: one that goes on (`.inl`) keeps both lengths;
one that unwinds past the frame (`.inr`) drops one active function and one activation. -/
theorem fnResume_ok {m : Module} {fr : FnFrame} {r : Ret} {o : Orc}
    {s s' : St} {l : List Event} {a : CallFrame ⊕ Ret}
    (h : (fnResume m fr r : M (CallFrame ⊕ Ret)).run o s = .ret l (.ok a, s')) :
    (∀ c, a = .inl c → s'.active.length = s.active.length ∧ s'.acts.length = s.acts.length) ∧
    (∀ r', a = .inr r' →
      s'.active.length = s.active.length - 1 ∧ s'.acts.length = s.acts.length - 1) := by
  have hq := fnResume_shape m fr r o s l a s' h
  refine ⟨fun c hc => ?_, fun r' hr => ?_⟩
  · subst hc; exact shapeP_eq hq
  · subst hr; exact popShape_eq hq

end Equiv.Whole.StartLinkActsULeave
