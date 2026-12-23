import Equiv.Whole.StartLinkActsU
import Equiv.Whole.StartLinkActsUWalk
import Equiv.Whole.PlainActsEnv
import Equiv.Whole.StartLinkActsUEnv
import Equiv.Whole.StartLinkActsUExecF4

/-!
# The start link: `activeActsU`'s `envStep` arm, the acting built-in call

In `StartLinkActsU`, arm `EnvStepArm` (:91).
This file states and proves the acting built-in call,
`EnvStepBuiltinArm`, which is `EnvStepArm` at a frame not in exit processing (`e.exit = none`)
and not started (`e.started = false`). At F4 its declaration is a built-in (`DeclsBuiltin`):
`Libc.prelude`, then `withLimits e (Libc.exec …) Libc.Res.endsRun`:

* `.ret v`: the activation is pushed and popped (net zero), `builtinResult` keeps the lists, and
  the step returns `.inr (.inl (.ret v))`;
* `.hang`: the activation stays open (acts + 1), the frame is returned with `started := true`;
* `.next c`: net zero, the frame is returned with `sys := some c`;
* `.trap` throws, and `.exit` is not a result of an F4 built-in (`PlainActs.rets_exec_F4`).

The rest of `EnvStepArm` (exit processing with no handler, the started frame, the assembly
`envStepArm`) is in `StartLinkActsUEnvRest.lean`.
-/

namespace Equiv.Whole.StartLinkActsU

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting)

set_option autoImplicit false

/-- **Leaf: an F4 built-in's semantics keeps the two lengths** on its ok runs
(`lenP`: the number of active functions and of activations). `Libc.exec` at `malloc`/`free`
(`Libc.execAlloc`) and `puts`/`putchar` (`Libc.execStdio`). It may go through
`StartLinkActsUWalk.shapeP`, which determines `lenP`. -/
def ExecF4Shape : Prop :=
  ∀ (cfg : SemCfg) (m : Module) (f : Libc.Fn), Equiv.Ops.F4Builtin f →
    ∀ (e : EnvFrame) (dc : Decl) (args : List Val),
      (haveI : Who := Who.main;
        StartLinkActsUWalk.OkFixes lenP (Libc.exec cfg m f e dc args : M Libc.Res))

/-- **`envStep` at an acting built-in call**: `EnvStepArm` at a frame with `e.exit = none` and
`e.started = false`. -/
def EnvStepBuiltinArm : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → DepthInv (.exec (.env e) st, s) →
      e.exit = none → e.started = false →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → DepthInv (x', s')

/-- Proof in `StartLinkActsUExecF4.lean`. -/
theorem execF4Shape : ExecF4Shape := StartLinkActsUExecF4.execF4Shape_proof

/-! ## The walk of `envStep` at an acting built-in call -/

section Walk
open StartLinkActsUEnv StartLinkActsUWalk
set_option linter.unusedSectionVars false
variable [Who]

/-- **No run of `x` returns a value.** -/
def NoOk {α : Type} (x : M α) : Prop := ∀ o s l a s', x.run o s ≠ .ret l (.ok a, s')

theorem NoOk.throw' {α : Type} (er : Outcome) : NoOk (throw er : M α) := by
  intro o s l a s' h; cases h

theorem NoOk.bind_left {α β : Type} {x : M α} {g : α → M β} (hx : NoOk x) : NoOk (x >>= g) := by
  intro o s l a s' h
  obtain ⟨_, _, _, _, h₁, -⟩ := OkFixes.run_bind_ok h
  exact hx _ _ _ _ _ h₁

theorem NoOk.bind_right {α β : Type} {x : M α} {g : α → M β} (hg : ∀ a, NoOk (g a)) :
    NoOk (x >>= g) := by
  intro o s l a s' h
  obtain ⟨b, _, _, _, -, h₂⟩ := OkFixes.run_bind_ok h
  exact hg b _ _ _ _ _ h₂

theorem NoOk.okT {α : Type} {P : St → Prop} {Q : α → St → Prop} {x : M α} (h : NoOk x) :
    OkT P x Q := fun o s l a s' _ hr => (h o s l a s' hr).elim

theorem okT_lenP {α : Type} {x : M α} {v : Nat × Nat} (h : OkFixes lenP x) :
    OkT (fun s => lenP s = v) x (fun _ s => lenP s = v) :=
  fun o s l a s' hs hr => (h o s l a s' hr).trans hs

theorem okFixes_lenP_of_shapeP {α : Type} {x : M α} (h : OkFixes shapeP x) : OkFixes lenP x := by
  intro o s l r s' hr
  have h' := h o s l r s' hr
  simp only [shapeP, Prod.mk.injEq] at h'
  have h2 := congrArg List.length h'.2
  simp only [List.length_map] at h2
  simp only [lenP, h'.1, h2]

theorem lenP_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes lenP (Libc.prelude f e dc : M (List Val)) := by
  have h := (ArgvStrEq.nh_prelude f e dc).comp (fun t => (t.active.length, t.acts.length))
  exact h

theorem lenP_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    OkFixes lenP (builtinResult e dc args v : M Val) := by
  refine okFixes_lenP_of_shapeP ?_
  unfold builtinResult
  dsimp only
  split
  · exact OkFixes.bind (OkFixes.of_fixes (Fixes.throw' _)) fun _ =>
      OkFixes.bind (sk_exitParams _ _ _ _ _) fun _ => OkFixes.pure' _
  · exact OkFixes.bind (sk_exitParams _ _ _ _ _) fun _ => OkFixes.pure' _

theorem fixes_pending (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act) (m : Module) :
    Fixes lenP (match Libc.pending f e dc acts m with
      | some why => unsupported why
      | none => pure () : M Unit) := by
  split
  · exact Fixes.throw' _
  · exact Fixes.pure' _

/-- **`withLimits` around a body that keeps both lengths** on its ok runs: the active functions'
number is kept, and one activation more is left open iff the result `stays`. -/
theorem withLimits_lenP {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (hx : OkFixes lenP x) (a b : Nat) :
    OkT (fun s => lenP s = (a, b)) (withLimits e x stays)
      (fun r s => s.active.length = a ∧ s.acts.length = b + (if stays r then 1 else 0)) := by
  intro o s l r s' hs h
  obtain ⟨s₁, h₁, h₂⟩ := withLimits_ret h
  have h3 := hx _ _ _ _ _ h₁
  simp only [lenP, St.acts_setActs, St.active_setActs, List.length_cons, Prod.mk.injEq] at h3 hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only at h₂
  subst h₂
  cases hst : stays r
  · simp only [St.acts_setActs, St.active_setActs, List.length_tail, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

/-- What an ok run of `envStep` at an acting built-in call leaves, from lengths `(a, b)`. -/
def EnvQ (a b : Nat) : StepRes → St → Prop
  | .inl (.env e'), s => s.active.length = a ∧ s.acts.length = b + (if e'.started then 1 else 0)
  | .inr (.inl _), s => lenP s = (a, b)
  | _, _ => False

omit [Who] in
/-- **`envStep` at an acting F4 built-in call**: a return keeps both lengths, a frame returned
to (`.next`, or `.hang` with `started := true`) has one activation more iff it is started. -/
theorem envStep_builtin_len (m : Module) (hdb : Equiv.Corr.DeclsBuiltin m) (e : EnvFrame)
    (hx : e.exit = none) (hs : e.started = false) (a b : Nat) :
    (haveI : Who := Who.main;
      OkT (fun s => lenP s = (a, b)) (envStep {} m e : M StepRes) (EnvQ a b)) := by
  letI : Who := Who.main
  unfold envStep
  simp only [hx]
  cases hd : m.decls[e.decl]? with
  | none =>
    refine NoOk.okT (NoOk.bind_left ?_)
    unfold Module.decl?; rw [hd]; exact NoOk.throw' _
  | some dc =>
    obtain ⟨f, hb, hf⟩ := hdb _ _ hd
    have hdc : (m.decl? e.decl : M Decl) = pure dc := by unfold Module.decl?; rw [hd]
    rw [hdc, pure_bind, hb]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    refine OkT.bind (R := fun _ s => lenP s = (a, b)) (OkT.of_fixes (lenP_prelude f e dc))
      fun args => ?_
    split
    · refine NoOk.okT ?_
      repeat' (first
        | exact NoOk.throw' _
        | refine NoOk.bind_left (NoOk.throw' _)
        | refine NoOk.bind_right fun _ => ?_
        | split)
    · refine OkT.get_bind fun s₀ hs₀ => ?_
      refine OkT.bind (R := fun r s => s.active.length = a ∧
          s.acts.length = b + (if Libc.Res.endsRun r then 1 else 0) ∧ PlainActs.NotExit r)
        ?_ fun r => ?_
      · intro o s l r s' hs' hr
        rw [hs'] at hr
        obtain ⟨h1, h2⟩ := withLimits_lenP e (execF4Shape {} m f hf e dc args) a b o s₀ l r s'
          hs₀ hr
        exact ⟨h1, h2, PlainActs.rets_withLimits_exec_F4 {} m hf e dc args o s₀ l r s' hr⟩
      rcases r with v | c | _ | _ | c <;> dsimp only
      · refine OkT.bind (R := fun _ s => lenP s = (a, b))
          (OkT.pre (okT_lenP (lenP_builtinResult e dc args v)) ?_) fun v' => ?_
        · rintro s ⟨h1, h2, -⟩
          simp only [Libc.Res.endsRun, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2
          simp only [lenP, h1, h2]
        refine OkT.bind (OkT.of_fixes (fixes_pending f e dc s₀.acts m)) fun _ => ?_
        exact OkT.pure' _ fun s h => h
      · exact fun _ _ _ _ _ hs' _ => hs'.2.2.elim
      · refine OkT.bind (R := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) fun _ => ?_
        exact OkT.throw' _
      · refine OkT.bind (R := fun _ s => s.active.length = a ∧ s.acts.length = b + 1)
          ?_ fun _ => ?_
        · intro o s l u s' hs' hr
          have := (fixes_pending f e dc s₀.acts m).run hr
          simp only [Libc.Res.endsRun, ↓reduceIte] at hs'
          simp only [lenP, Prod.mk.injEq] at this
          omega
        · exact OkT.pure' _ fun s h => by simpa [EnvQ] using h
      · refine OkT.bind (R := fun _ s => s.active.length = a ∧ s.acts.length = b)
          ?_ fun _ => ?_
        · intro o s l u s' hs' hr
          have := (fixes_pending f e dc s₀.acts m).run hr
          simp only [Libc.Res.endsRun, Bool.false_eq_true, ↓reduceIte] at hs'
          simp only [lenP, Prod.mk.injEq] at this
          omega
        · exact OkT.pure' _ fun s h => by simpa [EnvQ, hs] using h

end Walk

theorem envStepBuiltinArm : EnvStepBuiltinArm := by
  intro m f args o hC e st s _hR hD hx hs l y s' hrun x' hk
  obtain ⟨p, file, hS, -, -⟩ := hC
  obtain ⟨hp4, -, hc, -, -⟩ := hS
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  letI : Who := Who.main
  simp only [DepthInv, hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hD
  have hQ := envStep_builtin_len m hdb e hx hs (fnCount st) (fnCount st) o s l y s' hD.2 hrun
  rcases y with fr | r | ⟨c, fr⟩
  · cases fr with
    | fn _ => exact hQ.elim
    | env e' =>
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk
      subst hk
      exact ⟨hD.1, by simp only [lenP, hQ.1, hQ.2]⟩
  · cases r with
    | _ => 
      simp only [FVM.execK, Sum.inl.injEq] at hk
      subst hk
      exact ⟨hD.1, hQ⟩
  · exact hQ.elim

end Equiv.Whole.StartLinkActsU
