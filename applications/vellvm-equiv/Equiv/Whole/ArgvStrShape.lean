import Equiv.Whole.ArgvStrLock
import Equiv.Whole.WalkLibLocalsF6
import Equiv.Corr.FragmentF5
import Equiv.Whole.Scope
import Equiv.Sim.HeapDeclF4

/-!
# The shape half of the lock

`StrShapeStmt` (`ArgvStrLock`, F8): at every `ReachL` configuration of the `"todo"` run, an acting
environment frame is `puts`, `putchar`, `malloc` or `free` (`envDecl`), a frame ends by returning
(`noUnwind`), and no callback result comes back into an environment frame that is not in exit
processing (`noCallback`). Proved here (`strShape_reach`) by induction on `ReachL`, with no premise
beyond `StrCtx`.

The invariant `ShapeMS m` is on the machine state only:

* a suspended frame is a function frame, or an environment frame in exit processing
  (`e.exit ≠ none`): a function's call suspends a function frame (`fnStep`), and an environment
  frame suspends itself only in `exitStep`, where `e.exit = some _`. The start frame
  (`rootStack`, `EnvFrame.start`) has `exit = some .main`;
* a running environment frame not in exit processing has its declaration (`init` reads it with
  `Module.decl?`, and `envStep` keeps `decl`);
* a result is `Ret.ret`: the only `Ret.unwind` a function makes is `resume`'s (`fnStep`), which
  `TermRel` does not relate (`noResume_of_corrP`); `fnResume` and `EnvFrame.resume` unwind only on
  an unwind; `envStep`'s unwinding arm is a C++ runtime function's, after `Decl.builtin?` is
  `none`, which `DeclsBuiltin` excludes.

Then `envDecl` is `DeclsBuiltin` (from `InF6` and `CorrP`: `declsBuiltin_of_corr5`,
`declOkD_of_inF6`) and the built-ins' names (`name_mem_of_builtin`).

The step lemmas are `Rets` facts (what a computation returns, at every oracle and state), one per
piece of `sem`: `init_shape`, `fnStep_shape`, `envStep_shape`, `fnResume_shape`,
`envResume_shape`, composed in `mstep_shape`.

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (DeclsBuiltin)

/-! ## The invariant -/

/-- A suspended frame: a function frame, or an environment frame in exit processing. -/
def ShapeSusp : CallFrame → Prop
  | .fn _ => True
  | .env e => e.exit ≠ none

/-- A running frame: a function frame, or an environment frame in exit processing or with its
declaration. -/
def ShapeRun (m : Module) : CallFrame → Prop
  | .fn _ => True
  | .env e => e.exit ≠ none ∨ ∃ dc, m.decls[e.decl]? = some dc

/-- **The shape invariant** of a machine state (module docstring). -/
def ShapeMS (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .call _ st => ∀ fr ∈ st, ShapeSusp fr
  | .exec fr st => ShapeRun m fr ∧ ∀ fr ∈ st, ShapeSusp fr
  | .ret r st => (∃ v, r = .ret v) ∧ ∀ fr ∈ st, ShapeSusp fr

/-- No block of a function of `m` ends in `resume`. -/
def NoResume (m : Module) : Prop :=
  ∀ (f : FnId) (fn : Func) (l : Label) (b : Block), m.funcs[f]? = some fn →
    fn.blocks[l]? = some b → ∀ e, b.term ≠ Term.resume e

/-! ## Static facts from `CorrP` and `InF6` -/

/-- `TermRel` relates no `resume`. -/
theorem noResume_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) :
    NoResume m := by
  intro f fn l b hf hb e h
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, -, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hw hf
  obtain ⟨bid, vb, -, -, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, -, -, hT⟩ := hB
  rw [h] at hT
  generalize vb.blk_term.1.2 = t at hT
  cases hT

/-- `DeclsBuiltin` for an F6 program. -/
theorem declsBuiltin_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : DeclsBuiltin m :=
  Equiv.Corr.declsBuiltin_of_corr5 hc.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp)

/-- The names of the four F6 built-ins. -/
theorem name_mem_of_builtin {dc : Decl} {f : Libc.Fn} (h : dc.builtin? = some f)
    (hf : f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar) :
    dc.name ∈ ["puts", "putchar", "malloc", "free"] := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin h
  have key : ∀ g : Libc.Fn, Libc.Fn.ofName? dc.name = some g →
      (g = .malloc → dc.name = "malloc") ∧ (g = .free → dc.name = "free") ∧
      (g = .puts → dc.name = "puts") ∧ (g = .putchar → dc.name = "putchar") := by
    intro g hg
    unfold Libc.Fn.ofName? at hg
    split at hg <;> first
      | (simp only [Option.some.injEq] at hg; subst hg; simp_all)
      | (refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> subst h' <;>
          simp at hg)
  obtain ⟨k1, k2, k3, k4⟩ := key f h1
  rcases hf with rfl | rfl | rfl | rfl
  · simp [k1 rfl]
  · simp [k2 rfl]
  · simp [k3 rfl]
  · simp [k4 rfl]

/-! ## What each piece of `sem` returns -/

section Pieces

variable {H : Type} [LHeap H] [Who]

/-- `Rets` is monotone in the property. -/
theorem rets_mono {ε σ E α : Type} {P Q : α → Prop} {x : SemM ε σ E α} (h : Rets P x)
    (hpq : ∀ a, P a → Q a) : Rets Q x :=
  fun o s l a s' hr => hpq a (h o s l a s' hr)

/-- `Module.decl?` returns the declaration. -/
theorem decl?_shape (m : Module) (d : DeclId) :
    Rets (fun dc => m.decls[d]? = some dc) (Module.decl? (H := H) m d) := by
  unfold Module.decl?
  split
  · rename_i dc h; exact Rets.pure h
  · exact Rets.throw _

/-- `init` starts a function frame, or an environment frame with its declaration. -/
theorem init_shape (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Rets (fun fr => ShapeRun m fr) (init (H := H) cfg m c) := by
  unfold init
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure trivial
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · exact Rets.bind_of (decl?_shape m _) fun dc hdc =>
      Rets.pure (Or.inr ⟨dc, hdc⟩)
  · exact Rets.throw _

/-- A jump stays in a function frame. -/
theorem takeJump_shape (fn : Func) (fr : FnFrame) (ρ : Env) (v p : List Val) (j : Jump) :
    Rets (fun r => ∃ x, r = CallFrame.fn x) (takeJump (H := H) fn fr ρ v p j) := by
  unfold takeJump
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure ⟨_, rfl⟩

/-- `leave` ends the frame with the result it is given. -/
theorem leave_shape (fn : Func) (ρ : Env) (r : Ret) :
    Rets (fun x => x = Sum.inr (Sum.inl r)) (leave (H := H) fn ρ r) := by
  unfold leave
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure rfl
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- What a function frame's step may return: a function frame, a `ret` result, or a call that
suspends a function frame. -/
def FnRes : StepRes → Prop
  | .inl (.fn _) => True
  | .inr (.inl (.ret _)) => True
  | .inr (.inr (_, .fn _)) => True
  | _ => False

/-- **A function frame's step** in a module with no `resume`. -/
theorem fnStep_shape (cfg : SemCfg) {m : Module} (hm : NoResume m) (fr : FnFrame) :
    Rets FnRes (fnStep (H := H) cfg m fr) := by
  unfold fnStep
  refine Rets.bind_of (Q := fun fn => m.funcs[fr.fn]? = some fn) ?_ fun fn hfn => ?_
  · unfold Module.func?; split
    · rename_i fn h; exact Rets.pure h
    · exact Rets.throw _
  refine Rets.bind_of (Q := fun b => fn.blocks[fr.blk]? = some b) ?_ fun b hb => ?_
  · unfold Func.block?; split
    · rename_i b h; exact Rets.pure h
    · exact Rets.throw _
  dsimp only
  split
  · refine Rets.bind fun _ => ?_
    split
    · exact Rets.pure trivial
    · repeat (first
        | exact Rets.throw _
        | exact Rets.pure trivial
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))
  · exact Rets.bind fun _ => Rets.pure trivial
  · repeat (first
      | exact Rets.pure trivial
      | (refine Rets.bind fun _ => ?_))
  · split
    all_goals repeat (first
      | (exfalso; exact hm _ _ _ _ hfn hb _ ‹_›)
      | exact Rets.throw _
      | exact Rets.pure trivial
      | exact Rets.bind_of (takeJump_shape _ _ _ _ _ _) fun _ ⟨_, h⟩ => h ▸ Rets.pure trivial
      | exact rets_mono (leave_shape _ _ _) fun _ h => h ▸ trivial
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))

/-- What a step may return, in the invariant's terms: a running frame `ShapeRun` admits, a `ret`
result, or a call that suspends a frame `ShapeSusp` admits. -/
def StepShape (m : Module) : StepRes → Prop
  | .inl fr => ShapeRun m fr
  | .inr (.inl r) => ∃ v, r = .ret v
  | .inr (.inr (_, susp)) => ShapeSusp susp

theorem stepShape_of_fnRes {m : Module} {x : StepRes} (h : FnRes x) : StepShape m x := by
  rcases x with fr | r | ⟨c, susp⟩
  · cases fr with
    | fn _ => trivial
    | env _ => exact h.elim
  · cases r with
    | ret v => exact ⟨v, rfl⟩
    | unwind _ => exact h.elim
  · cases susp with
    | fn _ => trivial
    | env _ => exact h.elim

/-- `beginExit` puts the frame in exit processing. -/
theorem beginExit_shape (m : Module) (e : EnvFrame) (how : EnvExit) :
    Rets (StepShape m) (beginExit (H := H) e how) := by
  unfold beginExit
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure (Or.inl (Option.some_ne_none _))
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- Exit processing returns, or calls a handler from the frame, still in exit processing. -/
theorem exitStep_shape (m : Module) {e : EnvFrame} {how : EnvExit} (he : e.exit = some how) :
    Rets (StepShape m) (exitStep (H := H) m e how) := by
  unfold exitStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure ⟨_, rfl⟩
    | exact Rets.pure (show ShapeSusp (.env e) by simp [ShapeSusp, he])
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An environment frame's step**, in a module whose declarations are built-ins: it stays in an
environment frame with its declaration, starts exit processing, returns, or calls back from exit
processing. The C++ runtime's unwinding arm and the environment model (`EnvFrame.step`) come after
`Decl.builtin?` is `none`, which `DeclsBuiltin` excludes. -/
theorem envStep_shape (cfg : SemCfg) {m : Module} (hd : DeclsBuiltin m) (e : EnvFrame) :
    Rets (StepShape m) (envStep (H := H) cfg m e) := by
  unfold envStep
  split
  · rename_i how he
    first
      | exact exitStep_shape m he
      | exact Rets.bind_of (exitStep_shape m he) fun _ h => Rets.pure h
  refine Rets.bind_of (decl?_shape m e.decl) fun dc hdc => ?_
  obtain ⟨f, hf, -⟩ := hd _ _ hdc
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure ⟨_, rfl⟩
      | exact Rets.pure (Or.inr ⟨dc, hdc⟩)
      | exact Rets.bind_of (beginExit_shape m _ _) fun _ h => Rets.pure h
      | exact beginExit_shape m _ _
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i hn
    rw [hf] at hn
    exact absurd hn (by simp)

/-- A function frame resumed with a `ret` result continues as a function frame. -/
theorem fnResume_shape (m : Module) (fr : FnFrame) (v : Val) :
    Rets (fun x => ∃ fr', x = Sum.inl (CallFrame.fn fr')) (fnResume (H := H) m fr (.ret v)) := by
  unfold fnResume
  repeat (first
    | (exfalso; exact Ret.noConfusion ‹Ret.ret _ = Ret.unwind _›)
    | exact Rets.throw _
    | exact Rets.pure ⟨_, rfl⟩
    | exact Rets.bind_of (takeJump_shape _ _ _ _ _ _) fun _ ⟨_, h⟩ => h ▸ Rets.pure ⟨_, rfl⟩
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- An environment frame in exit processing resumed with a `ret` result stays in exit
processing. -/
theorem envResume_shape {e : EnvFrame} (he : e.exit ≠ none) (v : Val) :
    Rets (fun x => ∃ e', x = Sum.inl (CallFrame.env e') ∧ e'.exit ≠ none)
      (EnvFrame.resume (H := H) e (.ret v)) := by
  unfold EnvFrame.resume
  dsimp only
  split
  · exact Rets.bind fun _ => Rets.pure ⟨_, rfl, Option.some_ne_none _⟩
  · exact Rets.pure ⟨_, rfl, he⟩
  · exact absurd ‹_› he

/-- `Rets` through a map. -/
theorem rets_map_of {ε σ E α β : Type} {P : β → Prop} {Q : α → Prop} {x : SemM ε σ E α}
    {f : α → β} (hx : Rets Q x) (hf : ∀ a, Q a → P (f a)) : Rets P (f <$> x) := by
  rw [map_eq_pure_bind]
  exact Rets.bind_of hx fun a ha => Rets.pure (hf a ha)

/-- **A machine step keeps `ShapeMS`.** -/
theorem mstep_shape (cfg : SemCfg) {m : Module} (hm : NoResume m) (hd : DeclsBuiltin m)
    {ms : MState CallTarget CallFrame Ret} (hms : ShapeMS m ms) :
    Rets (fun x => ∀ ms', x = .inl ms' → ShapeMS m ms') (mstep (sem (H := H) cfg m) ms) := by
  cases ms with
  | call c st =>
    exact rets_map_of (init_shape cfg m c) fun fr hfr ms' h => by
      cases h; exact ⟨hfr, hms⟩
  | exec fr st =>
    have hst : ∀ x : StepRes, StepShape m x →
        ∀ ms', execK st x = .inl ms' → ShapeMS m ms' := by
      intro x hx ms' h
      rcases x with fr' | r | ⟨c, susp⟩
      · cases h; exact ⟨hx, hms.2⟩
      · cases h; exact ⟨hx, hms.2⟩
      · cases h
        intro f hf
        rcases List.mem_cons.mp hf with h' | h'
        · subst h'; exact hx
        · exact hms.2 f h'
    cases fr with
    | fn fr =>
      exact rets_map_of (fnStep_shape cfg hm fr) fun x hx => hst x (stepShape_of_fnRes hx)
    | env e => exact rets_map_of (envStep_shape cfg hd e) hst
  | ret r st =>
    cases st with
    | nil => exact Rets.pure fun _ h => by cases h
    | cons susp st =>
      obtain ⟨⟨v, rfl⟩, hsusp⟩ := hms
      have htl : ∀ f ∈ st, ShapeSusp f := fun f hf => hsusp f (List.mem_cons_of_mem _ hf)
      cases susp with
      | fn fr =>
        exact rets_map_of (fnResume_shape m fr v) fun x ⟨fr', hx⟩ ms' h => by
          subst hx; cases h; exact ⟨trivial, htl⟩
      | env e =>
        have he : e.exit ≠ none := hsusp (.env e) List.mem_cons_self
        exact rets_map_of (envResume_shape he v) fun x ⟨e', hx, he'⟩ ms' h => by
          subst hx; cases h; exact ⟨Or.inl he', htl⟩

end Pieces

/-! ## The invariant along the run -/

/-- A machine step that continues reaches a state the step's `Rets` fact admits. -/
theorem machineT_of_rets {m : Module} {o : Orc} {P : MState CallTarget CallFrame Ret → Prop}
    {ms ms' : MState CallTarget CallFrame Ret} {s s' : St} {l : List Event}
    (h : Rets (fun x => ∀ ms', x = .inl ms' → P ms')
      (haveI : Who := Who.main; (mstep (sem {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))))
    (hx : machineT {} m o (ms, s) = .ret l (.inl (ms', s'))) : P ms' := by
  unfold machineT SemM.cstep at hx
  dsimp only at hx
  revert h hx
  generalize hr : (haveI : Who := Who.main;
    (mstep (sem {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) = c
  intro h hx
  cases hrun : c.run o s with
  | div d => rw [hrun] at hx; cases hx
  | ret l0 p =>
    obtain ⟨x, s0⟩ := p
    rw [hrun, T.map_ret] at hx
    rcases x with err | x
    · simp [route] at hx
    · rcases x with x | x
      · simp only [route, T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, rfl, -⟩ := hx
        exact h o s l0 _ s0 hrun _ rfl
      · simp [route] at hx

/-- **`ShapeMS` at every `ReachL` configuration** of a module with no `resume` whose declarations
are built-ins. -/
theorem shapeMS_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hm : NoResume m) (hd : DeclsBuiltin m) {x : MCfg} (hx : ReachL m f args o x) :
    ShapeMS m x.1 := by
  induction hx with
  | start _ =>
    intro fr hfr
    simp only [rootStack, List.mem_singleton] at hfr
    subst hfr
    simp [ShapeSusp, EnvFrame.start]
  | step _ hstep ih =>
    exact machineT_of_rets (letI : Who := Who.main; mstep_shape (H := Mem) {} hm hd ih) hstep

/-- `StrShape` from `ShapeMS`, in a module whose declarations are built-ins. -/
theorem strShape_of_shapeMS {m : Module} (hd : DeclsBuiltin m) {x : MCfg}
    (h : ShapeMS m x.1) : StrShape m x where
  envDecl e st hx he := by
    rw [hx] at h
    rcases h.1 with h1 | ⟨dc, hdc⟩
    · exact absurd he h1
    · obtain ⟨g, hg, hg4⟩ := hd _ _ hdc
      exact ⟨dc, hdc, name_mem_of_builtin hg hg4⟩
  noUnwind r fr st hx := by
    rw [hx] at h
    exact h.1
  noCallback v e st hx := by
    rw [hx] at h
    exact h.2 (.env e) List.mem_cons_self

/-- **`StrShapeStmt`, proved** (F8 of the lock): from `InF6` and `CorrP` alone. -/
theorem strShape_reach : StrShapeStmt := by
  intro p m f fn l s1 hc x hx
  have hd := declsBuiltin_of_ctx hc.1 hc.2.1
  exact strShape_of_shapeMS hd (shapeMS_reach (noResume_of_corrP hc.2.1) hd hx)

end Equiv.Whole.ArgvStrEq
