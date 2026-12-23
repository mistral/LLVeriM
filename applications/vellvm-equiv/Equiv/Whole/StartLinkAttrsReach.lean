import Equiv.Whole.StartLinkStepEnvKit
import Equiv.Whole.ArgvStrAccessFreeAsm

/-!
# `AttrsReachU_stmt`, proved

`StartLinkStepEnvKit.AttrsReachU_stmt`: at every `ReachL` configuration of the unlinked run of
`stepSim_stmt`'s instance, a running environment frame has plain attributes
(`LibIOPlainF4.PlainAttrs`: default `memory(...)`, no `noreturn`/`willreturn`/`returns_twice`, default
fp environment).

The proof is an induction on `ReachL` (as `ArgvStrEq.shapeMS_reach`) with the frame invariant
`AttrMS`: a pending call has no site attributes, and every environment frame (running or suspended)
has plain attributes. One `Rets` fact per piece of `sem`:

* `init` (`init_attr`): a declaration's frame has `dc.attrs.meet c.site = dc.attrs.meet {}`, plain by
  `PlainAttrs.meet_empty` and `declsPlain_of_ctx` (`declOkD`'s inert attributes through `DeclRel`,
  `LibIOPlainF4.declRel_plain`).
* `fnStep` (`fnStep_attr`): a function frame continues as a function frame, returns, or calls with
  site `{}` (`ArgvStrEq.freeArms_of_ctx`'s `StepResOk`) suspending a function frame
  (`ArgvStrEq.fnStep_shape`).
* `envStep` (`envStep_attr`): an environment frame continues as itself with `started`, `sys` or
  `exit` changed (`beginExit`), returns, or calls an exit handler with site `{}`, suspending itself.
* `fnResume` (`fnResume_attr`) and `EnvFrame.resume` (`envResume_attr`): a function frame, the same
  environment frame with `exit` changed, or a result.
* the start (`attrMS_start`): `mainSetupG`'s call has site `{}`, and `EnvFrame.start` has `{}`.

Nothing is assumed: `attrsReachU` takes only `Hyp`. Axioms: std-3.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Equiv.Whole.StartLinkAttrsReach

open Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvKit
open Equiv.Whole.LibIOPlainF4 (PlainAttrs)

/-! ## The invariant -/

/-- An environment frame has plain attributes; a function frame: nothing. -/
def AttrOk : CallFrame → Prop
  | .fn _ => True
  | .env e => PlainAttrs e.attrs

/-- **The frame invariant**: a pending call has no site attributes, and every frame (running or
suspended) is `AttrOk`. -/
def AttrMS : MState CallTarget CallFrame Ret → Prop
  | .call c st => c.site = {} ∧ ∀ fr ∈ st, AttrOk fr
  | .exec fr st => AttrOk fr ∧ ∀ fr ∈ st, AttrOk fr
  | .ret _ st => ∀ fr ∈ st, AttrOk fr

/-- What a frame step returns keeps `AttrMS`. -/
def StepAttrOk : StepRes → Prop
  | .inl fr => AttrOk fr
  | .inr (.inl _) => True
  | .inr (.inr (c, susp)) => c.site = {} ∧ AttrOk susp

/-- What a resumption returns keeps `AttrMS`. -/
def ResAttrOk : CallFrame ⊕ Ret → Prop
  | .inl fr => AttrOk fr
  | .inr _ => True

/-- Every declaration of `m` has plain attributes. -/
def DeclsPlain (m : Module) : Prop :=
  ∀ (d : DeclId) (dc : Decl), m.decls[d]? = some dc → PlainAttrs dc.attrs

/-- An F6 module's declarations have plain attributes (`declOkD`'s inert attributes through
`DeclRel`). -/
theorem declsPlain_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : DeclsPlain m := by
  obtain ⟨ws, hC⟩ := hc.1
  intro d dc hd
  obtain ⟨vd, hvd, hr⟩ := hC.decl_at hd
  have hok := List.all_eq_true.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp) vd
    (List.mem_filter.1 hvd).1
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok
  exact LibIOPlainF4.declRel_plain hr hok.1.1.2

/-! ## The pieces -/

section Pieces

variable {H : Type} [LHeap H] [Who]

theorem rets_and {ε σ E α : Type} {P Q : α → Prop} {x : SemM ε σ E α} (hP : Rets P x)
    (hQ : Rets Q x) : Rets (fun a => P a ∧ Q a) x :=
  fun o s l a s' hr => ⟨hP o s l a s' hr, hQ o s l a s' hr⟩

/-- `init` from a call with no site attributes starts an `AttrOk` frame. -/
theorem init_attr (cfg : SemCfg) {m : Module} (hD : DeclsPlain m) (c : CallTarget)
    (hs : c.site = {}) : Rets AttrOk (init (H := H) cfg m c) := by
  unfold init
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure trivial
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · refine Rets.bind_of (ArgvStrEq.decl?_shape m _) fun dc hdc => Rets.pure ?_
    show PlainAttrs (dc.attrs.meet c.site)
    rw [hs]
    exact (hD _ _ hdc).meet_empty
  · exact Rets.throw _

/-- Exit processing returns, or calls a handler with site `{}`, suspending its own frame. -/
theorem exitStep_attr (m : Module) {e : EnvFrame} (he : PlainAttrs e.attrs) (how : EnvExit) :
    Rets StepAttrOk (exitStep (H := H) m e how) := by
  unfold exitStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.pure ⟨rfl, he⟩
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- `beginExit` keeps the frame's attributes. -/
theorem beginExit_attr {e : EnvFrame} (he : PlainAttrs e.attrs) (how : EnvExit) :
    Rets StepAttrOk (beginExit (H := H) e how) := by
  unfold beginExit
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure (show AttrOk (.env { e with exit := some how }) from he)
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An environment frame's step** keeps its attributes: it continues as itself (`started`, `sys`
or `exit` changed), returns, or calls an exit handler. -/
theorem envStep_attr (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) (he : PlainAttrs e.attrs) : Rets StepAttrOk (envStep (H := H) cfg m e) := by
  unfold envStep
  split
  · rename_i how _
    first
      | exact exitStep_attr m he how
      | exact Rets.bind_of (exitStep_attr m he how) fun _ h => Rets.pure h
  refine Rets.bind_of (ArgvStrEq.decl?_shape m e.decl) fun dc hdc => ?_
  obtain ⟨f, hf, -⟩ := hdb _ _ hdc
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure he
      | exact Rets.pure trivial
      | exact Rets.bind_of (beginExit_attr he _) fun _ h => Rets.pure h
      | exact beginExit_attr he _
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i hn
    rw [hf] at hn
    exact absurd hn (by simp)

/-- A resumed function frame continues as a function frame, or ends. -/
theorem fnResume_attr (m : Module) (fr : FnFrame) (r : Ret) :
    Rets ResAttrOk (fnResume (H := H) m fr r) := by
  unfold fnResume
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.bind_of (ArgvStrEq.takeJump_shape _ _ _ _ _ _) fun _ ⟨_, h⟩ =>
        h ▸ Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- A resumed environment frame keeps its attributes. -/
theorem envResume_attr {e : EnvFrame} (he : PlainAttrs e.attrs) (r : Ret) :
    Rets ResAttrOk (EnvFrame.resume (H := H) e r) := by
  unfold EnvFrame.resume
  cases r
  all_goals repeat (first
    | exact Rets.throw _
    | exact Rets.pure he
    | exact Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

end Pieces

/-- **A function frame's step** in an F6 module: a function frame, a result, or a call with site
`{}` suspending a function frame. -/
theorem fnStep_attr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (fr : FnFrame) :
    (letI : Who := Who.main; Rets StepAttrOk (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  refine ArgvStrEq.rets_mono (rets_and ((ArgvStrEq.freeArms_of_ctx hp hc).fnStep fr).2
    (ArgvStrEq.fnStep_shape (H := Mem) {} (ArgvStrEq.noResume_of_corrP hc) fr)) ?_
  rintro x ⟨h1, h2⟩
  rcases x with fr' | r | ⟨c, susp⟩
  · cases fr' with
    | fn _ => trivial
    | env _ => exact h2.elim
  · trivial
  · cases susp with
    | fn _ => exact ⟨h1.1, trivial⟩
    | env _ => exact h2.elim

/-! ## One machine step and the run -/

/-- **A machine step keeps `AttrMS`** in an F6 module. -/
theorem mstep_attr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {ms : MState CallTarget CallFrame Ret} (hms : AttrMS ms) :
    (letI : Who := Who.main;
      Rets (fun x => ∀ ms', x = .inl ms' → AttrMS ms')
        (mstep (sem (H := Mem) {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  have hD := declsPlain_of_ctx hp hc
  have hdb := ArgvStrEq.declsBuiltin_of_ctx hp hc
  cases ms with
  | call c st =>
    obtain ⟨hs, hst⟩ := hms
    exact ArgvStrEq.rets_map_of (init_attr {} hD c hs) fun fr hfr ms' e => by
      cases e; exact ⟨hfr, hst⟩
  | exec fr st =>
    obtain ⟨hfr, hst⟩ := hms
    have hk : ∀ x : StepRes, StepAttrOk x → ∀ ms', execK st x = .inl ms' → AttrMS ms' := by
      intro x hx ms' e
      rcases x with fr' | r | ⟨c, susp⟩
      · cases e; exact ⟨hx, hst⟩
      · cases e; exact hst
      · cases e
        refine ⟨hx.1, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with h' | h'
        · subst h'; exact hx.2
        · exact hst f h'
    cases fr with
    | fn fr => exact ArgvStrEq.rets_map_of (fnStep_attr hp hc fr) hk
    | env e => exact ArgvStrEq.rets_map_of (envStep_attr {} hdb e hfr) hk
  | ret r st =>
    cases st with
    | nil => exact Rets.pure fun _ e => by cases e
    | cons susp st =>
      have htl : ∀ f ∈ st, AttrOk f := fun f hf => hms f (List.mem_cons_of_mem _ hf)
      have hk : ∀ x : CallFrame ⊕ Ret, ResAttrOk x → ∀ ms', retK st x = .inl ms' → AttrMS ms' := by
        intro x hx ms' e
        rcases x with fr' | r'
        · cases e; exact ⟨hx, htl⟩
        · cases e; exact htl
      cases susp with
      | fn fr => exact ArgvStrEq.rets_map_of (fnResume_attr m fr r) hk
      | env e =>
        exact ArgvStrEq.rets_map_of (envResume_attr (hms (.env e) List.mem_cons_self) r) hk

/-- The start configuration satisfies `AttrMS`. -/
theorem attrMS_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {l : List Event}
    {c : CallTarget} {s : St} (hrun : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    AttrMS (.call c rootStack) := by
  refine ⟨ArgvStrEq.mainSetupG_site m f args o St.init l c s hrun, fun fr hfr => ?_⟩
  simp only [rootStack, List.mem_singleton] at hfr
  subst hfr
  exact LibIOPlainF4.PlainAttrs.empty

/-- **`AttrMS` at every `ReachL` configuration** of an F6 module. -/
theorem attrMS_reach {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {f : FnId} {args : M (List Val)} {o : Orc} {x : MCfg}
    (hx : ReachL m f args o x) : AttrMS x.1 := by
  induction hx with
  | start hrun => exact attrMS_start hrun
  | step _ hstep ih => exact ArgvStrEq.machineT_of_rets (mstep_attr hp hc ih) hstep

/-- **`AttrsReachU_stmt`, proved**: a reached environment frame of the unlinked run has plain
attributes. -/
theorem attrsReachU : AttrsReachU_stmt := by
  intro p m lm file f args o h e st s hx
  exact (attrMS_reach h.inF4.inF5.inF6 h.corr hx).1

end Equiv.Whole.StartLinkAttrsReach
