import Equiv.Whole.StartLinkLinkedInv
import Equiv.Whole.StartLinkLinkedWf

/-!
# (b) `linkedShape` and (c) `linkedStack`: the linked run's shape and stack invariants

**Status: proved.** `linkedShape : linkedShape_stmt` and `linkedStack : linkedStack_stmt`, std-3
axioms (propext, Classical.choice, Quot.sound), no `sorry`. With
`linkedWf_of_stack` (StartLinkLinkedWf) they give `linkedWf : linkedWf_stmt` and
`linkedReachInv : linkedReachInv_stmt` (`linkedReachInv_of_pieces`). The statements are
StartLinkLinkedInv's, unchanged.

Discharges `StartLinkRel.linkedShape_stmt` (b) and `StartLinkRel.linkedStack_stmt` (c)
(StartLinkLinkedInv), by the inductions of the unlinked run
(`ArgvStrEq.shapeMS_reach`, ArgvStrShape; `ArgvStrEq.stackF4_of_reach`, ArgvStrAvoidResumeShape)
with their static premises restated for the linked module `lm`:

* `DeclsSomeBuiltin lm` replaces `DeclsBuiltin`: every declaration is *some* built-in. `m`'s are
  `malloc`/`free`/`puts`/`putchar` (`declsBuiltin_of_ctx`), the start built-ins' are `.start op`
  (`Start.startDecl`). `envStep`'s non-built-in arms (the C++ runtime's unwinding arm, the
  environment model) are excluded by `builtin? ≠ none` alone, so `envStep_shapeL` and
  `rets_envStepL` are `envStep_shape`/`rets_envStep` with the weaker premise.
* `FnShapeL lm`: every function of `lm` has no parameter or return attributes, `br`/`condBr`/
  `switch`/`ret`/`unreachable` terminators (`TermF`) and plain calls (`CallPlain`). `m`'s functions
  get it from `CorrP` and `InF6` (`fnShapeL_of_corr`, the arguments of `funcAttrs_of_shapeCtx`,
  `termRel_of_strCtx` and `callSite_of_shapeCtx`), the start function from `Start.startFunc`
  (`startFunc_shape`): no parameters, `retAttrs = {}`, one block ending in `ret`, and calls
  (`opCall`, `mainCall`) with default attributes. The start function's call of `main` suspends
  it with `calleeRet = main.retAttrs`, which is `{}` by `CorrP` on `main`:
  that is `FnShapeL`'s `retAttrs` clause at `main`'s index, read by `rets_retAttrsL`.
* `DeclAttrsNilL lm`: `m`'s declarations by `CorrP`'s `DeclRel` (as
  `declAttrsNilL_of_shapeCtx`), the start built-ins' by `Start.startDecl`'s defaults.

The static facts come from `StartLinkRel.link_spec` (`lm = Start.linkWith m main start`).
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkLinkedShape

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Equiv.Whole (ReachL)
open Equiv.Whole.ArgvStrEq (ShapeMS ShapeRun ShapeSusp StepShape NoResume StackF4 FnRes
  init_shape fnStep_shape fnResume_shape envResume_shape exitStep_shape beginExit_shape decl?_shape
  stepShape_of_fnRes rets_map_of machineT_of_rets)
open Equiv.Whole.UBFreeOracleIndepAStack (SuspF4 StepOk copyCharge_zero returnedParams_nil
  rets_leave rets_exitStep rets_fnResume rets_envResume)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4 DeclAttrsNilL)

/-! ## The static premises -/

/-- Every declaration is a built-in (of any kind: the start built-ins included). -/
def DeclsSomeBuiltin (m : Module) : Prop :=
  ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∃ f, dc.builtin? = some f

/-- A call site with no function, return or argument attributes and no metadata. -/
def CallPlain (c : Call) : Prop :=
  c.attrs = {} ∧ c.retAttrs = {} ∧ c.md = {} ∧ ∀ a ∈ c.args, a.attrs = {}

/-- The terminators of the fragment (`TermRel`'s), and the start function's `ret`. -/
def TermF : Term → Prop
  | .br _ => True
  | .condBr .. => True
  | .switch .. => True
  | .ret _ => True
  | .unreachable => True
  | _ => False

/-- **The functions of the linked module**: no parameter or return attributes, `TermF`
terminators, plain calls. -/
def FnShapeL (m : Module) : Prop :=
  ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    (∀ a ∈ fn.paramAttrs, a = {}) ∧ fn.retAttrs = {} ∧
    ∀ (l : Nat) (b : Block), fn.blocks[l]? = some b →
      TermF b.term ∧ ∀ (pc : Nat) (c : Call), b.insts[pc]? = some (.call c) → CallPlain c

theorem noResume_of_fnShapeL {m : Module} (h : FnShapeL m) : NoResume m := by
  intro f fn l b hf hb e he
  have := ((h f fn hf).2.2 l b hb).1
  rw [he] at this
  exact this

/-! ### `m`'s functions and declarations (`CorrP`, `InF6`) -/

/-- `m`'s functions have `FnShapeL`'s shape (as `funcAttrs_of_shapeCtx`, `termRel_of_strCtx`,
`callSite_of_shapeCtx`, from `InF6` and `CorrP` only). -/
theorem fnShapeL_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : FnShapeL m := by
  intro g fn hg
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d (List.mem_of_getElem? hd)
  refine ⟨fun a ha => ?_, hR.retAttrs_empty hpa0, fun l b hb => ⟨?_, fun pc c hi => ?_⟩⟩
  · have h := hR.paramAttrs_empty hpa1
    rw [List.all_eq_true] at h
    simpa using h a ha
  · obtain ⟨bid, vb, -, -, hB⟩ := hR.blocks l b hb
    obtain ⟨sc0, -, -, -, -, -, hT⟩ := hB
    revert hT
    generalize vb.blk_term.1.2 = vt
    generalize b.term = t
    intro hT
    cases hT <;> trivial
  · obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
    obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
    obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
      Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
    cases hI with
    | op h => nomatch h
    | @call _ dt fe args anns obs _ _ hC =>
    obtain ⟨s, hfe, -, -, -, hA, -, -, -, hfaR, hrs, -, hmd, -⟩ := hC
    subst hfe
    have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
    have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
    have hci := List.mem_of_getElem? hcode
    have hparts := Equiv.Whole.InF5Facts.callOkD5_parts
      (Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb hci ⟨_, _, _, _, rfl⟩)
    have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hparts.annsOk
    have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
      refine Equiv.Sim.CallF4.args_immarg_nil hA ?_
      have hFa := hparts.argsOk
      rw [List.all_eq_true] at hFa ⊢
      intro p hp'
      have := hFa p hp'
      simp only [Bool.and_eq_true] at this
      exact this.2
    obtain ⟨-, hat, -⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
    rw [Equiv.Sim.Call.ann_fun_attributes_tail anns hann'] at hfaR
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hann'] at hrs
    refine ⟨Equiv.Corr.FnAttrRel.nil_call_eq hfaR, hrs.nil_eq.1, hmd, fun a ha => ?_⟩
    have := List.all_eq_true.1 hat a ha
    simpa using this

/-- `m`'s declarations have no parameter or return attributes (as `declAttrsNilL_of_shapeCtx`). -/
theorem declAttrsNilL_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hcp : Equiv.Corr.CorrP p m) : DeclAttrsNilL m := by
  have hdo := Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp
  obtain ⟨ws, hC⟩ := hcp.1
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := List.all_eq_true.1 hdo vd (List.mem_filter.1 hvd).1
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

/-! ### The start function -/

theorem startArgs_plain {ts : List Ty} {os : List Opd} :
    ∀ a ∈ (ts.zip os).map (fun (x : Ty × Opd) => ({ ty := x.1, val := x.2 } : Arg)),
      a.attrs = {} := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨_, -, rfl⟩ := ha; rfl

/-- **The start function's shape** (Start.lean `startFunc`): no parameter or return attributes,
one block ending in `ret`, whose calls (`opCall`, `mainCall`) are plain. -/
theorem startFunc_shape {n f : Nat} {main start : Func} {ops : List Libc.StartFn}
    {envs : List GlobalId} (hs : Start.startFunc n f main ops envs = some start) :
    start.paramAttrs = [] ∧ start.retAttrs = {} ∧
      ∀ (l : Nat) (b : Block), start.blocks[l]? = some b →
        TermF b.term ∧ ∀ (pc : Nat) (c : Call), b.insts[pc]? = some (.call c) → CallPlain c := by
  unfold Start.startFunc at hs
  dsimp only at hs
  revert hs
  split <;> (try split) <;> intro hs <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs
  all_goals obtain ⟨a, -, rfl⟩ := hs
  all_goals refine ⟨rfl, rfl, fun l b hb => ?_⟩
  all_goals rcases l with _ | l <;> simp at hb
  all_goals subst hb
  all_goals refine ⟨trivial, fun pc c hc => ?_⟩
  all_goals
    have h := List.mem_of_getElem? hc
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · obtain ⟨x, -, hx⟩ := List.mem_map.mp h
      simp only [Start.opCall, Inst.call.injEq] at hx
      subst hx
      exact ⟨rfl, rfl, rfl, startArgs_plain⟩
    · obtain ⟨g, -, hg⟩ := List.mem_map.mp h
      cases hg
    · simp only [Start.mainCall, Inst.call.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, startArgs_plain⟩

theorem startDecl_builtin (op : Libc.StartFn) : ∃ f, (Start.startDecl op).builtin? = some f := by
  cases op <;> exact ⟨_, rfl⟩

/-! ### The linked module -/

/-- **The static premises at the linked module.** -/
theorem linked_static {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (h : Start.link m = .ok lm) :
    FnShapeL lm ∧ DeclAttrsNilL lm ∧ DeclsSomeBuiltin lm := by
  have hp6 : Equiv.Fragment.InF6 p := hp.inF5.inF6
  obtain ⟨f, main, start, -, hs, rfl⟩ := StartLinkRel.link_spec h
  have hF := fnShapeL_of_corr hp6 hc
  have hD := declAttrsNilL_of_corr hp6 hc
  have hB := Equiv.Whole.ArgvStrEq.declsBuiltin_of_ctx hp6 hc
  refine ⟨?_, ?_, ?_⟩
  · intro g fn hg
    simp only [Start.linkWith, Array.getElem?_push] at hg
    split at hg
    · cases hg
      obtain ⟨h1, h2, h3⟩ := startFunc_shape hs
      exact ⟨(by rw [h1]; intro a ha; cases ha), h2, h3⟩
    · exact hF g fn hg
  · intro dc hm
    simp only [Start.linkWith, Array.toList_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hD dc hm
    · simp only [List.mem_map] at hm
      obtain ⟨op, -, rfl⟩ := hm
      exact ⟨(fun a ha => by cases ha), rfl⟩
  · intro d dc hd
    have hm := Array.mem_of_getElem? hd
    simp only [Start.linkWith, Array.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hm
      obtain ⟨g, hg, -⟩ := hB i dc hi
      exact ⟨g, hg⟩
    · simp only [List.mem_toArray, List.mem_map] at hm
      obtain ⟨op, -, rfl⟩ := hm
      exact startDecl_builtin op

/-! ## (b) The shape invariant -/

section Pieces

variable {H : Type} [LHeap H] [Who]

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- `ArgvStrEq.envStep_shape` with `DeclsSomeBuiltin`. -/
theorem envStep_shapeL (cfg : SemCfg) {m : Module} (hd : DeclsSomeBuiltin m) (e : EnvFrame) :
    Rets (StepShape m) (envStep (H := H) cfg m e) := by
  unfold envStep
  split
  · rename_i how he
    first
      | exact exitStep_shape m he
      | exact Rets.bind_of (exitStep_shape m he) fun _ h => Rets.pure h
  refine Rets.bind_of (decl?_shape m e.decl) fun dc hdc => ?_
  obtain ⟨f, hf⟩ := hd _ _ hdc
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

/-- `ArgvStrEq.mstep_shape` with `DeclsSomeBuiltin`. -/
theorem mstep_shapeL (cfg : SemCfg) {m : Module} (hm : NoResume m) (hd : DeclsSomeBuiltin m)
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
    | env e => exact rets_map_of (envStep_shapeL cfg hd e) hst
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

/-- `ArgvStrEq.shapeMS_reach` with `DeclsSomeBuiltin`. -/
theorem shapeMS_reachL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hm : NoResume m) (hd : DeclsSomeBuiltin m) {x : MCfg} (hx : ReachL m f args o x) :
    ShapeMS m x.1 := by
  induction hx with
  | start _ =>
    intro fr hfr
    simp only [rootStack, List.mem_singleton] at hfr
    subst hfr
    simp [ShapeSusp, EnvFrame.start]
  | step _ hstep ih =>
    exact machineT_of_rets (letI : Who := Who.main; mstep_shapeL (H := Mem) {} hm hd ih) hstep

/-- **(b) `linkedShape_stmt`, proved.** -/
theorem linkedShape : StartLinkRel.linkedShape_stmt := by
  intro p m lm file o hp hc hl xL hx
  obtain ⟨hF, -, hB⟩ := linked_static hp hc hl
  exact shapeMS_reachL (noResume_of_fnShapeL hF) hB hx

/-! ## (c) The stack invariant -/

/-- A callee of the linked module makes no late claims (`calleeLate_empty6`). -/
theorem calleeLate_emptyL {m : Module} (hF : FnShapeL m) (hde : DeclAttrsNilL m)
    {site : Bool} (hsite : site = false) (args : List Val) (code : Code) :
    CalleeLate.of m args site code = {} := by
  subst hsite
  unfold CalleeLate.of
  split
  · split
    · rename_i fn hf
      obtain ⟨hpa, hra, -⟩ := hF _ _ hf
      rw [returnedParams_nil _ _ _ _ hpa, hra]; rfl
    · rfl
  · split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      rw [returnedParams_nil _ _ _ _ this.1]; rfl
    · rfl
  · rfl

section
variable [Who]

omit [Who] in
/-- A callee of the linked module has empty return attributes (`rets_retAttrs6`). -/
theorem rets_retAttrsL {m : Module} (hF : FnShapeL m) (hde : DeclAttrsNilL m)
    (t : CallTarget) : Rets (fun r => r = {}) (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs Code.retAttrs
  split
  · exact Rets.bind_of (Equiv.Whole.ArgvStrEq.rets_funcAt m _) fun _ hfn =>
      Rets.pure (hF _ _ hfn).2.1
  · unfold Module.decl?
    split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      simp only [pure_bind]
      exact Rets.pure this.2
    · exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
  · exact Rets.pure rfl

/-- **A frame step of the linked module** suspends, at a call, an F4-shaped frame
(`rets_fnStep6`). -/
theorem rets_fnStepL (cfg : SemCfg) {m : Module} (hF : FnShapeL m) (hde : DeclAttrsNilL m)
    (fr : FnFrame) : Rets StepOk (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  refine Rets.bind_of (Equiv.Whole.ArgvStrEq.rets_funcAt m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (Equiv.Whole.ArgvStrEq.rets_blockAt fn fr.blk) fun b hb => ?_
  have hT := ((hF _ _ hfn).2.2 _ _ hb).1
  dsimp only
  split
  · -- a call
    rename_i c hci
    obtain ⟨hsa, hsr, hmd, harg⟩ := ((hF _ _ hfn).2.2 _ _ hb).2 _ _ hci
    refine Rets.bind fun r => ?_
    split
    · exact Rets.pure trivial
    · rename_i tgt
      split
      all_goals
        first
        | (refine Rets.bind_of (rets_retAttrsL hF hde tgt) fun cr hcr => Rets.pure ?_)
        | (refine Rets.bind fun _ => Rets.bind_of (rets_retAttrsL hF hde tgt) fun cr hcr =>
            Rets.pure ?_)
        exact ⟨(by intro _ _ h; cases h), hsa, hsr, hmd, harg, copyCharge_zero cfg harg, hcr,
          calleeLate_emptyL hF hde (by rw [hsr]) _ _⟩
  · -- an `alloca`
    inl_walk6
  · -- another instruction
    inl_walk6
  · -- the terminator
    split
    next => inl_walk6
    next => inl_walk6
    next => inl_walk6
    next => exact Equiv.Whole.UBFreeOracleIndepAStack.rets_mono (rets_leave fn _ _) fun y hy => by subst hy; intro e h; cases h
    next o ht =>
      refine Rets.bind fun v => ?_
      refine Rets.bind fun w => ?_
      exact Equiv.Whole.UBFreeOracleIndepAStack.rets_mono (rets_leave fn _ _) fun y hy => by subst hy; intro e h; cases h
    next => exact Rets.throw _
    all_goals
      rename_i ht
      rw [ht] at hT
      exact hT.elim

/-- **An environment step of the linked module** (`rets_envStep` with `DeclsSomeBuiltin`). -/
theorem rets_envStepL (cfg : SemCfg) {m : Module} (hdb : DeclsSomeBuiltin m)
    (e : EnvFrame) : Rets StepOk (envStep cfg m e : M StepRes) := by
  unfold envStep
  cases he : e.exit with
  | some how => exact rets_exitStep m e how
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
    | some dc =>
      obtain ⟨f, hb⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure (by simp [StepOk])
        | exact rets_mono (Equiv.Whole.UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
            fun y hy => by subst hy; trivial
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))

end

/-- **`StackF4` along `ReachL`** of the linked module (`stackF4_of_reach`; the `ret` arm reads
`ShapeMS`'s `ret v` from (b)). -/
theorem stackF4_reachL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hF : FnShapeL m) (hde : DeclAttrsNilL m) (hdb : DeclsSomeBuiltin m)
    {x : MCfg} (hx : ReachL m f args o x) : StackF4 x.1 := by
  have hshape : ∀ y, ReachL m f args o y → ShapeMS m y.1 :=
    fun y hy => shapeMS_reachL (noResume_of_fnShapeL hF) hdb hy
  induction hx with
  | start h => simp [StackF4, rootStack, SuspF4]
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have hSh := hshape x hx
    have h := Equiv.Whole.UBFreeOracleIndepAReach.machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih hSh ⊢
    match c, h, hSh with
    | .call cc st, h, _ =>
      obtain ⟨_, -, he⟩ := Equiv.Whole.UBFreeOracleIndepAReach.run_map_ok h
      cases he
      exact ih
    | .exec (.fn fr) st, h, _ =>
      obtain ⟨y, h1, he⟩ := Equiv.Whole.UBFreeOracleIndepAReach.run_map_ok h
      have hy : StepOk y := rets_fnStepL {} hF hde fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .exec (.env e) st, h, _ =>
      obtain ⟨y, h1, he⟩ := Equiv.Whole.UBFreeOracleIndepAReach.run_map_ok h
      have hy : StepOk y := rets_envStepL {} hdb e _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .ret r [], h, _ =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (susp :: st), h, hSh =>
      obtain ⟨⟨v, rfl⟩, -⟩ := hSh
      obtain ⟨y, h1, he⟩ := Equiv.Whole.UBFreeOracleIndepAReach.run_map_ok h
      have hy : ∃ c, y = .inl c := by
        cases susp with
        | fn fr => exact rets_fnResume m fr v _ _ _ _ _ h1
        | env e => exact rets_envResume e v _ _ _ _ _ h1
      obtain ⟨c, rfl⟩ := hy
      cases he
      exact fun c hc => ih c (List.mem_cons_of_mem _ hc)

/-- **(c) `linkedStack_stmt`, proved.** -/
theorem linkedStack : StartLinkRel.linkedStack_stmt := by
  intro p m lm file o hp hc hl xL hx
  obtain ⟨hF, hD, hB⟩ := linked_static hp hc hl
  exact stackF4_reachL hF hD hB hx

/-! ## The linked run's reach invariant -/

/-- (a), from (c) by `linkedWf_of_stack`. -/
theorem linkedWf : StartLinkRel.linkedWf_stmt := StartLinkRel.linkedWf_of_stack linkedStack

/-- **`linkedReachInv_stmt`, proved**: (a)-(c) at every reachable linked configuration. -/
theorem linkedReachInv : StartLinkRel.linkedReachInv_stmt :=
  StartLinkRel.linkedReachInv_of_pieces linkedWf linkedShape linkedStack

end Equiv.Whole.StartLinkLinkedShape
