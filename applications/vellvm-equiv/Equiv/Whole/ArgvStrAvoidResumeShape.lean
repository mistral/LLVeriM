import Equiv.Whole.ArgvStrAvoidTerm
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts

/-!
# The L-side half of the `argv` lock: the caller's shape

`resumeShape : ResumeShapeStmt` (as stated in `ArgvStrAvoidResume`, no restatement): at a reached
`.ret r (.fn fr :: st)` of the `"todo"` run, the caller `fr` is `UBFreeOracleIndepB.FrameF4`. It
is the last named premise of `fnResumeCase_of`.

Port of the A route's `UBFreeOracleIndepAStack.stackOkL_of_reach` (a second `ReachL` induction on
"every suspended function frame is `FrameF4`", `SuspF4`), with F6 facts in place of `InF4L`:

| step | why every suspended frame stays `SuspF4` |
|---|---|
| set-up (`rootStack`) | one environment frame |
| `init` | the stack is unchanged |
| `fnStep` (`rets_fnStep6`) | a call suspends `{fr with k := .inst, site := c, ..}`: the site has no attributes or metadata and its arguments none (`callSite_of_shapeCtx`: `CorrP`'s `CallRel` with `callOkD5`'s annotations and arguments, as `CallDefWildF6`), so `copyCharge = 0` (`copyCharge_zero`); the callee's return attributes and late claims are empty (`funcAttrs_of_shapeCtx`, `declAttrsNilL_of_shapeCtx`); `resume`/`indirectbr`/`invoke` have no `TermRel` (`termRel_of`) |
| `envStep` (`rets_envStep`) | `DeclsBuiltin` (`declsBuiltin_of_corr5`), as `envStepCase` |
| `fnResume`, `EnvFrame.resume` | the result is a value (`StrShape.noUnwind`, `ShapeCtx`'s reached clause), so both return `.inl` (`rets_fnResume`, `rets_envResume`) |

Unlike the A route, no "no unwind is returned" half is carried: F8 (`StrShape.noUnwind`) gives it
at every reached return.

The induction runs in `ShapeCtx` (`StrCtx` and F8 at every reached configuration), not `AvCtx`:
`resumeShape` takes it from `AvCtx` (`shapeCtx_of_avCtx`), and `callResumeShape_of_shape` from
`StrCtx` and `StrShapeStmt` (`shapeCtx_of_strShape`), for `ArgvStrStepCallResume.CallResumeShapeStmt`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)
open Equiv.Whole.UBFreeOracleIndepAStack (SuspF4 StepOk rets_mono copyCharge_zero
  returnedParams_nil rets_leave rets_envStep rets_fnResume rets_envResume)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4 DeclAttrsNilL)

/-! ## The setting of the induction -/

/-- **The setting of `stackF4_of_reach`**: `AvCtx` with only the F6 shape (F8, `StrShape`) at every
reached configuration. The induction reads `StrCtx` and `StrShape.noUnwind`, nothing of `StrLockV`
or `StrLow`, so it needs no more; `AvCtx` gives it (`shapeCtx_of_avCtx`), and so does `StrCtx` with
`StrShapeStmt` (`shapeCtx_of_strShape`), which is the form `CallResumeShapeStmt`
needs (`callResumeShape_of_shape`). -/
def ShapeCtx (m : Module) (f : FnId) (o : Orc) (sb : BlockId) : Prop :=
  ∃ p fn l s1, StrCtx p m f fn l s1 ∧ o = oracleOf6 p m "todo" ∧ sb = s1.mem.blocks.size ∧
    ∀ x, ReachL m f (argcArgsL "todo") o x → StrShape m x

/-- `AvCtx` contains `ShapeCtx` (its reached clause's `StrShape` part). -/
theorem shapeCtx_of_avCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId}
    (hc : AvCtx m f o sb) : ShapeCtx m f o sb := by
  obtain ⟨p, fn, l, s1, hS, ho, hsb, h⟩ := hc
  exact ⟨p, fn, l, s1, hS, ho, hsb, fun x hx => (h x hx).2.1⟩

/-- `StrCtx` and `StrShapeStmt` give `ShapeCtx` at the `"todo"` oracle and `s1`'s block count. -/
theorem shapeCtx_of_strShape (hSh : StrShapeStmt) {p : Equiv.Fragment.Prog} {m : Module}
    {f : FnId} {fn : Func} {l : List Event} {s1 : St} (hS : StrCtx p m f fn l s1) :
    ShapeCtx m f (oracleOf6 p m "todo") s1.mem.blocks.size :=
  ⟨p, fn, l, s1, hS, rfl, rfl, fun x hx => hSh p m f fn l s1 hS x hx⟩

/-- Use the `StrCtx` part of `ShapeCtx`. -/
theorem ShapeCtx.strCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId} {P : Prop}
    (hc : ShapeCtx m f o sb) (k : ∀ p fn l s1, StrCtx p m f fn l s1 → P) : P := by
  obtain ⟨p, fn, l, s1, hS, -⟩ := hc
  exact k p fn l s1 hS

/-! ## F6 facts of the setting -/

/-- A defined function of the setting has no parameter or return attributes (`hA_of_inF6` through
`FuncRel`, as `fnFacts_of_avCtx`). -/
theorem funcAttrs_of_shapeCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : ShapeCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    (∀ a ∈ fn.paramAttrs, a = {}) ∧ fn.retAttrs = {} := by
  obtain ⟨p, fn0, l, s1, ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d (List.mem_of_getElem? hd)
  refine ⟨fun a ha => ?_, hR.retAttrs_empty hpa0⟩
  have h := hR.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h
  simpa using h a ha

/-- The declarations of the setting have no parameter or return attributes (`declOkD` of F6,
through `DeclRel`, as `UBFreeOracleIndepBM4.declAttrsNilL_of_setting`). -/
theorem declAttrsNilL_of_shapeCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId}
    (hc : ShapeCtx m f o sb) : DeclAttrsNilL m := by
  obtain ⟨p, fn0, l, s1, ⟨hp, hcp, -⟩, -⟩ := hc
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

/-- **A call of a defined function of the setting** has no function, return or argument
attributes and no metadata: `CorrP`'s `CallRel`, with `callOkD5`'s annotations (`tail`/`notail`
only) and arguments (`immarg` only, which `ArgsRel` excludes), as `CallDefWildF6.callDef6W_of`. -/
theorem callSite_of_shapeCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : ShapeCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call} (hi : b.insts[pc]? = some (.call c)) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ c.md = {} ∧ ∀ a ∈ c.args, a.attrs = {} := by
  obtain ⟨p, fn0, l1, s1, ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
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

/-! ## The callee's attributes -/

/-- A callee of the setting makes no late claims. -/
theorem calleeLate_empty6 {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : ShapeCtx m f o sb)
    {site : Bool} (hsite : site = false) (args : List Val) (code : Code) :
    CalleeLate.of m args site code = {} := by
  subst hsite
  have hde := declAttrsNilL_of_shapeCtx hc
  unfold CalleeLate.of
  split
  · split
    · rename_i fn hf
      obtain ⟨hpa, hra⟩ := funcAttrs_of_shapeCtx hc hf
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
theorem rets_funcAt (m : Module) (g : FnId) :
    Rets (fun fn => m.funcs[g]? = some fn) (m.func? g : M Func) := by
  unfold Module.func?
  split
  · rename_i fn hf; exact Rets.pure hf
  · exact Rets.throw _

omit [Who] in
theorem rets_blockAt (fn : Func) (l : Label) :
    Rets (fun b => fn.blocks[l]? = some b) (fn.block? l : M Block) := by
  unfold Func.block?
  split
  · rename_i b hb; exact Rets.pure hb
  · exact Rets.throw _

omit [Who] in
/-- A callee of the setting has empty return attributes. -/
theorem rets_retAttrs6 {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : ShapeCtx m f o sb)
    (t : CallTarget) : Rets (fun r => r = {}) (t.retAttrs m : M ParamAttrs) := by
  have hde := declAttrsNilL_of_shapeCtx hc
  unfold CallTarget.retAttrs Code.retAttrs
  split
  · exact Rets.bind_of (rets_funcAt m _) fun _ hfn =>
      Rets.pure (funcAttrs_of_shapeCtx hc hfn).2
  · unfold Module.decl?
    split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      simp only [pure_bind]
      exact Rets.pure this.2
    · exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
  · exact Rets.pure rfl

/-- The `.inl` arms of a frame step. -/
macro "inl_walk6" : tactic => `(tactic| repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)))

/-- **A frame step of the setting** suspends, at a call, an F4-shaped frame (`StepOk`). -/
theorem rets_fnStep6 (cfg : SemCfg) {m : Module} {f : FnId} {o : Orc} {sb : BlockId}
    (hc : ShapeCtx m f o sb) (fr : FnFrame) : Rets StepOk (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  refine Rets.bind_of (rets_funcAt m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (rets_blockAt fn fr.blk) fun b hb => ?_
  obtain ⟨bs, w, sc, src, vt, hT, -⟩ := (hc.strCtx fun _ _ _ _ hS => termRel_of_strCtx hS hfn hb)
  dsimp only
  split
  · -- a call
    rename_i c hci
    obtain ⟨hsa, hsr, hmd, harg⟩ := callSite_of_shapeCtx hc hfn hb hci
    refine Rets.bind fun r => ?_
    split
    · exact Rets.pure trivial
    · rename_i tgt
      split
      all_goals
        first
        | (refine Rets.bind_of (rets_retAttrs6 hc tgt) fun cr hcr => Rets.pure ?_)
        | (refine Rets.bind fun _ => Rets.bind_of (rets_retAttrs6 hc tgt) fun cr hcr =>
            Rets.pure ?_)
        exact ⟨(by intro _ _ h; cases h), hsa, hsr, hmd, harg, copyCharge_zero cfg harg, hcr,
          calleeLate_empty6 hc (by rw [hsr]) _ _⟩
  · -- an `alloca`
    inl_walk6
  · -- another instruction
    inl_walk6
  · -- the terminator
    split
    next => inl_walk6
    next => inl_walk6
    next => inl_walk6
    next => exact rets_mono (rets_leave fn _ _) fun y hy => by subst hy; intro e h; cases h
    next o ht =>
      refine Rets.bind fun v => ?_
      refine Rets.bind fun w => ?_
      exact rets_mono (rets_leave fn _ _) fun y hy => by subst hy; intro e h; cases h
    next => exact Rets.throw _
    all_goals
      rename_i ht
      rw [ht] at hT
      cases hT

end

/-! ## The induction -/

/-- Every suspended frame of a machine state is `SuspF4`. -/
def StackF4 : MState CallTarget CallFrame Ret → Prop
  | .call _ st => ∀ c ∈ st, SuspF4 c
  | .exec _ st => ∀ c ∈ st, SuspF4 c
  | .ret _ st => ∀ c ∈ st, SuspF4 c

/-- **`StackF4` along `ReachL`** in the setting. -/
theorem stackF4_of_reach {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : ShapeCtx m f o sb)
    {x : MCfg} (hx : ReachL m f (argcArgsL "todo") o x) : StackF4 x.1 := by
  have hc' := hc
  obtain ⟨pp, fn0, l0, sI, hS, -, -, hreach⟩ := hc'
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hS.2.1.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hS.1)
  induction hx with
  | start h => simp [StackF4, rootStack, SuspF4]
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have hSh := hreach x hx
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih hSh ⊢
    match c, h, hSh with
    | .call cc st, h, _ =>
      obtain ⟨_, -, he⟩ := run_map_ok h
      cases he
      exact ih
    | .exec (.fn fr) st, h, _ =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepOk y := rets_fnStep6 {} hc fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .exec (.env e) st, h, _ =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepOk y := rets_envStep {} hdb e _ _ _ _ _ h1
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
      obtain ⟨v, rfl⟩ := hSh.noUnwind r susp st rfl
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : ∃ c, y = .inl c := by
        cases susp with
        | fn fr => exact rets_fnResume m fr v _ _ _ _ _ h1
        | env e => exact rets_envResume e v _ _ _ _ _ h1
      obtain ⟨c, rfl⟩ := hy
      cases he
      exact fun c hc => ih c (List.mem_cons_of_mem _ hc)

/-- **`ResumeShapeStmt`**, proved: at a reached `.ret r (.fn fr :: st)`, `fr` is `FrameF4`
(`stackF4_of_reach`). -/
theorem resumeShape : ResumeShapeStmt := by
  intro m f o sb hc x hx r fr st hx1
  have h := stackF4_of_reach (shapeCtx_of_avCtx hc) hx
  rw [hx1] at h
  exact h _ List.mem_cons_self

/-- **`ResumeShapeStmt`'s body at `StrCtx`'s binders, given `StrShapeStmt`**: at a reached
`.ret r (.fn fr :: st)` of the `"todo"` run, `fr` is `FrameF4` (`stackF4_of_reach` at
`shapeCtx_of_strShape`). The binders are `ArgvStrStepCallResume.CallResumeShapeStmt`'s
verbatim, so at the argc-drop assembly
`CallResumeShapeStmt_of_shape : CallResumeShapeStmt := callResumeShape_of_shape strShape_reach`
discharges `callArm_fnResume_of`'s premise. -/
theorem callResumeShape_of_shape (hSh : StrShapeStmt) :
    ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
      Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
      mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
      ∀ (l : List Event) (s1 : St),
        (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
          .ret l (.ok (), s1) →
        ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
          ∀ (r : Ret) (fr : FnFrame) (st : List CallFrame), x.1 = .ret r (.fn fr :: st) →
            FrameF4 fr := by
  intro p m f fn hp hc hr hmi hf hty l s1 hi x hx r fr st hx1
  have h := stackF4_of_reach (shapeCtx_of_strShape hSh ⟨hp, hc, hr, hmi, hf, hty, hi⟩) hx
  rw [hx1] at h
  exact h _ List.mem_cons_self

end Equiv.Whole.ArgvStrEq
