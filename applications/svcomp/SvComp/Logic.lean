import SvComp.BigStep
import LLVM2Lean.IR.Spec
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.CallOfBody
import Std.Tactic.Do

/-!
# The program logic on the adapter

A big-step obligation (`SvComp.BigStepSafe`) is a triple on `SvComp.call cfg m`, the big-step call
of the adapter's frame semantics. On a defined function it is the program logic's block view
(`call_fn`, the adapter's `Module.call_fn`): outside no-overflow (`Unobserved`) the adapter differs
from `IR.sem` only at a call's entry (the monitor) and in environment frames, and compression of a
defined function's frame loop never reaches either (`comp_eq_of_fn`). Under no-overflow every
frame step observes signed arithmetic first; its block view is in `SvComp/OverflowLogic.lean`. Entering the monitored target is the bad outcome
`unsupported entryFailure` (`call_target`), which no `NoBad` triple allows.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR


/-- Compression of two frame steps that agree on defined functions' frames agrees there:
compression continues only to mid-block frames, which are defined functions' frames. -/
theorem comp_le_of_fn (step₁ step₂ : CallFrame → M (CallFrame ⊕ Ret))
    (h : ∀ fr, step₁ (.fn fr) = step₂ (.fn fr)) :
    ∀ fr, comp Mid step₁ (.fn fr) ⊑ comp Mid step₂ (.fn fr) := by
  apply comp.fixpoint_induct Mid step₁ (fun C => ∀ fr, C (.fn fr) ⊑ comp Mid step₂ (.fn fr))
  · exact admissible_pi _ fun fr => adm_at (CallFrame.fn fr) (fun _ hc h' => csup_le hc h')
  · intro C ih fr
    show (step₁ (.fn fr) >>= compK Mid C) ⊑ _
    rw [comp_unfold, h fr]
    apply MonoBind.bind_mono_right
    rintro (s' | r)
    · cases s' with
      | fn fr' =>
        cases hN : Mid (.fn fr')
        · rw [compK_inl_false _ hN, compK_inl_false _ hN]
        · rw [compK_inl_true _ hN, compK_inl_true _ hN]; exact ih fr'
      | env e =>
        rw [compK_inl_false _ rfl, compK_inl_false _ rfl]
    · exact PartialOrder.rel_refl

theorem comp_eq_of_fn (step₁ step₂ : CallFrame → M (CallFrame ⊕ Ret))
    (h : ∀ fr, step₁ (.fn fr) = step₂ (.fn fr)) (fr : FnFrame) :
    comp Mid step₁ (.fn fr) = comp Mid step₂ (.fn fr) :=
  PartialOrder.rel_antisymm (comp_le_of_fn step₁ step₂ h fr)
    (comp_le_of_fn step₂ step₁ (fun fr => (h fr).symm) fr)

/-- A configuration whose frame steps are `IR.sem`'s: every property but no-overflow, whose
frames observe signed arithmetic first (`SvComp/OverflowLogic.lean` has its block view). Decided
on a literal configuration by `rfl`. -/
def Unobserved (cfg : Config) : Prop := (cfg.property == .noOverflow) = false

theorem fstep_fn_unobserved {cfg : Config} (h : Unobserved cfg) (m : Module) (fr : FnFrame) :
    (sem cfg m).fstep (.fn fr) = (IR.sem semCfg m).fstep (.fn fr) := by
  show (if cfg.property == .noOverflow then fnStepOv semCfg m fr else fnStep semCfg m fr) = _
  rw [h]; rfl

/-- The adapter's frame loop from a block entry of a defined function is the block view. -/
theorem iter_entry_adapter (cfg : Config) (hov : Unobserved cfg) (m : Module)
    (X : CallTarget → M Ret) {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn) (j : Label × Env) :
    iter (bigStep (sem cfg m) X) (entry f j) = runBM (fnBody semCfg m X f fn) j := by
  rw [← iter_comp Mid (bigStep (sem cfg m) X)]
  refine iter_embed (entry f) _ (fun j => blockStep (fnBody semCfg m X f fn j)) (fun j => ?_) j
  rw [← comp_entry (cfg := semCfg) (call := X) hf j]
  exact comp_eq_of_fn (bigStep (sem cfg m) X) (bigStep (IR.sem semCfg m) X)
    (fun fr => by simp only [bigStep, fstep_fn_unobserved hov]; rfl) _
/-- The adapter's big-step call. -/
abbrev call (cfg : Config) (m : Module) : CallTarget → M Ret := callBig (sem cfg m)

/-- A call target the monitor lets through: not the target of an unreach-call property. -/
def Unmonitored (cfg : Config) (m : Module) (c : CallTarget) : Prop :=
  (cfg.property == .unreachCall && targetCall m cfg.target c) = false

theorem init_unmonitored {cfg : Config} {m : Module} {c : CallTarget} (h : Unmonitored cfg m c) :
    (sem cfg m).init c = IR.init semCfg m c := by
  show (do
    if cfg.property == Property.unreachCall && targetCall m cfg.target c then unsupported entryFailure
    IR.init semCfg m c) = _
  rw [h]; simp

/-- **`Module.call_fn` for the adapter**: the big-step call of a defined function the monitor lets
through is the jumps-as-exceptions loop over its blocks, callees by `SvComp.call`. -/
theorem call_fn (cfg : Config) (hov : Unobserved cfg) (m : Module) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) (args : List Val) (tys : List Ty) (site : FnAttrs)
    (hu : Unmonitored cfg m ⟨.fn f, args, tys, site⟩) :
    call cfg m ⟨.fn f, args, tys, site⟩ =
      (enterFn semCfg m f args site >>= fun ρ => runBM (fnBody semCfg m (call cfg m) f fn) (0, ρ)) := by
  rw [call, callBig_unfold, init_unmonitored hu, init_eq, bind_assoc]
  congr 1; funext ρ
  rw [pure_bind]
  exact iter_entry_adapter cfg hov m _ hf (0, ρ)

/-- **Entering the monitored target is a bad outcome** (`unsupported entryFailure`). -/
theorem call_target {target : String} {m : Module} {c : CallTarget}
    (h : targetCall m target c = true) :
    call { target } m c = unsupported entryFailure := by
  rw [call, callBig_unfold]
  show ((do
    if ({ target } : Config).property == Property.unreachCall && targetCall m target c then
      unsupported entryFailure
    IR.init semCfg m c) >>= _) = _
  simp only [h, Bool.and_true]
  rfl
/-- **`Module.call_of_body` for the adapter**: a function contract from a contract on its body, the
entry discharged once by `entryOK` (no `norecurse` anywhere, plain integer arguments; nothing about
`noalias`, so the adapter's exact `noalias` check does not matter). -/
theorem call_of_body {cfg : Config} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} {site : FnAttrs} (hov : Unobserved cfg) (hf : m.funcs[f]? = some fn)
    (hok : entryOK m fn args site = true) (hu : Unmonitored cfg m ⟨.fn f, args, tys, site⟩)
    {P : SemM.Assn St Event} {Q : Ret → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (hP : ∀ o s h, P o s h → activeOK m s)
    (hbody : Triple (runBM (fnBody semCfg m (call cfg m) f fn) (0, args.toArray))
      (fun o s' h => ∃ s, P o s h ∧ s' = enterSt semCfg f (fn.attrs.meet site) s) Q E) :
    Triple (call cfg m ⟨.fn f, args, tys, site⟩) P Q E := by
  rw [call_fn cfg hov m hf args tys site hu]
  refine Triple.bind _ _ (fun ρ o s' h => ρ = args.toArray ∧ ∃ s, P o s h ∧
      s' = enterSt semCfg f (fn.attrs.meet site) s)
    ⟨fun o s h hp => (Spec.enterFn hf hok _ E).le_wp o s h
      ⟨hP o s h hp, trivial, rfl, s, hp, rfl⟩⟩
    fun ρ => ⟨fun o s h ⟨hρ, hq⟩ => hρ ▸ hbody.le_wp o s h hq⟩

/-! ## The verifier's nondeterministic inputs -/

/-- The width of the `__VERIFIER_nondet_*` declaration `d` of `m`, if it is one the adapter
admits (`nondetDecl`); `none` for any other declaration. Decided on a literal module by `rfl`. -/
def nondetWidthOf (m : Module) (d : DeclId) : Option Nat :=
  m.decls[d]?.bind fun dc => if nondetDecl dc then nondetWidth dc.name else none

/-- The static checks of a call without arguments to `d`, decided on the literal module (by
`rfl`): `d` is an admitted `__VERIFIER_nondet_*` declaration (`nondetWidthOf`), the call has no
unmodelled return attribute, its type is `d`'s, and its return ABI attributes are `d`'s
(`abiMismatch`). -/
def nondetCallOK (m : Module) (d : DeclId) (fty : FnTy) (ra : ParamAttrs) : Bool :=
  (nondetWidthOf m d).isSome && ra.unchecked.isNone && !ra.noalias &&
    (match m.decls[d]? with
      | some dc => dc.ty == fty && (abiMismatch [] ra (dc.paramAttrs.map ParamAttrs.valueChecks)
          dc.retAttrs fty.params.length).isNone
      | none => false)

/-- **The start of a call of a `__VERIFIER_nondet_*` declaration**: the call target `.decl d`,
whose result `Spec.call_nondet` gives. Only the verifier's nondet declarations are taken: a call of
any other external declaration has no spec, as the adapter admits no other environment call that
returns. The static checks are a side condition decided on the literal module. -/
@[spec] theorem Spec.beginCall_nondet (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env)
    (d : DeclId) (fty : FnTy) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind) (md : ValMd)
    (cc : Option CallConv) (h : nondetCallOK m d fty ra = true)
    (hrt : Code.returnsTwice m attrs (.decl d) = false)
    (Q : CallTarget ⊕ Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (beginCall cfg m fn ρ ⟨.external d, fty, [], attrs, ra, tk, md, cc⟩)
      (Q (.inl ⟨.decl d, [], [], attrs⟩)) Q E := by
  refine IR.triple_of_eq_wp (y := (pure (.inl ⟨.decl d, [], [], attrs⟩) : M (CallTarget ⊕ Val)))
    ?_ fun o s h hq => by rw [M.wp_pure]; exact hq
  simp only [nondetCallOK, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨-, hra⟩, hna⟩, hm⟩ := h
  cases hd : m.decls[d]? with
  | none => simp [hd] at hm
  | some dc =>
    simp only [hd, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hm
    obtain ⟨hty, habi⟩ := hm
    have hdecl : m.decl? d = pure dc := by simp [Module.decl?, hd]
    simp [beginCall, hra, hna, Callee.resolve, codeTy, Code.paramAttrs, Code.retAttrs,
      Code.siteAttrs, hdecl, hty, habi, abiMismatchReads_none habi, hrt, Call.targetRefusal?,
      Call.refusal?, vaNoteCall, argsRefusal?, siteDeadRefusal?, raiseRefused, evalCallArgs,
      checkCallArgs, checkStoreBacks, makeCopies, Call.copyCharge, byvalBytes]

/-- What the nondet frame step needs of an admitted nondet declaration: it has no parameter
attributes and is not `noreturn`, so `builtinResult` returns the chosen value unchanged. -/
theorem nondetDecl_frame {d : Decl} (h : nondetDecl d = true) :
    d.paramAttrs = [] ∧ d.attrs.noreturn = false := by
  unfold nondetDecl at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    exact ⟨h.1.1.1.2, h.1.2⟩

/-- The adapter's call of a `__VERIFIER_nondet_*` declaration is one environment choice, returned
as a defined `iw`; nothing else of the state changes. -/
theorem call_nondet_eq {cfg : Config} {m : Module} {d : DeclId} {w : Nat} {tys : List Ty}
    {site : FnAttrs} (hw : nondetWidthOf m d = some w)
    (hu : Unmonitored cfg m ⟨.decl d, [], tys, site⟩) (hs : site.noreturn = false) :
    call cfg m ⟨.decl d, [], tys, site⟩ =
      (do let k ← (chooseEnv : M Nat); pure (Ret.ret (.int w (.val (BitVec.ofNat w k))))) := by
  simp only [nondetWidthOf, Option.bind_eq_some_iff] at hw
  obtain ⟨dc, hd, hw⟩ := hw
  split at hw
  · rename_i hn
    have hdecl : m.decl? d = pure dc := by simp [Module.decl?, hd]
    obtain ⟨hpa, hnr⟩ := nondetDecl_frame hn
    rw [call, callBig_unfold, init_unmonitored hu]
    simp only [IR.init, hdecl, pure_bind]
    rw [iter_unfold]
    simp only [bigStep, SvComp.sem, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdecl,
      pure_bind, hn, hw, List.isEmpty_nil, bind_assoc]
    have hb : ∀ v, builtinResult
        { decl := d, args := [], argTys := tys, attrs := dc.attrs.meet site } dc [] v =
          pure v := by
      intro v
      simp [builtinResult, FnAttrs.meet, hnr, hs, hpa, exitParams]
    simp only [hb, pure_bind, bigK_ret, kont_inr]
  · cases hw

/-- **A call of a `__VERIFIER_nondet_*` declaration** (the environment frame of `SvComp.sem`):
every defined `iw` is a possible result, and the call advances the environment oracle's counter
and changes nothing else. The side conditions close by `rfl` on a literal module: the declaration
is an admitted nondet one (`nondetWidthOf`), the monitor lets it through (`Unmonitored`), the call
site is not `noreturn`. A walk reaches the call through `Spec.beginCall_nondet`, which resolves
it to `.decl d`; `llvm_bwalk` takes it as `Spec.call_nondet_wp`. -/
@[spec] theorem Spec.call_nondet {cfg : Config} {m : Module} {d : DeclId} {w : Nat}
    {tys : List Ty} {site : FnAttrs} (hw : nondetWidthOf m d = some w)
    (hu : Unmonitored cfg m ⟨.decl d, [], tys, site⟩) (hs : site.noreturn = false)
    (Q : Ret → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (call cfg m ⟨.decl d, [], tys, site⟩)
      (fun o s h => ∀ x : BitVec w, Q (.ret (.int w (.val x))) o (HasTicks.bump s .env) h) Q E :=
  IR.triple_of_eq_wp (call_nondet_eq hw hu hs) fun o s h hq => by
    rw [M.wp_of_run rfl]; exact hq _

/-! ## Contracts over owned memory

The adapter's call (`SvComp.call`) in the local triple of the ownership logic (`LTriple stL`,
`LLVM2Lean/IR/Own`), as `ltripleL_call_of_body` states it for `Module.call`: a defined function's
call from its body proved block by block over owned memory (`llvm_bwalk`, `LTriple.runBM_body`),
the recursion rules on `SvComp.call`, the nondet call as the walk takes it, and the reading of a
contract on `main` as the big-step obligation. -/

section Own
open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel

/-- **The activation of a defined function, at any meaning of calls**, under a configuration whose
frames are `IR.sem`'s (`Unobserved`): `init` sets the frame up and the big step runs it with the
calls inside through `X`, as `IR.sem`'s does (`iter_entry_adapter`). -/
theorem init_iter_adapter {cfg : Config} (hov : Unobserved cfg) {m : Module}
    (X : CallTarget → M Ret) {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    (args : List Val) (tys : List Ty) (site : FnAttrs)
    (hu : Unmonitored cfg m ⟨.fn f, args, tys, site⟩) :
    ((sem cfg m).init ⟨.fn f, args, tys, site⟩ >>= iter (bigStep (sem cfg m) X)) =
      ((IR.sem semCfg m).init ⟨.fn f, args, tys, site⟩ >>= iter (bigStep (IR.sem semCfg m) X)) := by
  rw [init_unmonitored hu, init_iter_fn semCfg m X hf, init_eq, bind_assoc]
  congr 1; funext ρ
  rw [pure_bind]
  exact iter_entry_adapter cfg hov m X hf (0, ρ)

/-- **A call contract on the adapter from a body proved over owned memory**
(`ltripleL_call_of_body` for `SvComp.call`): from a caller state of `A` with owned memory `F`, the
call of the defined function `f`, which the monitor lets through, meets the body's postcondition,
provided the body, from the state entering it from any `s₀` of `A`, meets it with `F` still owned;
the body's calls go through `SvComp.call`. -/
theorem ltripleL_call_of_body {cfg : Config} (hov : Unobserved cfg) {m : Module} {f : FnId}
    {fn : Func} {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr semCfg fn args site = true) (hu : Unmonitored cfg m ⟨.fn f, args, tys, site⟩)
    {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom semCfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody semCfg m (call cfg m) f fn)
        (0, (enterR semCfg f fn site args s₀).1.toArray))
      (fun _ s _ r => s = (enterR semCfg f fn site args s₀).2 ∧ F r) Q QE D) :
    LTriple stL (call cfg m ⟨.fn f, args, tys, site⟩ : M Ret) (fun _ s _ r => A s ∧ F r) Q QE D := by
  rw [call, callBig_unfold, init_iter_adapter hov _ hf args tys site hu]
  exact ltripleL_init_of_body _ hf hok hA hbody

/-! ### Recursion on the adapter's call -/

/-- **Recursive functions on the adapter, total correctness, by a well-founded measure**
(`ltripleL_rec_total_wf` at `SvComp.call`): a family of contracts on the logical calls `a`
(the call `tgt a`) holds when each call meets its contract assuming the contract of every call `a'`
whose measure is below, the decrease a pure conjunct of its precondition. Each call's proof unfolds
it once (`SvComp.ltripleL_call_of_body`) and uses the hypothesis at its recursive call sites. -/
theorem ltripleL_call_rec_total_wf {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (cfg : Config) (m : Module) (tgt : A → CallTarget) (meas : A → W)
    (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a, (∀ a', LTriple stL (call cfg m (tgt a'))
        (fun o s hi r => rel (meas a') (meas a) ∧ P a' o s hi r) (Q a') QE D) →
      LTriple stL (call cfg m (tgt a)) (P a) (Q a) QE D) :
    ∀ a, LTriple stL (call cfg m (tgt a)) (P a) (Q a) QE D :=
  ltripleL_rec_total_wf hwf (call cfg m) tgt meas P Q hbody

/-- **Recursive functions on the adapter, total correctness, by a `Nat` measure**. -/
theorem ltripleL_call_rec_total {A : Type} (cfg : Config) (m : Module) (tgt : A → CallTarget)
    (meas : A → Nat) (P : A → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a, (∀ a', LTriple stL (call cfg m (tgt a'))
        (fun o s hi r => meas a' < meas a ∧ P a' o s hi r) (Q a') QE D) →
      LTriple stL (call cfg m (tgt a)) (P a) (Q a) QE D) :
    ∀ a, LTriple stL (call cfg m (tgt a)) (P a) (Q a) QE D :=
  ltripleL_rec_total_wf Nat.lt_wfRel.wf (call cfg m) tgt meas P Q hbody

/-- **Recursive functions on the adapter, total correctness, by a ghost index**
(`ltripleL_rec_total_wf'` at `SvComp.call`): the precondition `P a n` indexed by `n`, which it may
tie to the state (a counter held in memory, the caller's state); each call meets its contract at
`n` assuming the contract of every call at an index below `n`. -/
theorem ltripleL_call_rec_total_wf' {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (cfg : Config) (m : Module) (tgt : A → CallTarget)
    (P : A → W → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : A → Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ a n, (∀ a', LTriple stL (call cfg m (tgt a'))
        (fun o s hi r => ∃ n', rel n' n ∧ P a' n' o s hi r) (Q a') QE D) →
      LTriple stL (call cfg m (tgt a)) (P a n) (Q a) QE D) :
    ∀ a n, LTriple stL (call cfg m (tgt a)) (P a n) (Q a) QE D :=
  ltripleL_rec_total_wf' hwf (call cfg m) tgt P Q hbody

/-- **Recursive functions on the adapter with call-site shaped contracts, total correctness**
(`ltripleL_rec_keep_wf` at `SvComp.call`): each logical call's `CallSpec` holds when it does
assuming the `CallSpec` of every call below it, the decrease a conjunct of the callee's fact, which
the call site proves (`body_call_keep`). -/
theorem ltripleL_call_rec_keep_wf {A W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (cfg : Config) (m : Module) (tgt : A → CallTarget) (meas : A → W) (Pre : A → St → Prop)
    (B : A → Ret → Prop) (R : A → St → St → Prop) (F : A → LProp) (F' : A → Ret → LProp)
    {D : DivPost Event}
    (hbody : ∀ a, (∀ a', CallSpec (call cfg m (tgt a'))
        (fun s => rel (meas a') (meas a) ∧ Pre a' s) (B a') (R a') (F a') (F' a') D) →
      CallSpec (call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D) :
    ∀ a, CallSpec (call cfg m (tgt a)) (Pre a) (B a) (R a) (F a) (F' a) D :=
  ltripleL_rec_keep_wf hwf (call cfg m) tgt meas Pre B R F F' hbody

/-! ### The nondet call inside a body -/

/-- **A `__VERIFIER_nondet_*` call over owned memory** (`Spec.call_nondet` as a local triple): every
defined `iw` is a possible result; the call changes only the environment counter, so the facts
`Φ` the counter's tick keeps pass, and so does any owned frame. -/
theorem ltripleL_call_nondet {cfg : Config} {m : Module} {d : DeclId} {wd : Nat} {tys : List Ty}
    {site : FnAttrs} (hw : nondetWidthOf m d = some wd)
    (hu : Unmonitored cfg m ⟨.decl d, [], tys, site⟩) (hs : site.noreturn = false)
    (Φ : St → Prop) (hΦ : ∀ s, Φ s → Φ (HasTicks.bump s .env)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (call cfg m ⟨.decl d, [], tys, site⟩ : M Ret) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => (∃ x : BitVec wd, v = .ret (.int wd (.val x))) ∧ Φ s ∧ F r) QE D := by
  rw [call_nondet_eq hw hu hs]
  exact LTriple.bind (ltripleL_of_run (x := (chooseEnv : M Nat)) (fun s => Φ s) (fun _ s => Φ s)
      (fun o s h => ⟨_, _, rfl, rfl, hΦ s h⟩) F QE D)
    fun k => (LTriple.pure (L := stL) (Q := fun v _ s _ r =>
      (∃ x : BitVec wd, v = .ret (.int wd (.val x))) ∧ Φ s ∧ F r) (QE := QE) (D := D)
      (Ret.ret (.int wd (.val (BitVec.ofNat wd k))))).pre fun _ _ _ _ ⟨h, hF⟩ => ⟨⟨_, rfl⟩, h, hF⟩

/-- **The nondet call in the body view** (`LTriple.bodySpecCall`'s premise): from the body's
facts `Φ` at the call's entry `s₀`, the result a defined `iw` and the facts again (the tick keeps
them, `hΦ`); no atom touched. Given to `llvm_bwalk` as
`LTriple.bodySpecCall (body_call_nondet hw (by rfl) (by rfl) Φ hΦ) R [] As _ _ (fun _ _ _ _ h => h)`
or, with no atom, `bodySpecCall` at an `emp` atom. -/
theorem body_call_nondet {cfg : Config} {m : Module} {d : DeclId} {wd : Nat} {tys : List Ty}
    {site : FnAttrs} (hw : nondetWidthOf m d = some wd)
    (hu : Unmonitored cfg m ⟨.decl d, [], tys, site⟩) (hs : site.noreturn = false)
    (Φ : St → Prop) (hΦ : ∀ s, Φ s → Φ (HasTicks.bump s .env)) {D : DivPost Event}
    (s₀ : St) (h₀ : Φ s₀) (_ : True) :
    LTriple stL (call cfg m ⟨.decl d, [], tys, site⟩ : M Ret) (fun _ s _ r => s = s₀ ∧ emp r)
      (fun v _ s _ r => ((∃ x : BitVec wd, v = .ret (.int wd (.val x))) ∧ Φ s) ∧ emp r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_call_nondet hw hu hs Φ hΦ emp _ D).conseq
    (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ h₀, hr⟩) (fun _ _ _ _ _ ⟨hx, h, hr⟩ => ⟨⟨hx, h⟩, hr⟩)
    (fun _ _ _ _ h => h)

/-- **The nondet call as the body walk takes it** (`llvm_bwalk`): the call is the `wp` of one
environment answer `k` and the return of `BitVec.ofNat w k` (`call_nondet_eq`), so the walk meets
the answer as a variable and the result as a literal `Ret.ret`, and the resumption after the call
(`triple_resumeI_ret`) is not split. The width is not in the program, so the specification is given
to the walk with it, `Spec.call_nondet_wp (wd := 32)`, not tagged; the answer's step is
`body_chooseEnv`. The side conditions close by `rfl` on a literal module. -/
theorem Spec.call_nondet_wp {cfg : Config} {m : Module} {d : DeclId} {wd : Nat}
    {tys : List Ty} {site : FnAttrs} (hw : nondetWidthOf m d = some wd)
    (hu : Unmonitored cfg m ⟨.decl d, [], tys, site⟩) (hs : site.noreturn = false)
    (Q : Ret → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (call cfg m ⟨.decl d, [], tys, site⟩)
      (wp (do let k ← (chooseEnv : M Nat); pure (Ret.ret (.int wd (.val (BitVec.ofNat wd k)))))
        Q E) Q E := by
  rw [call_nondet_eq hw hu hs]; exact ⟨fun _ _ _ h => h⟩

/-- **A nondet call claims nothing of its result** (`LLVM2Lean.IR.decl_late` without arguments). -/
theorem nondet_late {m : Module} {d : DeclId}
    (h : ((m.decls[d]?).map fun dc => dc.paramAttrs.all (!·.returned)).getD true = true) :
    ((m.decls[d]?).map fun dc =>
        if (returnedParams dc.ty [] dc.paramAttrs 0).isEmpty = true then ({} : CalleeLate)
        else if dc.isEnvFrame = true then {}
        else { retd := returnedParams dc.ty [] dc.paramAttrs 0, ret := dc.ty.ret }).getD {} =
      {} := decl_late [] h

attribute [bwalk_spec] Spec.beginCall_nondet

/-! ### From a contract on `main` to the big-step obligations -/

/-- **A native contract on `main` gives the big-step body of a safety task**: a local triple of the
adapter's call of `main`, from a state of `A` owning nothing, with no error, read as the
whole-state triple of `BigStepSafe.body` (`triple_of_ltripleL_pure`) from an initialised state of
`Init` whose memory is well-formed (`Mem.Wf`: initialisation keeps it, `init_wf`). -/
theorem bigStep_body_of_ltripleL {cfg : Config} {m : Module} {main : FnId} {Init A : St → Prop}
    (hc : LTriple stL (call cfg m ⟨.fn main, [], [], {}⟩ : M Ret) (fun _ s _ r => A s ∧ emp r)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ => False) DivPost.partial)
    (hA : ∀ s, Init s → s.mem.Wf ∧ A s) :
    Triple (callBig (sem cfg m) ⟨.fn main, [], [], {}⟩) (fun _ s _ => Init s)
      (fun _ _ _ _ => True) NoBad :=
  triple_of_ltripleL_pure (A := fun _ s _ => A s) (B := fun _ _ _ _ => True)
    (hc.post fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ hs => ⟨(hA _ hs).1, (hA _ hs).2, own_emp _⟩) fun _ _ _ _ _ _ _ _ _ => trivial

/-- **The initialised state is well-formed**: module initialisation from the start state (empty
memory, `Mem.Wf.empty`) keeps `Mem.Wf` (`CallKept.wfK_initModule`), and with any fact `I` that
initialisation establishes, `Init s ∧ s.mem.Wf` is a valid `Init` of the big-step obligations. -/
theorem init_wf {m : Module} {I : St → Prop} (h : TST (· = St.init) (IR.initModule m) (fun _ => I)) :
    TST (· = St.init) (IR.initModule m) (fun _ s => I s ∧ s.mem.Wf) := by
  refine ⟨fun o s hh hs => ?_⟩
  have h₁ := h.le_wp o s hh hs
  have h₂ := (CallKept.wfK_initModule m).le_wp (x := (IR.initModule m : M Unit)) o s hh
    (by subst hs; exact Mem.Wf.empty)
  rw [SemM.wp_eq] at h₁ h₂ ⊢
  revert h₁ h₂
  cases (IR.initModule m).run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok u => exact fun h₁ h₂ => ⟨h₁, h₂⟩
    | error e => exact fun h₁ _ => h₁
  | div t => exact fun h₁ _ => h₁

/-- **The big-step obligation of a safety task from a native contract on `main`**: admission, an
initialisation into `I` (the start state's memory well-formed, which initialisation keeps:
`init_wf`), and a contract of `main`'s call over owned memory from a state of `I` owning nothing,
with no error (partial correctness). -/
theorem bigStepSafe_of_ltripleL {cfg : Config} {m : Module} {main : FnId} {I : St → Prop}
    (hadm : admitModule cfg m = .ok main) (hinit : TST (· = St.init) (IR.initModule m) (fun _ => I))
    (hc : LTriple stL (call cfg m ⟨.fn main, [], [], {}⟩ : M Ret) (fun _ s _ r => I s ∧ emp r)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ => False) DivPost.partial) :
    BigStepSafe cfg m main (fun s => I s ∧ s.mem.Wf) :=
  ⟨hadm, init_wf hinit, bigStep_body_of_ltripleL hc fun _ h => ⟨h.2, h.1⟩⟩

/-- **The call of `main` from the body of `main`** (`ltripleL_init_of_body_nil` for `SvComp.call`):
from a state in which `f` is not active, owning nothing, the call meets the body's postcondition,
provided the body, entered from any such state `s₀` (`enterSt`), meets it. -/
theorem ltripleL_main_of_body {cfg : Config} (hov : Unobserved cfg) {m : Module} {f : FnId}
    {fn : Func} (hf : m.funcs[f]? = some fn) (hok : entryOKr semCfg fn [] {} = true)
    (hu : Unmonitored cfg m ⟨.fn f, [], [], {}⟩)
    (hr : rootsNeeded semCfg fn {} [] = false) {A : St → Prop} (hA : ∀ s, A s → f ∉ s.active)
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody semCfg m (call cfg m) f fn) (0, #[]))
      (fun _ s _ r => s = enterSt semCfg f (fn.attrs.meet {}) s₀ ∧ emp r) Q QE D) :
    LTriple stL (call cfg m ⟨.fn f, [], [], {}⟩ : M Ret) (fun _ s _ r => A s ∧ emp r) Q QE D := by
  rw [call, callBig_unfold, init_iter_adapter hov _ hf [] [] {} hu]
  exact ltripleL_init_of_body_nil _ hf hok hr (fun s hs => ⟨hA s hs, trivial⟩) hbody

end Own

end SvComp
