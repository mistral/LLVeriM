import Equiv.Whole.StartLinkActsUPush
import Equiv.Whole.StartLinkExtraReach
import Equiv.Whole.StartLinkPrologue
import Equiv.Ops.MemInvInitF4Quiet
import Equiv.Whole.StartLinkActPlainDefs

/-!
# The start part of `StartActPlain_stmt`

The walk for `StartActPlain_stmt` carries `nofree` of the activations along the linked
run. This file gives the start part, at the linked module `lm`:

* `setupNF`: the set-up `mainSetupG lm (startFn lm) (pure [])` ends with no activation and no exit
  handler, and returns the start call (`.fn (startFn lm)`, no site attributes);
* `startFnNF`: the start function (`Start.startFunc`) has default attributes, so it is not
  `nofree`;
* `initNF_run`: `IR.init` at a call target pushes exactly one activation for a defined function
  (its `nofree` the definition's met with the call site's) and none for an external one, whose
  frame is not an exit frame.

`NF s` is the list of the activations' `nofree` flags.
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.CallKept

namespace Equiv.Whole.StartLinkActPlainStart
set_option autoImplicit false

open Equiv.Whole.StartLinkActsUPieces

/-- The activations' `nofree` flags, innermost first. -/
def NF (s : St) : List Bool := s.acts.map (·.nofree)

section Push
variable [Who]

omit [Who] in
theorem nf_of_acts {s s' : St} (h : s'.acts = s.acts) : NF s' = NF s := by
  simp [NF, h]

theorem pushAct_nf {a : FnAttrs} {o : Orc} {s s' : St} {l : List Event} {u : Unit}
    (h : (pushAct a : M Unit).run o s = .ret l (.ok u, s')) :
    s'.active = s.active ∧ NF s' = a.nofree :: NF s := by
  obtain ⟨ha, mk, hc⟩ := pushAct_ok h
  exact ⟨ha, by simp [NF, hc, FnAttrs.act]⟩

omit [Who] in
theorem bindRoots_nf {cfg : SemCfg} {eff : MemEffects} {ps : List ParamAttrs} {args : List Val}
    {o : Orc} {s s' : St} {l : List Event} {r : List Val}
    (h : (bindRoots cfg eff ps args : M (List Val)).run o s = .ret l (.ok r, s')) :
    s'.active = s.active ∧ NF s' = NF s := by
  unfold bindRoots at h
  dsimp only at h
  split at h
  · obtain ⟨l1, s0, s1, l2, h1, h2⟩ := run_bind_ok_inv h
    simp only [run_get, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨-, rfl, rfl⟩ := h1
    split at h2
    · split at h2
      · rename_i top rest hacts
        obtain ⟨l3, u3, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
        rw [run_modify] at h3
        simp only [T.ret.injEq, Prod.mk.injEq] at h3
        obtain ⟨-, -, rfl⟩ := h3
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h4
        obtain ⟨-, -, rfl⟩ := h4
        simp [NF, hacts]
      · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h2
        obtain ⟨-, -, rfl⟩ := h2; simp
    · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, -, rfl⟩ := h2; simp
  · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; simp

omit [Who] in
theorem nf_vaSetCall (v : Option (List (Ty × Option (Nat × Nat)))) (as : List Act) :
    (Act.vaSetCall v as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> simp [Act.vaSetCall]

omit [Who] in
theorem nf_vaSetPrep (pr : VaPrep) (as : List Act) :
    (Act.vaSetPrep pr as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> simp [Act.vaSetPrep]

omit [Who] in
theorem vaTakeCall_nf {o : Orc} {s s' : St} {l : List Event}
    {r : Option (List (Ty × Option (Nat × Nat)))}
    (h : (vaTakeCall : M _).run o s = .ret l (.ok r, s')) : NF s' = NF s := by
  unfold vaTakeCall at h
  obtain ⟨l1, s0, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  simp only [run_get, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨-, rfl, rfl⟩ := h1
  split at h2
  · obtain ⟨l3, u3, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
    rw [run_modify] at h3
    simp only [T.ret.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, -, rfl⟩ := h3
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, -, rfl⟩ := h4
    simp [NF, nf_vaSetCall]
  · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2; rfl

/-- **`initFn` pushes one activation, with the met attributes' `nofree`.** -/
theorem initFn_nf {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    {args : List Val} {site : FnAttrs} {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    NF s' = (fn.attrs.meet site).nofree :: NF s := by
  unfold initFn at h
  obtain ⟨l0, fn0, s0, l0', h0, h⟩ := run_bind_ok_inv h
  have hfn : fn0 = fn := by
    simp only [Module.func?, hf, SemM.run_pure, T.ret.injEq, Prod.mk.injEq,
      Except.ok.injEq] at h0
    exact h0.2.1.symm
  subst hfn
  have e0 := nonHeap_lists ((fixes_func? m f).run h0)
  dsimp only at h
  split at h
  case isFalse =>
    obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    have e : (throwIllFormed "call: argument count" : M Unit).run o s0 =
        .ret [] (.error (.illFormed "call: argument count"), s0) := rfl
    rw [e] at hu; cases hu
  obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
  have e1 := nonHeap_lists ((Fixes.mapM_list fun _ => ArgvStrEq.fixes_checkAttrs _ _ _).run h1)
  obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
  have e3 := enterActive_ok h3
  obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
  have e5 := pushAct_nf h5
  obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
  have e7 := bindRoots_nf h7
  obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
  have e9 := nonHeap_lists ((LHeapFrame.access _ _).run h9)
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  rw [nf_of_acts e9.2, e7.2, e5.2, nf_of_acts e3.2, nf_of_acts e1.2, nf_of_acts e0.2]

/-- **`vaInit` pushes one activation, with the met attributes' `nofree`.** -/
theorem vaInit_nf {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    {args : List Val} {site : FnAttrs} {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (vaInit cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    NF s' = (fn.attrs.meet site).nofree :: NF s := by
  unfold vaInit at h
  obtain ⟨l0, fn0, s0, l0', h0, h⟩ := run_bind_ok_inv h
  have e0 := nonHeap_lists ((fixes_func? m f).run h0)
  obtain ⟨l1, r1, s1, l1', h1, h⟩ := run_bind_ok_inv h
  have e1 := vaTakeCall_nf h1
  obtain ⟨pr, s2, e2c, l2, h⟩ : ∃ pr s2, s2.acts = s1.acts ∧
      ∃ l2, ((do
        let fr ← initFn cfg m f (args.take fn0.ty.params.length) site
        modify fun s => s.setActs (Act.vaSetPrep pr s.acts)
        pure fr) : M FnFrame).run o s2 = .ret l2 (.ok fr, s') := by
    dsimp only at h
    split at h
    · obtain ⟨l2, pr, s2, l2', h2, h⟩ := run_bind_ok_inv h
      simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
      obtain ⟨-, rfl, rfl⟩ := h2
      exact ⟨_, _, rfl, _, h⟩
    · obtain ⟨l2, pr, s2, l2', h2, h⟩ := run_bind_ok_inv h
      have e2 := nonHeap_lists ((fixes_vaPrep _ _ _).run h2)
      exact ⟨_, _, e2.2, _, h⟩
  obtain ⟨l3, fr3, s3, l3', h3, h⟩ := run_bind_ok_inv h
  have e3 := initFn_nf hf h3
  obtain ⟨l4, u4, s4, l4', h4, h⟩ := run_bind_ok_inv h
  rw [run_modify] at h4
  simp only [T.ret.injEq, Prod.mk.injEq] at h4
  obtain ⟨-, -, rfl⟩ := h4
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  have : NF (s3.setActs (Act.vaSetPrep pr s3.acts)) = NF s3 := by
    simp [NF, nf_vaSetPrep]
  rw [this, e3, nf_of_acts e2c, e1, nf_of_acts e0.2]

end Push

/-- **`IR.init`'s effect on the activations** (the start part's (c)): at a defined function `f`,
one activation is pushed whose `nofree` is the definition's met with the call site's; at an
external declaration, the activations are unchanged and the environment frame is not an exit
frame. -/
theorem initNF_run {m : Module} (c : CallTarget) {o : Orc} {s s' : St} {l : List Event}
    {fr : CallFrame}
    (h : (letI : Who := Who.main; (IR.init (H := Mem) {} m c : M CallFrame)).run o s =
      .ret l (.ok fr, s')) :
    (∀ ff, fr = .fn ff → ∃ f fn, c.code = .fn f ∧ m.funcs[f]? = some fn ∧
      NF s' = (fn.attrs.meet c.site).nofree :: NF s) ∧
    (∀ e, fr = .env e → (∀ f, c.code ≠ .fn f) ∧ e.exit = none ∧ NF s' = NF s) := by
  letI : Who := Who.main
  rcases c with ⟨code, args, argTys, site⟩
  cases code with
  | fn f =>
    cases hf : m.funcs[f]? with
    | none =>
      exfalso
      simp only [IR.init, Module.func?, hf] at h
      obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
      have e : (throwIllFormed "call: no such function" : M Func).run o s =
          .ret [] (.error (.illFormed "call: no such function"), s) := rfl
      rw [e] at hu; cases hu
    | some fn =>
      simp only [IR.init, Module.func?, hf, pure_bind] at h
      have key : ∃ ff, fr = .fn ff ∧ NF s' = (fn.attrs.meet site).nofree :: NF s := by
        split at h
        · obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
          have e : (unsupported "call-site norecurse on a call to a function that is not norecurse" :
              M Unit).run o s = .ret [] (.error (.unsupported
                "call-site norecurse on a call to a function that is not norecurse"), s) := rfl
          rw [e] at hu; cases hu
        · split at h
          · obtain ⟨l2, ff, s2, l2', h2, h⟩ := run_bind_ok_inv h
            simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            exact ⟨ff, rfl, vaInit_nf hf h2⟩
          · obtain ⟨l2, ff, s2, l2', h2, h⟩ := run_bind_ok_inv h
            simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            exact ⟨ff, rfl, initFn_nf hf h2⟩
      obtain ⟨ff, rfl, hnf⟩ := key
      refine ⟨fun _ _ => ⟨f, fn, rfl, hf, hnf⟩, fun e he => ?_⟩
      cases he
  | decl d =>
    cases hd : m.decls[d]? with
    | none =>
      exfalso
      simp only [IR.init, Module.decl?, hd] at h
      obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
      have e : (throwIllFormed "call: no such declaration" : M Decl).run o s =
          .ret [] (.error (.illFormed "call: no such declaration"), s) := rfl
      rw [e] at hu; cases hu
    | some dc =>
      simp only [IR.init, Module.decl?, hd, pure_bind, SemM.run_pure, T.ret.injEq, Prod.mk.injEq,
        Except.ok.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      refine ⟨fun _ he => ?_, fun e he => ?_⟩
      · cases he
      · cases he; exact ⟨fun _ => by simp, rfl, rfl⟩
  | block b lb =>
    exfalso
    simp only [IR.init] at h
    simp [ub, SemM.run_throw] at h

/-! ## The start function is not `nofree` -/

/-- `Start.startFunc` builds a function with default attributes. -/
theorem startFunc_attrs {n : Nat} {f : FnId} {main : Func} {ops : List Libc.StartFn}
    {envs : List GlobalId} {start : Func} (h : Start.startFunc n f main ops envs = some start) :
    start.attrs = {} := by
  unfold Start.startFunc at h
  simp only [bind, Option.bind, pure] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- **`StartFnNF`** (b): the linked module's start function is not `nofree`. -/
theorem startFnNF {m lm : Module} {sc : Bool} (hl : Start.link m sc = .ok lm) {fn : Func}
    (hfn : lm.funcs[Start.startFn lm]? = some fn) : (fn.attrs.meet {}).nofree = false := by
  obtain ⟨f, main, start, -, hs, rfl⟩ := Equiv.Whole.StartLinkPrologue.link_parts hl
  have hidx : Start.startFn (Start.linkWith m main start sc) = m.funcs.size := by
    simp [Start.startFn, Start.linkWith]
  rw [hidx] at hfn
  have : fn = start := by
    simpa [Start.linkWith] using hfn.symm
  subst this
  rw [FnAttrs.meet_default, startFunc_attrs hs]

/-! ## The set-up -/

/-- `mainSetupG`'s call target is `.fn f`. -/
theorem mainSetupG_code (m : Module) (f : FnId) (args : M (List Val)) :
    Rets (fun c : CallTarget => c.code = .fn f) (mainSetupG m f args : M CallTarget) := by
  unfold mainSetupG
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure rfl

/-- Every initialiser of the linked module evaluates (F4: `m`'s by `InitModuleNoOomF4.premises`,
`errno`'s by `errno_init`). -/
theorem heval_link {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∀ g ∈ lm.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  obtain ⟨-, hI, -, -⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Corr.globalsSmallD_of_inF4D hD)
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb hsome
  intro g h c hc'
  have hmem : g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    rw [hg] at h
    split at h <;> simp_all
  rcases hmem with h | rfl
  · obtain ⟨v, hv, -⟩ := hI g h c hc'; exact ⟨v, hv⟩
  · obtain ⟨v, hv, -⟩ := Equiv.Whole.StartLinkInit.errno_init c hc'; exact ⟨v, hv⟩

/-- **`SetupNF`** (a): the linked set-up ends with no activation and no exit handler, and returns
the start call with no call-site attributes. -/
theorem setupNF {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {o : Orc} {l : List Event}
    {c : CallTarget} {s : St}
    (hrun : (mainSetupG lm (Start.startFn lm) (pure [])).run o St.init = .ret l (.ok c, s)) :
    s.acts = [] ∧ s.atexit.handlers = [] ∧ c.code = .fn (Start.startFn lm) ∧ c.site = {} := by
  obtain ⟨l1, hi⟩ := Equiv.Whole.StartLinkRel.ExtraReach.setup_initModule hrun
  obtain ⟨-, hh, ha⟩ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_link hp hc hl) hi
  exact ⟨ha, hh, mainSetupG_code lm _ _ o St.init _ _ _ hrun,
    ArgvStrEq.mainSetupG_site lm _ _ o St.init _ _ _ hrun⟩

/-! ## The row's named Props (`StartLinkActPlainDefs`) -/

/-- **`SetupNF_stmt`** (a). -/
theorem setupNF_stmt : StartLinkActPlain.SetupNF_stmt :=
  fun _ _ _ hp hc hl _ _ _ _ hrun => setupNF hp hc hl hrun

/-- **`StartFnNF_stmt`** (b). -/
theorem startFnNF_stmt : StartLinkActPlain.StartFnNF_stmt :=
  fun _ _ hl _ hfn => startFnNF hl hfn

/-- **`InitNF_stmt`** (c). The row's `NF` (`StartLinkActPlainNF.NF`) is this file's `NF`. -/
theorem initNF_stmt : StartLinkActPlain.InitNF_stmt :=
  fun _ c _ _ _ _ _ h => initNF_run c h

end Equiv.Whole.StartLinkActPlainStart
