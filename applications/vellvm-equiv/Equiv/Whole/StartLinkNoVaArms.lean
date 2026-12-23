import Equiv.Whole.StartLinkNoVaKit
import Equiv.Whole.StartLinkActPlainArms
import Equiv.Whole.PlainActsTerm
import Equiv.Whole.PlainActsInst

/-!
# `NoVa`: the `init`, resume, terminator, `alloca` and generic arms at `PV`

The `KeepsPV` twins (`PV s = PF s && NoVa s.acts`,
`StartLinkNoVaKit`) of `PlainActsEnter` (`init`, `fnResume`, `EnvFrame.resume`),
`PlainActsF4Leaves` (`leave` and its leaves), `PlainActsTerm`, `PlainActsAlloca` and
`PlainActsInst`. Each proof follows the `KeepsPF` one step by step; the writers of the activations
met here are `pushAct` (an `FnAttrs.act`, `va = none`), `popFrame` (a tail) and `setCbLate` (the
head's `cbLate`), all in the kit. The `call` arm uses `StartLinkNoVaCall`, and the `envStep` arm
uses `StartLinkNoVaEnv`.

Nothing here is assumed; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkNoVa

open Equiv.Ops
open Equiv.Whole.ArgvStrEq (FnsFree fixes_checkAttrs fixes_enterActive
  fixes_releaseCopies fixes_hideFrame fixes_callResult fixes_unwindArgs fixes_unwindCopies
  fixes_vaExit fixes_exitParams_unwind fixes_asCond jumpPlain_switch fnStep_alloca_free
  fnStep_inst_free fixes_exec_of_instRel JumpPlain TermPlain OpdPlain CallPlain fnsFree_of_ctx)

/-! ## `EnvFrame.resume` -/

theorem keepsPV_envResume (e : EnvFrame) (r : Ret) :
    (letI : Who := Who.main; KeepsPV (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))) := by
  letI : Who := Who.main
  cases r with
  | ret v =>
    simp only [EnvFrame.resume]
    split
    · exact FixesFrom.bind (keepsPV_modify fun s h => by
        rw [PV_iff] at h ⊢; exact h) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.of_fixes (Fixes.pure' _)
    · simp only [wholeMem_mem]
      refine FixesFrom.bind (KeepsPV.of_afProj (Fixes.get')) fun _ => ?_
      refine FixesFrom.bind (KeepsPV.of_afProj ?_) fun _ => ?_
      · af_fixes
      refine FixesFrom.bind (keepsPV_modify fun s h => PV_setCbLate _ h) fun _ => ?_
      refine FixesFrom.bind (KeepsPV.of_afProj ?_) fun _ => ?_
      · af_fixes
      refine FixesFrom.bind (KeepsPV.of_afProj ?_) fun _ => ?_
      · af_fixes
      exact FixesFrom.of_fixes (Fixes.pure' _)
  | unwind p =>
    simp only [EnvFrame.resume]
    refine KeepsPV.of_afProj ?_
    af_fixes

/-! ## `init` -/

section Enter
variable [Who]

theorem keepsPV_initFn (m : Module) (f : FnId) (fn : Func) (args : List Val)
    (hf : m.funcs[f]? = some fn) (hmem : fn.attrs.mem = {}) (hps : ∀ a ∈ fn.paramAttrs, a = {}) :
    KeepsPV (initFn {} m f args : M FnFrame) := by
  have hk : KeepsPV (do
      let args ← List.mapM (fun x => checkAttrs "parameter" x.snd.forEntry x.fst)
            (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)))
      enterActive m f
      pushAct fn.attrs
      let args ← bindRoots ({} : SemCfg) ({} : MemEffects) fn.paramAttrs args
      LHeap.access ‹Who› (CReq.pushFrame ({} : SemCfg) f)
      pure ({ fn := f, blk := 0, pc := 0, env := Env.jump #[] 0 args } : FnFrame) : M FnFrame) := by
    refine FixesFrom.bind (KeepsPV.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap ?_)) fun _ => ?_
    · exact Fixes.mapM_list fun _ => fixes_checkAttrs _ _ _
    refine FixesFrom.bind (KeepsPV.of_afProj (fixes_enterActive m f)) fun _ => ?_
    refine FixesFrom.bind (keepsPV_pushAct _ hmem) fun _ => ?_
    refine FixesFrom.bind (keepsPV_bindRoots _ _ _ hps) fun _ => ?_
    exact FixesFrom.bind (KeepsPV.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap
      (LHeapFrame.access _ _))) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
  unfold initFn
  simp only [Module.func?, hf, pure_bind, FnAttrs.meet_default]
  rw [hmem]
  split
  · exact hk
  · exact FixesFrom.bind (FixesFrom.of_fixes (Fixes.throw' _)) fun _ => hk

end Enter

theorem keepsPV_init {m : Module} (hF : FnsFree m) (c : CallTarget) (hs : c.site = {}) :
    (letI : Who := Who.main; KeepsPV (IR.init (H := Mem) {} m c : M CallFrame)) := by
  letI : Who := Who.main
  rcases c with ⟨code, args, argTys, site⟩
  simp only at hs
  subst hs
  cases code with
  | fn f =>
    cases hf : m.funcs[f]? with
    | none =>
      simp only [IR.init, Module.func?, hf, throwIllFormed]
      exact keepsPV_throw_bind _ _
    | some fn =>
      obtain ⟨hm, hps, hv⟩ := hF f fn hf
      simp only [IR.init, Module.func?, hf, pure_bind, hv, Bool.false_and, Bool.false_eq_true,
        ite_false]
      exact FixesFrom.bind (keepsPV_initFn m f fn args hf hm hps) fun _ =>
        FixesFrom.of_fixes (Fixes.pure' _)
  | decl d =>
    cases hd : m.decls[d]? with
    | none =>
      simp only [IR.init, Module.decl?, hd, throwIllFormed]
      exact keepsPV_throw_bind _ _
    | some dc =>
      simp only [IR.init, Module.decl?, hd, pure_bind]
      exact FixesFrom.of_fixes (Fixes.pure' _)
  | block b l =>
    simp only [IR.init]
    exact FixesFrom.of_fixes (Fixes.throw' _)

/-! ## `fnResume` -/

section R
variable [Who]

local macro "pk_all" : tactic => `(tactic| repeat' (first
    | exact keepsPV_popFrame
    | exact keepsPV_nh (fixes_releaseCopies _)
    | exact keepsPV_nh (fixes_hideFrame _ _ _)
    | exact keepsPV_nh (fixes_callResult _ _ _ _ _)
    | exact keepsPV_nh (fixes_unwindArgs _ _)
    | exact keepsPV_nh (fixes_unwindCopies _ _)
    | exact keepsPV_nh (fixes_vaExit _)
    | exact keepsPV_nh (fixes_exitParams_unwind _ _ _)
    | exact keepsPV_nh (fixes_ub _)
    | exact keepsPV_throw_bind _ _
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | exact FixesFrom.of_fixes (Fixes.throw' _)
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only)))

theorem keepsPV_fnResume' (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    KeepsPV (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)) := by
  simp only [IR.fnResume, Module.func?]
  refine FixesFrom.bind (keepsPV_nh (fixes_releaseCopies _)) fun _ => ?_
  cases m.funcs[fr.fn]? with
  | none => simp only [throwIllFormed]; exact keepsPV_throw_bind _ _
  | some fn =>
    simp only [pure_bind]
    cases r
    · simp only [hk]; pk_all
    · simp only [hk, padFor, pure_bind]; pk_all

end R

theorem keepsPV_fnResume (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    (letI : Who := Who.main; KeepsPV (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret))) :=
  letI : Who := Who.main
  keepsPV_fnResume' m fr r hk

/-! ## A defined function's exit -/

section Leave
variable [Who]

/-- **`finalizeInit` keeps `PV`**: under `PF` the innermost activation has no parameter shadow, so
nothing is finalized. -/
theorem keepsPV_finalizeInit (i : Nat) (x : Option Val) :
    KeepsPV (finalizeInit i x : M Unit) := by
  unfold finalizeInit
  refine FixesFrom.get_bind fun s hs => ?_
  cases ha : s.acts.head? with
  | none => exact FixesFrom.of_fixes (Fixes.pure' _)
  | some a =>
    have hp := plainB_of_PF (PF_of_PV hs) (List.mem_of_head? ha)
    simp only [plainB, Bool.and_eq_true, List.isEmpty_iff] at hp
    simp only [hp.1.1, List.find?_nil]
    exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPV_poisonRecorded (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    KeepsPV (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded poisonArg
  refine KeepsPV.of_afProj ?_
  refine Fixes.bind (Fixes.afProj_of_nonHeap Fixes.get') fun _ => ?_
  split
  · exact Fixes.afProj_of_nonHeap (fixes_unsupported _)
  · refine Fixes.bind (Fixes.forIn_list fun _ _ => ?_) fun _ => Fixes.pure' _
    dsimp only
    af_fixes

local macro "pv_leave" : tactic => `(tactic| repeat' (first
    | exact keepsPV_poisonRecorded _ _ _ _
    | exact keepsPV_finalizeInit _ _
    | exact keepsPV_popFrame
    | with_reducible exact keepsPV_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPV.map ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPV.of_afProj ?_; af_fixes; done)))

theorem keepsPV_exitParams (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), KeepsPV (exitParams fin unwind arg ps i : M Unit)
  | [], _ => FixesFrom.of_fixes (Fixes.pure' _)
  | a :: as, i => by
    have ih := keepsPV_exitParams fin unwind arg as (i + 1)
    unfold exitParams poisonParam
    pv_leave
    all_goals exact ih

omit [Who] in
theorem keepsPV_vaExit [Who] (fn : Func) : KeepsPV (vaExit fn : M Unit) :=
  keepsPV_nh (fixes_vaExit fn)

/-- **`leave` keeps `PV`**, for any function, scope and result. -/
theorem keepsPV_leave (fn : Func) (ρ : Env) (r : Ret) :
    KeepsPV (leave fn ρ r : M StepRes) := by
  unfold leave
  pv_leave
  all_goals first | exact keepsPV_vaExit _ | exact keepsPV_exitParams _ _ _ _ _

end Leave

/-! ## The terminator arm -/

section Term
variable [Who]

omit [Who] in
theorem keepsPV_block? (fn : Func) (l : Label) : KeepsPV (fn.block? l : M Block) := by
  unfold Func.block?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.throwThe' _)

theorem keepsPV_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (j : Jump) (hj : JumpPlain j) :
    KeepsPV (takeJump fn fr ρ [] [] j : M CallFrame) := by
  unfold takeJump
  refine FixesFrom.bind (keepsPV_block? _ _) fun _ => ?_
  refine FixesFrom.bind (keepsPV_opdEvalList _ hj) fun _ => ?_
  exact FixesFrom.of_fixes (Fixes.pure' _)

/-- **The terminator arm** under `TermPlain`. -/
theorem keepsPV_fnStep_term {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hT : TermPlain b.term) :
    KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [IR.fnStep, Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  generalize b.term = t at hT ⊢
  cases t with
  | br j =>
    exact FixesFrom.bind (keepsPV_takeJump _ _ _ j hT) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
  | condBr c t e =>
    refine FixesFrom.bind (keepsPV_opdEval _ hT.1) fun _ => ?_
    refine FixesFrom.bind (KeepsPV.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    refine FixesFrom.bind (keepsPV_takeJump _ _ _ _ ?_) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
    split
    · exact hT.2.1
    · exact hT.2.2
  | switch w c d cs =>
    refine FixesFrom.bind (keepsPV_opdEval _ hT.1) fun _ => ?_
    refine FixesFrom.bind (KeepsPV.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    exact FixesFrom.bind (keepsPV_takeJump _ _ _ _ (jumpPlain_switch hT.2.1 hT.2.2)) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
  | ret o =>
    cases o with
    | none => exact keepsPV_leave _ _ _
    | some o =>
      refine FixesFrom.bind (keepsPV_opdEval _ hT) fun _ => ?_
      refine FixesFrom.bind (keepsPV_nh (fixes_checkAttrs _ _ _)) fun _ => ?_
      exact keepsPV_leave _ _ _
  | unreachable => exact keepsPV_nh (fixes_ub _)
  | _ => exact hT.elim

end Term

/-! ## The generic arm's tail and the `alloca` arm -/

section Tail
variable [Who]

theorem keepsPV_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    KeepsPV (checkCasWrite ρ i v : M Unit) := by
  cases i <;> try exact FixesFrom.of_fixes (Fixes.pure' _)
  rename_i t p _ _ al _ vol _ _ _ _
  simp only [checkCasWrite]
  split
  · refine FixesFrom.get_bind fun s hs => ?_
    simp only [accessFree_of_PV hs, ↓reduceIte]
    exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

omit [Who] in
theorem keepsPV_poisonInits [Who] (z : Option InitPz) : KeepsPV (poisonInits z : M Unit) := by
  unfold poisonInits
  refine KeepsPV.of_afProj ?_
  af_fixes

omit [Who] in
theorem keepsPV_nosyncLate [Who] (m : Module) (i : Inst) : KeepsPV (nosyncLate m i : M Unit) := by
  unfold nosyncLate
  refine KeepsPV.of_afProj ?_
  af_fixes

theorem keepsPV_checkInstEffect (ρ : Env) (i : Inst) :
    KeepsPV (checkInstEffect ρ i : M (List Nat × Option InitPz)) := by
  unfold checkInstEffect
  split <;> (try simp only [syncCheck, pure_bind]) <;> first
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | (refine FixesFrom.get_bind fun s hs => ?_
       simp only [accessFree_of_PV hs, ↓reduceIte]
       exact FixesFrom.of_fixes (Fixes.pure' _))

/-- **`allocaStep` keeps `PV`** at a plain count. -/
theorem keepsPV_allocaStep (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat) {count : Opd}
    (hcount : OpdPlain count) (al : Nat) :
    KeepsPV (IR.allocaStep {} ρ static sd t cw count al : M Val) := by
  unfold IR.allocaStep
  refine FixesFrom.bind (keepsPV_opdEval ρ hcount) fun _ => KeepsPV.of_afProj ?_
  af_fixes
  all_goals unfold PVal.getDefined
  all_goals af_fixes

end Tail

/-! ## `fnStep` over `BlockFree`, given the call arm -/

section Assembly
open Equiv.Whole.StartLinkAFL
open Equiv.Whole.StartLinkActPlainArms (pf_throw_bindL)

/-- A missing function or block: `fnStep` throws before touching the state. -/
theorem pv_throw_bindL {β : Type} (e : Outcome) (g : β → M StepRes) :
    (letI : Who := Who.main; KeepsPV ((throwThe Outcome e : M β) >>= g)) := by
  letI : Who := Who.main
  have h : ((throwThe Outcome e : M β) >>= g) = (throwThe Outcome e : M StepRes) := rfl
  rw [h]
  exact FixesFrom.of_fixes (Fixes.throwThe' _)

/-- **`fnStep` keeps `PV` at any module**, given the block's facts and the call arm `hCall`
(`keepsPV_fnStep_call`); the twin of `pfFnStep_of_block`. -/
theorem pvFnStep_of_block {m0 m : Module} {fr : FnFrame}
    (hCall : ∀ {fn : Func} {b : Block} {c : Call}, m.funcs[fr.fn]? = some fn →
      fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some (.call c) → CallPlain c →
      (letI : Who := Who.main; KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes)))
    (hB : ∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → BlockFree m0 b) :
    (letI : Who := Who.main; KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    unfold fnStep Module.func?
    rw [hfn]
    exact pv_throw_bindL _ _
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none =>
      unfold fnStep Module.func?
      rw [hfn]
      simp only [pure_bind, Func.block?, hb]
      exact pv_throw_bindL _ _
    | some b =>
      have hF := hB fn b hfn hb
      cases hi : b.insts[fr.pc]? with
      | none => exact keepsPV_fnStep_term hfn hb hi hF.term
      | some i =>
        by_cases hcall : ∃ c, i = .call c
        · obtain ⟨c, rfl⟩ := hcall
          exact hCall hfn hb hi (hF.call _ _ hi).1
        · by_cases hal : ∃ t cw count al sd, i = .alloca t cw count al sd
          · obtain ⟨t, cw, count, al, sd, rfl⟩ := hal
            have hP := hF.alloca _ _ _ _ _ _ hi
            rw [fnStep_alloca_free hfn hb hi]
            exact FixesFrom.bind (keepsPV_allocaStep _ _ _ _ _ hP _) fun _ =>
              FixesFrom.of_fixes (Fixes.pure' _)
          · have hcall' : ∀ c, i ≠ .call c := fun c h => hcall ⟨c, h⟩
            have hal' : ∀ t cw count al sd, i ≠ .alloca t cw count al sd :=
              fun t cw count al sd h => hal ⟨t, cw, count, al, sd, h⟩
            obtain ⟨⟨sc, id, ins, md, hI⟩, hcs⟩ := hF.inst _ _ hi hcall' hal'
            rw [fnStep_inst_free hfn hb hi hcall' hal']
            refine FixesFrom.bind (keepsPV_checkInstEffect _ _) fun x => ?_
            obtain ⟨ur, pz⟩ := x
            exact FixesFrom.bind (KeepsPV.of_afProj
                (fixes_exec_of_instRel hI hcall' hal' hcs _ _ _ _ _))
              fun v => FixesFrom.bind (keepsPV_checkCasWrite _ _ _) fun _ =>
                FixesFrom.bind (keepsPV_poisonInits _) fun _ =>
                  FixesFrom.bind (keepsPV_nosyncLate _ _) fun _ =>
                    FixesFrom.of_fixes (Fixes.pure' _)

/-- **The `PV` arms at the linked module**, given the call arm (any module) and the `envStep` arm
at `lm`. The `Rets` halves are `freeArms_lm`'s. -/
theorem pvArms_lm_of {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm)
    (hCall : ∀ {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call},
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
      b.insts[fr.pc]? = some (.call c) → CallPlain c →
      (letI : Who := Who.main; KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes)))
    (hE : ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsPV (IR.envStep (H := Mem) {} lm e : M StepRes))) :
    PlainActsWalk.Arms lm PV PlainActsWalk.FrameInv.free := by
  have hp6 : Equiv.Fragment.InF6 p := hp.inF5.inF6
  have hFA := freeArms_lm hp hc hl
  have hShape := Equiv.Whole.StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1
  obtain ⟨f, main, start, -, hs, rfl⟩ := StartLinkRel.link_spec hl
  rw [hShape.envGlobals] at hs
  obtain ⟨hsm, hsp, hsv, hsb⟩ := startFunc_free hs
  have hfuncs : ∀ (g : Nat) (fn : Func), (Start.linkWith m main start false).funcs[g]? = some fn →
      (m.funcs[g]? = some fn) ∨ fn = start := by
    intro g fn hg
    simp only [Start.linkWith, Array.getElem?_push] at hg
    split at hg
    · cases hg; exact .inr rfl
    · exact .inl hg
  have hFF : FnsFree (Start.linkWith m main start false) := by
    intro g fn hg
    rcases hfuncs g fn hg with h | rfl
    · exact fnsFree_of_ctx hp6 hc g fn h
    · exact ⟨hsm, hsp, hsv⟩
  refine
    { init := fun c hc' => ⟨keepsPV_init hFF c hc', (hFA.init c hc').2⟩
      fnStep := fun fr _ => ⟨?_, PlainActsWalk.rets_stepOk_free (hFA.fnStep fr).2⟩
      envStep := fun e he => ⟨hE e he, PlainActsWalk.rets_stepOk_free (hFA.envStep e he).2⟩
      fnResume := fun fr r hk =>
        ⟨keepsPV_fnResume _ fr r hk, PlainActsWalk.rets_resumeOk_free (hFA.fnResume fr r hk).2⟩
      envResume := fun e r he =>
        ⟨keepsPV_envResume e r, PlainActsWalk.rets_resumeOk_free (hFA.envResume e r he).2⟩ }
  refine pvFnStep_of_block (m0 := m) (fun hfn hb hi h => hCall hfn hb hi h) fun fn b hfn hb => ?_
  rcases hfuncs _ _ hfn with h | rfl
  · exact blockFree_of_ctx hp6 hc h hb
  · obtain ⟨hT, hI⟩ := hsb _ _ hb
    exact blockFree_start hT hI

/-- **The linked set-up ends at `PV`**: `initModule lm` keeps `tagged = false ∧ acts = []`
(`accessFreeL_start`'s walk), so `PF` holds (`PF_of_noAct`) and `NoVa []`. -/
theorem pv_start {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {f : FnId} {o : Orc}
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG lm f (pure [])).run o St.init = .ret l (.ok c, s)) :
    PV s = true := by
  letI : Who := Who.main
  obtain ⟨l1, hi⟩ := StartLinkRel.ExtraReach.setup_initModule hrun
  have := (Equiv.Whole.EntryF6LSet.initModule_keeps (m := lm)
    (fun s => s.tagged = false ∧ s.acts = []) (initFixesId_lm hp hc hl)
    (fun s k h => by simpa [HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa using h) (fun s _ h => by simpa [StG.setAddrs] using h)).run
    (o := o) (s := St.init) ⟨rfl, rfl⟩
  rw [hi] at this
  obtain ⟨ht, ha⟩ := this
  refine PV_mk (PlainActsWalk.PF_of_noAct ⟨ht, ha⟩) ?_
  rw [ha]; rfl

theorem startOk_pv {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) (f : FnId) (o : Orc) :
    PlainActsWalk.StartOk lm f (pure []) o PV PlainActsWalk.FrameInv.free where
  setup hrun := ⟨pv_start hp hc hl hrun,
    Equiv.Whole.ArgvStrEq.mainSetupG_site lm f (pure []) o St.init _ _ _ hrun⟩
  root := rfl

/-- **`PV` at every linked `ReachL` configuration**, given the call arm and the `envStep` arm. -/
theorem pv_reachLm_of {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm)
    (hCall : ∀ {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call},
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
      b.insts[fr.pc]? = some (.call c) → CallPlain c →
      (letI : Who := Who.main; KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes)))
    (hE : ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsPV (IR.envStep (H := Mem) {} lm e : M StepRes)))
    {f : FnId} {o : Orc} {x : MCfg} (hx : ReachL lm f (pure []) o x) : PV x.2 = true :=
  (PlainActsWalk.reachL_arms (pvArms_lm_of hp hc hl hCall hE) (startOk_pv hp hc hl f o) hx).2

end Assembly

end Equiv.Whole.StartLinkNoVa
