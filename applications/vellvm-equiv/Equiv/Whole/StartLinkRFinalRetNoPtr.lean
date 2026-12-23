import Equiv.Whole.StartLinkRFinal
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
import Equiv.Whole.ArgvStrAccEnvSite

/-!
# `retNoPtr_reach_stmt`

`StartLinkRFinal.retNoPtr_reach_stmt`: at a reachable unlinked configuration `(.ret r rootStack, s)`
of an F4 module, `r` is no returned pointer. Proved from the vendored checker-soundness invariant
along the run, `MachOk` (`UBFreeOracleIndepAFnStepRetPlaced`), with the five frame triples
`FrameStepsW` built as in `UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting` but from `CorrP` and
`InF4` directly (that file's `InSetting` also asks for `FileOk`, `ArgcFileOk` and `LibOk`, which
this statement does not take; its proofs use only `m.wf` and `DeclsBuiltin`).

* `machOk_reach'`: `MachOk m c₀` along `ReachL`, with `c₀` the set-up's call.
* At `.ret r rootStack` the stack invariant `Chain` is its `start` arm (the `root` arm needs the
  start frame in exit processing after a return, `RootFrame`, but `EnvFrame.start.exit = some .main`;
  `cons` would need a `Chain` of the empty stack),
  so `Post m 0 c₀ r`: `c₀.RetOk m r`, a returned value has `main`'s return type.
* `main` is `i32()` or `i32(i32, ptr)` (`mainSigL`, through `sigL4?`), so the value is `.int 32 _`.

Standard axioms only; no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.Sound

namespace Equiv.Whole.StartLinkRFinal
set_option autoImplicit false

open Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced (MachOk Chain FrameStepsW machOk_step startL_fn
  kt_mainArgsL_tys)
open LLVM2Lean.IR.CallKept (KT ST.toKT)

/-- `CorrP` gives LLVM2Lean's checker. -/
theorem wf_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) :
    m.wf = .ok () := by
  obtain ⟨ws, hW⟩ := hc.1
  exact (Module.check_iff m).1 hW.check

/-- The five frame triples at an F4 module (`frameSteps_setting`'s proof, from `CorrP`/`InF4`). -/
theorem frameSteps_F4 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : haveI : Who := Who.main; FrameStepsW {} m :=
  letI : Who := Who.main
  { init := fun g c => ST.toKT (IR.Sound.ST.init (wf_of_corrP hc) g c)
    fnStep := fun g c fr => ST.toKT
      (IR.Sound.ST.fnStep (wf_of_corrP hc) constOk (intrinsicOk {}) (instOk constOk) ehOk g c fr)
    envStep := UBFreeOracleIndepAFnStepRetEnv.envStepOk_builtin (wf_of_corrP hc)
      (Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp))
    fnResume := fun g c fr c' r h => ST.toKT
      (IR.Sound.ST.fnResume (wf_of_corrP hc) constOk ehOk g c fr c' r h)
    envResume := fun g c e c' r h => ST.toKT (IR.Sound.ST.envResume g c e c' r h) }

/-- The set-up gives `Pre m 0` for its call (`machOk_start`, from `m.wf` and `startL`). -/
theorem machOk_start' {m : Module} {file : String} {f : FnId} {args : M (List Val)} {o : Orc}
    (hm : m.wf = .ok ()) (hst : startL m file = some (f, args)) {l : List Event} {c : CallTarget}
    {s : St} (h : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    MachOk m c (.call c rootStack) s := by
  obtain ⟨fn, hfn, ha⟩ := startL_fn hst
  have hk : KT InitBase (mainSetupG m f args) (fun c s => Pre m 0 c s) := by
    unfold Equiv.Whole.mainSetupG
    refine (ST.toKT (ST.initModule (w := Who.main) hm)).bind fun _ => ?_
    refine KT.bind (R := fun vs s => Inv m 0 s ∧ Val.haveTys vs fn.ty.params = true)
      (@kt_mainArgsL_tys Who.main m _ _ _ ha) fun vs => KT.pure _ fun s ⟨hs, hv⟩ => ?_
    have hl := Typing.haveTys_length hv
    exact ⟨hs, fn, hfn, by rw [← hl, List.take_length]; exact hv, Or.inr hl⟩
  have := hk.run (o := o) (s := St.init) InitBase.empty
  rw [h] at this
  exact ⟨0, .start, this⟩

/-- **`MachOk` along `ReachL`** for the set-up's call `c₀`, at an F4 module. -/
theorem machOk_reach' {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hst : startL m file = some (f, args)) {x : MCfg} (hx : ReachL m f args o x) :
    ∃ l c₀ s₀, (mainSetupG m f args).run o St.init = .ret l (.ok c₀, s₀) ∧ MachOk m c₀ x.1 x.2 := by
  induction hx with
  | start h => exact ⟨_, _, _, h, machOk_start' (wf_of_corrP hc) hst h⟩
  | step _ hmt ih =>
    obtain ⟨l, c₀, s₀, h0, h⟩ := ih
    exact ⟨l, c₀, s₀, h0, machOk_step (frameSteps_F4 hp hc) h hmt⟩

/-- `startL`'s function is `main`, so its type is `mainSigL` in F4. -/
theorem startL_main_ty {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m) (hst : startL m file = some (f, args)) :
    ∃ fn, m.funcs[f]? = some fn ∧ fn.ty.ret = .int 32 := by
  unfold startL at hst
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hst
  have hf : f₀ = f := by
    revert h; split
    · intro h; cases h; rfl
    · intro h; cases h
  subst hf
  have hname : fn.name = "main" := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == "main") hf₀
    revert this
    rw [hfn]; intro h; simpa using h
  have hL := Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hp) hp hi hc
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL4?, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 f₀ (Array.getElem?_eq_some_iff.mp hfn).1
  rw [(Array.getElem?_eq_some_iff.mp hfn).2] at this
  simp only [hname, beq_self_eq_true, ↓reduceIte, Equiv.Corr.mainSigL, decide_eq_true_eq] at this
  refine ⟨fn, hfn, ?_⟩
  rcases this with h | h <;> rw [h]

/-- **`retNoPtr_reach_stmt`**. -/
theorem retNoPtr_reach : retNoPtr_reach_stmt := by
  intro p m file f args o hp hi hc hst r s hx v hv
  cases hv
  obtain ⟨l, c₀, s₀, h0, hM⟩ := machOk_reach' hp hc hst hx
  have hcode : c₀.code = .fn f := ArgvStrEq.mainSetup_code h0
  obtain ⟨fn, hfn, hret⟩ := startL_main_ty hp hi hc hst
  simp only [MachOk, rootStack] at hM
  obtain ⟨g, c, hch, hpost⟩ := hM
  have hcc : c = c₀ := by
    cases hch with
    | start => rfl
    | root hR => simp [IR.Sound.RootFrame, EnvFrame.start] at hR
    | cons hch' _ => cases hch'
  subst hcc
  have hty := hpost.2 fn.ty (by simp [Code.ty?, hcode, hfn])
  rw [hret] at hty
  obtain ⟨x, rfl⟩ := Typing.int_iff.1 hty
  exact ⟨32, x, rfl⟩

end Equiv.Whole.StartLinkRFinal
