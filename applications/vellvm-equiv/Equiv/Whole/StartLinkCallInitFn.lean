import Equiv.Whole.StartLinkCallInitTailProof
import Equiv.Whole.StartLinkCallEnterActiveProof
import Equiv.Whole.StartLinkCallInitArgs
import Equiv.Whole.StartLinkCallCode
import Equiv.Whole.StartLinkAttrsReach
import Equiv.Whole.StartLinkLinkedInv
import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Whole.RelF4
import Equiv.Whole.StartLinkSizeGeU

/-!
# A2 of `stepSim_stmt .call`: `init`'s `.fn` arm (`initFnArm`), proved

This file proves
`initFnArm : StartLinkStepCall.InitFnArm_stmt` exactly as stated (StartLinkStepCall.lean:64). It
adds no premise and changes no statement.

`IR.init {} m ct` at `ct.code = .fn g` (Frame.lean:1499), on both sides:
* **Call-site `norecurse`**: `ct.site = {}` at every reached `.call` configuration
  (`StartLinkAttrsReach.attrMS_reach`), and `CallRel` gives
  `ct'.site = ct.site`, so the `unsupported` branch is not taken.
* **`varargs`**: false for every function of an F4 module (`varargs_of_InF4L`); the linked callee
  is the same function (`Ext.f`).
* **`initFn`** (Frame.lean:1463), after `func?` and the arity check (equal on both sides; `map`
  keeps the length; the failing case throws the same `illFormed` on both sides):
  - the parameter checks: default attributes (`paramAttrs_of_InF4L`), so `checkArgs_run`
    (StartLinkCallInitArgs) on each side, related by `polP_map_ren`;
  - `enterActive`: `rr_enterActive` (StartLinkCallEnterActiveProof), whose premises
    come from the reach: `inF4L_norec`, `g < m.funcs.size = Start.startFn lm` (`linkExt_of_F4`),
    `activeOK` from `St.Ok.active` (`machOk_of_reach`);
  - the tail: `rr_initTail` (StartLinkCallInitTailProof) at the state after
    `enterActive`, with `hun`/`hak` from F4's inert attributes met with the site `{}`, `hps` as
    above and `hge` from `StartLinkSizeGeU.sizeGeU` (`enterActive` keeps the memory).
* The frame: `{fn := g, blk := 0, pc := 0, env := ρ}` with `ρ' = ρ.map renVal` is
  `renCallFrame` of it.

Standard axioms only.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLinkCallInitTail
open Equiv.Whole.StartLinkStepMem (Hyp oU oL PairEB)

namespace Equiv.Whole.StartLinkCallInitFn
set_option autoImplicit false

/-- `initFn` at a function of the module whose arity matches, as the three runs the arm
relates. -/
theorem initFn_eq [Who] (cfg : SemCfg) (m : Module) (g : FnId) (fn : Func)
    (hg : m.funcs[g]? = some fn) (args : List Val) (site : FnAttrs)
    (hlen : args.length = fn.ty.params.length) :
    (initFn cfg m g args site : M FnFrame) = (do
      let args ← (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).mapM
        (fun (va : Val × ParamAttrs) => checkAttrs "parameter" va.2.forEntry va.1)
      enterActive m g
      (fun ρ => ({ fn := g, blk := 0, pc := 0, env := ρ } : FnFrame)) <$>
        initTail cfg g (fn.attrs.meet site) fn.paramAttrs args) := by
  simp only [initFn, Module.func?, hg, pure_bind, hlen, initTail, map_eq_pure_bind, bind_assoc]
  rfl


section
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- `bind` past a pinned, event-free, successful step on both sides (as
`StartLinkAllocaArm.RRAt.bind_run`, StartLinkStepMemAlloca:125, which this file does not import). -/
theorem bind_run {α β γ ε : Type} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M ε} {Z : List (BlockId × Nat)} {sU sL tU tL : St}
    {a : α} {b : β}
    (hx : x.run oU sU = .ret [] (.ok a, tU)) (hy : y.run oL sL = .ret [] (.ok b, tL))
    (h : RRAt I c k δ startFn oU oL Rw (f a) (g b) Z tU tL) :
    RRAt I c k δ startFn oU oL Rw (x >>= f) (y >>= g) Z sU sL :=
  ⟨fun l r t hr => h.1 l r t (by rwa [run_bind_ret hx] at hr) |>.imp
      fun _ ⟨r', t', hy', hR⟩ => ⟨r', t', by rw [run_bind_ret hy]; exact hy', hR⟩,
   fun d hd => by rw [run_bind_ret hy]; exact h.2 d (by rwa [run_bind_ret hx] at hd)⟩

end

/-- `initFn` at an arity mismatch. -/
theorem initFn_eq_bad [Who] (cfg : SemCfg) (m : Module) (g : FnId) (fn : Func)
    (hg : m.funcs[g]? = some fn) (args : List Val) (site : FnAttrs)
    (hlen : ¬ args.length = fn.ty.params.length) :
    (initFn cfg m g args site : M FnFrame) = throw (.illFormed "call: argument count") := by
  simp only [initFn, Module.func?, hg, pure_bind, hlen, throwIllFormed]
  simp [throwThe, MonadExceptOf.throw]
  rfl

/-- **A2**: `InitFnArm_stmt`, proved. -/
theorem initFnArm : StartLinkStepCall.InitFnArm_stmt := by
  intro p m lm file f args o h hAc δ Z ct ct' st stL sU sL g fn hP hcode hg hO hc hs
  letI : Who := Who.main
  have hC := StartLinkByteReadReach.inSetting_of_hyp h hAc
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  obtain ⟨_, _, _, _, _, _, hsf, _, _⟩ := linkExt_of_F4 h.inF4 h.corr h.link
  have hgL : lm.funcs[g]? = some fn := hext.f g fn hg
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hg
  have hsite : ct.site = {} :=
    (StartLinkAttrsReach.attrMS_reach h.inF4.inF5.inF6 h.corr hP.1.1).1
  obtain ⟨hcode', hargs, hsite', -⟩ := hc
  have hcodeL : ct'.code = .fn g := hcode'.trans hcode
  have hinert := RelF4.inF4L_attrs hm hg
  have hnr : fn.attrs.norecurse = false := Equiv.Corr.inertAttrsL.norecurse hinert
  have hva : fn.ty.varargs = false := UBFreeOracleIndepB.varargs_of_InF4L hm hfn
  have hEnv : StartLinkStepEnv.Hyp p m lm file f args o :=
    { inF4 := h.inF4, sp := h.sp, corr := h.corr, run := h.run, fileOk := h.fileOk, gep := h.gep,
      refusal := h.refusal, link := h.link, start := h.start, lib := h.lib }
  have hge : (Cut.ofLink m lm).initU ≤ sU.mem.blocks.size :=
    StartLinkSizeGeU.sizeGeU hEnv _ hP.1.1
  have hact : activeOK m sU := by
    obtain ⟨c₀, hM⟩ := UBFreeOracleIndepAFnStepRetPlaced.machOk_of_reach hC
      (UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting m f args o hC) hP.1.1
    obtain ⟨_, _, ⟨hok, _⟩, _⟩ := hM
    exact hok.active
  have hgs : g ≠ Start.startFn lm := by
    rw [hsf]; exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp hg).1
  have hEA := StartLinkCallEnterActiveProof.rr_enterActive (Cut.ofLink m lm)
    (Off.ofLink m lm file) δ (Start.startFn lm) (oU m lm file o) (oL m lm file o) Z m lm g sU sL
    hext (RelF4.inF4L_norec hm) hgs hact hs
  obtain ⟨x, y, z, n, o', hfa⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hinert
  have hun : (fn.attrs.meet {}).unchecked = none := by rw [hfa]; rfl
  have hak : (fn.attrs.meet {}).mem.argKinds = false := by rw [hfa]; rfl
  have hps := UBFreeOracleIndepB.paramAttrs_of_InF4L hm hfn
  simp only [IR.init, hcode, hcodeL, Module.func?, hg, hgL, pure_bind, hsite, hsite', hva,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hargs]
  by_cases hlen : ct.args.length = fn.ty.params.length
  · have hlenL : (ct.args.map (renVal (Cut.ofLink m lm).ren)).length = fn.ty.params.length := by
      rw [List.length_map]; exact hlen
    rw [initFn_eq _ _ _ _ hg _ _ hlen, initFn_eq _ _ _ _ hgL _ _ hlenL, bind_assoc, bind_assoc]
    refine bind_run (StartLinkCallInitArgs.checkArgs_run _ _ _ hps _)
      (StartLinkCallInitArgs.checkArgs_run _ _ _ hps _) ?_
    rw [bind_assoc, bind_assoc]
    refine bind_run hEA.1.1 hEA.1.2 ?_
    rw [StartLinkCallInitArgs.polP_map_ren hs.mem]
    have hT := StartLinkCallInitTailProof.rr_initTail (Cut.ofLink m lm) (Off.ofLink m lm file) δ
      (Start.startFn lm) (oU m lm file o) (oL m lm file o) Z _ _ g (fn.attrs.meet {})
      fn.paramAttrs (ct.args.map (StartLinkPrologue.polP sU.mem)) hun hak hps hEA.2 hge
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    exact RRAt.bind hT fun a b Z' t t' hab hs' hI => RRAt.pure (by
      subst hab; simp [renCallFrame, renFnFrame, renLate]) hs' hI
  · have hlenL : ¬ (ct.args.map (renVal (Cut.ofLink m lm).ren)).length = fn.ty.params.length := by
      rw [List.length_map]; exact hlen
    rw [initFn_eq_bad _ _ _ _ hg _ _ hlen, initFn_eq_bad _ _ _ _ hgL _ _ hlenL]
    exact (RRAt.throw (Rv := fun (fr fr' : FnFrame) => fr' = renFnFrame (Cut.ofLink m lm).ren fr)
      _ hs trivial).bind fun a b Z' t t' hab hs' hI => RRAt.pure (by subst hab; rfl) hs' hI

end Equiv.Whole.StartLinkCallInitFn
