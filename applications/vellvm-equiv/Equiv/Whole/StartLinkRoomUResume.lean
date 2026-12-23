import Equiv.Whole.StartLinkRoomUStack
import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.ArgvStrChainRetL
import Equiv.Whole.CallGlue
import Equiv.Whole.RelF4

/-!
# Case 5 (`fn` arm): the resume after a defined callee returns

The F4 port of F6's `ArgvStrChainRetProof.retResumeFn`, for the chain `ChainF4` of
`reachL_lockPairAt_stmt` (`StartLinkRoomULock`), at an arbitrary oracle `o`:

* `CallResumeF4`: `GlueF3.StepF3G`'s alternative 4, last conjunct (`call_sim`'s resume closure),
  at F4's instantiation `Ss := VSteps4 q F`, `S1 := VStep4 q F`, `keepG := CalleeKeep4Os`,
  `logK := HeapRetLog4 q F`, with the resumed relation `Rr` reading the returned value `w` and
  state `s2` (as F6's `CallResumeF6`). The form of `RelF4.call_step4_def_gen_a`: no real-return
  guard.
* `RetF4At`: `StepF3G`'s alternative 1 (the return) at the same instantiation.
* `retResumeV4`: Vellvm. `RetF4At` at the callee's segment (entered at `st1`/`s1`/`dt'`, returning
  `w` at `s`), and `CallResumeF4` at `μ0 ≤ μ`, `x1 →* x`, give `μ1 ≥ μ`, one `VStep4` from a
  returning position `y` (`x →* y`) to `x2`, back at `x1`'s callers, and `Rr μ1 x2 … w s`.
* `retResumeL4`: LLVM2Lean. At a suspended caller pinned by `CallSuspPin`, a plain result `w` and
  the resumed caller's `FramesF3` tail fact, one machine step resumes `resumeFr fr w` at `s`.
* `plainVS_of_ret4`: the returned value is plain (`RelF3.plainV_of_ret3`, `inF4L_ret`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap MemMap ValRel)
open Equiv.Ops (MemF3)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack)
open Equiv.Whole.GlueF3 (memAfter LogMatch StackKept FixedKept StackLogged AlignInv)
open Equiv.Whole.RunHypF3 (FTab VPos RunsTo LogExt)
open Equiv.Whole.GlueF4 (VSteps4 VStep4 CalleeKeep4Os HeapRetLog4)
open Equiv.Whole.ArgvStrEq (callSusp CallSuspPin)
open Equiv.Whole.ArgvStrEq.ChainRet (resumeFr machineT_ret_fn machineT_ret_fn_tail)
open Equiv.Sim.CallF3 (PlainVS)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The clauses -/

-- `CallResumeF4` and `RetF4At` are the skeleton's (StartLinkRoomUChain.lean), this file's text verbatim.

/-- **`CallResumeF4` is monotone in `μ1`.** -/
theorem CallResumeF4.mono {q : mcfg dtyp} {F : FTab} {Rr : MemMap → VPos → SegV → SegL → Val → St → Prop}
    {μ1 μ1' : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hle : μ1.Le μ1') (h : CallResumeF4 q F Rr μ1 x x1 cv cl dt' kV st1 s1 kL) :
    CallResumeF4 q F Rr μ1' x x1 cv cl dt' kV st1 s1 kL :=
  fun μ' v w st2 fm s2 y a1 => h μ' v w st2 fm s2 y (hle.trans a1)

/-! ## Vellvm: the resume closure at the callee's return -/

/-- **Vellvm's half of the `fn` resume.** The callee's segment `cv0`/`cl0` (entered at `st1`, `s1`,
`dt'`) returns `w` at `s` (`RetF4At` with LLVM2Lean's run pinned to `s`), and the caller's resume
closure (`CallResumeF4` at `μ0 ≤ μ`, the callee entered at `x1` and moved to `x`) resumes: some
`μ1 ≥ μ`, a returning position `y` (`x →* y`), one `VStep4` to `x2` at `x1`'s caller's callers, the
log extended, and the resumed pair related by `Rr` at `w`, `s`. Also `ValRel μ1.ι dt' v w`, for
`plainVS_of_ret4`. -/
theorem retResumeV4 {q : mcfg dtyp} {F : FTab} {Rr : MemMap → VPos → SegV → SegL → Val → St → Prop}
    {μ0 μ : MemMap} {xc x1 x : VPos} {cv0 cv : SegV} {cl0 cl : SegL} {dt' : dtyp}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    {w : Val} {s : St}
    (hRA : RetF4At q F μ x cv0 cl0) (hrun : ∀ X, cl0.run X = .ret [] (.ok (.inr (.ret w)), s))
    (hv0 : cv0.s0 = st1) (hl0 : cl0.s0 = s1) (hd0 : cv0.dt = dt')
    (hle0 : μ0.Le μ) (hx1x : VSteps4 q F x1 x) (hcl : x.callers = x1.callers)
    (hlog : LogExt x1.log x.log) (hCR : CallResumeF4 q F Rr μ0 xc x1 cv cl dt' kV st1 s1 kL) :
    ∃ (μ1 : MemMap) (v : dvalue) (st' : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame)
      (y x2 : VPos) (n : Nat), μ.Le μ1 ∧ ValRel μ1.ι dt' v w ∧ VSteps4 q F x y ∧
      VStep4 q F y x2 ∧ x2.callers = xc.callers ∧ LogExt x.log x2.log ∧ n < cl.fuel ∧
      Rr μ1 x2 { cv with seg := kV (.inr v), st := retSt st1 st' fm }
        { cl with run := fun X => kL X (.ret w) s, fuel := n } w s := by
  subst hv0 hl0 hd0
  obtain ⟨v, w', st', s', μ1, -, hRF, hgs, hrun', hFB, hLe, hV, hMem, hSK, hFK, hCK, hAF',
    y, hSy, hcy, hcy0, hterm, hlog', hLM, hSL, hAI, hRK⟩ := hRA
  have hrr := (hrun (fun _ => default)).symm.trans (hrun' (fun _ => default))
  simp only [T.ret.injEq, Except.ok.injEq, Sum.inr.injEq, Ret.ret.injEq, Prod.mk.injEq] at hrr
  obtain ⟨-, rfl, rfl⟩ := hrr
  obtain ⟨fm, hfm⟩ := hRF.1
  obtain ⟨x2, hst2, hcl2, hlog2, n, hn, hRr⟩ :=
    hCR μ1 v w st' fm s y (hle0.trans hLe) hV (hx1x.trans hSy) (hcy.trans hcl) hcy0
      hterm hfm hRF.2 hgs hFB hAF' (hMem fm hfm) hSK hFK hCK (hlog.trans hlog') hLM hSL hAI hRK
  exact ⟨μ1, v, st', fm, y, x2, n, hLe, hV, hSy, hst2, hcl2, hlog'.trans hlog2, hn, hRr⟩

/-! ## LLVM2Lean: one machine step into the resumed caller -/

/-- **The returned value is plain** (`PlainVS` at `Who.main`): related to a Vellvm value at a type
related to an F4 function's return type, which is `tyL2` or `void` (`RelF4.inF4L_ret`). -/
theorem plainVS_of_ret4 {o : Orc} {m : Module} (hL : Equiv.Corr.InF4L m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} {s : St}
    (ht : Equiv.Bridge.TyRel dt fn.ty.ret) (hv : ValRel ι dt v w) :
    haveI : Who := Who.main; PlainVS (o := o) s w :=
  letI : Who := Who.main
  Equiv.Sim.CallF3.plainVS_of_plainV
    (Equiv.Whole.RelF3.plainV_of_ret3 ht hv (Equiv.Whole.RelF4.inF4L_ret hL hg))

/-- **LLVM2Lean's half of the `fn` resume**: at a return of a plain `w` into a suspended caller
pinned by `CallSuspPin` (a direct call of a defined function, `tail` only in a byval- and
alloca-free caller), whose resumed state `s` has `FramesF3`'s last conjunct for the caller (a
function without `alloca` owns no block in the top frame), one machine step resumes the caller at
`resumeFr fr w`, at the same state. -/
theorem retResumeL4 {o : Orc} {m : Module} {fr : FnFrame} {c : Call} {st : List CallFrame} {s : St}
    {w : Val} (hPin : haveI : Who := Who.main; CallSuspPin o m fr c)
    (hTE : ∀ fn, m.funcs[fr.fn]? = some fn → Equiv.Corr.hasAllocaL fn = false →
      TopFrameEmpty s.mem)
    (hw : haveI : Who := Who.main; PlainVS (o := o) s w) :
    machineT {} m o (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) := by
  obtain ⟨fr0, g, fng, vs, tl, caller, b, s0, rfl, hfc, -, -, hCF4, hbv, hna⟩ := hPin
  cases tl with
  | false => exact machineT_ret_fn hfc hCF4 hw
  | true =>
    have hT : TopFrameEmpty s.mem := hTE caller hfc (hna rfl)
    have h := machineT_ret_fn_tail (st := st) hfc (hbv rfl) hCF4
      (by rw [CallGlue.hide_of_topFrameEmpty hT]; exact hw)
    rwa [CallGlue.hide_of_topFrameEmpty hT] at h

/-! ## Both halves together -/

/-- **The `fn` resume, both sides** (the core of case 5's `fn` arm, generic in the resumed relation
`Rr`): the callee's segment returns `w` at `s` (`RetF4At`, entered at `st1`/`s1`/`dt'`), the callee is
an F4 function whose return type is related to `dt'`, the suspended caller is pinned
(`CallSuspPin`) with its resume closure (`CallResumeF4` at `μ0 ≤ μ`, the callee moved `x1 →* x`), and
`Rr` gives the resumed caller's `FramesF3` tail fact (`hTail`; `MidBlockF4At`'s `FramesF3` at the
caller's function). Then one LLVM2Lean step resumes `resumeFr fr w` at `s`, and Vellvm steps
`x →* y → x2` with `Rr μ1 x2 … w s` at some `μ1 ≥ μ`. -/
theorem retResumeFn4_core {q : mcfg dtyp} {F : FTab} {o : Orc} {m : Module}
    {Rr : MemMap → VPos → SegV → SegL → Val → St → Prop}
    {μ0 μ : MemMap} {xc x1 x : VPos} {cv0 cv : SegV} {cl0 cl : SegL} {dt' : dtyp}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    {fr : FnFrame} {c : Call} {st : List CallFrame} {r : Ret} {s : St}
    (hL : Equiv.Corr.InF4L m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn)
    (hty : Equiv.Bridge.TyRel dt' fn.ty.ret)
    (hRA : RetF4At q F μ x cv0 cl0) (hrun : ∀ X, cl0.run X = .ret [] (.ok (.inr r), s))
    (hv0 : cv0.s0 = st1) (hl0 : cl0.s0 = s1) (hd0 : cv0.dt = dt')
    (hle0 : μ0.Le μ) (hx1x : VSteps4 q F x1 x) (hcl : x.callers = x1.callers)
    (hlog : LogExt x1.log x.log) (hPin : haveI : Who := Who.main; CallSuspPin o m fr c)
    (hCR : CallResumeF4 q F Rr μ0 xc x1 cv cl dt' kV st1 s1 kL)
    (hTail : ∀ μ1 x2 cv2 cl2 w, cl2.f = cl.f → Rr μ1 x2 cv2 cl2 w s →
      ∀ fn, m.funcs[fr.fn]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem) :
    ∃ (w : Val) (μ1 : MemMap) (v : dvalue) (st' : FusedS)
      (fm : Vellvm.Semantics.Implementations.Memory.Frame) (y x2 : VPos) (n : Nat),
      r = .ret w ∧
      machineT {} m o (.ret r (.fn fr :: st), s) = .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) ∧
      μ.Le μ1 ∧ VSteps4 q F x y ∧ VStep4 q F y x2 ∧ x2.callers = xc.callers ∧
      LogExt x.log x2.log ∧ n < cl.fuel ∧
      Rr μ1 x2 { cv with seg := kV (.inr v), st := retSt st1 st' fm }
        { cl with run := fun X => kL X (.ret w) s, fuel := n } w s := by
  obtain ⟨_v, w, _st, _s, _μ, -, -, -, hrw, -⟩ := id hRA
  have hrr := (hrun (fun _ => default)).symm.trans (hrw (fun _ => default))
  simp only [T.ret.injEq, Except.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at hrr
  obtain ⟨-, rfl, -⟩ := hrr
  obtain ⟨μ1, v, st', fm, y, x2, n, hLe, hV, hSy, hst2, hcl2, hlog2, hn, hRr⟩ :=
    retResumeV4 hRA hrun hv0 hl0 hd0 hle0 hx1x hcl hlog hCR
  have hw := plainVS_of_ret4 (o := o) (s := s) hL hg hty hV
  exact ⟨w, μ1, v, st', fm, y, x2, n, rfl, retResumeL4 hPin (hTail _ _ _ _ _ (by rfl) hRr) hw, hLe, hSy, hst2,
    hcl2, hlog2, hn, hRr⟩

/-- **The tail fact from `MidBlockF4At`**: its `FramesF3` (at the segment's function `cl.f = g`) gives
`retResumeFn4_core`'s `hTail` for a resumed caller of function `g`. -/
theorem topFrameEmpty_of_midBlockF4At {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : Equiv.Corr.FnWit} {d : Equiv.Corr.VDef} {dead : List local_id}
    {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop} {x? : Option VPos} {lb : Label} {b : Block}
    {isp isr : List Inst} {ρ : Env} {s : St} {g : FnId}
    (h : Equiv.Whole.RelF4.MidBlockF4At q μ F m o genv w d dead cv cl inv x? lb b isp isr ρ s)
    (hf : cl.f = g) :
    ∀ fn, m.funcs[g]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hF3, -⟩ := h
  subst hf
  exact hF3.2.2.2.2.2.2

/-- `resumeFr` keeps the frame's function and block, steps past the call and binds `w`. -/
@[simp] theorem resumeFr_fn (fr : FnFrame) (w : Val) : (resumeFr fr w).fn = fr.fn := rfl
@[simp] theorem resumeFr_blk (fr : FnFrame) (w : Val) : (resumeFr fr w).blk = fr.blk := rfl
@[simp] theorem resumeFr_pc (fr : FnFrame) (w : Val) : (resumeFr fr w).pc = fr.pc + 1 := rfl
@[simp] theorem resumeFr_env (fr : FnFrame) (w : Val) : (resumeFr fr w).env = fr.env.push w := rfl

/-- The resumed frame's executed prefix: `isp ++ [.call c]` has length `fr.pc + 1` when
`isp.length = fr.pc`. -/
theorem resumeFr_isp {fr : FnFrame} {w : Val} {isp : List Inst} {c : Call}
    (hpc : isp.length = fr.pc) : (isp ++ [Inst.call c]).length = (resumeFr fr w).pc := by
  simp [hpc]

end Equiv.Whole.StartLinkRoomUChain
