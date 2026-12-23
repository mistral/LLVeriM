import Equiv.Whole.ArgvStrChainRetArms
import Equiv.Whole.ArgvStrChainRetL
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.CallDefF6RetPlain
import Equiv.Whole.CallGlue

/-!
# Case 5, the `fn` arm: `retResumeFn`

`RetResumeFn` (ArgvStrChainRetArms): a frame returned from a defined function (`lk = fn st1 s1 dt'`,
`RetF6Seg`: `RetF6At` at the callee's segment, whose run returns `r` at `s`) into a
suspended caller pinned by `CallerF6`'s `fn` arm (`CallSuspPin`, `CallResumeF6` at `μ0 ≤ μ`).

* Vellvm: `CallResumeF6` at `RetF6At`'s `μ' ≥ μ ≥ μ0`, value `v`, state `st'` and position `y`
  (`VSteps6 x1 x y`) gives one more `VStep6 y x2` and the resumed caller's `MidF6R` at
  `fr.blk`, `isp ++ [.call c]`, `fr.env.push w`, `s` (`CallerRr`).
* LLVM2Lean: `machineT_ret_fn` (a non-`tail` call) or `machineT_ret_fn_tail` (a `tail` call: the
  reveal `s.hideMem false` is `s`, since the caller has no `alloca` (`CallSuspPin`'s last
  conjunct) and the resumed `MidBlockF6At`'s `FramesF3` then gives `TopFrameEmpty s.mem`). The
  returned value is plain (`plainVS_of_liveValF6`, from `RetK6`'s `RetLive6`).
* The successor is the resumed frame `resumeFr fr w`, whose `FrameF6At` at the caller's link `lkc`
  is that `MidF6R` (`callSusp`/`resumeFr` keep `fn`, `blk`, and `pc + 1`, `env.push w`).
  `ChainCtx` moves to `μ'` (`MemMap.Le` keeps `blockOf`; injectivity from the new `MemF6`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.ChainRet

section Chain
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Case 5, the `fn` arm, proved.** -/
theorem retResumeFn : RetResumeFn := by
  intro p ws m F genv f fn l s1 _hS μ x xc lk lkc r fr st s y' l' hK _hR hctx hret hc _hAF hT
  obtain ⟨st1, s1', dt', rfl⟩ := hK
  -- the returning frame (`RetF6Seg` at the callee's segment)
  obtain ⟨-, -, cv0, cl0, ⟨hv0, hl0, hd0⟩, -, -, -, hRA, hrun⟩ := hret
  subst hv0 hl0 hd0
  obtain ⟨v, w, st', s', μ1, -, hRF, hgs, hrun', hFB, hLe, hV, hOk, hMem, hSK, hFK, hCK, hAF',
    y, hSy, hcy, hcy0, hterm, hlog', hLM, hSL, hAI, hRK⟩ := hRA
  have hrr := (hrun (fun _ => default)).symm.trans (hrun' (fun _ => default))
  simp only [T.ret.injEq, Except.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at hrr
  obtain ⟨-, rfl, rfl⟩ := hrr
  -- the suspended caller (`CallerF6`'s `fn` arm)
  obtain ⟨μ0, x1, hle0, hx1x, hcl, hlog, hxcx1, hlc, cv, cl, isp, c, kV, kL, hLk, hf, hpc, hPin,
    hCR⟩ := callerF6_fn_elim hc
  obtain ⟨fm, hfm⟩ := hRF.1
  have hM1 := hMem fm hfm
  -- Vellvm: the resume closure
  obtain ⟨x2, hst2, hcl2, hlog2, n, -, hRr⟩ :=
    hCR μ1 v w st' fm s y (hle0.trans hLe) hV hOk (F6Mutations.vsteps6_trans hx1x hSy) (hcy.trans hcl) hcy0
      hterm hfm hRF.2 hgs hFB hAF' hM1 hSK hFK hCK (hlog.trans hlog') hLM hSL hAI hRK
  have hRr' := hRr
  obtain ⟨-, d2, w2, -, -, -, -, hMB, -⟩ := hRr'
  have hw : (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := oracleOf6 p m "todo") s w) :=
    CallDefF6RetPlain.plainVS_of_liveValF6 hV (hRK.2.2.1 v st' hterm) hM1.inv.wf.nonnull
  -- LLVM2Lean: one machine step into the resumed caller
  obtain ⟨fr0, g, fng, vs, tl, caller, b, s0, rfl, hfc, -, -, hCF4, hbv, hna⟩ := hPin
  have hstepL : machineT {} m (oracleOf6 p m "todo")
      (.ret (.ret w) (.fn (haveI : Who := Who.main; callSusp {} fr0 c vs tl) :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr (haveI : Who := Who.main; callSusp {} fr0 c vs tl) w)) st,
        s)) := by
    cases tl with
    | false => exact machineT_ret_fn hfc hCF4 hw
    | true =>
      have hTE : TopFrameEmpty s.mem := by
        obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hF3, -⟩ := hMB
        exact hF3.2.2.2.2.2.2 caller (by rw [hf]; exact hfc) (hna rfl)
      have h := machineT_ret_fn_tail (st := st) hfc (hbv rfl) hCF4
        (by rw [CallGlue.hide_of_topFrameEmpty hTE]; exact hw)
      rwa [CallGlue.hide_of_topFrameEmpty hTE] at h
  change MidF6R p ws m F genv _ Rq6 _ (resumeFr (haveI : Who := Who.main; callSusp {} fr0 c vs tl) w).blk
    (isp ++ [.call c]) (resumeFr (haveI : Who := Who.main; callSusp {} fr0 c vs tl) w).env s μ1 x2 _ _ at hRr
  rw [hstepL] at hT
  simp only [T.ret.injEq, Sum.inl.injEq] at hT
  obtain ⟨-, rfl⟩ := hT
  obtain ⟨hCW, hp, hrun6, -, ⟨b2, hb2⟩, ⟨b1, hb1⟩⟩ := hctx
  refine ⟨μ1, x2, hLe, F6Mutations.vsteps6_trans hxcx1 (F6Mutations.vsteps6_trans hx1x (F6Mutations.vsteps6_trans hSy (.step hst2 (.refl _)))),
    hcl2, hlc.trans (hlog.trans (hlog'.trans hlog2)),
    ⟨hCW, hp, hrun6, midBlockF6At_inj hMB, ⟨b2, hLe.ι _ _ hb2⟩, ⟨b1, hLe.ι _ _ hb1⟩⟩,
    { cv with seg := kV (.inr v), st := retSt cv0.s0 st' fm },
    { cl with run := fun X => kL X (.ret w) s, fuel := n }, isp ++ [.call c],
    linkSeg_congr (cv := cv) (cl := cl) rfl rfl rfl hLk, hf, by simp [resumeFr, hpc], hRr⟩

end Chain

end Equiv.Whole.ArgvStrEq.ChainRet
