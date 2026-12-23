import Equiv.Whole.ArgvStrChainCall
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.ArgvStrChainCaller

/-!
# argc-drop C, case 4 against `ChainStep4`

`chainStep4_of`: case 4 of chain invariant C (`ArgvStrChain.ChainStep4`), from the leaf
`ExtSuspend4` (the `.external` suspend arm). Three arms:

* `chainStep4_call`: a running frame at a call of a `.defined` callee. `callF6At_of_mid` gives the
  L instruction, `CallF4` and `CallF6AtG`; `machineT_call_def`/`_tail` give the step (a `tail` call
  at `TopFrameEmpty`, so the state is kept, `CallGlue.hide_of_topFrameEmpty`). The pending call is
  `CallF6` at the callee's entry (`μ1`, `x1`, link `.fn st1 s dt'`, `callF6_fn_intro`), and the stack
  gains the suspended caller `callSusp {} fr c vs tl` as `CallerF6` (`callerF6_fn_intro_at`, with
  `CallSuspPin` from the step's data and `CallResumeF6` at `CallerRr`), over the old stack moved to
  `μ1` (`stackMove`, same position).
* `chainStep4_enter`: a pending call of a function (`c.code = .fn g`, including the start
  configuration `.call c rootStack`): `machineT_init_fn` enters block 0, and `FrameF6At` at the same
  `μ`, `x`, `lk` is `CallF6`'s `AtF6R` at `isp = []` (`atBlockF6At_mid`); the stack is unchanged.
* `chainStep4_ext`: a running frame at a call of an `.external` callee: `ExtSuspend4` gives the
  pending call and `CallF6` at the link `.decl c s cv.s0 cl.s0 cv.dt fc`; the stack gains `fc` as
  `CallerF6`'s `decl` arm (`callerF6_decl_intro`, at the same position).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit CorrWith)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos LogExt)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Whole.F6 (VSteps6 Rq6 oracleOf6)

section Arms
variable {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
  {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}

/-- **Case 4, the entry arm**: a pending call of a defined function enters its block 0, and the
callee's frame is related at the same `μ`, `x` and link (`CallF6`'s `AtF6R`, a block entry). -/
theorem chainStep4_enter {sb : BlockId} {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget}
    {st : List CallFrame} {s : St} {g : FnId} {l' : List Event} {y' : MCfg}
    (hCtx : ChainCtx p ws m μ sb) (hC : CallF6 p ws m F genv o μ x lk c s)
    (hSt : StackF6 p ws m F genv o μ x lk st) (hc : c.code = .fn g)
    (hstep : machineT {} m o (.call c st, s) = .ret l' (.inl y')) :
    ChainF6 p ws m F genv o sb y' := by
  obtain ⟨hsite, fng, hg, hok, hrn, hA, hnr, cv, cl, hL, hclf, hAt⟩ := (callF6_fn_iff hc).1 hC
  obtain ⟨code, args, tys, site⟩ := c
  simp only at hc hsite hok hrn hA hAt
  subst hc hsite
  rw [machineT_init_fn hg hok hrn hA hnr] at hstep
  injection hstep with _ hy
  injection hy with hy
  subst hy
  obtain ⟨hS, d, w, hH, hG, hGL, hLib, hA', hR⟩ := hAt
  exact ⟨μ, x, lk, hCtx, ⟨cv, cl, [], hL, hclf, rfl, hS, d, w, hH, hG, hGL, hLib,
    atBlockF6At_mid hH hA', hR⟩, hSt⟩

/-- **Case 4, the `.external` suspend arm**, from the leaf `ExtSuspend4`: the pending library call
is `CallF6` at the `decl` link, and the suspended frame is `CallerF6`'s `decl` arm at the same
position, over the unchanged stack. -/
theorem chainStep4_ext (hX : ExtSuspend4 p m o) {sb : BlockId} {μ : MemMap} {x : VPos} {lk : Link}
    {fr : FnFrame} {st : List CallFrame} {s : St} {c' : LLVM2Lean.IR.Call} {d : DeclId}
    {l' : List Event} {y' : MCfg}
    (hCtx : ChainCtx p ws m μ sb) (hFr : FrameF6At p ws m F genv o μ x lk fr s)
    (hSt : StackF6 p ws m F genv o μ x lk st) (hAF : s.accessFree = true)
    (hhd : headInst m fr = some (.call c')) (hce : c'.callee = .external d)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l' (.inl y')) :
    ChainF6 p ws m F genv o sb y' := by
  obtain ⟨c, fc, cv, cl, rfl, -, hLS, hCF⟩ := hX ws F genv μ sb x lk fr st s c' d y' l' hCtx hFr hAF hhd
    hce hstep
  exact ⟨μ, x, _, hCtx, hCF,
    .caller (callerF6_decl_intro (.refl _) rfl (LogExt.refl _) rfl rfl rfl hLS) hSt⟩

/-- **Case 4, the `.defined` suspend arm**: at a related running frame whose head is a call of a
defined function `g`, the step pushes the suspended caller `callSusp {} fr c vs tl` and leaves the
pending call of `g`; the pending call is `CallF6` at the callee's entry (`μ1`, `x1`, link
`.fn st1 s dt'`), and the suspended caller is `CallerF6`'s `fn` arm at `xc = x`, over the old stack
moved to `μ1`. -/
theorem chainStep4_call {sb : BlockId} {μ : MemMap} {x : VPos} {lk : Link}
    {fr : FnFrame} {st : List CallFrame} {s : St} {c : LLVM2Lean.IR.Call} {g : FnId}
    {l' : List Event} {y' : MCfg}
    (hCtx : ChainCtx p ws m μ sb) (hFr : FrameF6At p ws m F genv o μ x lk fr s)
    (hSt : StackF6 p ws m F genv o μ x lk st)
    (hhd : headInst m fr = some (.call c)) (hce : c.callee = .defined g)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l' (.inl y')) :
    ChainF6 p ws m F genv o sb y' := by
  letI : Who := Who.main
  obtain ⟨hCW, hp, hrun, -, ⟨b2, hb2⟩, ⟨b1, hb1⟩⟩ := hCtx
  obtain ⟨cv, cl, isp, hLS, hfn, hlen, hS, d, w, hH, hG, hGL, hLib, hM, hos, hR⟩ := hFr
  have hM0 := hM
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, -, -, -, -, -, -,
    -, -, -, -, -, hpos, -⟩ := hM0
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  have hf' : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c) := by
    simpa [headInst, hf', hb] using hhd
  have hiL' := hi
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md rest' iL' isr'
  have e : iL' = .call c := by simpa using hiL'
  subst e
  cases hI with
  | op h => cases h
  | call hCl =>
  rename_i dt fe args anns obs
  obtain ⟨s0, hf0, hnok, hCe, -⟩ := hCl
  subst hf0
  rw [hce] at hCe hnok
  cases hCe with
  | defined hfg hname =>
  rename_i fn'
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (.Name s0)) : exp dtyp) = none := by
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
      Equiv.Corr.callNameOk_defined hnok]
  have hfD : Name s0 ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) := by
    obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hCW hfg
    unfold Equiv.Corr.defNamesD
    exact List.mem_map.2 ⟨d', List.mem_of_getElem? hd', by rw [hR'.name, hname]⟩
  obtain ⟨c2, g2, fng, vs, ⟨b', hb', hi2⟩, hCF, hnmt, htfe, hhlT, hcb, hG'⟩ :=
    callF6At_of_mid p ws m F genv o Equiv.Whole.F6.rqStd_rq6 hCW hp hH hS hG hGL hLib hR hM id dt
      (Name s0) args anns obs md rest' hcx hni hfD hos
  rw [hb] at hb'
  cases hb'
  rw [hlen, hi] at hi2
  cases hi2
  have hg2 : g2 = g := by
    have := hCF.callee
    rw [hce] at this
    cases this
    rfl
  subst hg2
  -- the machine step: the suspended caller is pushed, the state kept
  have hy : ∃ tl : Bool, (tl = true → c.tail = .tail) ∧
      y' = (.call ⟨.fn g2, vs, c.args.map (·.ty), {}⟩ (.fn (callSusp {} fr c vs tl) :: st), s) := by
    by_cases htl : c.tail = .tail
    · rw [machineT_call_def_tail hf' hb hi hCF htl hcb,
        Equiv.Whole.CallGlue.hide_of_topFrameEmpty (htfe htl) true] at hstep
      injection hstep with _ hy
      injection hy with hy
      exact ⟨true, fun _ => htl, hy.symm⟩
    · rw [machineT_call_def hf' hb hi hCF htl hnmt] at hstep
      injection hstep with _ hy
      injection hy with hy
      exact ⟨false, fun h => absurd h Bool.false_ne_true, hy.symm⟩
  obtain ⟨tl, htl, rfl⟩ := hy
  obtain ⟨dt', cc, fv, args', kV, st1, dfg, b0, μ1, kL, -, -, -, -, -, -, -, -, -, hfg', hok, hrn,
    hA, hnr, -, hle, x1, hVS, -, hLg, ⟨n, hRe⟩, hRes⟩ := hG'
  have hRe0 := hRe
  obtain ⟨-, d1, w1, hH1, -, -, -, hA1, -, -⟩ := hRe0
  refine ⟨μ1, x1, .fn st1 s dt',
    ⟨hCW, hp, hrun, midBlockF6At_inj (atBlockF6At_mid hH1 hA1), ⟨b2, hle.ι _ _ hb2⟩,
      ⟨b1, hle.ι _ _ hb1⟩⟩,
    callF6_fn_intro (c := ⟨.fn g2, vs, c.args.map (·.ty), {}⟩) rfl rfl hfg' hok hrn hA hnr
      ⟨rfl, rfl, rfl⟩ rfl hRe,
    .caller (callerF6_fn_intro_at (fr := callSusp {} fr c vs tl) (isp := isp) (c := c) hVS hLg hLS hfn
      hlen
      ⟨fr, g2, fng, vs, tl, cl.fn, b, s, rfl, hf', hb, hi, hCF, fun _ => hcb,
        fun h => hhlT (htl h)⟩ hRes)
      (stackMove p m o ws F genv μ μ1 x x lk st hSt hle (.refl _) rfl (LogExt.refl _))⟩

end Arms

/-- **Case 4 of chain invariant C, as `ChainStep4`**, from the `.external` suspend leaf
`ExtSuspend4`: `ChainCase4`'s three shapes are `chainStep4_call`
(a `.defined` callee), `chainStep4_ext` (an `.external` callee) and `chainStep4_enter` (a pending
call of a function, including the start configuration at `rootStack`). -/
theorem chainStep4_of (hX : ∀ p m, ExtSuspend4 p m (oracleOf6 p m "todo")) : ChainStep4 := by
  intro p ws m F genv f fn l s1 _hSet y y' l' _hReach hChain hAF hK hstep
  obtain ⟨μ, x, lk, hCtx, hAt⟩ := hChain
  obtain ⟨y1, s⟩ := y
  rcases hK with ⟨fr, st, c, hy1, hhd, ⟨g, hce⟩ | ⟨d, hce⟩⟩ | ⟨c, st, g, hy1, hc⟩
  · simp only at hy1
    subst hy1
    obtain ⟨hFr, hSt⟩ := hAt
    exact chainStep4_call hCtx hFr hSt hhd hce hstep
  · simp only at hy1
    subst hy1
    obtain ⟨hFr, hSt⟩ := hAt
    exact chainStep4_ext (hX p m) hCtx hFr hSt hAF hhd hce hstep
  · simp only at hy1
    subst hy1
    obtain ⟨hC, hSt⟩ := hAt
    exact chainStep4_enter hCtx hC hSt hc hstep

end Equiv.Whole.ArgvStrEq
