import Equiv.Whole.StartLinkRoomUResume
import Equiv.Whole.StartLinkRoomUResumeDecl
import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.StartLinkRoomUChain

/-!
# Case 5: the assembly over local stand-ins

Case 5 of `ChainF4` (a return `.ret r (.fn fr :: st)` resumed into its suspended caller `fr`). It is
written against the clause texts, generic in the mid-block relation `Mid` (`MidF4R … `) and the
return clause at a function link `Seg` (`RetF4Seg`), as `RetF4DeclG`/`FrameF4AtG`
(StartLinkRoomUResumeDecl).

* `CallerAt4G`: the suspended caller's own clause (F6 `CallerAt` at F4; `CallerAt4`): the
  `fn` arm carries `CallSuspPin` and `CallResumeF4` at the resumed `Mid`, the `decl` arm the frame
  identity and the `lkc` tie, `base` is `False`.
* `RetF4G`: the return clause by link (F6 `RetF6`): `Seg` at `base`/`fn`, `RetF4DeclG` at `decl`.
* `retResumeFn4G`: the `fn` arm (F6 `retResumeFn`), by `retResumeFn4_core`.
* `retResumeDecl4G`: the `decl` arm (F6 `retResumeDecl_of`), by `retResumeDecl4_of`.
* `retResumeF4G`: both arms (F6 `retResumeF6_of_arms`).
* `chainStep5F4G`: case 5 with the stack (F6 `chainStep5_of_retResume`, `stackMove4G`).

Premises beyond the clauses: `Hyp`, `ArgcFileOk`, `LibOk m file o'` (the setting of
`reachL_lockPairAt_stmt`), `ReachL` at `o'`, and two facts about the stand-ins that the definitions
give: `hSeg` (`RetF4Seg` reads off its segment's return clause, `HeadF1`'s function and
return type; `headF1_fn_ty`) and `hMid` (`MidF4R` carries `FramesF3`'s tail fact,
`topFrameEmpty_of_midBlockF4At`).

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
open Equiv.Bridge (MemMap)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (VSteps4 VStep4)
open Equiv.Whole.ArgvStrEq (Link LinkSeg CallSuspPin)
open Equiv.Whole.ArgvStrEq.ChainRet (resumeFr)
open Equiv.Whole (ReachL)
open Equiv.Whole.StartLinkStepMem (Hyp)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The shape of the skeleton's mid-block relation `MidF4R … lb isp ρ s μ x cv cl`. -/
abbrev MidRel : Type 1 :=
  Label → List Inst → Env → St → MemMap → VPos → SegV → SegL → Prop

/-- **The suspended caller's own clause** (F6 `CallerAt` at F4: the agreed `CallerAt4`), over `Mid`.
* `fn st1 s1 dt'`: `VSteps4 xc x1`, `LogExt xc.log x1.log`, the caller's segment at its link `lkc`,
  `cl.f = fr.fn`, `isp.length = fr.pc`, `CallSuspPin o m fr c`, and the resume closure
  `CallResumeF4` at `Rr := Mid fr.blk (isp ++ [.call c]) (fr.env.push w) s2`.
* `decl c s0 sv sl dt fc`: `x1 = xc`, `fr = fc` and the `lkc` tie.
* `base`: `False`. -/
def CallerAt4G (q : mcfg dtyp) (F : FTab) (o : Orc) (m : Module) (Mid : MidRel)
    (μ0 : MemMap) (x1 xc : VPos) (lkc : Link) (fr : FnFrame) : Link → Prop
  | .fn st1 s1 dt' => VSteps4 q F xc x1 ∧ LogExt xc.log x1.log ∧
      ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c : Call)
        (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue))
        (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
        LinkSeg lkc cv cl ∧ cl.f = fr.fn ∧ isp.length = fr.pc ∧
        (haveI : Who := Who.main; CallSuspPin o m fr c) ∧
        CallResumeF4 q F (fun μ' x2 cv2 cl2 w2 s2 => Mid fr.blk (isp ++ [.call c]) (fr.env.push w2) s2 μ' x2 cv2 cl2)
          μ0 xc x1 cv cl dt' kV st1 s1 kL
  | .decl _ _ sv sl dt fc => x1 = xc ∧ fr = fc ∧
      ∀ (cv : SegV) (cl : SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt → LinkSeg lkc cv cl
  | .base => False

/-- **The return clause by link** (F6 `RetF6`): `Seg` at a function link, `RetF4DeclG` at a
declaration link. -/
def RetF4G (Seg : MemMap → VPos → Link → Ret → St → Prop) (Mid : MidRel) (o : Orc)
    (μ : MemMap) (x : VPos) : Link → Ret → St → Prop
  | .base, r, s => Seg μ x .base r s
  | .fn st1 s1 dt', r, s => Seg μ x (.fn st1 s1 dt') r s
  | .decl _ _ sv sl dt fc, r, s => RetF4DeclG Mid o μ x sv sl dt fc r s

/-- `HeadF1` gives the segment's function and return type (`hSeg`'s two facts beyond the return
clause). -/
theorem headF1_fn_ty {q : mcfg dtyp} {ws : List Equiv.Corr.FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation}
    {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {w : Equiv.Corr.FnWit} {d : Equiv.Corr.VDef}
    {cv : SegV} {cl : SegL} (h : Equiv.Whole.RelF1.HeadF1 q ws m F genv w d cv cl) :
    m.funcs[cl.f]? = some cl.fn ∧ Equiv.Bridge.TyRel cv.dt cl.fn.ty.ret :=
  ⟨h.1, h.2.2.2.2.2.1⟩

section Arms
variable {q : mcfg dtyp} {F : FTab} {m : Module} {Mid : MidRel}
  {Seg : MemMap → VPos → Link → Ret → St → Prop}

/-- **Case 5, the `fn` arm, at the clause shapes** (F6 `retResumeFn`): a return of the callee's
segment (`Seg` at `fn st1 s1 dt'`) into the caller pinned by `CallerAt4G`'s `fn` arm. The step
resumes `resumeFr fr w` with no event at the same state, related at `lkc` at some `μ' ≥ μ` and a
position `x'` after `xc`. -/
theorem retResumeFn4G {o : Orc} (hL : Equiv.Corr.InF4L m)
    (hSeg : ∀ μ x lk r s, Seg μ x lk r s → ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧
      m.funcs[cl.f]? = some cl.fn ∧ Equiv.Bridge.TyRel cv.dt cl.fn.ty.ret ∧
      RetF4At q F μ x cv cl ∧ ∀ X, cl.run X = .ret [] (.ok (.inr r), s))
    (hMid : ∀ lb isp ρ s μ x cv cl, Mid lb isp ρ s μ x cv cl →
      ∀ fn, m.funcs[cl.f]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)
    {μ : MemMap} {x xc : VPos} {st1 : FusedS} {s1 : St} {dt' : dtyp} {lkc : Link} {r : Ret}
    {fr : FnFrame} {st : List CallFrame} {s : St} {l' : List Event} {y' : MCfg}
    (hret : Seg μ x (.fn st1 s1 dt') r s)
    (hc : CallerF4G q F (CallerAt4G q F o m Mid) μ x xc (.fn st1 s1 dt') lkc fr)
    (hstep : machineT {} m o (.ret r (.fn fr :: st), s) = .ret l' (.inl y')) :
    ∃ (μ' : MemMap) (x' : VPos) (w : Val), μ.Le μ' ∧ VSteps4 q F xc x' ∧
      x'.callers = xc.callers ∧ LogExt xc.log x'.log ∧ r = .ret w ∧ l' = [] ∧
      y' = (.exec (.fn (resumeFr fr w)) st, s) ∧ FrameF4AtG Mid μ' x' lkc (resumeFr fr w) s := by
  obtain ⟨cv0, cl0, hLk0, hfn0, hty0, hRA, hrun⟩ := hSeg _ _ _ _ _ hret
  obtain ⟨hv0, hl0, hd0⟩ := hLk0
  obtain ⟨μ0, x1, hle0, hx1x, hcl, hlog, hc'⟩ := hc
  obtain ⟨hxcx1, hlc, cv, cl, isp, c, kV, kL, hLk, hf, hpc, hPin, hCR⟩ := hc'
  have hty : Equiv.Bridge.TyRel dt' cl0.fn.ty.ret := by rw [← hd0]; exact hty0
  obtain ⟨w, μ1, v, st', fm, y, x2, n, rfl, hL1, hLe, hSy, hst2, hcl2, hlog2, -, hRr⟩ :=
    retResumeFn4_core hL hfn0 hty hRA hrun hv0 hl0 hd0 hle0 hx1x hcl hlog hPin hCR
      (fun _ _ _ cl2 _ he hR => by
        rw [← hf, ← he]; exact hMid _ _ _ _ _ _ _ cl2 hR)
  rw [hL1] at hstep
  simp only [T.ret.injEq, Sum.inl.injEq] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  exact ⟨μ1, x2, w, hLe,
    hxcx1.trans (hx1x.trans (hSy.trans (.step hst2 (.refl _)))), hcl2,
    hlc.trans (hlog.trans hlog2), rfl, rfl, rfl,
    { cv with seg := kV (.inr v), st := Sim.VInstr.retSt st1 st' fm },
    { cl with run := fun X => kL X (.ret w) s, fuel := n }, isp ++ [Inst.call c],
    Equiv.Whole.ArgvStrEq.linkSeg_congr (cv := cv) (cl := cl) rfl rfl rfl hLk, hf,
    resumeFr_isp hpc, hRr⟩

/-- **Case 5, the `decl` arm, at the clause shapes** (F6 `retResumeDecl_of`): a declaration's return
(`RetF4DeclG`) into the caller `CallerAt4G`'s `decl` arm pins. The step resumes `resumeFr fr w` with
no event at the same state, related at `lkc` at the same `μ` and `x` (`retResumeDecl4_of`). -/
theorem retResumeDecl4G {p : Equiv.Fragment.Prog} {lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hLo : LibOk m file o')
    (hMid : ∀ lb isp ρ s μ x cv cl, Mid lb isp ρ s μ x cv cl →
      ∀ fn, m.funcs[cl.f]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)
    {μ : MemMap} {x xc : VPos} {c : CallTarget} {s0 : St} {sv : FusedS} {sl : St} {dt : dtyp}
    {fc : FnFrame} {lkc : Link} {r : Ret} {fr : FnFrame} {st : List CallFrame} {s : St}
    {l' : List Event} {y' : MCfg}
    (hx : ReachL m f args o' (.ret r (.fn fr :: st), s))
    (hret : RetF4DeclG Mid o' μ x sv sl dt fc r s)
    (hc : CallerF4G q F (CallerAt4G q F o' m Mid) μ x xc (.decl c s0 sv sl dt fc) lkc fr)
    (hstep : machineT {} m o' (.ret r (.fn fr :: st), s) = .ret l' (.inl y')) :
    ∃ (μ' : MemMap) (x' : VPos) (w : Val), μ.Le μ' ∧ VSteps4 q F xc x' ∧
      x'.callers = xc.callers ∧ LogExt xc.log x'.log ∧ r = .ret w ∧ l' = [] ∧
      y' = (.exec (.fn (resumeFr fr w)) st, s) ∧ FrameF4AtG Mid μ' x' lkc (resumeFr fr w) s := by
  obtain ⟨μ0, x1, -, hx1x, hcl, hlog, hc'⟩ := hc
  obtain ⟨rfl, rfl, hLk⟩ := hc'
  obtain ⟨w, hr, hl, hy, hF⟩ := retResumeDecl4_of h hA hLo hx hret hLk
    (fun lb isp ρ cv cl hM => hMid lb isp ρ s μ x cv cl hM) hstep
  exact ⟨μ, x, w, Equiv.Bridge.MemMap.Le.refl μ, hx1x, hcl, hlog, hr, hl, hy, hF⟩

/-- **Case 5's frame-local obligation, both arms** (F6 `retResumeF6_of_arms`): the `base` link has
no caller (`CallerAt4G … .base = False`). -/
theorem retResumeF4G {p : Equiv.Fragment.Prog} {lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hLo : LibOk m file o')
    (hSeg : ∀ μ x lk r s, Seg μ x lk r s → ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧
      m.funcs[cl.f]? = some cl.fn ∧ Equiv.Bridge.TyRel cv.dt cl.fn.ty.ret ∧
      RetF4At q F μ x cv cl ∧ ∀ X, cl.run X = .ret [] (.ok (.inr r), s))
    (hMid : ∀ lb isp ρ s μ x cv cl, Mid lb isp ρ s μ x cv cl →
      ∀ fn, m.funcs[cl.f]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)
    {μ : MemMap} {x xc : VPos} {lk lkc : Link} {r : Ret} {fr : FnFrame} {st : List CallFrame}
    {s : St} {l' : List Event} {y' : MCfg}
    (hx : ReachL m f args o' (.ret r (.fn fr :: st), s))
    (hret : RetF4G Seg Mid o' μ x lk r s)
    (hc : CallerF4G q F (CallerAt4G q F o' m Mid) μ x xc lk lkc fr)
    (hstep : machineT {} m o' (.ret r (.fn fr :: st), s) = .ret l' (.inl y')) :
    ∃ (μ' : MemMap) (x' : VPos) (w : Val), μ.Le μ' ∧ VSteps4 q F xc x' ∧
      x'.callers = xc.callers ∧ LogExt xc.log x'.log ∧ r = .ret w ∧ l' = [] ∧
      y' = (.exec (.fn (resumeFr fr w)) st, s) ∧ FrameF4AtG Mid μ' x' lkc (resumeFr fr w) s := by
  cases lk with
  | base => obtain ⟨_, _, _, _, _, _, hF⟩ := hc; exact hF.elim
  | fn st1 s1 dt' =>
    exact retResumeFn4G (Equiv.Whole.UBFreeOracleIndepAReachInit.inF4L_of_setting
      (inSetting_of_hyp h hA hLo)) hSeg hMid hret hc hstep
  | decl c s0 sv sl dt fc => exact retResumeDecl4G h hA hLo hMid hx hret hc hstep

/-- **Case 5 with the stack** (F6 `chainStep5_of_retResume`): a return `.ret r (.fn fr :: st)` with
its clause at `(μ, x, lk)` and the stack `StackF4G … μ x lk (.fn fr :: st)` steps (one continuing
machine step) to the resumed caller `resumeFr fr w`, related at its own link `lkc` at `(μ', x')`
with `μ ≤ μ'`, and the frames below it moved to `(μ', x')` (`stackMove4G`). -/
theorem chainStep5F4G {p : Equiv.Fragment.Prog} {lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} {Bot : EnvFrame → Prop} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hLo : LibOk m file o')
    (hSeg : ∀ μ x lk r s, Seg μ x lk r s → ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧
      m.funcs[cl.f]? = some cl.fn ∧ Equiv.Bridge.TyRel cv.dt cl.fn.ty.ret ∧
      RetF4At q F μ x cv cl ∧ ∀ X, cl.run X = .ret [] (.ok (.inr r), s))
    (hMid : ∀ lb isp ρ s μ x cv cl, Mid lb isp ρ s μ x cv cl →
      ∀ fn, m.funcs[cl.f]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)
    {μ : MemMap} {x : VPos} {lk : Link} {r : Ret} {fr : FnFrame} {st : List CallFrame}
    {s : St} {l' : List Event} {y' : MCfg}
    (hx : ReachL m f args o' (.ret r (.fn fr :: st), s))
    (hret : RetF4G Seg Mid o' μ x lk r s)
    (hstk : StackF4G q F (CallerAt4G q F o' m Mid) Bot μ x lk (.fn fr :: st))
    (hstep : machineT {} m o' (.ret r (.fn fr :: st), s) = .ret l' (.inl y')) :
    ∃ (μ' : MemMap) (x' : VPos) (lk' : Link) (w : Val), μ.Le μ' ∧ r = .ret w ∧ l' = [] ∧
      y' = (.exec (.fn (resumeFr fr w)) st, s) ∧ FrameF4AtG Mid μ' x' lk' (resumeFr fr w) s ∧
      StackF4G q F (CallerAt4G q F o' m Mid) Bot μ' x' lk' st := by
  cases hstk with
  | @caller _ xc _ lkc _ _ hc hs =>
    obtain ⟨μ', x', w, hle, hv, hcl, hlog, hr, hl, hy, hF⟩ :=
      retResumeF4G h hA hLo hSeg hMid hx hret hc hstep
    exact ⟨μ', x', lkc, w, hle, hr, hl, hy, hF,
      stackMove4G (CallerAt4G q F o' m Mid) Bot μ μ' xc x' lkc st hs hle hv hcl hlog⟩

end Arms

/-! ## At the skeleton's definitions (StartLinkRoomUChain.lean) -/

section Skeleton
variable {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module} {F : FTab}
  {genv : rmap dvalue} {o : Orc}

/-- The skeleton's `CallerAt4` is `CallerAt4G` at `Mid := MidF4R` (`CallerRr4` unfolds to the
resumed `MidF4R`). -/
theorem callerAt4_eq :
    CallerAt4 p ws m F genv o = CallerAt4G (Equiv.Corr.lower p) F o m (MidF4R p ws m F genv o) := by
  funext μ0 x1 xc lkc fr lk
  cases lk <;> rfl

/-- The skeleton's `RetF4` is `RetF4G` at `Seg := RetF4Seg`, `Mid := MidF4R`. -/
theorem retF4_iff {μ : MemMap} {x : VPos} {lk : Link} {r : Ret} {s : St} :
    RetF4 p ws m F genv o μ x lk r s ↔
      RetF4G (RetF4Seg p ws m F genv) (MidF4R p ws m F genv o) o μ x lk r s := by
  cases lk <;> exact Iff.rfl

/-- **`hSeg` at `RetF4Seg`**: `HeadF1` gives the function and return type (`headF1_fn_ty`). -/
theorem hSeg_retF4Seg :
    ∀ μ x lk r s, RetF4Seg p ws m F genv μ x lk r s →
      ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧ m.funcs[cl.f]? = some cl.fn ∧
        Equiv.Bridge.TyRel cv.dt cl.fn.ty.ret ∧ RetF4At (Equiv.Corr.lower p) F μ x cv cl ∧
        ∀ X, cl.run X = .ret [] (.ok (.inr r), s) := by
  intro μ x lk r s hS
  obtain ⟨_, _, cv, cl, hLk, hH, -, -, hRA, hrun⟩ := hS
  exact ⟨cv, cl, hLk, (headF1_fn_ty hH).1, (headF1_fn_ty hH).2, hRA, hrun⟩

/-- **`hMid` at `MidF4R`**: its `MidBlockF4At` gives `FramesF3`'s tail fact
(`topFrameEmpty_of_midBlockF4At`). -/
theorem hMid_midF4R :
    ∀ lb isp ρ s μ x cv cl, MidF4R p ws m F genv o lb isp ρ s μ x cv cl →
      ∀ fn, m.funcs[cl.f]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem := by
  intro lb isp ρ s μ x cv cl hM
  obtain ⟨-, _, _, _, _, -, -, -, -, hMB, -, -⟩ := hM
  exact topFrameEmpty_of_midBlockF4At hMB rfl

end Skeleton

/-- **Case 5 of `ChainF4`** (the skeleton's `ChainStep5_4`, `chainStep5_of_retResume`): a return
into a function frame `.ret r (.fn fr :: st)` steps to the resumed caller `resumeFr fr w`, at the
caller's link, with the frames below moved by `stackMove4G`. The `fn` arm is `retResumeFn4G`, the
`decl` arm `retResumeDecl4G` (`retResumeDecl4_of`). -/
theorem chainStep5_4 : ChainStep5_4 := by
  intro p ws m lm file f args o F genv hS oU hLo y y' l' hR hC _ hK hT
  obtain ⟨r, fr, st, hy⟩ := hK
  obtain ⟨y1, s⟩ := y
  simp only at hy
  subst hy
  obtain ⟨μ, x, lk, hctx, hAt⟩ := hC
  obtain ⟨hret, hstk⟩ := hAt.resolve_right (List.cons_ne_nil _ _)
  have hstk' : StackF4G (Equiv.Corr.lower p) F
      (CallerAt4G (Equiv.Corr.lower p) F oU m (MidF4R p ws m F genv oU))
      (fun e => e.exit.isSome = true) μ x lk (.fn fr :: st) := by
    rw [← callerAt4_eq]; exact hstk
  obtain ⟨μ', x', lk', w, -, -, -, rfl, hF, hs'⟩ :=
    chainStep5F4G hS.1 hS.2.1 hLo hSeg_retF4Seg hMid_midF4R hR (retF4_iff.mp hret) hstk' hT
  refine ⟨μ', x', lk', hctx, hF, ?_⟩
  show StackF4G _ _ (CallerAt4 p ws m F genv oU) _ _ _ _ _
  rw [callerAt4_eq]; exact hs'

end Equiv.Whole.StartLinkRoomUChain
