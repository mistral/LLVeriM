import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.ArgvStrChainPinDecl
import Equiv.Whole.StartLinkRoomUEnv
import Equiv.Whole.StartLinkRoomUResumeDecl

/-!
# case 6: a declaration's call resumes its caller (F4 arms)

The F4 copy of `ArgvStrEq.DeclResumeArm` (`ArgvStrChainPinDecl.lean:71`), the interface between case
6's `RetF4OfCallDecl` hand-off and its per-built-in arms:

* `DeclResumeArm4 (· = .puts ∨ · = .putchar)`: `StartLinkRoomUCase6Puts.lean`
  (F6 model `ArgvStrChainPinDeclPutsCore.declResumeArm_puts`, at F4 via `CallCurPin`).
* `DeclResumeArm4 (· = .malloc ∨ · = .free)`: `StartLinkRoomUDeclMalloc.lean`
  (F6 models `ArgvStrChainPinDeclMallocRun` / `ArgvStrChainPinDeclFreePin`).

Differences from F6's text, one each:
* the setting: `ChainSetting … ∧ ChainCtx` at `oracleOf6 p m "todo"` becomes `StartLinkStepMem.Hyp`
  (InF4, scalarParams, CorrP, **RunHypF4**, NoWrapGep, link, startL, LibOk at `o`),
  `GlueF3.ArgcFileOk m file`, `LibOk m file o'` at the chain's oracle `o'` (as in
  `retResumeDecl4_of`), and `CorrWith ws (lower p) m` (`HeadF1`'s `ws`; F6's `ChainCtx` first
  conjunct). No `ReachL` premise: the arms work at pinned witnesses (no `CurL`).
* `MidF6R` becomes `MidF4RL`, this file's stand-in for the skeleton's `MidF4R`: F6's text with
  `MidBlockF4At … (InvF4 μ (argvOf d) x cl) (some x) lb b isp isr ρ s` (its `b`, `isr` existential,
  as inside `MidBlockF6At`) and `Reach4 p F x` in place of `Reach6`. It keeps `SegAt`, `HeadF1`,
  `GlobalsInv`, `GlobalsLogInv`, `LibTable`, `s.os.started = false`.
* `VSteps6` becomes `GlueF4.VSteps4`.

* `declResumeArm4_or`: arms combine (F6 `declResumeArm_or`).
* `declResumeArm4_all`: the two arms give the arm at every declaration of `m` (`DeclsBuiltin`,
  from `Hyp`): the body `RetF4OfCallDecl`'s wrapper consumes.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt SegAt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The caller's mid-block relation, F4** (stand-in for the skeleton's `MidF4R`; F6's `MidF6R` with
`MidBlockF4At`/`InvF4` and `Reach4`). -/
def MidF4RL (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
    (o : Orc) (lb : Label) (isp : List Inst) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit),
    Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧
    GlueF4.GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 ∧
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem ∧
    GlueF4.LibTable (Equiv.Corr.lower p) F genv ∧
    (∃ (b : Block) (isr : List Inst),
      RelF4.MidBlockF4At (Equiv.Corr.lower p) μ F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
        (RelF4.InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s) ∧
    s.os.started = false ∧ GlueF4.Reach4 p F x

/-- **A declaration's call resumes its caller, F4** (`ArgvStrEq.DeclResumeArm` at F4), for the
built-ins `b` with `B b`: in the setting at the chain's oracle `o'`, the suspended caller `fc` related
by `MidF4RL` at its head call `c'` (`c'.callee = .external d`; `beginCall` turns it into `c` at `s0`,
state kept), and the call `c` of declaration `dc` returning `r` at `s'`, the caller resumes:
`r = .ret w` with `w` plain at `s'`, and `MidF4RL` holds at `isp ++ [.call c']`, `fc.env.push w`,
`s'`, at `μ' ≥ μ` and a position `x'` that `x` steps to (same callers, log extended), on a segment
with the same `s0`, `dt` and function. -/
def DeclResumeArm4 (B : Libc.Fn → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o o' : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file → LibOk m file o' →
    ∀ (ws : List FnWit) (F : FTab) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      c.code = .decl d → m.decls[d]? = some dc →
      (∃ b, dc.builtin? = some b ∧ B b) → cl.f = fc.fn → isp.length = fc.pc →
      Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret l (.ok r, s') →
      ∃ (w : Val) (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o') s' w) ∧ μ.Le μ' ∧
        GlueF4.VSteps4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ LogExt x.log x'.log ∧
        cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
        MidF4RL p ws m F genv o' fc.blk (isp ++ [.call c']) (fc.env.push w) s' μ' x' cv' cl'

/-- **Arms combine** (F6 `declResumeArm_or`). -/
theorem declResumeArm4_or {B₁ B₂ : Libc.Fn → Prop} (h₁ : DeclResumeArm4 B₁)
    (h₂ : DeclResumeArm4 B₂) : DeclResumeArm4 fun b => B₁ b ∨ B₂ b := by
  intro p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc hdc hB
  obtain ⟨b, hb, hb' | hb'⟩ := hB
  · exact h₁ p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc
      hdc ⟨b, hb, hb'⟩
  · exact h₂ p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc
      hdc ⟨b, hb, hb'⟩

/-- `DeclsBuiltin` from `Hyp` (`Corr.declsBuiltin_of_corr`). -/
theorem declsBuiltin_of_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) : Equiv.Corr.DeclsBuiltin m :=
  Equiv.Corr.declsBuiltin_of_corr h.corr.1 (Equiv.Corr.lower_F4 p h.inF4)

/-- **The two arms give the arm at every declaration** (F4 has only the four built-ins,
`DeclsBuiltin`). -/
theorem declResumeArm4_all (hP : DeclResumeArm4 fun b => b = .puts ∨ b = .putchar)
    (hM : DeclResumeArm4 fun b => b = .malloc ∨ b = .free) : DeclResumeArm4 fun _ => True := by
  intro p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc hdc _
  obtain ⟨b, hb, hb4⟩ := declsBuiltin_of_hyp hH d dc hdc
  rcases hb4 with h | h | h | h
  · exact hM p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc
      hdc ⟨b, hb, .inl h⟩
  · exact hM p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc
      hdc ⟨b, hb, .inr h⟩
  · exact hP p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc
      hdc ⟨b, hb, .inl h⟩
  · exact hP p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc
      hdc ⟨b, hb, .inr h⟩

/-- **`RetF4`'s decl arm from the arms** (the core of F6 `retF6_of_callF6_decl_of_arms`, stated over
`CallF4`'s decl-arm components): a pending
declaration call, whose caller `fc` is related by `MidF4RL` at its head call `c'`, that returned `r` at
`s'` gives `RetF4DeclG` (the decl-arm text case 5 consumes) at `Mid := MidF4RL … o'`, at
`μ' ≥ μ` and `x'` with `VSteps4 x x'`, the same callers and the log extended (what the stack move
needs). -/
theorem retF4Decl_of_arms (hA4 : DeclResumeArm4 fun _ => True)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o o' : Orc} (hH : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    (hL : LibOk m file o') {ws : List FnWit} {F : FTab} {genv : rmap dvalue}
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    {μ : MemMap} {x : VPos} {c : CallTarget} {d : DeclId} {s0 s' : St} {l : List Event} {r : Ret}
    {sv : Vellvm.Semantics.InterpretationStack.FusedS} {sl : St}
    {dt : Vellvm.Syntax.DynamicTypes.dtyp} {fc : FnFrame}
    {cv : SegV} {cl : SegL} {isp : List Inst} {c' : Call}
    (hc : c.code = .decl d) (hv : cv.s0 = sv) (hl : cl.s0 = sl) (hdt : cv.dt = dt)
    (hclf : cl.f = fc.fn) (hisp : isp.length = fc.pc)
    (hhead : Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c')) (hcal : c'.callee = .external d)
    (hbc : (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0))
    (hMR : MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl)
    (hrun : (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret l (.ok r, s')) :
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ GlueF4.VSteps4 (Equiv.Corr.lower p) F x x' ∧
      x'.callers = x.callers ∧ LogExt x.log x'.log ∧
      Equiv.Whole.StartLinkRoomUChain.RetF4DeclG (MidF4RL p ws m F genv o') o' μ' x' sv sl dt fc
        r s' := by
  obtain ⟨dc, hdc⟩ := Equiv.Whole.ArgvStrEq.decl_of_call_ok hc hrun
  obtain ⟨w, μ', x', cv', cl', rfl, hpw, hle, hVS, hcl, hlog, hv', hl', hdt', hf', hM'⟩ :=
    hA4 p m lm file f args o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc hdc
      (by obtain ⟨b, hb, -⟩ := declsBuiltin_of_hyp hH d dc hdc; exact ⟨b, hb, trivial⟩)
      hclf hisp hhead hcal hbc hMR hrun
  exact ⟨μ', x', hle, hVS, hcl, hlog, w, rfl, hpw, cv', cl', isp, c', hf'.trans hclf, hisp, hM',
    hv'.trans hv, hl'.trans hl, hdt'.trans hdt⟩

end Equiv.Whole.StartLinkRoomUDecl
