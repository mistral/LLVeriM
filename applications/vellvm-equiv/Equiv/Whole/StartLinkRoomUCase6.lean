import Equiv.Whole.StartLinkRoomUDecl

/-!
# Case 6: the step, generic in the chain's clauses

`ArgvStrChainEnv.chainStep6_of` (:718) and `ArgvStrChainPinDecl.retF6_of_callF6_decl_of_arms`
(:145) are stated over the skeleton's clauses as parameters, so that `ChainStep6_4` and
`RetF4OfCallDecl` are instances once the `StartLinkRoomUChain` skeleton fixes them:

* `Call μ x lk c s` — `CallF4` (pending call `c` at `s`, link `lk`);
* `Stk μ x lk st` — `StackF4` (the suspended frames below);
* `RetC μ x lk r s` — `RetF4` (a returned frame);
* `Ctx μ` — the chain context (`ChainCtx`).

`EnvAt` is the `ChainAt` env arm with `EnvL` (`EnvPending` + the `Fresh` conjunct) and
`ChainAt6G` is `ChainAt` restricted to the configurations case 6 reads and produces; the
skeleton's `ChainAt` is expected to agree with it there (`.call`, `.exec (.env _)`, `.ret`).

* `chainStep6_gen`: from the decl link of `Call` (`CallF6DeclLink`), the return hand-off
  (`RetOfCallDeclG`, `RetF6OfCallDecl`) and `Stk`'s bottom (`stackF6_env`), a case-6 step from a
  related configuration reaches a related one.
* `retOfCallDecl_of_arms`: the hand-off from the arms (`DeclResumeArm4`, through
  `retF4Decl_of_arms`), at a `Call` whose decl arm is the text over `MidF4RL`, a `RetC` whose decl
  arm is the `RetF4DeclG`, a stack move and a context move.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUCase6

open Equiv.Whole.ArgvStrEq (Link EnvPending envOf)
open Equiv.Whole (ReachL)
open Equiv.Whole.StartLinkRoomUEnv (EnvL Fresh)
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Equiv.Whole.StartLinkRoomUDecl (MidF4RL DeclResumeArm4)
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Generic

variable (m : Module) (o : Orc)
  (Call : MemMap → VPos → Link → CallTarget → St → Prop)
  (Stk : MemMap → VPos → Link → List CallFrame → Prop)
  (RetC : MemMap → VPos → Link → Ret → St → Prop)
  (Ctx : MemMap → Prop)

/-- **The env arm** (F6 `ChainAt`'s `.exec (.env e) st` clause, with `EnvL`): an acting frame of a
pending declaration call, or the bottom frame in exit processing. -/
def EnvAt (μ : MemMap) (x : VPos) (lk : Link) (e : EnvFrame) (st : List CallFrame) (s : St) : Prop :=
  (∃ c s0 l d sv sl dt fc, lk = .decl c s0 sv sl dt fc ∧ Call μ x lk c s0 ∧
      EnvL m o c s0 d l e s ∧ Stk μ x lk st) ∨
    (st = [] ∧ e.exit.isSome = true)

/-- **`ChainAt` at the configurations case 6 reads and produces** (F6 `ChainAt`'s `.call`, env and
`.ret` clauses; the `.exec (.fn _)` clause is not case 6's and is `False` here). -/
def ChainAt6G (μ : MemMap) (x : VPos) (lk : Link) : MCfg → Prop
  | (.exec (.fn _) _, _) => False
  | (.call c st, s) => Call μ x lk c s ∧ Stk μ x lk st
  | (.exec (.env e) st, s) => EnvAt m o Call Stk μ x lk e st s
  | (.ret r st, s) => (RetC μ x lk r s ∧ Stk μ x lk st) ∨ st = []

/-- **The return hand-off, generic** (F6 `RetF6OfCallDecl`'s body over the clauses). -/
def RetOfCallDeclG : Prop :=
  ∀ (μ : MemMap) (x : VPos) (c : CallTarget) (d : DeclId) (s0 s' : St) (l : List Event) (r : Ret)
    (st : List CallFrame) (sv : Vellvm.Semantics.InterpretationStack.FusedS) (sl : St)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (fc : FnFrame),
    Ctx μ → c.code = .decl d → Call μ x (.decl c s0 sv sl dt fc) c s0 →
    (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l (.ok r, s') →
    Stk μ x (.decl c s0 sv sl dt fc) st →
    ∃ (μ' : MemMap) (x' : VPos), Ctx μ' ∧ RetC μ' x' (.decl c s0 sv sl dt fc) r s' ∧
      Stk μ' x' (.decl c s0 sv sl dt fc) st

/-- **Case 6, generic** (F6 `chainStep6_of`): with `DeclsBuiltin`, no exit handler, `Call`'s decl
link (`hL`), the hand-off (`hR`) and `Stk`'s bottom (`hB`: an env frame on the stack is the
bottom, in exit processing), a step in case 6 from a related configuration reaches a related one
(at the same `μ`, `x`, link, or at the hand-off's). -/
theorem chainStep6_gen (hdb : Equiv.Corr.DeclsBuiltin m)
    (hL : ∀ μ x lk c s d, Call μ x lk c s → c.code = .decl d →
      ∃ sv sl dt fc, lk = .decl c s sv sl dt fc)
    (hR : RetOfCallDeclG m o Call Stk RetC Ctx)
    (hB : ∀ μ x lk e st, Stk μ x lk (.env e :: st) → st = [] ∧ e.exit.isSome = true)
    {y y' : MCfg} {l' : List Event} (hs : y.2.atexit.handlers = [])
    (hK : Equiv.Whole.ArgvStrEq.ChainCase6 y)
    {μ : MemMap} {x : VPos} {lk : Link} (hctx : Ctx μ)
    (hat : ChainAt6G m o Call Stk RetC μ x lk y)
    (hst : machineT {} m o y = .ret l' (.inl y')) :
    ∃ (μ' : MemMap) (x' : VPos) (lk' : Link), Ctx μ' ∧ ChainAt6G m o Call Stk RetC μ' x' lk' y' := by
  obtain ⟨yc, ys⟩ := y
  obtain ⟨yc', ys'⟩ := y'
  simp only at hs hK
  rcases hK with ⟨c, st, d, rfl, hc⟩ | ⟨e, st, rfl⟩ | ⟨r, e, st, rfl⟩
  · -- the pending call of a declaration
    obtain ⟨h1, h2⟩ := hat
    obtain ⟨sv, sl, dt, fc, rfl⟩ := hL μ x lk c ys d h1 hc
    obtain ⟨dc, hd, -, hx', hE⟩ := StartLinkRoomUEnv.init_env4 (st := st) hc hst
    cases hx'
    exact ⟨μ, x, _, hctx, .inl ⟨c, ys, [], d, sv, sl, dt, fc, rfl, h1, hE, h2⟩⟩
  · rcases hat with ⟨c, s0, l, d, sv, sl, dt, fc, rfl, hcall, hE, hst6⟩ | ⟨rfl, hex⟩
    · -- an acting environment frame
      rcases StartLinkRoomUEnv.acting_env4 hdb hs hE hst with ⟨e', h1, hE'⟩ | ⟨r, h1, hrun⟩
      · simp only at h1 hE'; subst h1
        exact ⟨μ, x, _, hctx, .inl ⟨c, s0, l ++ l', d, sv, sl, dt, fc, rfl, hcall, hE', hst6⟩⟩
      · simp only at h1 hrun; subst h1
        obtain ⟨μ', x', hctx', hret, hst'⟩ :=
          hR μ x c d s0 ys' (l ++ l') r st sv sl dt fc hctx hE.1 hcall hrun hst6
        exact ⟨μ', x', _, hctx', .inl ⟨hret, hst'⟩⟩
    · -- exit processing
      obtain ⟨-, -, r, hr⟩ := StartLinkRoomUEnv.exit_env4 hex hs hst
      simp only at hr; subst hr
      exact ⟨μ, x, lk, hctx, .inr rfl⟩
  · -- a return into an environment frame
    rcases hat with ⟨-, hst6⟩ | hnil
    · obtain ⟨rfl, hex⟩ := hB μ x lk e st hst6
      rcases StartLinkRoomUEnv.resume_env4 hex hst with ⟨e', h1, he'⟩ | ⟨r', h1⟩
      · simp only at h1; subst h1
        exact ⟨μ, x, lk, hctx, .inr ⟨rfl, he'⟩⟩
      · simp only at h1; subst h1
        exact ⟨μ, x, lk, hctx, .inr rfl⟩
    · cases hnil

end Generic

/-! ## The hand-off from the arms -/

/-- **`CallF4`'s decl arm** (F6 `CallF6`'s `.decl` clause over `MidF4RL`; stand-in for the
skeleton's `callF4_decl_iff` right-hand side). -/
def CallF4DeclG (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (lk : Link) (c : CallTarget) (s : St)
    (d : DeclId) : Prop :=
  ∃ (sv : Vellvm.Semantics.InterpretationStack.FusedS) (sl : St)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (fc : FnFrame), lk = .decl c s sv sl dt fc ∧
    ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c' : Call),
      cv.s0 = sv ∧ cl.s0 = sl ∧ cv.dt = dt ∧ cl.f = fc.fn ∧ isp.length = fc.pc ∧
      Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
      (haveI : Who := Who.main; (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
        .ret [] (.ok (.inl c), s) ∧
      MidF4RL p ws m F genv o fc.blk isp fc.env s μ x cv cl

/-- **`RetOfCallDeclG` from the arms** (`retF6_of_callF6_decl_of_arms`): at the chain's oracle
`o'`, for clauses `Call`/`RetC`/`Stk`/`Ctx` whose decl arms are `CallF4DeclG` (`hCall`) and
`RetF4DeclG` over `MidF4RL` (`hRet`), whose stack moves along `μ ≤ μ'`, `VSteps4`, the
same callers and a log extension (`hMove`, `stackMove`), and whose context moves along a
resumed `MidF4RL` (`hCtx`; `ChainCtx`: `μ'.ι` injective and the `argv` blocks kept), the arms
give the hand-off. -/
theorem retOfCallDecl_of_arms (hA4 : DeclResumeArm4 fun _ => True)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o o' : Orc} (hH : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    (hL : LibOk m file o') {ws : List FnWit} {F : FTab} {genv : rmap dvalue}
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (Call : MemMap → VPos → Link → CallTarget → St → Prop)
    (Stk : MemMap → VPos → Link → List CallFrame → Prop)
    (RetC : MemMap → VPos → Link → Ret → St → Prop)
    (Ctx : MemMap → Prop)
    (hCall : ∀ μ x lk c s d, c.code = .decl d → Call μ x lk c s →
      CallF4DeclG p ws m F genv o' μ x lk c s d)
    (hRet : ∀ μ x c s0 sv sl dt fc r s,
      Equiv.Whole.StartLinkRoomUChain.RetF4DeclG (MidF4RL p ws m F genv o') o' μ x sv sl dt fc r s →
      RetC μ x (.decl c s0 sv sl dt fc) r s)
    (hMove : ∀ μ μ' x x' lk st, Stk μ x lk st → μ.Le μ' →
      GlueF4.VSteps4 (Equiv.Corr.lower p) F x x' → x'.callers = x.callers → LogExt x.log x'.log →
      Stk μ' x' lk st)
    (hCtx : ∀ μ μ' lb isp ρ s x' cv cl, Ctx μ → μ.Le μ' →
      MidF4RL p ws m F genv o' lb isp ρ s μ' x' cv cl → Ctx μ') :
    RetOfCallDeclG m o' Call Stk RetC Ctx := by
  intro μ x c d s0 s' l r st sv sl dt fc hctx hc hcall hrun hst
  obtain ⟨sv', sl', dt', fc', hlk, cv, cl, isp, c', hv, hl, hdt, hclf, hisp, hhead, hcal, hbc, hMR⟩ :=
    hCall μ x _ c s0 d hc hcall
  cases hlk
  obtain ⟨μ', x', hle, hVS, hcl, hlog, hR⟩ :=
    StartLinkRoomUDecl.retF4Decl_of_arms hA4 hH hA hL hCW hc hv hl hdt hclf hisp hhead hcal hbc hMR
      hrun
  obtain ⟨w, -, -, cv', cl', isp', c'', -, -, hM', -, -, -⟩ := id hR
  exact ⟨μ', x', hCtx μ μ' _ _ _ _ x' cv' cl' hctx hle hM', hRet μ' x' c s0 sv sl dt fc r s' hR,
    hMove μ μ' x x' _ st hst hle hVS hcl hlog⟩

end Equiv.Whole.StartLinkRoomUCase6
