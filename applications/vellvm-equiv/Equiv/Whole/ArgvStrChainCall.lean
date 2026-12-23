import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.ArgvStrChain
import Equiv.Whole.GlueF6ArgsW
import Equiv.Sim.CallF4
import Equiv.Whole.CallDefWildF6
import Equiv.Whole.CallDef6ResumeWProof

/-!
# argc-drop C, case 4: a call of a defined function

The chain invariant `ChainF6` (`ArgvStrChain`) relates each ReachL function frame
to an F6 block position (`ArgvStrAccInst.MidBlockF6At` / `AtBlockF6At`). Case 4 is the step of a
`call` instruction whose callee is a defined function: the caller's frame is suspended
(`.call tgt (.fn fr' :: st)`), and the next machine step enters the callee at block 0.

## 1. The L bridge

* `machineT_call_def`: at `b.insts[fr.pc]? = some (.call c)` with a non-`tail` call of a defined
  function (`CallF4.CallF4`), one machine step pushes the suspended caller and leaves the call
  pending, at the same state.
* `machineT_call_def_tail`: the `tail` variant (the caller's stack hidden, `hideFrame`).
* `machineT_init_fn`: the pending call of a defined function enters it, at `enterSt`, with the
  arguments as the entry environment (`GlueF6ArgsW.enterFn_run_rP6`, under StepF6G clause 4's
  entry premises).

## 2. The call clause, F6

* `CallF6At`: `GlueF6Step.StepF6G`'s alternative 4 at `StepF6`'s instantiation
  (`stepF6_of_callF6At`).
* `CallF6AtG`: the same, at a given callee `g`/`fng`, arguments `vs`/`tys` and L state `s1`, with
  the callee's entry related by `Re` and the resume by `Rr` (which also sees L's return value and
  state); `callF6At_of_G` forgets the split.
* `CallResumeF6`: `CallF6AtG`'s resume closure (`call_sim`) as a standalone predicate, the candidate
  body of `ChainF6`'s suspended caller; `CallResumeF6.mono` transports it along `μ1 ≤ μ1'` (case 5's
  requirement), and `callF6AtG_split` separates it from the entry data.

## 3. The callee's entry

* `R_F6_callee_entry6W_at`: `CallDefWildF6.R_F6_callee_entry6W` with the entry pinned at block 0,
  registers `vs.toArray` and state `enterSt {} g (fng.attrs.meet {}) s1`.

## 4. The producer

* `AtF6R.r_F6R`, `MidF6R.r_F6R`: `ArgvStrChain`'s pinned block entry / mid-block positions are
  `GlueF6Step.R_F6R … true`.
* `callF6At_of_mid`: at a `MidBlockF6At … lb isp ρ s` whose head is a direct call of a defined
  function, the L instruction at `isp.length` is a `.call c` with `CallF4` (no `musttail`; a `tail`
  call at an empty top frame), and `CallF6AtG` holds with `Re := AtF6R … 0 vs.toArray (enterSt …)`
  and `Rr := MidF6R … lb (isp ++ [.call c]) (ρ.push w) s2`. Its proof is
  `CallDefWildF6.callDef6W_ofRq` at the pinned witnesses.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Sim.CallF4 (CallF4)
open Equiv.Sim.CallF3 (beginCall3)
open Equiv.Whole.GlueF6ArgsW (ArgsOKrP6 enterFn_run_rP6)

section L
variable [Who]

-- `callSusp` is in ArgvStrChainClauses.


/-- **`fnStep` at a direct, non-`tail` call of a defined function** (F4's `CallF4`): the call target
and the suspended caller, with no event and the state unchanged. -/
theorem fnStep_call_def {o : Orc} {m : Module} {fr : FnFrame} {caller : Func} {b : Block}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {s : St}
    (hf : m.funcs[fr.fn]? = some caller) (hb : caller.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (hC : CallF4 (o := o) m fr.env c g fn ws s)
    (htl : c.tail ≠ .tail) (hmt : c.tail ≠ .musttail) :
    (fnStep {} m fr : M StepRes).run o s =
      .ret [] (.ok (.inr (.inr (⟨.fn g, ws, c.args.map (·.ty), {}⟩,
        .fn (callSusp {} fr c ws false)))), s) := by
  have hev := CallF4.hev hC
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hmt hev
  subst hce hattrs hra hmd hcc
  have hdir := Equiv.Sim.Call.directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hbc := beginCall3 (cfg := {}) (o := o) (caller := caller) (ρ := fr.env) (tk := tk) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (tk == .tail || tk == .musttail) = false := by
    cases tk <;> simp_all
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rw [run_bind_ret hbc]
  simp only [htlb, Bool.false_eq_true, ↓reduceIte]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind, Equiv.Sim.Call.calleeLate_nil hg hfp hfr]
  rfl

/-- **`fnStep` at a direct `tail` call of a defined function**: as `fnStep_call_def`, with the
caller's stack hidden (`hideFrame … true`) for the callee's run. -/
theorem fnStep_call_def_tail {o : Orc} {m : Module} {fr : FnFrame} {caller : Func} {b : Block}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {s : St}
    (hf : m.funcs[fr.fn]? = some caller) (hb : caller.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (hC : CallF4 (o := o) m fr.env c g fn ws s)
    (htl : c.tail = .tail) (hcb : caller.paramAttrs.all (·.byval.isNone) = true) :
    (fnStep {} m fr : M StepRes).run o s =
      .ret [] (.ok (.inr (.inr (⟨.fn g, ws, c.args.map (·.ty), {}⟩,
        .fn (callSusp {} fr c ws true)))), s.setMem (s.hideMem true)) := by
  have hev := CallF4.hev hC
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hev
  subst hce hattrs hra hmd hcc htl
  have hdir := Equiv.Sim.Call.directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hbc := beginCall3 (cfg := {}) (o := o) (caller := caller) (ρ := fr.env) (tk := .tail)
    (cc := none) hdir hat hpa hlen.symm hev
  have htlb : (TailKind.tail == .tail || TailKind.tail == .musttail) = true := rfl
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rw [run_bind_ret hbc]
  simp only [htlb, ↓reduceIte]
  rw [run_bind_ret (Equiv.Sim.L.run_hideFrame hcb s)]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind, Equiv.Sim.Call.calleeLate_nil hg hfp hfr]
  rfl

end L

/-- **One machine step at a direct, non-`tail` call of a defined function**: the caller is
suspended on the stack and the call is pending, at the same state. -/
theorem machineT_call_def {m : Module} {o : Orc} {fr : FnFrame} {caller : Func} {b : Block}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {st : List CallFrame} {s : St}
    (hf : m.funcs[fr.fn]? = some caller) (hb : caller.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c))
    (hC : haveI : Who := Who.main; CallF4 (o := o) m fr.env c g fn ws s)
    (htl : c.tail ≠ .tail) (hmt : c.tail ≠ .musttail) :
    machineT {} m o (.exec (.fn fr) st, s) =
      .ret [] (.inl (.call ⟨.fn g, ws, c.args.map (·.ty), {}⟩
        (.fn (callSusp {} fr c ws false) :: st), s)) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  rw [fnStep_call_def hf hb hi hC htl hmt]
  rfl

/-- **One machine step at a direct `tail` call of a defined function** (the caller's stack
hidden). -/
theorem machineT_call_def_tail {m : Module} {o : Orc} {fr : FnFrame} {caller : Func} {b : Block}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {st : List CallFrame} {s : St}
    (hf : m.funcs[fr.fn]? = some caller) (hb : caller.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c))
    (hC : haveI : Who := Who.main; CallF4 (o := o) m fr.env c g fn ws s)
    (htl : c.tail = .tail) (hcb : caller.paramAttrs.all (·.byval.isNone) = true) :
    machineT {} m o (.exec (.fn fr) st, s) =
      .ret [] (.inl (.call ⟨.fn g, ws, c.args.map (·.ty), {}⟩
        (.fn (callSusp {} fr c ws true) :: st), s.setMem (s.hideMem true))) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  rw [fnStep_call_def_tail hf hb hi hC htl hcb]
  rfl

/-- **The machine step into a defined callee** (StepF6G clause 4's entry premises): the pending
call enters the callee's block 0 with its arguments as the environment, at `enterSt`. -/
theorem machineT_init_fn {m : Module} {o : Orc} {g : FnId} {fng : Func} {vs : List Val}
    {tys : List Ty} {st : List CallFrame} {s1 : St} {wild : Bool}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false)
    (hA : ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild) (hnr : NorecOK m g s1) :
    machineT {} m o (.call ⟨.fn g, vs, tys, {}⟩ st, s1) =
      .ret [] (.inl (.exec (.fn (runFr g 0 0 vs.toArray)) st,
        (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1))) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_call, SemM.run_map]
  change route <$> (fun p => (Except.map (fun fr => (.inl (.exec fr st) : MState _ _ _ ⊕ _)) p.fst,
    p.snd)) <$> (init {} m ⟨.fn g, vs, tys, {}⟩ : M CallFrame).run o s1 = _
  rw [init_eq, run_bind_ret (enterFn_run_rP6 hg hok hrn hA hnr)]
  rfl

/-! ## 2. The call clause, F6 -/

section V
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter LogMatch StackKept FixedKept StackLogged AlignInv)
open Equiv.Whole.RunHypF3 (VPos RunsTo)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (MemF6 CalleeKeep6 CalleeKeep6Os AddrAgreeNoArgv)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The call clause, F6** (`GlueF6Step.StepF6G`'s alternative 4, a call of a defined function, at
`StepF6`'s instantiation: `MemI := MemF6 … wild Ad`, `Ss := VSteps6 q F`, `S1 := VStep6 q F`,
`κ := GlueF4.declFix m`, `keepG := CalleeKeep6Os`, `logK := RetK6 … wild Rq`,
`wOk := RetValOk6V · · wild`, `argsOk := ArgsOKrP6 · · wild`). `R` is the relation the callee's
entry and the resumed caller are related at. `stepF6_of_callF6At` checks it is that alternative
verbatim. -/
def CallF6At (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) (wild : Bool) (Rq : VPos → List Req6)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
      (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) ∧
    lookup_defn fv F = some (denote_function dfg) ∧
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
    cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
    (dc_param_attrs (df_prototype dfg)).1 = [] ∧
    (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
    (df_args dfg).length = args.length ∧
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
    -- LLVM2Lean: pointer arguments enter through `entryOKr`, unrooted
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧
    rootsNeeded {} fng {} vs = false ∧ GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    -- the callee's entries are related at `μ1`, at the position after the `call` step
    ∃ (x1 : VPos), VSteps6 q F x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
    (∃ n, R μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (Equiv.Whole.GlueF4.declFix m X) }) ∧
    -- `call_sim`: every related return, at any `μ' ≥ μ1`, from a returning position `y` of the
    -- callee, resumes to a related pair at a position `x2` after the `ret` step from `y`, back at
    -- `x`'s callers. The lock supplies `x2`: only it knows the caller at the head of `y.callers`
    -- and the rest of its `call` instruction (`VStep.ret`'s `RunsTo F (c.kV (.inr v)) …`).
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → Equiv.Bridge.ValRel μ'.ι dt' v w → GlueF6Step.RetValOk6V v w wild →
      VSteps6 q F x1 y → y.callers = x1.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF6 μ' (memAfter st1 st2 fm) s2.mem wild Ad →
      StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → CalleeKeep6Os s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → GlueF6Step.RetK6 q F o μ' y s2 wild (Rq := Rq) →
      ∃ x2 : VPos, VStep6 q F y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })

/-- **The call clause with the callee and the L-side relations split** (`CallF6At`'s body at given
callee `g`/`fng`, arguments `vs`/`tys` and L state `s1`). The callee's entry is related by `Re` and the
resumed caller by `Rr`, which also sees LLVM2Lean's return value `w` and state `s2`: the chain pins the
entry at block 0 (`machineT_init_fn`'s state) and the resume at the caller's `isp ++ [.call c]`,
`ρ.push w`, `s2` (case 5's `fnResume`). `callF6At_of_G` forgets the split. -/
def CallF6AtG (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (Re : MemMap → VPos → SegV → SegL → Prop)
    (Rr : MemMap → VPos → SegV → SegL → Val → St → Prop) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) (wild : Bool) (Rq : VPos → List Req6)
    (Ad : PtrMap → Mem → Prop) (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) :
    Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) ∧
    lookup_defn fv F = some (denote_function dfg) ∧
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
    cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
    (dc_param_attrs (df_prototype dfg)).1 = [] ∧
    (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
    (df_args dfg).length = args.length ∧
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
    -- LLVM2Lean: pointer arguments enter through `entryOKr`, unrooted
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧
    rootsNeeded {} fng {} vs = false ∧ GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    -- the callee's entries are related at `μ1`, at the position after the `call` step
    ∃ (x1 : VPos), VSteps6 q F x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
    (∃ n, Re μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (Equiv.Whole.GlueF4.declFix m X) }) ∧
    -- `call_sim`: every related return, at any `μ' ≥ μ1`, from a returning position `y` of the
    -- callee, resumes to a related pair at a position `x2` after the `ret` step from `y`, back at
    -- `x`'s callers. The lock supplies `x2`: only it knows the caller at the head of `y.callers`
    -- and the rest of its `call` instruction (`VStep.ret`'s `RunsTo F (c.kV (.inr v)) …`).
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → Equiv.Bridge.ValRel μ'.ι dt' v w → GlueF6Step.RetValOk6V v w wild →
      VSteps6 q F x1 y → y.callers = x1.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF6 μ' (memAfter st1 st2 fm) s2.mem wild Ad →
      StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → CalleeKeep6Os s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → GlueF6Step.RetK6 q F o μ' y s2 wild (Rq := Rq) →
      ∃ x2 : VPos, VStep6 q F y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, Rr μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n } w s2)

/-- `CallF6At` is `StepF6`'s fourth alternative (definitionally). -/
theorem stepF6_of_callF6At {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos}
    {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (h : CallF6At q F m o R μ x cv cl wild Rq Ad) :
    GlueF6Step.StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  .inl (.inr (.inr (.inr (.inl h))))

/-- **`CallF6AtG` gives `CallF6At`** at any `R` containing the entry relation `Re` and the resume
relation `Rr` (with its return value and state forgotten). -/
theorem callF6At_of_G {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {Re : MemMap → VPos → SegV → SegL → Prop}
    {Rr : MemMap → VPos → SegV → SegL → Val → St → Prop} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6}
    {Ad : PtrMap → Mem → Prop} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    (h : CallF6AtG q F m o Re Rr μ x cv cl wild Rq Ad g fng vs tys s1)
    (hRe : ∀ μ x cv cl, Re μ x cv cl → R μ x cv cl)
    (hRr : ∀ μ x cv cl w s, Rr μ x cv cl w s → R μ x cv cl) :
    CallF6At q F m o R μ x cv cl wild Rq Ad := by
  obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, x1, h17, h18, h19, ⟨n, hn⟩, h20⟩ := h
  refine ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, x1, h17, h18, h19, ⟨n, hRe _ _ _ _ hn⟩, ?_⟩
  intro μ' v w st2 fm s2 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
  obtain ⟨x2, b1, b2, b3, n', hn', hr⟩ :=
    h20 μ' v w st2 fm s2 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
  exact ⟨x2, b1, b2, b3, n', hn', hRr _ _ _ _ _ _ hr⟩

-- `CallResumeF6` and `CallResumeF6.mono` are in ArgvStrChainClauses.

/-- **`CallF6AtG`'s split** for the push (case 4) and the pop (case 5): the entry data and the callee's
entry related by `Re` at `μ1 ≥ μ`, together with the resume closure `CallResumeF6` at `μ1`. -/
theorem callF6AtG_split {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {Re : MemMap → VPos → SegV → SegL → Prop}
    {Rr : MemMap → VPos → SegV → SegL → Val → St → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6}
    {Ad : PtrMap → Mem → Prop} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    (h : CallF6AtG q F m o Re Rr μ x cv cl wild Rq Ad g fng vs tys s1) :
    ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St))
      (x1 : VPos),
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧ μ.Le μ1 ∧
      VSteps6 q F x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
      Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
      (∃ n, Re μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (Equiv.Whole.GlueF4.declFix m X) }) ∧
      CallResumeF6 q F o Rr μ1 x x1 cv cl wild Rq Ad dt' kV st1 s1 kL := by
  obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, μ1, kL, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16,
    h17, x1, h18, h19, h20, he, h21⟩ := h
  exact ⟨dt', cc, fv, args, kV, st1, dfg, b0, μ1, kL, x1, h16, h17, h18, h19, h20, he, h21⟩

end V

section Entry

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock)
open Equiv.Ops (MemInv MemF3 PtrBytesOk FragsIn)
open Equiv.Ops.LiveBound (SizeBound)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG ArgsLiveF4 ArgvOnly4 HeapLogged)
open Equiv.Whole.RelF6
open Equiv.Whole.F6 (OracleFrom6 VStep6 Rq6)

open Equiv.Whole.RelF6EntryProof (memF6_setUsed lockF6_callSt liveAid_callSt stackOwned_pushFrame
  vFrameCover_callSt)
open Equiv.Whole.CallArgsF6 (ArgsLiveF6)

open Equiv.Whole.CallRetWildF6 (ArgsLiveW)
open Equiv.Whole.CallDefWildF6 (memF6_setUsedW lockF6_callStW)
open Equiv.Whole.RelF6 (InvF6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The callee's entry at explicit witnesses** (`CallDefWildF6.R_F6_callee_entry6W` with its
`R_F6`'s `AtBlockF6` disjunct opened): the callee `g` is at block `0`, with the arguments `vs` as its
registers and LLVM2Lean's state at `enterSt {} g (fng.attrs.meet {}) s1`, which is the state
`machineT_init_fn` steps to. Its premises are `R_F6_callee_entry6W`'s without `GlobalsInv`,
`GlobalsLogInv` and `LibTable` (only `R_F6`'s outer conjuncts read them); the proof is
`R_F6_callee_entry6W`'s. -/
theorem R_F6_callee_entry6W_at {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [AdCarry Ad E New] (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (hWP : ∀ (j : Nat) (a : dtyp × dvalue) (w : Val), args[j]? = some a → vs[j]? = some w →
      WildPairsF6.WildPairV a.2 w)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF6 μ st1.1 s1.mem true Ad)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveW true μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem) (hUO : UnnamedOk6 q μ st1 s1.mem)
    (hAc : ActsF6 m s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hMP : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s1.mem true)
    {Rq : VPos → List Equiv.Whole.F6.Req6}
    (hO : OracleFrom6 (VStep6 q F) Rq o x (FVM.HasTicks.tick s1 .int)) :
    ∃ (n : Nat) (w : FnWit), ws[g]? = some w ∧
      HeadF1 q ws m F genv w dfg (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) ∧
      SegAt F (entryV dfg b0 dt args st1) x ∧
      AtBlockF6At q μ m o genv w dfg (Equiv.Corr.deadF4 q dfg) (entryV dfg b0 dt args st1)
        (GlueF4.entryL4 m o g fng vs s1 n) (OracleFrom6 (VStep6 q F) Rq o x)
        (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf dfg) x (GlueF4.entryL4 m o g fng vs s1 n) ρ mem true)
        (some x) true 0 vs.toArray (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1) Ad := by
  -- F3's entry at the empty-argument liveness, then `InvF4` at the arguments' F4 liveness: the
  -- invariant is the only part of `R_F3_callee_entry`'s conclusion that reads `ArgsLive`/`ArgvOnly`.
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry μ.ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hmeta : ∀ bk, (enterSt {} g (fng.attrs.meet {}) s1).mem.meta? bk = s1.mem.meta? bk := by
    intro bk; simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, w, hw, ⟨hg, hd, hw, hR, rfl, hty, hT⟩,
    ⟨by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩, ?_⟩
  · intro T O r hr k
    rw [hx, hxs]
    simp only [entryV, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  have hp := hMF.inv.push
  refine ⟨b, vb, sc0, [],
    hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    RelF4.globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF6_enter {} g hg hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_, ?_⟩
  · -- `EnvRel6 true` at the entry: `EnvRel` from `R_callee_entry`, and the pairing clause at the
    -- arguments' slots, by `WildPairsF6.wildPairs6_callee_entry` (each slot holds its argument,
    -- `RelEntry.lookup_argFrame`); `hWP` is its `ArgsWild` premise, unfolded.
    have hWP6 : WildPairsF6.WildPairs6 sc0 (locals (callSt st1 dfg args)) vs.toArray := by
      obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
      rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
      rw [hsc] at hsc'
      have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
      subst e0
      exact WildPairsF6.wildPairs6_callee_entry st1 dfg (Equiv.Whole.Scope.ssa hR).1
        (by have := hA.1; have := hA.2.1; have := hR.len; omega) hWP
    have hE6 : WildPairsF6.EnvRel6 true μ.ι sc0 (fng.inCtx 0 ++ b.params.toArray)
        (locals (callSt st1 dfg args)) vs.toArray := ⟨hE, hWP6⟩
    exact WildPairsF6.EnvRel6.mask _ (by simpa [addAll, GlueF4.entryL4, entryL, entryV] using hE6)
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hg).1
      · exact ha x hx
    · obtain ⟨_, _, _, _, _, hfa⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hfa
      simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true'] at hAF ⊢
      refine ⟨hAF.1, ?_, ?_⟩
      · simp [enterSt, hfa, hAF.2.1]
        rfl
      · -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
        -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); the entered activation's `errnomem` is the
        -- default `readwrite` (`FnAttrs.act`, `Sem/Frame.lean:233`) and `enterSt` keeps `addrs`
        simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hAF ⊢
        simp [enterSt, hfa]
        exact hAF.2.2.imp_right fun h => ⟨rfl, h⟩
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · exact memF6_setUsedW _ _
      { inv := ⟨Equiv.Bridge.MemRel.of_memory_stack (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
          hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
          ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
          hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩
        sb := SizeBound.push hMF.sb
        nc := Equiv.Ops.LiveBound.NoCopy.push hMF.nc
        lock := lockF6_callStW hMF.lock
        vab := ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩
        padG := fun b o hp => by simpa [Mem.pushFrame, Mem.meta?] using hMF.padG b o hp
        addr := AdCarry.pushFrame hMF.addr
        live := fun aid b base hb => by
          simpa [entryV, Mem.pushFrame, Mem.meta?] using liveAid_callSt (dfg := dfg) (args := args) (hMF.live aid b base hb)
        owned := stackOwned_pushFrame hMF.owned
        vcover := vFrameCover_callSt hMF.vcover
        place := hMF.place.of_fixed fun b k' hk' =>
          ⟨k', by simpa [Mem.pushFrame, Mem.meta?] using hk', rfl, id⟩
        glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_pushFrame hMF.glue.1,
          hMF.glue.2.fixedKept hMF.inv.rel.mapped fun b k hk =>
            ⟨k, by simpa [Mem.pushFrame, Mem.meta?] using hk, rfl⟩⟩
        heap := hMF.heap.pushFrame
        stackSz := hMF.stackSz.pushFrame }
  · obtain ⟨h0, -, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact RelF3.lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, trivial, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _,
      calleeKeep6_enterSt, fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases (h1 a ha' aid ha).2 with ⟨b, r, k, hb, hk, hgk⟩ | ⟨b, r, k, fam, hb, hk, hh, hpd⟩ |
          ⟨le, b, k, h1, h2, h3, h5, h6, h7, h8⟩
      · exact Or.inl ⟨b, r, k, hb, by rw [hmeta]; exact hk, hgk⟩
      · exact Or.inr (Or.inl ⟨b, r, k, fam, hb, by rw [hmeta]; exact hk, hh, hpd⟩)
      · exact Or.inr (Or.inr ⟨le, b, k, h1, h2, by rw [hmeta]; exact h3, h5, h6, h7, h8⟩)
    · exact hLM
    · intro aid b base k hb hk hs
      exact hSL aid b base k hb (by rw [hmeta] at hk; exact hk) hs
    · intro aid b base k fam hb hk hs
      exact hHL aid b base k fam hb (by rw [hmeta] at hk; exact hk) hs
    · intro i v hv hex aid ha hGC
      obtain ⟨b, r, k, hb, hk, hgk⟩ := hGC
      obtain ⟨b', r', k', hb', hk', hl, hh, hpd⟩ :=
        hAO i v hv hex aid ha ⟨b, r, k, hb, by rw [hmeta] at hk; exact hk, hgk⟩
      exact ⟨b', r', k', hb', by rw [hmeta]; exact hk', hl, hh, hpd⟩
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by rw [hmeta]; exact hk, hs⟩
    · refine ⟨fun aid b base k hb hk hs => hAI.1 aid b base k hb ?_ hs, hAI.2⟩
      rw [hmeta] at hk; exact hk
    · exact hMP.of_meta hmeta
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩
    · rw [hx, hid]; rfl
    · rw [hxs]; rfl
  · -- No root has a slot at the entry scope (the arguments, `RelInit.entry_block`).
    obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
    rw [hsc] at hsc'
    have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
    subst e0
    exact RelF4.rootsF4_entry hR
  · exact GlueF4.constGlobals_of_meta hCG hmeta
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨⟩
      exact RelF6Unnamed.UnnamedOk6.of_meta (RelF6Unnamed.UnnamedOk6.of_genv hUO (by rw [hxs]; rfl)) hmeta
    · simpa [enterSt, StG.setMem, StG.setActive, StG.setActs, FVM.HasTicks.tick] using hO

end Entry

/-! ## 4. The producer: `CallF6AtG` from a block position at a defined call -/

section Producer
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.CallF3 (PlainVS PtrShape)
open Equiv.Sim.InstrF4Mem (EvalsTo AddrCase4 LivePtrB GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.CallF4 (CallF4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.Call
open Equiv.Sim.CallF5 (ArgSrc5 checkAttrs_empty_tyD5)
open Equiv.Sim.CallF6 (BlocksMapped ptr_const6)
open Equiv.Whole.CallRetWildF6 (PtrShapeW ArgSim6W ArgsSim6W CallSim6W)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 StepF6Lib R_F6R)
open Equiv.Whole.CallRetWildF6 (CallDef6ResumeW)
open Equiv.Whole.CallDefF6 (noLibHead_call_def6 def_not_decl6)
open Equiv.Whole.CallDefWildF6
open Equiv.Whole.GlueF6ArgsW (ArgsOKrP6)

/-- `AtF6R` is `R_F6R … true` at the pinned witnesses. -/
theorem AtF6R.r_F6R {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {lb : Label} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : AtF6R p ws m F genv o Rq Ad lb ρ s μ x cv cl) : R_F6R p ws m F genv o μ x cv cl true Rq Ad := by
  obtain ⟨hS, d, w, hH, hG, hGL, hL, hA, hos, hR⟩ := h
  exact ⟨⟨hS, d, w, hH, hG, hGL, hL, .inl ⟨lb, ρ, s, hA, hos⟩⟩, hR⟩

/-- `MidF6R` is `R_F6R … true` at the pinned witnesses. -/
theorem MidF6R.r_F6R {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : MidF6R p ws m F genv o Rq Ad lb isp ρ s μ x cv cl) :
    R_F6R p ws m F genv o μ x cv cl true Rq Ad := by
  obtain ⟨hS, d, w, hH, hG, hGL, hL, hM, hos, hR⟩ := h
  exact ⟨⟨hS, d, w, hH, hG, hGL, hL, .inr ⟨lb, isp, ρ, s, hM, hos⟩⟩, hR⟩

/-- **Case 4's V-side producer** (`CallDefWildF6.callDef6W_ofRq`'s proof at pinned witnesses): at a
block position `MidBlockF6At … lb isp ρ s` (Mid6's instantiation at `wild := true`) whose next
instruction is a direct call of a defined function `f`, LLVM2Lean's instruction at `isp.length` is a
`.call c` meeting `CallF4` (so `machineT_call_def`/`_tail` apply), and Vellvm's call clause holds with
the callee entered at block `0`, registers `vs.toArray` and state `enterSt {} g (fng.attrs.meet {}) s`
(`machineT_init_fn`'s target, `AtF6R`), and every resume at the caller's `isp ++ [.call c]`,
registers `ρ.push w` and LLVM2Lean's state `s2` after the return (`MidF6R`). The resume part is
`CallDef6ResumeWProof.callDef6ResumeW_true`, so no premise stands for it. -/
theorem callF6At_of_mid (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true lb isp ρ s Ad)
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p)) (hos : s.os.started = false) :
    ∃ (c : LLVM2Lean.IR.Call) (g : FnId) (fng : Func) (vs : List Val),
      (∃ b : Block, cl.fn.blocks[lb]? = some b ∧ b.insts[isp.length]? = some (.call c)) ∧
      (haveI : Who := Who.main; CallF4 (o := o) m ρ c g fng vs s) ∧ c.tail ≠ .musttail ∧
      (c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem) ∧
      (c.tail = .tail → Equiv.Corr.hasAllocaL cl.fn = false) ∧
      cl.fn.paramAttrs.all (·.byval.isNone) = true ∧
      CallF6AtG (Equiv.Corr.lower p) F m o
        (fun μ1 x1 cv1 cl1 => AtF6R p ws m F genv o Rq Ad 0 vs.toArray
          (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ1 x1 cv1 cl1)
        (fun μ' x2 cv2 cl2 w2 s2 => MidF6R p ws m F genv o Rq Ad lb (isp ++ [.call c]) (ρ.push w2) s2
          μ' x2 cv2 cl2)
        μ x cv cl true Rq Ad g fng vs (c.args.map (·.ty)) s := by
  open Equiv.Whole.RelF4 Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1 in
  open Equiv.Bridge (TyRel) in
  open Equiv.Whole.GlueF3 (PadG) in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hRf, hbm, hty, hT⟩ := hH'
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG, hUO, hTr⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_inF6`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m
      (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
  have hxa : ∀ pa ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) pa.1.2 := by
    intro pa hpa y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv
      (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 pa hpa)
  have hpo : ∀ pa ∈ args, Equiv.Corr.opdPtrOkD pa.1 = true := by
    intro pa hpa
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pa, hpa, rfl⟩
  -- the arguments are F5's typed atoms (`callOkD5`)
  have hatom : ∀ pa ∈ args, Equiv.Corr.tyD5 pa.1.1 = true ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) pa.1.2 = true := by
    intro pa hpa
    have h := List.all_eq_true.1 (Equiv.Whole.InF5Facts.callOkD5_parts hcall).argsOk pa hpa
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
    exact h.1
  have hgo : ∀ pa ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m pa.1.2 := by
    intro pa hpa
    have h := (hatom pa hpa).2
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    cases e0
    case EXP_Ident i =>
      cases i
      case ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h)
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  -- no parameter or return attributes on LLVM2Lean's side (`hA_of_inF6` through `FuncRel`)
  have hMa : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
    intro g fn hg
    obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
    obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d' (List.mem_of_getElem? hd')
    refine ⟨?_, hR'.retAttrs_empty hpa0⟩
    have h := hR'.paramAttrs_empty hpa1
    rw [List.all_eq_true] at h ⊢
    intro a ha
    simpa using h a ha
  have hIA := Equiv.Whole.EntryF1.attrs_inert hC (Equiv.Whole.RelF6EntryProof.lower_attrs_inert_F6 p hp)
  have hnd : ∀ (d0 : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d0]? = some dc →
      (.EXP_Ident (.ID_Global f) : exp dtyp) ≠
        .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))) := by
    intro d0 dc hd0 heq
    obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hd0
    have hfe : f = vd.dc_name := by
      rw [hrel.1]; injection heq with h; injection h
    have hvm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
    exact def_not_decl6 hp hf (by rw [hfe]; exact List.mem_map.2 ⟨vd, hvm, rfl⟩)
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt, hpost⟩ :=
    call_sim6W (o := o) hE.toEnvRel
      (Equiv.Sim.CallF6.BlocksMapped.of_memRel hMF.inv.rel) hGL hMF.inv.wf.nonnull hIm hcall hpo hgo
      hwc hMa hnd hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  have hinert : Equiv.Corr.inertAttrsL fng.attrs = true := hIA fng (Array.mem_of_getElem? hg)
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD5`'s `ANN_tail`)
  have hhlT : c.tail = .tail → Equiv.Corr.hasAllocaL cl.fn = false := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hRf
    cases h : Equiv.Corr.hasAllocaL cl.fn
    · rfl
    · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := fun ht =>
    hFL.2.2.2.2.2.2 cl.fn hfn (hhlT ht)
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := by
    have h0 := (hMa _ cl.fn hfn).1
    rw [List.all_eq_true] at h0 ⊢
    intro a ha
    have := h0 a ha
    simp only [beq_iff_eq] at this
    subst this; rfl
  -- LLVM2Lean: the call step, `tail` or not, under the oracle `declFix m X`
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) hcb
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine Equiv.Whole.RunHypF3.VStep.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hgst hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the call pin: `call_sim6`'s `hdvs`, `hnm`/`hnmg`, `hpst` and `hpost`
  have hpin : Equiv.Whole.RunHypF3.CallPin (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    intro i' c' hc' _
    rw [hcode] at hc'; cases hc'
    refine ⟨id, dt, args, anns, [], md, dvs, dfg, b0, ?_, hdgm, hb0', ?_, ?_⟩
    · rw [hnmg, hnm]
    · rw [hpst]; exact Equiv.Whole.WalkCallF5.forall2_evalTo_args5 (by rw [hgst]; exact hdvs)
    · rw [hpst, hpost]
  have hS6 : VStep6 (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ :=
    ⟨.inl ⟨hstep, noLibHead_call_def6 hp hcode hni hf, hpin⟩, by rw [hpst]; rfl⟩
  -- the call step reads no answer: its head is not `malloc` (`hni`)
  have hRq : Rq x = [] := by
    have hm : Equiv.Whole.GlueF4.headMalloc x = none := by
      unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]
      split
      · rename_i heq
        simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
        obtain ⟨⟨⟨-, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := heq
        simp [Equiv.Whole.GlueF4.isMallocExp, hni]
      · rfl
    rw [hRqS x hm]
    unfold Rq6; rw [hcode]; simp [hm]
  refine ⟨c, g, fng, vsL, ⟨b, hb, by rw [hins]; simp⟩, hCF, hnmt, htfe, hhlT, hcb,
    dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, μ,
    fun X => Classical.choose (hLc (Equiv.Whole.GlueF4.declFix m X)), ?_, hlk, hchk, ?_, hpa1, hpa2,
    hfa, ?_, hb0', hg, ?_, ?_, ?_, ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, VSteps6.step hS6 (.refl _),
    by simp, Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hgst hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable hinert
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL hinert (hMa g fng hg).1
  · -- `argsOKr`: every argument is an integer, a pointer, a poison pointer or pointer-free at its top
    refine argsOKrP6_aggPW (hMa g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨-, hV', -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    exact argShape6W (hatom _ (List.getElem_mem hja)).1 hV' hP
  · refine NorecOK.of_module ?_ hFL.2.2.2.2.1
    rw [List.all_eq_true]
    intro fn hfn
    simp [Equiv.Corr.inertAttrsL.norecurse (hIA fn (by simpa using hfn))]
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (Equiv.Whole.GlueF4.declFix m X))).1
  · -- the callee's entry: part (a), `CalleeEntry6`, at `μ`; the arguments' liveness from their
    -- sources (`CallArgsF6.argsLive6_of_call`) and the caller's `LiveF6`
    have hAL := argsLiveW_of_call hInv.1 (by rw [hpst]) hdl (by rw [hwl])
      hcl_len hxa (fun j pa a dv w h1 h2 h3 h4 => (hpw j pa a dv w h1 h2 h3 h4).2.2.2.2.2.2)
    have hArgs : Equiv.Whole.RelEntry.ArgsRel μ.ι (Equiv.Sim.Call.callArgs args dvs) fng.ty.params vsL := by
      refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨pa, hpa, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j pa a' a.2 v hpa ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    -- the arguments' pointer leaves are paired (`wildPairV_of_arg`, at the caller's `EnvRel6 true`)
    have hWPa : ∀ (j : Nat) (a : dtyp × dvalue) (v : Val), (Equiv.Sim.Call.callArgs args dvs)[j]? = some a →
        vsL[j]? = some v → WildPairsF6.WildPairV a.2 v := by
      intro j a v ha hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨pa, hpa, -⟩ := Option.map_eq_some_iff.1 ha1
      have hj : j < c.args.length := by
        have := (List.getElem?_eq_some_iff.1 hv).1; rw [hwl] at this; exact this
      obtain ⟨-, hvr, hO, -, hev, -, hsrc⟩ :=
        hpw j pa c.args[j] a.2 v hpa (List.getElem?_eq_getElem hj) ha2 hv
      exact wildPairV_of_arg (o := o) hE hO hev hvr hsrc
    have hLGq : GlueF4.logG (Equiv.Corr.lower p) ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG (Equiv.Corr.lower p) x := by
      funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
    obtain ⟨hLG0, hMLG0⟩ := hLGx x rfl
    have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG (Equiv.Corr.lower p) x aid).isSome = true)
      hdl (by rw [hwl]) hcl_len (fun j pa a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j pa a dv w h1 h2 h3 h4
        have hpm := List.mem_of_getElem? h1
        refine Equiv.Whole.WalkCallF5.argLogG5_of_src (ex := Equiv.Corr.argvOf d) (genv := genv)
          (mem := s.mem) (ρ := ρ) hLG0 (by rw [hpst]; exact hgst) (fun g' hg' => ?_) (fun y hy => ?_)
          (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
        · have ht := (hatom pa hpm).2
          rw [hg'] at ht
          have hgm : g' ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p) := by
            simpa [Equiv.Corr.atomD5] using ht
          obtain ⟨pv, hlk', -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
          exact ⟨hgm, pv, hlk'⟩
        · have h0 := Equiv.Corr.instr_not_mentions_argv
            (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
          simpa using h0.2 pa hpm)
    have hO : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ (FVM.HasTicks.tick s .int) := by
      have h := Equiv.Whole.F6.oracleFrom6_step hTr hS6
      rwa [hRq, List.length_nil, Nat.add_zero] at h
    -- `ArgvOnly4` at the callee's entry: its locals are the arguments
    have hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ s.mem := by
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      exact (hAL.2.2 a ha aid hai).1 hgc
    -- `LocalsInLogG` at the callee's entry: its locals are the arguments (`argLogG5_of_src`)
    have hLG1 : LocalsInLogG (Equiv.Corr.lower p)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ (Equiv.Corr.argvOf dfg) := by
      intro i v hv _ aid hai
      rw [hLGq]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨pa, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map and the log
    have hMLG1 : GlueF4.MemInLogG (Equiv.Corr.lower p)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
      intro a mb aid0 hr h0 aid ha
      rw [hLGq] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    obtain ⟨n, w', -, hH', hS', hAt⟩ := R_F6_callee_entry6W_at (Equiv.Corr.lower p) ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL
      hArgs hWPa st hgst s hFL.2.2.2.2.1 hMF hinert hFL.2.2.2.2.2.1
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 hAL hInv.1.2.1 hInv.1.2.2.1 hAO hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2.1 hGL hPd
      hLG1 hMLG1 hCG (by have h := hUO x rfl; rw [hpst] at h; exact h) hAc0 hInv.2.2.2.2
      (Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6.congr (x := x) (by rw [hpst]; rfl) rfl hInv.1.2.2.2.2.2.2) hO
    exact ⟨n, hS', dfg, w', hH', globalsInv_of_globalsLive4 hC hGL,
      globalsLogInv_of_fixedKept hInv.2.2.1 hGLog, hLib, hAt,
      by simpa [enterSt, StG.setMem, StG.setActive, StG.setActs] using hos,
      Equiv.Whole.F6Mutations.Reach6.steps hR (VSteps6.step hS6 (.refl _))⟩
  · -- part (c), the resume after the callee's `ret` (`CallDefF6Ret.CallDef6Resume`):
    -- `call_step5_def_gen`'s resume at F6, with `InvF6`, `RootsF4`, `LocalsInLogG` and the result's
    -- `PlainVS` from (c)
    intro μ' v wr st2 fm s2 y hle hv hwk hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKp hlx hLM2 hSL2 hAI2 hKV2
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F
        ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine Equiv.Whole.RunHypF3.VStep.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 hterm hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    have hgy : yst.2.2 = st.2.2 := GlueF4.VSteps4.genv_eq hSy.vsteps4
    have hS6' : VStep6 (Equiv.Corr.lower p) F
        ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine ⟨.inl ⟨hret, fun i c hc => ?_, fun i c hc _ => ?_⟩, by cases id <;> exact hgl.trans hgy.symm⟩
      · simp only at hc; rw [hcy0] at hc; cases hc
      · simp only at hc; rw [hcy0] at hc; cases hc
    -- (c)'s premises: the malloc-root one from `root_shape` (a defined callee is no `malloc`)
    have hmr : ∀ x', id = .IId x' → x' ∉ Equiv.Corr.mallocRootsD d := by
      intro x' hid hx'
      subst hid
      rcases Equiv.Whole.RootsF4Walk.root_shape hRf hmem hci hx' with
        ⟨dt0, f0, args0, anns0, obs0, heq, hf0⟩ | ⟨fm0, c0, t1, a1, t2, b2, heq⟩
      · injection heq with h1 h2; injection h1 with h1 h3; injection h3 with h3; injection h3 with h3
        rw [h3, hf0] at hni
        exact absurd hni (by decide +kernel)
      · cases heq
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      have := hE.toEnvRel.1; simpa using this
    have hRes' := Equiv.Whole.CallDef6ResumeWProof.callDef6ResumeW_true (Equiv.Corr.lower p) F o μ μ' d x
      ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩
      cl ρ s s2 sc0 pre rest' id dt v wr st2 fm hInv hFL.1 (by rw [hpst]; exact hRt0) hlen hmr
      (hLGx x rfl).1 hMF.inv.wf.nonnull hle hv hterm (by rw [hpst]; exact hgl) hfb hSK hFK hKp hlx
      hLM2 hSL2 hAI2 hKV2.1 hMF2.padG hKV2.2.2.1 hwk.toRetValOk6
      hKp.1.2.2 hKV2.2.2.2.2 (by rw [hpst])
    obtain ⟨hInv2, hRt2, hLG2, hpl⟩ := hRes'
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hRf hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨_, hS6', rfl, Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel',
      ?_, d, w, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib, ?_, hKp.2 hos,
        Equiv.Whole.F6Mutations.Reach6.steps hR
          (Equiv.Whole.F6Mutations.vsteps6_trans (VSteps6.step hS6 hSy) (VSteps6.step hS6' (.refl _)))⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    refine ⟨b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hKp.1.2.1 hKp.1.1, hKp.1.1.trans hAd, hle.pad.trans hPd, hInv2,
      fun X => ?_, Nat.le_refl _, ?_, ?_, Equiv.Whole.RelF6.ActsF6.resume hAc0 hfb.2.1 hFK, ?_, ?_, ?_⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · -- `EnvRel6 true` grows by the result: `EnvRel` at `μ'.ι` (the pairing clause does not read `ι`)
      have hE' : WildPairsF6.EnvRel6 true μ'.ι _ _ _ _ := ⟨Equiv.Whole.RelF3.envRel_mono hle.ι hE.1, hE.2⟩
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        -- the returned pair `(v, wr)` meets `WildPairV`: `StepF6`'s `wOk` at `true` is
        -- `RetValOk6V v wr true`, which is `WildPairV v wr`
        have hWPr : WildPairsF6.WildPairV v wr := hwk
        have := WildPairsF6.EnvRel6.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
          (WildPairsF6.EnvRel6.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv (fun _ => hWPr))
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := WildPairsF6.EnvRel6.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact hRt2
    · -- `LocalsInLogG` from (c); `MemInLogG` after the resume as at F5 (`HeapRetLog4`'s `RetMemInLogG`)
      intro x2 hx2; cases hx2
      refine ⟨hLG2, ?_⟩
      have hKV := hKV2.1.2.1 v st2 hterm
      have hgl2 : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals st2 := by
        cases id <;> rfl
      intro a mb aid0 hr h0 aid ha
      have hr' : read_byte_raw_mem st2.1.state_memory_stack.Memory_stack_memory a =
          some (mb, some aid0) := by
        have hm2 : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).1 = (retSt st st2 fm).1 := by
          cases id <;> rfl
        rw [hm2] at hr
        simp only [retSt] at hr
        rw [Equiv.Bridge.read_free_frame_memory] at hr
        split at hr
        · cases hr
        · exact hr
      simp only [GlueF4.logG, GlueF4.globalLogE, hgl2] at h0 ⊢
      exact hKV a mb aid0 hr' h0 aid ha
    · -- `ConstGlobals` after the resume: `HeapRetLog4`'s `RetConstGlobals`
      have hCG2 := hKV2.1.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2
    · -- the oracle after the resume: `RetK6`'s `OracleFrom6` at `y`, whose `ret` reads nothing
      have hRqy : Rq ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ = [] := by
        have hm : Equiv.Whole.GlueF4.headMalloc
            ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ = none := by
          unfold Equiv.Whole.GlueF4.headMalloc; simp only; rw [hcy0]
        rw [hRqS _ hm]
        unfold Rq6; simp only; rw [hcy0]; simp [hm]
      refine ⟨?_, ?_⟩
      · -- `UnnamedOk6` after the resume: `RetK6`'s `RetUnnamed6` at `y`'s `ret`
        rintro _ ⟨⟩
        refine RelF6Unnamed.UnnamedOk6.of_genv (hKV2.2.2.2.1 v st2 hterm) ?_
        cases id <;> rfl
      · have h := Equiv.Whole.F6.oracleFrom6_step hKV2.2.1 hS6'
        rwa [hRqy, List.length_nil, Nat.add_zero] at h

end Producer

/-! ## 5. Case 4 against `ChainStep4`: the `.external` suspend leaf -/

section Step4
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.F6 (oracleOf6)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Case 4's `.external` suspend arm** (proved by
`extSuspend4`): at a related running frame (`FrameF6At` at `μ`, `x`, link `lk`) whose
head is a call `c'` of the declaration `d`, a continuing machine step suspends the frame `fc` and
leaves a pending call `c` of `d` at the same state `s`, and `CallF6` holds at the same `μ` and `x`,
at the link `decl c s cv.s0 cl.s0 cv.dt fc` built from a segment `cv`/`cl` meeting `lk`. -/
def ExtSuspend4 (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : Prop :=
  ∀ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (μ : MemMap) (sb : BlockId) (x : VPos) (lk : Link) (fr : FnFrame) (st : List CallFrame) (s : St)
    (c' : LLVM2Lean.IR.Call) (d : DeclId) (y' : MCfg) (l' : List Event),
    ChainCtx p ws m μ sb → FrameF6At p ws m F genv o μ x lk fr s → s.accessFree = true →
    headInst m fr = some (.call c') → c'.callee = .external d →
    machineT {} m o (.exec (.fn fr) st, s) = .ret l' (.inl y') →
    ∃ (c : CallTarget) (fc : FnFrame) (cv : SegV) (cl : SegL),
      y' = (.call c (.fn fc :: st), s) ∧ c.code = .decl d ∧ LinkSeg lk cv cl ∧
      CallF6 p ws m F genv o μ x (.decl c s cv.s0 cl.s0 cv.dt fc) c s

end Step4

end Equiv.Whole.ArgvStrEq
