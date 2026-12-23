import Equiv.Whole.PrefixLockInvXFrame

/-!
# A defined function's call step at `R_F4X`

`RelF4.call_step4_def_gen` with `R_F4` replaced by `R_F4X`, i.e. with the widened block invariant
`InvX = InvF4 ∧ LogExact ∧ ConstExact ∧ HeapAlivePos ∧ IntrUnbound`
(`UBFreePrefixLockProofF4.InvX`), for the call leg (C) of `prefixLock_stmt` (layer 4).

The returning-position invariant is `PrefixLockInvXFrame.logKX` (`GlueF4.HeapRetLog4` ∧ `Exact3`), not `StepF4`'s
`HeapRetLog4`. `StepF3G`'s `call_sim` must produce `R_F4X` at the caller's
resume position `x2`, at the callee's memory `s2.mem` after its pop. `Exact3` at `x2` holds only if
it already holds at the callee's returning `y`, and `HeapRetLog4` says nothing about it. The `ret`
alternative at `R_F4X` provides it (`exact_pop`), and the lock's
`ResumeOK` carries it.

The callee's entry is `PrefixLockInvXFrame.R_F4X_callee_entry`.

* `call_step4_defX`: `call_step4_def_gen`'s proof (`call_step4_defX4` at F4's machine). `Exact3` enters the callee by
  `exact_step_call` (the push keeps the block records, the call step keeps log and globals). At the
  resume it comes from `logKX` at `y` by `exact_frame`: the `ret` step keeps the log, the
  globals and LLVM2Lean's memory. `IntrUnbound` reads only `genv`.

The proof is `RelF4`'s, with the `Exact3`/`IntrUnbound` conjuncts added; no existing
statement changes. Standard axioms only; no `sorry`.

## The pin

`CallAlt4`'s witnesses (the call event `Call dt' cc fv args` in state `st1`, the callee's entry) are
existential. A per-call theorem started at a call site (`FnF4PtrLocal.PtrCallSite`) has its own call
event, from the head instruction's `CallPrem`; to use `CallAlt4`'s callee relation it must know that
the two events are the same. `CallAlt4P … t` is `CallAlt4` with two more conjuncts on its witnesses:
`t` (the head instruction's denotation) reaches the same call event from `x.st` (`CallPrem`), and
`st1 = x.st`. `VNormRunner.vstep_call_real` then identifies the event with any other `CallPrem` of
the head. The two conjuncts are `VStep.call`'s premise at `x`, which the proof already builds
(`hstep`).

`call_step4_defX_alt4_pin` carries the one proof; `call_step4_defX_alt4_st` is its projection, which
drops the two conjuncts. Both
statements are unchanged.
-/

namespace Equiv.Whole.PrefixLockCallStepX

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X InvX)
open Equiv.Whole.PrefixLockInvXFrame (logKX R_F4X_callee_entry)
open Equiv.Whole.UBFreeF4Converse4 (Exact3 IntrUnbound exact_frame exact_step_call fixedFwd_of_meta
  heapAliveBack_of_meta)

set_option autoImplicit false

/-- **`StepF3G`'s alternative 4** (a call of a defined function), verbatim, as a predicate: the
form the call leg (C) consumes. `call_step4_defX` only ever takes this alternative
(`call_step4_defX_alt4`); `stepF3G_of_callAlt4` injects it back (at `S0 := Ss`). `S0` is the step
from `x` to the callee entry `x1`: `call_step4_defX_alt4` gives it as one `VStep` that is also a
`VStep4` (`hS0`), which the call leg uses to identify `x1` with the real callee entry. -/
def CallAlt4 (S0 Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret) (keepG : St → St → Prop)
    (logK : MemMap → VPos → Mem → Prop) : Prop :=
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
    rootsNeeded {} fng {} vs = false ∧ Equiv.Whole.GlueF3.ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    -- the callee's entries are related at `μ1`, at the position after the `call` step
    ∃ (x1 : VPos), S0 x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
    (∃ n, R μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }) ∧
    -- `call_sim`: every related return, at any `μ' ≥ μ1`, from a returning position `y` of the
    -- callee, resumes to a related pair at a position `x2` after the `ret` step from `y`, back at
    -- `x`'s callers. The lock supplies `x2`: only it knows the caller at the head of `y.callers`
    -- and the rest of its `call` instruction (`VStep.ret`'s `RunsTo F (c.kV (.inr v)) …`).
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → ValRel μ'.ι dt' v w →
      Ss x1 y → y.callers = x1.callers → y.top.code = [] →
      Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF3 μ' (Equiv.Whole.GlueF3.memAfter st1 st2 fm) s2.mem →
      Equiv.Whole.GlueF3.StackKept s1.mem s2.mem → Equiv.Whole.GlueF3.FixedKept s1.mem s2.mem → keepG s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      Equiv.Whole.GlueF3.LogMatch μ' y s2.mem → Equiv.Whole.GlueF3.StackLogged μ' y s2.mem →
      Equiv.Whole.GlueF3.AlignInv μ' y s2.mem → logK μ' y s2.mem →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })

theorem stepF3G_of_callAlt4 {Ss S1 : VPos → VPos → Prop} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV}
    {cl : SegL} {κ : (CallTarget → M Ret) → CallTarget → M Ret} {keepG : St → St → Prop}
    {logK : MemMap → VPos → Mem → Prop} (h : CallAlt4 Ss Ss S1 F m o R μ x cv cl κ keepG logK) :
    Equiv.Whole.GlueF3.StepF3G Ss S1 F m o R μ x cv cl κ keepG logK :=
  .inr (.inr (.inr (.inl h)))

/-- **`CallAlt4`, pinned to the head** (module docstring, "The pin"): `CallAlt4`'s text with, first, the call event
reached by `t` from `x.st` (`CallPrem`) and the call-time state `st1 = x.st`. -/
def CallAlt4P (S0 Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret) (keepG : St → St → Prop)
    (logK : MemMap → VPos → Mem → Prop) (t : CFGtop Unit) : Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
      (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- the pin: the call event is the head instruction's own, from `x`'s state
    (∃ K : exc ⊕ dvalue → CFGtop Unit, Equiv.Whole.VNormRunner.CallPrem F t x.st dt' cc fv args K st1) ∧
    st1 = x.st ∧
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
    rootsNeeded {} fng {} vs = false ∧ Equiv.Whole.GlueF3.ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    -- the callee's entries are related at `μ1`, at the position after the `call` step
    ∃ (x1 : VPos), S0 x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
    (∃ n, R μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }) ∧
    -- `call_sim`: every related return, at any `μ' ≥ μ1`, from a returning position `y` of the
    -- callee, resumes to a related pair at a position `x2` after the `ret` step from `y`, back at
    -- `x`'s callers. The lock supplies `x2`: only it knows the caller at the head of `y.callers`
    -- and the rest of its `call` instruction (`VStep.ret`'s `RunsTo F (c.kV (.inr v)) …`).
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → ValRel μ'.ι dt' v w →
      Ss x1 y → y.callers = x1.callers → y.top.code = [] →
      Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF3 μ' (Equiv.Whole.GlueF3.memAfter st1 st2 fm) s2.mem →
      Equiv.Whole.GlueF3.StackKept s1.mem s2.mem → Equiv.Whole.GlueF3.FixedKept s1.mem s2.mem → keepG s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      Equiv.Whole.GlueF3.LogMatch μ' y s2.mem → Equiv.Whole.GlueF3.StackLogged μ' y s2.mem →
      Equiv.Whole.GlueF3.AlignInv μ' y s2.mem → logK μ' y s2.mem →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })

/-- **A call of a defined function, at `R_F4X`, pinned** (`call_step4_defX_alt4_st` with the pin):
`CallAlt4P` at the head instruction's denotation. This is the proof; `call_step4_defX_alt4_st`
projects it. -/
theorem call_step4_defX_alt4_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Ss S1 : VPos → VPos → Prop} (hSs : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → Ss a b)
    (hS1 : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → S1 a b)
    {S0 : VPos → VPos → Prop}
    (hS0 : ∀ {a b : VPos}, Equiv.Whole.RunHypF3.VStep q F a b → GlueF4.VStep4 q F a b →
      (∃ c : Equiv.Whole.RunHypF3.VCaller, b.callers = c :: a.callers ∧ c.st = a.st) → S0 a b)
    (hSg : ∀ {a b : VPos}, Ss a b → b.st.2.2 = a.st.2.2)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    CallAlt4P S0 Ss S1 F m o (R_F4X q ws m F genv o) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (logKX q F)
      (denote_instr ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) x.top.va) := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInvX, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG⟩, hos⟩ := hM
  have hInv := hInvX.1
  have hRoots := And.intro hRt0 (And.intro hAc0 hAd)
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
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_f4frD`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt⟩ :=
    Equiv.Sim.CallF4.call_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hIm hcall hpo hgo hxa hwc
      (hM_of_InF4L hL) (hnd_of_defName hC hD hf) hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD4`'s `ANN_tail`)
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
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
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (hcb_of_InF4L hL hfn)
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
  have hstep : Equiv.Whole.RunHypF3.VStep q F x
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
  have hS4 : GlueF4.VStep4 q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ :=
    ⟨.inl ⟨hstep, noLibHead_call_def hD hcode hni hf⟩, by rw [hpst]; rfl⟩
  refine (⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc (GlueF4.declFix m X)), ⟨post, ?_⟩, hpst.symm, ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg,
    ?_, ?_, ?_, ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, hS0 hstep hS4 ⟨_, rfl, hpst.symm⟩, by simp,
    Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩)
  · -- the pin: `VStep.call`'s premise at `x` (`hstep`)
    intro T O r hr k
    rw [hpst]
    exact hVev r x.top.va k st fv rfl hgst hfv'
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
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (inF4L_attrs hL hg)
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL (inF4L_attrs hL hg) (hM_of_InF4L hL g fng hg).1
  · -- `argsOKr`: every argument passes its (attribute-free) entry check in `s.mem`
    refine Equiv.Whole.RelF3.argsOKrP_plainP (hM_of_InF4L hL g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨hT, hV, -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    have hsc : Equiv.Corr.scalarTyL c.args[j].ty = true := by
      have h := inF4L_params hL hg
      rw [hfty, hpar] at h
      exact List.all_eq_true.1 h _ (List.mem_map.2 ⟨_, List.getElem_mem hjc, rfl⟩)
    exact Equiv.Whole.RelF3.scalar_shape hsc hT hV hP
  · exact NorecOK.of_module (inF4L_norec hL) hFL.2.2.2.2.1
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).1
  · -- the callee's entry: `R_F4_callee_entry` at `μ`; each argument's liveness from its source
    -- (`ArgSrc4`: a caller's local, an address, or an F2 constant) and the caller's `LiveF4`
    have hsrc := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun p dv w =>
        ((∀ p ∈ RelF3.dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
        ∀ aid ∈ RelF3.dvAids dv,
          (GlobalConstAid μ s.mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
          (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid ∨
          ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
            (∃ fr ∈ s.mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false)))
      hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, -, -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
        exact argLive4_of_src hInv.1 (by rw [hpst]) hS' hV' (hxa p (List.mem_of_getElem? h1)))
    refine R_F4X_callee_entry q ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL ?_ st hgst s
      hFL.2.2.2.2.1 hMF (inF4L_attrs hL hg) hFL.2.2.2.2.2.1 (globalsInv_of_globalsLive4 hC hGL) ?_ hLib
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 ?_ hInv.1.2.1 hInv.1.2.2.1 ?_ hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2 hGL hPd ?_ ?_ hCG ?_ ?_ hInv.2.2.2.2.2 ?_ hInvX.2.2.2.2 hos
    · refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j p a' a.2 v hp ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    · -- `GlobalsLogInv` at the call's memory: the blocks' size and alignment are fixed (`FixedKept`)
      exact globalsLogInv_of_fixedKept hInv.2.2.1 hGLog
    · refine ⟨fun a ha => ?_, fun w hw => ?_, fun a ha => ?_⟩
      · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
      · obtain ⟨p, dv, -, h, -⟩ := hsrc.2 w hw; exact h
      · obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha; exact h
    · -- `ArgvOnly4` at the callee's entry: its locals are the arguments
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha
      exact (h aid hai).1 hgc
    · -- `LocalsInLogG` at the callee's entry: its locals are the arguments, each of whose aids is
      -- in `logG` (`argLogG_of_src`: a caller's local by the caller's `LocalsInLogG`, `@g` by
      -- `logG`'s globals overlay); `logG` is the caller's (`callSt` keeps globals and the log)
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
        (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG q x aid).isSome = true)
        hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
          obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
          have hpm := List.mem_of_getElem? h1
          refine argLogG_of_src (ex := Equiv.Corr.argvOf d) (genv := genv) (mem := s.mem) (ρ := ρ) hLG0
            (by rw [hpst]; exact hgst) (fun g hg => ?_) (fun y hy => ?_)
            (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
          · have h := hcall
            simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at h
            have ht := (h.1.1.1.1.1.2 p hpm).1
            obtain ⟨⟨t0, e0⟩, at0⟩ := p
            simp only at hg; subst hg
            simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at ht
            have hgm := Equiv.Sim.TermF4Edge.mem_of_atomD4_glob ht.2
            obtain ⟨pv, hlk, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
            exact ⟨hgm, pv, hlk⟩
          · have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
              hmem hci
            simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
            simpa using h0.2 p hpm)
      intro i v hv _ aid hai
      rw [hL]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    · -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map (`pushMS`, `allocaSt`)
      -- and the global environment, and the log is the caller's, so `logG` is the caller's
      obtain ⟨-, hMLG0⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      intro a mb aid0 hr h0 aid ha
      rw [hL] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    · -- `NoFrag4` at the callee's entry: the caller's (`InvF4`, read at `s` via `hAd`) and each
      -- argument's block (`NoFrag4Boundary.noFrag4_callEntry4`, from `args_sim4`'s premises)
      have hcall' := hcall
      simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
      have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 &&
          Equiv.Corr.opdPtrOkD p.1) = true := by
        rw [List.all_eq_true] at hFa ⊢
        intro p hp'
        have := hFa p hp'
        simp only [Bool.and_eq_true] at this ⊢
        exact ⟨this.1, hpo p hp'⟩
      obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
      have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
        hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
      have hN1 := hInv.2.2.2.1
      rw [hpst] at hN1
      have hN0 : Equiv.Sim.InstrF4Mem.NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
        intro b' o' q' j' as' h'
        obtain ⟨h1, h2⟩ := hN1 b' o' q' j' as' h'
        exact ⟨by rw [hAd]; exact h1, h2⟩
      exact Equiv.Whole.NoFrag4Boundary.noFrag4_callEntry4 hE hLL hGL hN0 (argsRel_mask hnmD hAR) hFt
        hgo hxa hc hdvs st dfg
    · -- `ActsF4` at the call's state: the caller's (`hRoots.2.1`)
      exact hRoots.2.1
    · -- `Exact3` at the callee's entry: the caller's, across the call's push (`exact_step_call`)
      exact exact_step_call q {} g (fng.attrs.meet {}) s hS4 (by simp) (MemMap.Le.refl μ)
        ⟨hInvX.2.1, hInvX.2.2.1, hInvX.2.2.2.1⟩
  · -- the resume after the callee's `ret`
    intro μ' v wr st2 fm s2 y hle hv hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKpO hlx hLM2 hSL2 hAI2 hKX2
    -- `keepG` is `CalleeKeep4Os`: `CalleeKeep4`, and the OS state stays unstarted across the call (#11 (A))
    have hKp := hKpO.toKeep
    have hos2 : s2.os.started = false := hKpO.2 hos
    have hKV2 := hKX2.1
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep q F ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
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
    -- the callee keeps every global/const block alive and visible, and the address table
    -- (`GlueF4.CalleeKeep4`, the resume's `keepG`)
    have hGK : Equiv.Whole.GlueF4.GlobsKept s.mem s2.mem ∧ s2.addrs.globals = s.addrs.globals :=
      ⟨hKp.2.2, hKp.2.1⟩
    have hgy : yst.2.2 = st.2.2 := hSg hSy
    -- `Exact3` at the resume: `logKX`'s at the returning `y` (the callee's memory after its pop),
    -- moved to `x2` by the `ret` step, which keeps the log and the globals and not the memory
    have hgx : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).2.2 = yst.2.2 := by
      cases id <;> exact hgl.trans hgy.symm
    have hEx2 : Exact3 q μ' ⟨{ x.top with code := rest' }, x.callers,
        Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ s2.mem :=
      exact_frame (x := ⟨ytop, _, yst, ylog⟩) q (MemMap.Le.refl μ') (fixedFwd_of_meta fun _ _ h => h)
        (heapAliveBack_of_meta fun _ _ h => h) rfl hgx hKX2.2
    refine ⟨_, hS1 ⟨.inl ⟨hret, fun i c hc => by simp only at hc; rw [hcy0] at hc; cases hc⟩,
      by cases id <;> exact hgl.trans hgy.symm⟩, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel', ?_,
      d, w, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib, Or.inr ?_⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨lb, b, isp ++ [.call c], isr2, ρ.push wr, s2, ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hGK.1 hGK.2, ?_, hle.pad.trans hPd,
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hEx2.1, hEx2.2.1, hEx2.2.2, hInvX.2.2.2.2⟩,
      fun X => ?_, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩, hos2⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · have hE' := Equiv.Whole.RelF3.envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.mask (Equiv.Corr.deadF4 q d)
          (EnvRel.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · -- the address table: the callee keeps it (`CalleeKeep4`'s `keepG`, `hKp.2.1`), and the caller's
      -- `s` has the segment entry
      exact hKp.2.1.trans hAd
    · -- `LiveF4` after the resume (the caller's locals and the result, at `μ'`)
      obtain ⟨hvp, hva', hwn⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret hL hg)
      refine liveF4_resume hInv.1 hle ?_ hvp hva' hwn hlx hSK hFK hGK.1 hfb.2.2.2
        (fun aid le h => hLM2 aid le h) (fun aid b base k h1 h2 h3 => hSL2 aid b base k h1 h2 h3) hAI2
        hMF2.padG
        -- `HeapLogged` at the resume: `StepF3G`'s `logK` resume premise at F4 (`HeapRetLog4`'s
        -- first half)
        (fun aid b base k fam h1 h2 h3 => hKV2.1 aid b base k fam h1 h2 h3)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · obtain ⟨⟨fr0, hfr0⟩, -⟩ := hFL
      refine Equiv.Whole.GlueF3.StackKept.trans hInv.2.1 hSK fun fr hfr bb hbb => ⟨fr, ?_, hbb⟩
      rw [hfr0]; exact List.mem_cons_of_mem _ hfr
    · exact Equiv.Whole.GlueF3.FixedKept.trans hInv.2.2.1 hFK
    · -- `NoFrag4` after the resume: `noFrag4_resume4_of`,
      -- from the caller's `NoFrag4` (`InvF4`), `LocalsLive4` at the call and `keepG` (`hKp`)
      have hN0 := hInv.2.2.2.1
      rw [hpst] at hN0
      have hK' : GlueF4.CalleeKeep4 (cl.s0.setMem s.mem) (cl.s0.setMem s2.mem) :=
        ⟨hKp.1, rfl, hKp.2.2⟩
      obtain ⟨hvp, -, -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret hL hg)
      refine noFrag4_resume4_of hN0 hLL hle hK' hvp ?_
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · -- `CalleeKeep4` from the segment's start: the caller's part, then the callee's (`keepG`)
      obtain ⟨hf1, -, hg1⟩ := hInv.2.2.2.2.1
      exact ⟨fun bk o' q' j as h => hf1 bk o' q' j as (hKp.1 bk o' q' j as h), rfl,
        Equiv.Whole.GlueF4.GlobsKept.trans hg1 hKp.2.2⟩
    · -- `BlockSane4` after the callee's run: `logK`'s fourth part (`HeapRetLog4`),
      -- at `μ'` on the callee's memory after its pop
      exact hKV2.2.2.2
    · have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s2 wr :=
        Equiv.Sim.CallF3.plainVS_of_plainV
          (Equiv.Whole.RelF3.plainV_of_ret3 htyr hv (hfty ▸ inF4L_ret hL hg))
      exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · -- `RootsF4` after the resume: the caller's roots across the callee's run (`FixedKept` keeps
      -- each root block's kind, `FrameBack` the activations), the result slot a non-pointer
      -- (`plain_of_ret3`) or past every old slot; `ActsF4` likewise (`actsF4_resume`)
      obtain ⟨hvp, -, -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret hL hg)
      have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact rootsF4_resume hRoots.1 (fun a ha => by rw [ha] at hvp; simp [RelF3.dvPtrs] at hvp)
        (.inr (by have := hE.1; simpa using this)) hle hFK hfb.2.1
    · exact actsF4_resume hRoots.2.1 hfb.2.1 hFK
    · -- `LocalsInLogG` after the resume: the caller's locals plus a pointer-free result, read over
      -- the callee's grown log (`hlx`) with the caller's globals (`hgl`), so `logG` only grows
      intro x2 hx2; cases hx2
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      obtain ⟨-, hva', -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret hL hg)
      have hgl' : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals x.st := by
        rw [hpst]; cases id <;> exact hgl
      have hLx : ∀ aid, (GlueF4.logG q x aid).isSome = true →
          (GlueF4.logG q ⟨{ x.top with code := rest' }, x.callers,
            Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ aid).isSome = true := by
        intro aid h
        simp only [GlueF4.logG, GlueF4.globalLogE] at h ⊢
        rw [hgl']
        cases hxl : x.log aid with
        | some le => rw [hlx aid le hxl]; rfl
        | none =>
          rw [hxl] at h
          cases hyl : ylog aid <;> simp_all
      refine ⟨fun i u hu hi aid ha => hLx aid ?_, ?_⟩
      · rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
        cases id with
        | IId y =>
          simp only [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; rw [hva'] at ha; cases ha
          · exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
        | IVoid _ => exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
      · -- `MemInLogG` after the resume: Vellvm's memory is the callee's
        -- after its `ret` (`st2`, where `logK`'s `RetMemInLogG` half gives `MemInLogG`) with the frame
        -- freed (`read_free_frame_memory`: a read is `none` or `st2`'s); the log is `y`'s and the
        -- globals are `st2`'s (`globals_retSt`, `callWrite` writes a local)
        have hKV := hKV2.2.1 v st2 hterm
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
    · -- `ConstGlobals` after the resume: the callee's `ret` gives it
      -- at `μ'` on `s2.mem` in the globals of the state `st2` its run ends in (`logK`'s
      -- `RetConstGlobals` third part), and those are the caller's (`hgl`, `hgst`)
      have hCG2 := hKV2.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2

/-- **A call of a defined function, at `R_F4X`** (`RelF4.call_step4_def_gen` at `InvX`):
`StepF3G` at `R_F4X`, with the returning-position invariant `logKX`. `S0` may also use that the step
pushes one caller whose call-time state is `x`'s own (`hS0`'s third argument: an F4 call head reads
its arguments and callee without changing the state). `call_step4_defX_alt4` is the form without it.
The proof projects `call_step4_defX_alt4_pin` (module docstring, "The pin"). -/
theorem call_step4_defX_alt4_st (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Ss S1 : VPos → VPos → Prop} (hSs : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → Ss a b)
    (hS1 : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → S1 a b)
    {S0 : VPos → VPos → Prop}
    (hS0 : ∀ {a b : VPos}, Equiv.Whole.RunHypF3.VStep q F a b → GlueF4.VStep4 q F a b →
      (∃ c : Equiv.Whole.RunHypF3.VCaller, b.callers = c :: a.callers ∧ c.st = a.st) → S0 a b)
    (hSg : ∀ {a b : VPos}, Ss a b → b.st.2.2 = a.st.2.2)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    CallAlt4 S0 Ss S1 F m o (R_F4X q ws m F genv o) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (logKX q F) := by
  obtain ⟨dt', cc, fv, as, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, h⟩ :=
    call_step4_defX_alt4_pin q ws m F genv o hSs hS1 hS0 hSg hC hD hL hH hS hG hGLog hLib hM id dt f args anns
      obs md rest' hcode hni hf
  exact ⟨dt', cc, fv, as, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h⟩

/-- **A call of a defined function, at `R_F4X`** (`RelF4.call_step4_def_gen` at `InvX`):
`StepF3G` at `R_F4X`, with the returning-position invariant `logKX`. -/
theorem call_step4_defX_alt4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Ss S1 : VPos → VPos → Prop} (hSs : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → Ss a b)
    (hS1 : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → S1 a b)
    {S0 : VPos → VPos → Prop}
    (hS0 : ∀ {a b : VPos}, Equiv.Whole.RunHypF3.VStep q F a b → GlueF4.VStep4 q F a b → S0 a b)
    (hSg : ∀ {a b : VPos}, Ss a b → b.st.2.2 = a.st.2.2)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    CallAlt4 S0 Ss S1 F m o (R_F4X q ws m F genv o) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (logKX q F) :=
  call_step4_defX_alt4_st q ws m F genv o hSs hS1 (fun h1 h2 _ => hS0 h1 h2) hSg hC hD hL hH hS hG hGLog hLib
    hM id dt f args anns obs md rest' hcode hni hf

/-- **A call of a defined function, at `R_F4X`**, as `StepF3G` (`call_step4_defX_alt4` injected). -/
theorem call_step4_defX (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Ss S1 : VPos → VPos → Prop} (hSs : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → Ss a b)
    (hS1 : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → S1 a b)
    (hSg : ∀ {a b : VPos}, Ss a b → b.st.2.2 = a.st.2.2)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    Equiv.Whole.GlueF3.StepF3G Ss S1 F m o (R_F4X q ws m F genv o) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (logKX q F) :=
  stepF3G_of_callAlt4 (call_step4_defX_alt4 q ws m F genv o hSs hS1 (fun _ h => hSs h) hSg hC hD hL hH hS hG hGLog hLib hM
    id dt f args anns obs md rest' hcode hni hf)

/-- `call_step4_defX` over F4's machine (`Ss := VSteps4 q F`, `S1 := VStep4 q F`), as
`RelF4.call_step4_def` instantiates `call_step4_def_gen`. -/
theorem call_step4_defX4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    Equiv.Whole.GlueF3.StepF3G (GlueF4.VSteps4 q F) (GlueF4.VStep4 q F) F m o (R_F4X q ws m F genv o) μ x cv cl
      (GlueF4.declFix m) GlueF4.CalleeKeep4Os (logKX q F) :=
  call_step4_defX q ws m F genv o (fun h => GlueF4.VSteps4.single h) (fun h => h)
    (fun h => GlueF4.VSteps4.genv_eq h) hC hD hL hH hS hG hGLog hLib hM id dt f args anns obs md rest'
    hcode hni hf

end Equiv.Whole.PrefixLockCallStepX
