import Equiv.Whole.F6TypingLocalsFit

/-!
# The non-call instruction step

`localsFit_of_leaves` (`F6TypingLocalsFitProof.lean`) inducts over `VSteps6` and carries
`FrmTyped` for every frame. Its non-call instruction case (`VStep.instr`: an operation, `alloca`,
`load`, `store` or `comment` of the top frame) is the named statement `InstrStepFits`, proved
separately (`F6TypingLocalsFitInstr`). It is stated for one definition `d` of the frame, the one the
induction carries; `LoadFitsLeaf` gives the `load` case.
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf)
open Equiv.Whole.RelF4 (KeepS GlobPtrs vrun_bind_ret vrun_ret_ret vrun_eou_ret vrun_lread_ret
  vrun_gread_ret)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A non-call instruction keeps the top frame's locals fitting its definition**: at a `Reach6`
position of a typed F4/F5 program with `CorrP`, whose top frame belongs to the live definition `d`
(block map, `cur` reachable) and whose locals fit `tyEnv q d`, the run of a non-call head
instruction (`VStep.instr`) ends in a state whose locals fit `tyEnv q d`. -/
def InstrStepFits : Prop :=
  LoadFitsLeaf →
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos)
    (d : definition dtyp (cfg dtyp)) (i : VInstrT) (c : code dtyp) (s' : FusedS), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → d ∈ (Equiv.Corr.lower p).m_definitions →
    x.top.bmap = ocfg_map (blks (df_instrs d)) → liveD (Equiv.Corr.lower p) d = true →
    x.top.cur ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) →
    EnvFits (tyEnv (Equiv.Corr.lower p) d) (Equiv.Sim.VInstr.locals x.st) →
    x.top.code = i :: c → Equiv.Whole.RunHypF3.isCall i = false →
    Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () s' →
    EnvFits (tyEnv (Equiv.Corr.lower p) d) (Equiv.Sim.VInstr.locals s')

/-! ## The run invariant of `localsFit_of_leaves`

`LocalsInv q x`: the top frame belongs to a live definition `d` (block map, `cur` reachable) whose
environment its locals fit (`TopOk`), and the callers form a chain (`StackOk`): each caller frame
belongs to a live definition `dc` whose environment its locals at the call fit, its `cur` block holds
the `call` of the frame above (by that frame's definition's name `g`), and its continuation is that
instruction's `callPost`. The definitions are carried, not recovered from block maps: two
definitions may share one. -/

/-- The top frame of `x` belongs to the live definition `d`, and its locals fit `tyEnv q d`. -/
def TopOk (q : mcfg dtyp) (x : VPos) (d : definition dtyp (cfg dtyp)) : Prop :=
  d ∈ q.m_definitions ∧ x.top.bmap = ocfg_map (blks (df_instrs d)) ∧ liveD q d = true ∧
    x.top.cur ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) ∧
    EnvFits (tyEnv q d) (Equiv.Sim.VInstr.locals x.st)

/-- The caller `c` belongs to the live definition `dc`, its locals at the call fit `tyEnv q dc`,
and it called `@g` from its `cur` block with the continuation `callPost` of that `call`. -/
def CallerOk (q : mcfg dtyp) (g : function_id) (c : Equiv.Whole.RunHypF3.VCaller)
    (dc : definition dtyp (cfg dtyp)) : Prop :=
  dc ∈ q.m_definitions ∧ c.frm.bmap = ocfg_map (blks (df_instrs dc)) ∧ liveD q dc = true ∧
    c.frm.cur ∈ reachIds (blks (df_instrs dc)) (init (df_instrs dc)) ∧
    EnvFits (tyEnv q dc) (Equiv.Sim.VInstr.locals c.st) ∧
    ∃ (id : instr_id) (dt : dtyp) (argsE : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
      (b : block dtyp), RM.find c.frm.cur c.frm.bmap = some b ∧
      ((id, INSTR_Call (dt, EXP_Ident (ID_Global g)) argsE anns obs), md) ∈ b.blk_code ∧
      c.kV = Equiv.Sim.Call.callPost id dt anns md

/-- The caller chain: the first caller called `@g`, and each next one called the one before. -/
def StackOk (q : mcfg dtyp) : function_id → List Equiv.Whole.RunHypF3.VCaller → Prop
  | _, [] => True
  | g, c :: cs => ∃ dc, CallerOk q g c dc ∧ StackOk q (dc_name (df_prototype dc)) cs

/-- **The invariant of `localsFit_of_leaves`.** -/
def LocalsInv (q : mcfg dtyp) (x : VPos) : Prop :=
  ∃ d, TopOk q x d ∧ StackOk q (dc_name (df_prototype d)) x.callers

/-! ## The call and return steps -/

/-- **A call's entry frame fits its callee**: at a `Reach6` position whose
top frame belongs to `d` (`TopOk`) and whose head is a call of the definition `dfg`, with argument
values `dvs` (`CallPin`'s data), the callee's entry locals (`callSt`'s `argFrame`) fit
`tyEnv q dfg`. -/
def CallEntryFits : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos)
    (d dfg : definition dtyp (cfg dtyp)) (id : instr_id) (dt : dtyp)
    (argsE : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
    (c : code dtyp), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → TopOk (Equiv.Corr.lower p) x d →
    x.top.code = ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE
      anns obs), md) :: c →
    dfg ∈ (Equiv.Corr.lower p).m_definitions →
    Equiv.Corr.Forall2 (fun (a : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
      EvalTo F (some a.1.1) a.1.2 x.st dv) argsE dvs →
    EnvFits (tyEnv (Equiv.Corr.lower p) dfg)
      (Equiv.Sim.VInstr.locals (callSt x.st dfg (Equiv.Sim.Call.callArgs argsE dvs)))

/-- **A return writes a fitting value to its caller**: at a `Reach6`
position whose top frame belongs to `d` (`TopOk`) and returns `v` (`VStep.ret`), to a caller `c`
that called `d`'s name (`CallerOk`), the run of `c`'s continuation ends in a state whose locals fit
the caller's environment. `RetEvalLeaf` and `RetVoidLeaf` are premises. -/
def RetStepFits : Prop :=
  RetEvalLeaf → RetVoidLeaf →
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos)
    (c : Equiv.Whole.RunHypF3.VCaller) (cs : List Equiv.Whole.RunHypF3.VCaller)
    (d dc : definition dtyp (cfg dtyp)) (s2 s3 : FusedS) (v : dvalue) (fm : Frame), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → x.callers = c :: cs → TopOk (Equiv.Corr.lower p) x d →
    CallerOk (Equiv.Corr.lower p) (dc_name (df_prototype d)) c dc →
    x.top.code = [] →
    Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 →
    Equiv.Whole.RunHypF3.RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 →
    EnvFits (tyEnv (Equiv.Corr.lower p) dc) (Equiv.Sim.VInstr.locals s3)

/-! ## The entry, jump and library steps -/

/-- **`@main`'s entry frame is typed**: the entry position of `VMainEntry` at `ArgsPin`'s arguments
has a top frame that belongs to a live definition whose environment its locals fit. -/
def EntryFits : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (fv : dvalue)
    (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : VPos), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Equiv.Whole.RunHypF3.VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 →
    Equiv.Whole.RunHypF3.ArgsPin a → ∃ d, TopOk (Equiv.Corr.lower p) x0 d

/-- **A jump keeps the top frame typed** (`VStep.jump`): the target is reachable and the locals
after its `φ`s fit `tyEnv q d`. `PhiRunLeaf` is a premise. -/
def JumpStepFits : Prop :=
  PhiRunLeaf →
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos)
    (d : definition dtyp (cfg dtyp)) (tgt : block_id) (b : block dtyp) (s' s'' : FusedS),
    CorrP p m → (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) →
    TyOkD (Equiv.Corr.lower p) = true → Reach6 p F x → TopOk (Equiv.Corr.lower p) x d →
    x.top.code = [] →
    Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s' →
    RM.find tgt x.top.bmap = some b →
    Equiv.Whole.RunHypF3.RunsTo F (denote_phis x.top.cur b.blk_phis) s' () s'' →
    tgt ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) ∧
      EnvFits (tyEnv (Equiv.Corr.lower p) d) (Equiv.Sim.VInstr.locals s'')

/-- **A library call keeps the top frame's locals fitting** (`LibCallStep`). `LibResultLeaf` is a
premise. -/
def LibStepFits : Prop :=
  LibResultLeaf →
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x y : VPos)
    (d : definition dtyp (cfg dtyp)), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → TopOk (Equiv.Corr.lower p) x d →
    VStep6 (Equiv.Corr.lower p) F x y → Equiv.Whole.GlueF4.LibCallStep F x y →
    Equiv.Whole.GlueF4.LibHeadOK (Equiv.Corr.lower p) x →
    EnvFits (tyEnv (Equiv.Corr.lower p) d) (Equiv.Sim.VInstr.locals y.st)

end Equiv.Whole.F6Typing
