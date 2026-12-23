import Equiv.Whole.UBFreeF4VecPadOnly
import Equiv.Whole.PrefixLockCodeSuffix

/-!
# (a): `VecPadOnly` preservation, per step kind (statements)

`VecPadOnly q V x` (`UBFreeF4AllocEndVecE`) is kept by each run-machine step, given the lowered
static condition `AllocEndVecElemD` (`allocEndVecElem` read on `mcfg dtyp`):

* (1) `vecPadOnly_mem_stmt`: `alloca`, `load` and `store`. An `alloca` binds a
  fresh aid, which joins `V` exactly at a `vecPadD` type (`allocaV`; `vecPadOnly_alloca` is the core).
* (2) `vecPadOnly_other_stmt`, `vecPadOnly_jump_stmt`, `vecPadOnly_lib_stmt`: every other non-call
  instruction, a jump with its φs, and a library step.
* (3) `vecPadOnly_call_stmt`, `vecPadOnly_ret_stmt`: a call's entry and a return.

Each takes the context `VPOCtx` (F4, `AllocEndVecElemD`, every frame's `bmap` is a definition's,
`CodeSuffix`, `GlobPtrs`, the top frame's terminator is its block's), the step's own premises (as in `VStep`/`LibCallStep`), `VStep4`'s
global-environment conjunct, and freshness (`AidFresh`) of an aid the step logs. The assembly
discharges `VPOCtx` and `AidFresh` along `Reach4`, and `KVPost` (the return
continuation only binds the call's result, `callPost`) from the caller pin.

`vecPadOnly_frame` (`UBFreeF4VecPadOnly`) is the expected core of (2), (3) and of `load`/`store`.
No `sorry`: these are `Prop` definitions; each `theorem … : …_stmt` is proved.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo logAfter isCall entryFrm LogE)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)

set_option autoImplicit false

/-! ## The lowered static condition -/

/-- `UBFreeF4.elemUseOk` on `instr dtyp`: one instruction's use of `%y`, a vecPad `alloca` of store
size `S`. A `load`/`store` through exactly `%y` of at most `S` bytes, with a stored value not
mentioning `%y`; any other instruction does not mention `%y`. -/
def elemUseOkD (y : local_id) (S : N) : instr dtyp → Bool
  | INSTR_Load u (_, EXP_Ident (ID_Local z)) _ =>
      !(z == y) || decide ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp u).toNat ≤ S.toNat)
  | INSTR_Store (u, v) (_, EXP_Ident (ID_Local z)) _ =>
      !Equiv.Corr.mentionsD y v &&
        (!(z == y) || decide ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp u).toNat ≤ S.toNat))
  | i => !Equiv.Corr.instrMentionsD y i

/-- `UBFreeF4.elemUsesOk` on `block dtyp`: every use of `%y` in `bs` is allowed, none is in a φ or a
terminator. -/
def elemUsesOkD (y : local_id) (S : N) (bs : List (block dtyp)) : Bool :=
  bs.all fun b =>
    !b.blk_phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => Equiv.Corr.mentionsD y e)) &&
    b.blk_code.all (fun ((_, i), _) => elemUseOkD y S i) &&
    !Equiv.Corr.termMentionsD y b.blk_term.1.2

/-- **`AllocEndVecElem` on the lowered program**: every vecPad `alloca %y` of a definition `d` is
used in `d`'s blocks only as `elemUsesOkD` allows. -/
def AllocEndVecElemD (q : mcfg dtyp) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ b ∈ (df_instrs d).blks, ∀ (y : raw_id) (t : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
    ((IId y, INSTR_Alloca t anns), md) ∈ b.blk_code → vecPadD t = true →
    elemUsesOkD y (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t) (df_instrs d).blks = true

/-- **The lowering stub** (leaf (0)): `allocEndVecElem p` gives
`AllocEndVecElemD (lower p)` on F4. Model: `UBFreeF4AllocSzOkE.alloca_lower`, `blockMentions_ft`. -/
def allocEndVecElemD_lower_stmt : Prop :=
  ∀ p : Equiv.Fragment.Prog, Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    AllocEndVecElemD (Equiv.Corr.lower p)

/-! ## The step context -/

/-- Every frame's block map is a definition's of `q`. -/
def FramesDef (q : mcfg dtyp) (x : VPos) : Prop :=
  ∀ fs ∈ frames x, ∃ d ∈ q.m_definitions, fs.1 = ocfg_map (blks (df_instrs d))

/-- The static and positional context of a step (assembly: `Reach4` and `InvXE`). -/
structure VPOCtx (q : mcfg dtyp) (x : VPos) : Prop where
  f4 : Equiv.Corr.InF4D q
  elem : AllocEndVecElemD q
  defs : FramesDef q x
  suffix : Equiv.Whole.PrefixLockCodeSuffix.CodeSuffix x
  globs : Equiv.Whole.RelF4.GlobPtrs q x
  /-- The top frame's terminator is its current block's (`PrefixLockNoInvoke.TermFrm x.top`;
  needed by `vecPadOnly_ret_stmt`). -/
  term : ∃ b, RM.find x.top.cur x.top.bmap = some b ∧ x.top.term = b.blk_term

/-- `aid` is fresh for `VecPadOnly`: not in `V`, in no local of any frame, in no global. -/
def AidFresh (V : N → Prop) (x : VPos) (aid : N) : Prop :=
  ¬ V aid ∧ (∀ fs ∈ frames x, ∀ z v, Maps.lookup z (locals fs.2) = some v → aid ∉ RelF3.dvAids v) ∧
    (∀ g v, Maps.lookup g (globals x.st) = some v → aid ∉ RelF3.dvAids v)

/-- `V` after the instruction `i` from `s`: an `alloca` at a `vecPadD` type adds the fresh aid
(`next_provenance`, `RunHypF3.logAfter_cases`); otherwise `V`. -/
def allocaV (V : N → Prop) (s : FusedS) (i : VInstrT) : N → Prop :=
  fun a => V a ∨ ∃ (y : raw_id) (t : dtyp) (anns : List (annotation dtyp)),
    i.1 = (IId y, INSTR_Alloca t anns) ∧
    a = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance ∧ vecPadD t = true

/-- `alloca`, `load` or `store`. -/
def memInstr (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Alloca _ _ | INSTR_Load _ _ _ | INSTR_Store _ _ _ => true
  | _ => false

/-! ## (1) `alloca`, `load`, `store` -/

/-- **(1)** A `VStep.instr` at an `alloca`/`load`/`store` keeps `VecPadOnly`, `V` growing by
`allocaV`. -/
def vecPadOnly_mem_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (fr : VFrm) (i : VInstrT) (c : code dtyp)
    (cs : List VCaller) (s s' : FusedS) (log log' : N → Option LogE),
    VPOCtx q ⟨fr, cs, s, log⟩ → fr.code = i :: c → memInstr i = true →
    RunsTo F (denote_instr i fr.va) s () s' → logAfter F i s s' log log' → s'.2.2 = s.2.2 →
    AidFresh V ⟨fr, cs, s, log⟩ (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance) →
    VecPadOnly q V ⟨fr, cs, s, log⟩ →
    VecPadOnly q (allocaV V s i) ⟨{ fr with code := c }, cs, s', log'⟩

/-! ## (2) other instructions, jumps with φs, library steps -/

/-- **(2a)** A `VStep.instr` at any other non-call instruction keeps `VecPadOnly` at `V`. -/
def vecPadOnly_other_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (fr : VFrm) (i : VInstrT) (c : code dtyp)
    (cs : List VCaller) (s s' : FusedS) (log log' : N → Option LogE),
    VPOCtx q ⟨fr, cs, s, log⟩ → fr.code = i :: c → memInstr i = false → isCall i = false →
    RunsTo F (denote_instr i fr.va) s () s' → logAfter F i s s' log log' → s'.2.2 = s.2.2 →
    VecPadOnly q V ⟨fr, cs, s, log⟩ → VecPadOnly q V ⟨{ fr with code := c }, cs, s', log'⟩

/-- **(2b)** A `VStep.jump` (terminator, then the target's φs) keeps `VecPadOnly`. -/
def vecPadOnly_jump_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (fr : VFrm) (cs : List VCaller) (s s' s'' : FusedS)
    (log : N → Option LogE) (tgt : block_id) (b : block dtyp),
    VPOCtx q ⟨fr, cs, s, log⟩ → fr.code = [] → RunsTo F (denote_terminator fr.term) s (.inl tgt) s' →
    RM.find tgt fr.bmap = some b → RunsTo F (denote_phis fr.cur b.blk_phis) s' () s'' →
    s''.2.2 = s.2.2 →
    VecPadOnly q V ⟨fr, cs, s, log⟩ → VecPadOnly q V ⟨⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩, cs, s'', log⟩

/-- **(2c)** A library step (`malloc`/`free`/`llvm.mem*`, `puts`/`putchar`) keeps `VecPadOnly` at `V`;
an aid it logs is fresh, and so is `next_provenance` (`malloc`'s result aid: the old log may already
hold the very entry `malloc` writes, so log-change freshness alone does not exclude it from `V`).
`LibTable` at `x`'s globals is `libIoTop_stmt`'s. -/
def vecPadOnly_lib_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (x x' : VPos),
    VPOCtx q x → Equiv.Whole.GlueF4.LibCallStep F x x' → Equiv.Whole.GlueF4.LibHeadOK q x →
    Equiv.Whole.GlueF4.LibTable q F x.st.2.2 →
    x'.st.2.2 = x.st.2.2 → (∀ aid, x'.log aid ≠ x.log aid → AidFresh V x aid) →
    AidFresh V x (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) →
    VecPadOnly q V x → VecPadOnly q V x'

/-! ## (3) call entry and return -/

/-- **(3a)** A call's entry, in the pinned form of `RunHypF3.CallPin` (callee named by the
instruction, arguments its operands' values from `x.st`, continuation `callPost`), keeps
`VecPadOnly` at `V`: the callee's locals are its arguments, and no operand of a call mentions a
vecPad `alloca` (`elemUseOkD`). The pin is needed: `VStep.call` alone does not tie `args` to the
operands. The assembly takes it from the walk's call step (`call_sim3`'s `hdvs`/`hpst`). -/
def vecPadOnly_call_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (x : VPos) (c : code dtyp) (id : instr_id) (dt : dtyp)
    (argsE : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
    (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp),
    VPOCtx q x →
    x.top.code = ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs), md) :: c →
    dfg ∈ q.m_definitions →
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
    Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
      Equiv.Whole.RunHypF3.EvalTo F (some p.1.1) p.1.2 x.st dv) argsE dvs →
    VecPadOnly q V x →
    VecPadOnly q V ⟨entryFrm dfg b0 (some (callVa x.st)),
      ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost id dt anns md, x.st⟩ :: x.callers,
      callSt x.st dfg (Equiv.Sim.Call.callArgs argsE dvs), x.log⟩

/-- The return continuation of a caller binds at most the returned value (`callPost`: `lwrite id rv`),
and keeps the globals. Discharged by the assembly from the caller pin (`CallerSim`'s `CallPrem`). -/
def KVPost (F : FTab) (c : VCaller) : Prop :=
  ∀ (v : dvalue) (s s' : FusedS), RunsTo F (c.kV (.inr v)) s () s' →
    s'.2.2 = s.2.2 ∧ ∀ z w, Maps.lookup z (locals s') = some w → Maps.lookup z (locals s) = some w ∨ w = v

/-- **(3b)** A `VStep.ret` keeps `VecPadOnly` at `V`: the returned value mentions no vecPad
`alloca` (`termMentionsD`), the callee's frame is dropped, the caller's is restored. -/
def vecPadOnly_ret_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (fr : VFrm) (c : VCaller) (cs : List VCaller)
    (s s2 s3 : FusedS) (log : N → Option LogE) (v : dvalue) (fm : Frame),
    VPOCtx q ⟨fr, c :: cs, s, log⟩ → KVPost F c →
    fr.code = [] → RunsTo F (denote_terminator fr.term) s (.inr v) s2 →
    s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
    RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 → s3.2.2 = s.2.2 →
    VecPadOnly q V ⟨fr, c :: cs, s, log⟩ → VecPadOnly q V ⟨c.frm, cs, s3, log⟩

end Equiv.Whole.UBFreeF4VecPadOnly
