import Equiv.Whole.LibOkExactReachCurL
import Equiv.Whole.CallSimRunF4
import Equiv.Whole.LockCallF4

/-!
# The pinned lock at `LibOk'`: the leaf statements and the dispatcher

`R_F4`'s witnesses are tied to LLVM2Lean's machine only through `cl.run`, which is not injective, so
`PinF4` at a successor cannot be recovered from a black-box `StepF4` into `R_F4`; every leaf is
**pinned**. Each leaf therefore
takes the segment's cursor at pinned witnesses, `MidBlockF4At … lb b isp isr ρ s ∧ CurL … ρ isr s`,
and concludes into the pinned relation `RPin` (`R_F4 ∧ PinF4`)
directly.

This file is the **single source of the leaf shapes**. Every leaf proves
the Prop below as stated.

- `WalkOut4At`: the pinned walk outcome (successor `MidBlockF4At ∧ CurL`, UB, or excused).
- `PinWalk4`: (iii) one straight-line instruction (`libIntr? i = none`); proved by
  `RelF4WalkPin.walk_step4_instr_pin` and `WalkPin4Sim.instr_sim4AP`.
- `PinWalkLib4`: (ii) one library intrinsic (`malloc`/`free`/`llvm.mem*`); `walk_step4_lib_pin`.
- `PinBlkWalk4`: (iii) a call-free stretch (`blk_walk4_P`, pinned);
  `RelF4LockPin.blk_walk4_PP` from `PinWalk4`, `PinWalkLib4`.
- `PinCallDef4`: (i) a call of a defined function, callee entry and resume;
  `LockCallF4.call_step4_def_pin`.
- `PinLibCall4`: (ii) a call of `puts`/`putchar`; `callAt4_pin`.
- `PinTerm4`: (iii) the terminator: return, UB, or jump into the next block's
  `AtBlockF4At ∧ CurL` (`curL_jump`).

The library leaves take `LibOkExactF4Stmt.LibCallOkAt` at their cursor (what `LibOk'` gives there:
`curOk_of_libOk'`, from `LibOkExactReachCurL.libCallOkAt_of_libOk'`).

**The dispatcher** `lockF4'_pin`: `RPin` is closed under `StepF4'` given the leaves at every segment
(`PinLeaves4`). Proof: `RelF4Lock.blockLockF4_of_sim_a`'s case split at pinned witnesses, with
`LockCallF4.atBlock_mid4_at` at a block entry, `PinBlkWalk4` to the first user call (or the end of
the block), `callOkD4`'s name clause to tell a defined callee from a declaration, and `stepF4'_pre`
to fold the stretch into the step. Leaf (i) is proved here (`leafF4_pinCallDef4`).
-/

namespace Equiv.Whole.LibOkExactLockGlue

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 StepF4' GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.LibOkExactF4Stmt (CurL AtBlockF4At MidBlockF4At PinF4 LibCallOkAt)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The pinned relation and the library premise -/

/-- **The pinned relation**: `R_F4` with `PinF4` beside it, at the start `(fL, argsL)` of
`startL`. -/
def RPin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) : MemMap → VPos → SegV → SegL → Prop :=
  fun μ x cv cl => R_F4 q ws m F genv o μ x cv cl ∧ PinF4 q ws m F genv o fL argsL μ x cv cl

/-- **`LibOk'` at every pinned cursor**: the per-call premise `LibCallOkAt` at every cursor that
`CurL` pins (of a segment whose function is `m`'s). -/
def CurOk (m : Module) (fL : FnId) (argsL : M (List Val)) (o : Orc) : Prop :=
  ∀ (cl : SegL) (lb : Label) (b : Block) (ρ : Env) (isr : List Inst) (s : St),
    m.funcs[cl.f]? = some cl.fn → CurL m fL argsL o cl lb b ρ isr s → LibCallOkAt m o cl.fn ρ isr s

/-- `CurOk` from `LibOk'` (`LibOkExactReachCurL.libCallOkAt_of_libOk'`). -/
theorem curOk_of_libOk' {m : Module} {file : String} {o : Orc} {fL : FnId} {argsL : M (List Val)}
    (hL : Equiv.Whole.LibOk' m file o) (hst : Equiv.Whole.startL m file = some (fL, argsL)) :
    CurOk m fL argsL o :=
  fun cl lb b ρ isr s hfn hC =>
    Equiv.Whole.LibOkExactReachCurL.libCallOkAt_of_libOk' m file o fL argsL cl lb b ρ isr s hL hst hfn hC

/-! ## The leaf statements

Every leaf takes LLVM2Lean's OS state unstarted at the
pinned block state (`s.os.started = false →`, right after `CurL`), as `PinF4` carries it, and the walk
outcome `WalkOut4At` gives it back at the successor's pinned state; `PinCallDef4`'s callee keeps it
(`GlueF4.CalleeKeep4Os`, `StepF4`'s `keepG`). The library output calls and the return read it at the
pinned state; `R_F4`'s `AtBlockF4Os`/`MidBlockF4Os` name it only at their own witnesses. -/

/-- **The pinned walk outcome** from `x` to the code `c` in block `lb` (`RelF4Lock.blk_walk4_a`'s outcomes with
the successor's `MidBlockF4` at pinned witnesses `isp' isr' ρ' s'` and the cursor `CurL` there), or
UB on both sides, or excused. -/
def WalkOut4At (q : mcfg dtyp) (m : Module) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc) (fL : FnId) (argsL : M (List Val)) (μ : MemMap) (x : VPos)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) (lb : Label) (b : Block) (c : code dtyp) : Prop :=
  (∃ μ' x' isp' isr' ρ' s', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') lb b isp' isr' ρ' s' ∧
      CurL m fL argsL o cl lb b ρ' isr' s' ∧ s'.os.started = false) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv

/-- **(iii) One straight-line instruction at a pinned cursor** (`RelF4WalkPin.walk_step4_instr_pin`'s
statement at the segment; its `hnf` comes from `nofrz_walk4`). -/
def PinWalk4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c → isUCall i = false →
    GlueF4.libIntr? i = none → WalkOut4At q m F genv o fL argsL μ x w d cv cl lb b c

/-- **(ii) One library intrinsic at a pinned cursor** (`malloc`/`free`/`llvm.mem*`;
`WalkLibF4.walk_step4_lib_a'` pinned), with `LibOk'`'s per-call premise at the cursor
(`LibCallOkAt`) in place of `hLO : ∀ n, o.int n ≠ 1`. -/
def PinWalkLib4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    LibCallOkAt m o cl.fn ρ isr s →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c → isUCall i = false →
    ∀ n : string, GlueF4.libIntr? i = some n → WalkOut4At q m F genv o fL argsL μ x w d cv cl lb b c

/-- **(iii) A call-free stretch at a pinned cursor** (`RelF4Lock.blk_walk4_a` pinned): from
`MidBlockF4At ∧ CurL` at `x` with `x.top.code = pre ++ rest` and no user call in `pre`, the walk
reaches `rest` in block `lb` with the cursor pinned there, or ends in UB or an excuse. Proved from
`PinWalk4` and `PinWalkLib4` by `blk_walk4_P`'s induction. -/
def PinBlkWalk4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    ∀ (pre rest : code dtyp), x.top.code = pre ++ rest → nUCalls pre = 0 →
    WalkOut4At q m F genv o fL argsL μ x w d cv cl lb b rest

/-- **(i) A call of a defined function at a pinned cursor** (`LockCallF4.call_step4_def_pin`'s
statement at the segment, `Ss := VSteps4 q F`, `S1 := VStep4 q F`): `StepF3G'` into `RPin`
(alternative 4: the callee's entry pair and every resumed pair pinned). -/
def PinCallDef4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    ∀ (id : instr_id) (dt : dtyp) (f : function_id)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' →
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (.EXP_Ident (.ID_Global f) : exp dtyp) = none →
      f ∈ Equiv.Corr.defNamesD q →
      Equiv.Whole.GlueF3.StepF3G' (GlueF4.VSteps4 q F) (GlueF4.VStep4 q F) F m o
        (RPin q ws m F genv o fL argsL) μ x cv cl (GlueF4.declFix m) GlueF4.CalleeKeep4Os
        (GlueF4.HeapRetLog4 q F)

/-- **(ii) A call of `puts`/`putchar` at a pinned cursor** (`RelF4.call_step4_lib_a` pinned), with
`LibOk'`'s per-call premise at the cursor (`LibCallOkAt`) in place of the pointwise environment
facts: `StepF4'` into `RPin` (in practice `ExcusedV4`, `LibStep` with the resumed pair pinned, or
`CallUb4`; no `ExcusedL4`). -/
def PinLibCall4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    LibCallOkAt m o cl.fn ρ isr s →
    ∀ (id : instr_id) (dt : dtyp) (f : function_id)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' →
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (.EXP_Ident (.ID_Global f) : exp dtyp) = none →
      f ∈ Equiv.Corr.declNamesD q →
      StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl

/-- **(iii) The terminator at a pinned cursor** (`RelF4.atTerm_step4_a` pinned): at the end of the
block's code (`x.top.code = []`; the rest of LLVM2Lean's block `isr` is then `[]`, from
`MidBlockF4At`'s `CodeRel`), `StepF4'` into `RPin`: a return, UB, or a jump into the next block's
`AtBlockF4At ∧ CurL` (`LibOkExactReachCurL.curL_jump`). -/
def PinTerm4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    x.top.code = [] →
    StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl

/-- The dispatcher's leaves at a segment. `PinWalk4` and `PinWalkLib4` are not conjuncts: they
enter through `PinBlkWalk4` (`RelF4LockPin.pinBlkWalk4`, from `PinWalk4`, `PinWalkLib4` and
`CurOk`). -/
def PinLeaves4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  PinBlkWalk4 q ws m F genv o fL argsL w d cv cl ∧ PinCallDef4 q ws m F genv o fL argsL w d cv cl ∧
    PinLibCall4 q ws m F genv o fL argsL w d cv cl ∧ PinTerm4 q ws m F genv o fL argsL w d cv cl

/-! ## The leaves at every F4 pair -/

/-- **A leaf family at every F4 pair**: the leaf `P` at every segment head (`HeadF1`) of every F4
pair (`CorrWith`, `InF4D`, `InF4L`), every function table, global environment, oracle and start
`(fL, argsL)` at which `LibOk'` holds at the pinned cursors (`CurOk`, which `lockF4'_pin` has from
`curOk_of_libOk'`). The `CurOk` premise is what `PinBlkWalk4` needs to feed `PinWalkLib4`. -/
def LeafF4 (P : mcfg dtyp → List FnWit → Module → Vellvm.Utils.IntMaps.IntMap function_denotation →
    rmap dvalue → Orc → FnId → M (List Val) → FnWit → VDef → SegV → SegL → Prop) : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module), CorrWith ws q m → InF4D q → InF4L m →
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
      (fL : FnId) (argsL : M (List Val)), CurOk m fL argsL o →
    ∀ (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL),
      HeadF1 q ws m F genv w d cv cl → P q ws m F genv o fL argsL w d cv cl

/-- **The pinned leaves at every F4 pair**: the one open input of the two locks
(`LibOkExactLockArgc.lockMainArgcF4'`, `LibOkExactLockMain0.lockMain0F4'`). -/
def PinLeavesF4Stmt : Prop := LeafF4 PinLeaves4

/-- **The combinator**: `PinLeavesF4Stmt` from the four leaf families, one per owner (the walk to the
first user call, the defined call, the library call, the terminator). -/
theorem pinLeavesF4_of (hW : LeafF4 PinBlkWalk4) (hC : LeafF4 PinCallDef4) (hL : LeafF4 PinLibCall4)
    (hT : LeafF4 PinTerm4) : PinLeavesF4Stmt :=
  fun q ws m hCo hD hLm F genv o fL argsL hOk w d cv cl hH =>
    ⟨hW q ws m hCo hD hLm F genv o fL argsL hOk w d cv cl hH,
      hC q ws m hCo hD hLm F genv o fL argsL hOk w d cv cl hH,
      hL q ws m hCo hD hLm F genv o fL argsL hOk w d cv cl hH,
      hT q ws m hCo hD hLm F genv o fL argsL hOk w d cv cl hH⟩

/-- **Leaf (i), the defined call**: `PinCallDef4` at every F4 pair, from
`LockCallF4.call_step4_def_pin` at `Ss := VSteps4`, `S1 := VStep4` (`pinCallDef4_of`). -/
theorem leafF4_pinCallDef4 : LeafF4 PinCallDef4 :=
  fun q ws m hC hD hL F genv o _ _ _ _ _ _ _ _ =>
    fun _ _ hH hS hG hGLog hLib _ _ _ _ _ _ hM hCur hos _ _ _ _ _ _ _ _ hcode hni hf =>
      LockCallF4.call_step4_def_pin q ws m F genv o
        (fun h => GlueF4.VSteps4.single h) (fun h => h) (fun h => GlueF4.VSteps4.genv_eq h)
        hC hD (Equiv.Corr.inF4aL_of_inF4L hL) hH hS hG hGLog hLib hM hCur hos _ _ _ _ _ _ _ _ hcode hni hf

/-! ## The dispatcher's pieces -/

/-- **A step from a later position of the same frame is a step from `x`, at `StepF4'`**
(`RelF4.stepF4_pre` over `StepF3G'`: the same proof, with the real-return premise of `call_sim`
passed through). -/
theorem stepF4'_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap} {x x' : VPos} {cv : SegV}
    {cl : SegL} (hxx : GlueF4.VSteps4 q F x x') (hc : x'.callers = x.callers)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    (hμ : μ.Le μ') (h : StepF4' F m o q R μ' x' cv cl) : StepF4' F m o q R μ x cv cl := by
  rcases h with h | ⟨y, hy, hs, hb⟩ | h | h
  · refine .inl ?_
    rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hmem, hSK, hFK, hKG, hAF', y, hy,
        hyc, hcode, hruns, hly, hLM, hSL, hAI, hLK⟩ |
      hub |
      ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
      ⟨y, hy, hs, hb⟩
    · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hmem, hSK, hFK, hKG, hAF',
        y, hxx.trans hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSL, hAI, hLK⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
        hxx.trans hs, hcc.trans hc, hlx.trans hlj, hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
        hxx.trans hs, by rw [hlen, hc], hlx.trans hl1, hent,
        fun μ' v w st2 fm s2 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
            obtain ⟨x2, hx2, hcx2, hr⟩ :=
              hres μ' v w st2 fm s2 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
            exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨y, hxx.trans hy, hs, hb⟩)))
  · exact .inr (.inl ⟨y, hxx.trans hy, hs, hb⟩)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2,
      h3, h4, h5, h6, h7, μ'', x'', hle, hs, hcc, hl, hR⟩ := h
    exact .inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1,
      s2, kL, h1, h2, h3, h4, h5, h6, h7, μ'', x'', hμ.trans hle, hxx.trans hs, hcc.trans hc,
      hlx.trans hl, hR⟩))
  · exact .inr (.inr (.inr h))

/-- **The user call at a pinned cursor**: a defined callee (`PinCallDef4`) or a declaration
(`PinLibCall4`), by `callOkD4`'s name clause (as `RelF4.call_step4_a`). -/
theorem call_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hD : InF4D q) {fL : FnId} {argsL : M (List Val)} (hOk : CurOk m fL argsL o)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hCur : CurL m fL argsL o cl lb b ρ isr s) (hos : s.os.started = false)
    (hDef : PinCallDef4 q ws m F genv o fL argsL w d cv cl)
    (hLibC : PinLibCall4 q ws m F genv o fL argsL w d cv cl)
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl := by
  have hM' := hM
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE,
    hV, hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, -⟩ := hM'
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hH.2.1
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0, ← hpcode, hcode]; simp
  have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  match fe, hok with
  | .EXP_Ident (.ID_Global f), hok =>
    simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hok
    rcases hok.1.1.1.1.1.1.1.1 with hfd | hfl
    · exact .inl (hDef μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos id dt f args anns obs md
        rest' hcode hni hfd)
    · exact hLibC μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos (hOk cl lb b ρ isr s hH.1 hCur)
        id dt f args anns obs md rest' hcode hni hfl

/-- **The block step at a pinned cursor** (`RelF4Lock.blockLockF4_of_sim_a` at pinned witnesses): from
`MidBlockF4At ∧ CurL`, the stretch to the first user call (or to the end of the block's code) by
`PinBlkWalk4`, then the call (`call_pin`) or the terminator (`PinTerm4`), folded by `stepF4'_pre`. -/
theorem blockLock_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hD : InF4D q) {fL : FnId} {argsL : M (List Val)} (hOk : CurOk m fL argsL o)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hCur : CurL m fL argsL o cl lb b ρ isr s) (hos : s.os.started = false)
    (hP : PinLeaves4 q ws m F genv o fL argsL w d cv cl) :
    StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl := by
  obtain ⟨hW, hDef, hLibC, hTerm⟩ := hP
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none ∧ nUCalls pre = 0
  · obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hni, hnc⟩ := hc
    rcases hW μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos pre _ hcode hnc with
      ⟨μ', x', isp', isr', ρ', s', hμ, hxx, hcx, hlx, hcode', hS', hM', hCur', hos'⟩ | hub | hex
    · exact stepF4'_pre hxx hcx hlx hμ
        (call_pin q ws m F genv o hD hOk hH hS' (globalsInv_mono hμ hG)
          (GlueF4.globalsLogInv_mono hμ hGLog) hLib hM' hCur' hos' hDef hLibC id dt fe args anns obs md
          rest' hcode' hni)
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)
  · rcases hW μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos x.top.code [] (by simp)
        (nUCalls_eq_zero_of_noCall _ hc) with
      ⟨μ', x', isp', isr', ρ', s', hμ, hxx, hcx, hlx, hcode', hS', hM', hCur', hos'⟩ | hub | hex
    · exact stepF4'_pre hxx hcx hlx hμ
        (hTerm μ' x' hH hS' (globalsInv_mono hμ hG) (GlueF4.globalsLogInv_mono hμ hGLog) hLib
          lb b isp' isr' ρ' s' hM' hCur' hos' hcode')
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)

/-! ## The dispatcher -/

/-- **The pinned lock's closure** (the dispatcher): `RPin` is closed under `StepF4'`, given the
leaves at every segment (`PinLeaves4`) and `LibOk'` at the pinned cursors (`CurOk`, from
`curOk_of_libOk'`). `PinF4`'s pinned witnesses (a block entry by `LockCallF4.atBlock_mid4_at`, or the middle of
a block) are the ones the leaves read. -/
theorem lockF4'_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hD : InF4D q) {fL : FnId} {argsL : M (List Val)} (hOk : CurOk m fL argsL o)
    (hP : ∀ w d cv cl, HeadF1 q ws m F genv w d cv cl → PinLeaves4 q ws m F genv o fL argsL w d cv cl) :
    ∀ μ x cv cl, RPin q ws m F genv o fL argsL μ x cv cl →
      StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl := by
  intro μ x cv cl ⟨hR, hPin⟩
  obtain ⟨hS, -, -, -, hG, hGLog, hLib, -⟩ := hR
  obtain ⟨d, w, hH, ⟨lb, b, ρ, s, hA, hCur, hos⟩ | ⟨lb, b, isp, isr, ρ, s, hM, hCur, hos⟩⟩ := hPin
  · exact blockLock_pin q ws m F genv o hD hOk hH hS hG hGLog hLib
      (LockCallF4.atBlock_mid4_at q ws m F genv o hH hA) hCur hos (hP w d cv cl hH)
  · exact blockLock_pin q ws m F genv o hD hOk hH hS hG hGLog hLib hM hCur hos (hP w d cv cl hH)

/-- **The dispatcher at an F4 pair, from `PinLeavesF4Stmt`** (what both locks use). -/
theorem lockF4'_pinF4 (hP : PinLeavesF4Stmt) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {fL : FnId} {argsL : M (List Val)} (hOk : CurOk m fL argsL o) :
    ∀ μ x cv cl, RPin q ws m F genv o fL argsL μ x cv cl →
      StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl :=
  lockF4'_pin q ws m F genv o hD hOk (fun w d cv cl hH => hP q ws m hC hD hL F genv o fL argsL hOk w d cv cl hH)

end Equiv.Whole.LibOkExactLockGlue
