import Equiv.Whole.RelF4LockPinExamples
import Equiv.Whole.CallCurPin
import Equiv.Whole.OutTickAtCorpusExamples
import Equiv.Whole.LibOkExactLockPinWitExamples

/-!
# Rule 6 for `CallCurPin.leafPinPuts4` at a reached cursor of `puts.ll`

The `puts` leaf of `CallCurPin` (`leafPinPuts4 : LeafF4 PinPuts4`) had its non-vacuity only through
`PinLibCall4`'s cursor premises on `putchar` programs. Here it is applied at a pinned cursor reached
on `puts.ll` (`puts(@msg)` with `@msg = c"hi\00"`, then `ret i32 0`).

* **The witness** `PinWitP o`: at `@main()`'s real entry (Vellvm's `entry_main0_F4`, LLVM2Lean's
  `initModule`), `HeadF1`, `SegAt`, the globals invariants, `LibTable`, `MidBlockF4At` and `CurL`
  hold together at block `0`, `isp = []`, `isr = bW.insts` (the first instruction is
  `%r = call i32 @puts(ptr @msg)`), `ρ = #[]`, `s = sE o`. It is
  `RelF4LockPinExamples.pinMid_entry0_real` at `puts.ll` with `initModule`'s final state pinned
  (`sI o`, `init_eq`), at every oracle where `initModule` returns (`pinWitP_o2`, `pinWitP_oA`).
* **`LibCallOkAt` at the cursor.**
  - Instance: at `o2`, `LibOk'` holds (`OutTickAtCorpusExamples.libOk'_puts`), so `CurOk` and then
    `LibCallOkAt` hold at the cursor (`curOk_P_o2`, `libCallOkAt_P_o2`).
  - Mutation: at `oA` (answers `3`, `outAct 3 = abort`), the same cursor is reached and
    `LibCallOkAt` fails there (`not_libCallOkAt_P_oA`). The environment frame the cursor's call
    enters is `OutTickAtCorpusExamples.EP` at `sP` (`frame_P`, `sE_oA`), the reached `puts` frame
    where `PutsFrame` holds and `LibStepOk` fails at `oA` (`not_libStepOk_P_oA`). So `CurOk` fails
    at `oA` (`not_curOk_P_oA`).
* **The leaf at the cursor** (`o2`): the head instruction is a call of the declared `puts`
  (`code_W`, `decl_puts`), not of a defined function (`not_def_puts`). Every premise of `PinPuts4`
  holds, and `leafPinPuts4` gives `StepF4'` into `RPin` there (`pinPuts4_step_P`). Its `LibCallOkAt`
  premise is false at the same cursor at `oA` (`not_libCallOkAt_P_oA`).
* **The `putchar` leaf at a reached cursor** (`pinPutchar4_step_W`):
  `LibOkExactLockPinWitExamples.pinLibCall4_step_W` (the reached entry cursor of `putchar.ll`,
  `o2`) applied to `LibCallPin4.leafPinLibCall4_of leafPinPutchar4 leafPinPuts4`.
  The mutation is that file's `not_libCallOkAt_W_oA` (same cursor, `oA`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.CallCurPinCorpusExamples

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExact
open Equiv.Whole.GlueF1 (entryMainV SegL)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF4 (R_F4 InvF4)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable GlobalsLogInv StepF4')
open Equiv.Whole.LibOkExactF4Stmt (MidBlockF4At CurL LibCallOkAt hideIf_false)
open Equiv.Whole.LibOkExactLockGlue (RPin CurOk curOk_of_libOk')
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.ExamplesRunF4 (F4_putsP F4_putsV F4_putsM inF4_F4_puts lower_F4_puts corrP_F4_puts
  scalarParams_F4_puts start_F4_puts)
open Equiv.Whole.OutTickAtCorpusExamples (EP sP putsD libOk'_puts puts_frameP cStrOk_oA abort_P_oA)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The correspondence data of `puts.ll` -/

/-- The correspondence witnesses of `puts.ll` (`inferWits`). -/
def putsW : List FnWit :=
  match Equiv.Corr.inferWits F4_putsV F4_putsM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_puts : CorrWith putsW F4_putsV F4_putsM :=
  Equiv.Corr.corrWith?_sound (by
    have h : (Equiv.Corr.corrWith? putsW F4_putsV F4_putsM).toBool = true := by decide +kernel
    revert h; cases Equiv.Corr.corrWith? putsW F4_putsV F4_putsM <;> simp [Except.toBool])

/-- Vellvm's `@main` (definition `0`). -/
def mainDef : VDef := F4_putsV.m_definitions[0]!
/-- Its entry block. -/
def b0 : block dtyp := (blks (df_instrs mainDef))[0]!
/-- LLVM2Lean's `@main` (function `0`). -/
def mainFn : Func := F4_putsM.funcs[0]!

set_option maxRecDepth 10000 in
theorem mainDef_get : F4_putsV.m_definitions[0]? = some mainDef := rfl

set_option maxRecDepth 10000 in
theorem hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 := rfl

/-- The argument of the call, `ptr @msg`. -/
def argMsg : (dtyp × exp dtyp) × List param_attr :=
  ((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string% "msg")))), [])

set_option maxRecDepth 10000 in
/-- `@main`'s entry block starts with `%r = call i32 @puts(ptr @msg)`. -/
theorem b0_code : ∃ md rest, b0.blk_code = (((IId (Name (string% "r"))), INSTR_Call (DTYPE_Base (DTYPE_I 32),
    EXP_Ident (ID_Global (Name (string% "puts")))) [argMsg] [] []), md) :: rest := ⟨_, _, rfl⟩

/-! ## `initModule`'s final state, pinned -/

/-- `initModule`'s run on `puts.ll`. -/
def initR (o : Orc) : T Event (Except Outcome Unit × St) :=
  haveI : Who := Who.main; (initModule F4_putsM : M Unit).run o { mem := Mem.empty }

/-- Its final state. -/
def sI (o : Orc) : St := match initR o with | .ret _ (.ok (), s) => s | _ => { mem := Mem.empty }

/-- It returns, with no event. -/
def initOk (o : Orc) : Bool := match initR o with | .ret [] (.ok (), _) => true | _ => false

theorem init_eq {o : Orc} (h : initOk o = true) : initR o = .ret [] (.ok (), sI o) := by
  unfold initOk at h; unfold sI; split at h <;> simp_all

abbrev o2 : Orc := LibOkExactF4StmtExamples.o2
abbrev oA : Orc := LibOkExactF4StmtExamples.oA

theorem initOk_o2 : initOk o2 = true := by decide +kernel
theorem initOk_oA : initOk oA = true := by decide +kernel

/-! ## The witness -/

/-- `main`'s entry block. -/
def bW : Block := mainFn.blocks[0]!
/-- The cursor's state: `main` entered after `initModule`. -/
def sE (o : Orc) : St := haveI : Who := Who.main; enterSt {} 0 (mainFn.attrs.meet {}) (sI o)
/-- LLVM2Lean's segment at the entry (`entryL4`, fuel `n`). -/
def clW (o : Orc) (n : Nat) : SegL := GlueF4.entryL4 F4_putsM o 0 mainFn [] (sI o) n

theorem bW_get : mainFn.blocks[0]? = some bW := by
  show mainFn.blocks[0]? = some mainFn.blocks[0]!
  have h : mainFn.blocks.size = 1 := by decide +kernel
  rw [getElem!_pos mainFn.blocks 0 (by omega), getElem?_pos mainFn.blocks 0 (by omega)]

theorem mainFn_get : F4_putsM.funcs[0]? = some mainFn := by
  show F4_putsM.funcs[0]? = some F4_putsM.funcs[0]!
  have h : F4_putsM.funcs.size = 1 := by decide +kernel
  rw [getElem!_pos F4_putsM.funcs 0 (by omega), getElem?_pos F4_putsM.funcs 0 (by omega)]

/-- **The pinned witness** on `puts.ll` at oracle `o`: the premises the pinned leaves read, together,
at `main`'s entry cursor (block `0`, `isp = []`, `isr = bW.insts`, `ρ = #[]`, `s = sE o`). -/
def PinWitP (o : Orc) : Prop :=
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
    (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit),
    HeadF1 F4_putsV putsW F4_putsM F s0.2.2 w d (entryMainV mainDef b0 s0 σ2 va) (clW o n) ∧
    SegAt F (entryMainV mainDef b0 s0 σ2 va) (mainPos0 mainDef b0 s0 σ2 va) ∧
    GlobalsInv μ0 F4_putsV s0.2.2 (clW o n).s0 ∧
    GlobalsLogInv μ0 F4_putsV s0.2.2 (clW o n).s0.mem ∧
    LibTable F4_putsV F s0.2.2 ∧
    MidBlockF4At F4_putsV μ0 F F4_putsM o s0.2.2 w d (Equiv.Corr.deadF4 F4_putsV d)
      (entryMainV mainDef b0 s0 σ2 va) (clW o n)
      (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 mainDef b0 s0 σ2 va) (clW o n))
      (some (mainPos0 mainDef b0 s0 σ2 va)) 0 bW [] bW.insts #[] (sE o) ∧
    CurL F4_putsM 0 (pure []) o (clW o n) 0 bW #[] bW.insts (sE o)

set_option maxRecDepth 10000 in
/-- **The witness holds** wherever `initModule` returns (`RelF4LockPinExamples.pinMid_entry0_real`
at `puts.ll`). -/
theorem pinWitP (o : Orc) (hi : initOk o = true) : PinWitP o := by
  have h := RelF4LockPinExamples.pinMid_entry0_real F4_putsP F4_putsM inF4_F4_puts
    scalarParams_F4_puts corrP_F4_puts putsW (lower_F4_puts ▸ corrWith_puts) mainDef 0
    mainFn (by rw [lower_F4_puts]; exact mainDef_get)
    (by rw [lower_F4_puts]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_puts]; decide +kernel) (by decide +kernel) (by rw [lower_F4_puts]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel) o
  rw [lower_F4_puts] at h
  obtain ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hrun, hb, hH, hS, hG, hGL, hLib, hM, hCur⟩ := h
  have he : (T.ret [] (.ok (), s1) : T Event (Except Outcome Unit × St)) = .ret [] (.ok (), sI o) :=
    hrun.symm.trans (init_eq hi)
  cases he
  rw [bW_get] at hb
  cases hb
  exact ⟨F, s0, σ2, va, μ0, n, d, w, hH, hS, hG, hGL, hLib, hM, hCur⟩

theorem pinWitP_o2 : PinWitP o2 := pinWitP o2 initOk_o2

/-- The OS state is not started at the cursor's state at `o2` (`initModule` and `enterSt` make no
system call; evaluated). -/
theorem sE_os_o2 : (sE o2).os.started = false := by decide +kernel
theorem pinWitP_oA : PinWitP oA := pinWitP oA initOk_oA

/-! ## `LibCallOkAt` at the cursor: the instance at `o2` -/

theorem curOk_P_o2 : CurOk F4_putsM 0 (pure []) o2 := curOk_of_libOk' libOk'_puts start_F4_puts

/-- **Instance**: at `o2`, `LibCallOkAt` at the witness cursor. -/
theorem libCallOkAt_P_o2 : LibCallOkAt F4_putsM o2 mainFn #[] bW.insts (sE o2) := by
  obtain ⟨_, _, _, _, _, n, _, _, _, _, _, _, _, _, hCur⟩ := pinWitP_o2
  exact curOk_P_o2 (clW o2 n) 0 bW #[] bW.insts (sE o2) mainFn_get hCur

/-! ## The mutation: `LibCallOkAt` fails at `oA`, at the same cursor -/

/-- The call `%r = call i32 @puts(ptr @msg)`. -/
def cW : Call := match bW.insts with | .call c :: _ => c | _ => default

theorem bW_insts : bW.insts = .call ⟨.external 0, cW.fty, cW.args, {}, {}, .none, {}, cW.cc⟩ ::
    bW.insts.drop 1 := by rfl
theorem cW_args : cW.args.length = 1 := by decide +kernel

/-- `@msg`'s address at the cursor (the argument the call passes). -/
def vMsg : Val := match EP.args with | [v] => v | _ => default

/-- The argument's evaluation at the cursor, at `oA`. -/
def evalR : T Event (Except Outcome Val × St) :=
  haveI : Who := Who.main; ((cW.args[0]!).val.eval (#[] : Env) : M Val).run oA (sE oA)

/-- It returns `vMsg` with no event and no state change. -/
def evalChk : Bool :=
  match evalR with
  | .ret [] (.ok v, s) => decide (v = vMsg) && decide (s = sE oA)
  | _ => false

theorem evalChk_true : evalChk = true := by decide +kernel

theorem eval_msg : (haveI : Who := Who.main; ((cW.args[0]!).val.eval (#[] : Env) : M Val).run oA (sE oA))
    = .ret [] (.ok vMsg, sE oA) := by
  have h := evalChk_true
  show evalR = _
  unfold evalChk at h
  split at h
  · next v s heq =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [heq, h.1, h.2]
  · simp at h

theorem plain_msg : (haveI : Who := Who.main; LibCallL4.PlainVAt oA (sE oA) vMsg) := by
  letI : Who := Who.main
  have h : vMsg = .ptr (.val OutTickAtCorpusExamples.qP) := by decide +kernel
  rw [h]; exact LibCallL4.plainVAt_ptr (by decide +kernel)

/-- The cursor's state at `oA` is the reached `puts` frame's state (`OutTickAtCorpusExamples.sP`). -/
theorem sE_oA : sE oA = sP := by decide +kernel

def atW : FnAttrs := (F4_putsM.decls[0]!).attrs.meet {}
/-- The environment frame the cursor's call enters. -/
def EW : EnvFrame := { decl := 0, args := [vMsg], argTys := cW.args.map (·.ty), attrs := atW }

/-- It is the reached `puts` frame `EP`. -/
theorem frame_P : EW = EP := by decide +kernel

/-- **Mutation**: at `oA`, `LibCallOkAt` is false at the witness cursor (reached at `oA` too,
`pinWitP_oA`): the call enters `EP` at `sP`, where `PutsFrame` holds and `puts`' first environment
answer is `abort`. -/
theorem not_libCallOkAt_P_oA : ¬ LibCallOkAt F4_putsM oA mainFn #[] bW.insts (sE oA) := by
  intro h
  obtain ⟨st, hst⟩ := h 0 (F4_putsM.decls[0]!) cW.fty cW.args .none cW.cc (bW.insts.drop 1)
    [vMsg] bW_insts
    (fun h => by cases h) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [cW_args]; rfl)
    (by
      intro p hp
      have hz : cW.args.zip [vMsg] = [(cW.args[0]!, vMsg)] := by decide +kernel
      rw [hz, List.mem_singleton] at hp
      subst hp
      exact ⟨eval_msg, plain_msg⟩)
    [] (sE oA) (hideIf_false _ _ _ _)
  replace hst : LibStepOk F4_putsM oA (.exec (.env EW) st, sE oA) := hst
  rw [frame_P, sE_oA] at hst
  exact (OutTickAt.libStepOk_puts (puts_frameP oA cStrOk_oA) hst).noAbort abort_P_oA

/-- **Mutation**: `CurOk` fails on `puts.ll` at `oA`, at the witness cursor. -/
theorem not_curOk_P_oA : ¬ CurOk F4_putsM 0 (pure []) oA := by
  intro h
  obtain ⟨_, _, _, _, _, n, _, _, _, _, _, _, _, _, hCur⟩ := pinWitP_oA
  exact not_libCallOkAt_P_oA (h (clW oA n) 0 bW #[] bW.insts (sE oA) mainFn_get hCur)

/-! ## The `puts` leaf at the witness -/

theorem inF4D_puts : InF4D F4_putsV :=
  lower_F4_puts ▸ Equiv.Corr.lower_F4 F4_putsP inF4_F4_puts
theorem inF4L_puts : InF4L F4_putsM :=
  Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 F4_putsP inF4_F4_puts) inF4_F4_puts
    scalarParams_F4_puts corrP_F4_puts

theorem nm_puts : Name (string% "puts") = Equiv.FragX.nm "puts" := by decide +kernel

/-- The witness's head instruction: `%r = call i32 @puts(ptr @msg)`. -/
theorem code_W (s0 : FusedS) (σ2 : state) (va : ptr) :
    ∃ md rest', (mainPos0 mainDef b0 s0 σ2 va).top.code =
      ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
        EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [argMsg] [] []), md) :: rest' := by
  obtain ⟨md, rest, hc⟩ := b0_code
  rw [nm_puts] at hc
  exact ⟨md, rest, hc⟩

theorem decl_puts : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD F4_putsV := by
  rw [← nm_puts]; decide +kernel
/-- **Mutation** (the leaf split): `puts` is not a defined function, so the call goes to the
library leaf (`PinLibCall4`, here `PinPuts4`), not to `PinCallDef4`. -/
theorem not_def_puts : Equiv.FragX.nm "puts" ∉ Equiv.Corr.defNamesD F4_putsV := by
  rw [← nm_puts]; decide +kernel

/-- **Instance (`leafPinPuts4`)**: every premise of `PinPuts4` holds at the witness at `o2`, so
`CallCurPin.leafPinPuts4` steps there: `StepF4'` into `RPin`. Its `LibCallOkAt` premise fails at the
same cursor at `oA` (`not_libCallOkAt_P_oA`). -/
theorem pinPuts4_step_P :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (μ0 : MemMap) (n : Nat),
      StepF4' F F4_putsM o2 F4_putsV (RPin F4_putsV putsW F4_putsM F s0.2.2 o2 0 (pure []))
        μ0 (mainPos0 mainDef b0 s0 σ2 va) (entryMainV mainDef b0 s0 σ2 va) (clW o2 n) := by
  obtain ⟨F, s0, σ2, va, μ0, n, d, w, hH, hS, hG, hGL, hLib, hM, hCur⟩ := pinWitP_o2
  obtain ⟨md, rest', hc⟩ := code_W s0 σ2 va
  exact ⟨F, s0, σ2, va, μ0, n,
    CallCurPin.leafPinPuts4 F4_putsV putsW F4_putsM corrWith_puts inF4D_puts inF4L_puts F s0.2.2 o2 0
      (pure []) curOk_P_o2 w d _ _ hH μ0 _ hH hS hG hGL hLib 0 bW [] bW.insts #[] (sE o2) hM hCur
      sE_os_o2 libCallOkAt_P_o2 _ _ _ _ _ md rest' hc decl_puts⟩

/-- **Instance (`leafPinPutchar4`, through `PinLibCall4`)**: at the reached entry cursor of
`putchar.ll` at `o2` (`LibOkExactLockPinWitExamples.PinWitF4`), the library leaf
assembled from the two leaves (`LibCallPin4.leafPinLibCall4_of leafPinPutchar4
leafPinPuts4`) steps: `StepF4'` into `RPin`. Its `LibCallOkAt` premise is false at the same cursor at
`oA` (`LibOkExactLockPinWitExamples.not_libCallOkAt_W_oA`). -/
theorem pinPutchar4_step_W :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (μ0 : MemMap) (n : Nat),
      StepF4' F ExamplesRunF4.F4_putcharM LibOkExactLockPinWitExamples.o2 ExamplesRunF4.F4_putcharV
        (RPin ExamplesRunF4.F4_putcharV PrefixLockLibLegExamples.putcharW ExamplesRunF4.F4_putcharM F
          s0.2.2 LibOkExactLockPinWitExamples.o2 0 (pure []))
        μ0 (mainPos0 PrefixLockLibLegExamples.mainDef PrefixLockLibLegExamples.b0 s0 σ2 va)
        (entryMainV PrefixLockLibLegExamples.mainDef PrefixLockLibLegExamples.b0 s0 σ2 va)
        (LibOkExactLockPinWitExamples.clW LibOkExactLockPinWitExamples.o2 n) :=
  LibOkExactLockPinWitExamples.pinLibCall4_step_W
    (LibCallPin4.leafPinLibCall4_of CallCurPin.leafPinPutchar4 CallCurPin.leafPinPuts4)

end Equiv.Whole.CallCurPinCorpusExamples
