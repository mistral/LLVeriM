import Equiv.Whole.RelF4LockPinExamples
import Equiv.Whole.LibOkExactLockGlueExamples
import Equiv.Whole.PrefixLockLibLegExamples
import Equiv.Whole.LockCallF4Examples

/-!
# Rule 6 for the pinned leaves at a reached entry: `PinWitF4` on `putchar.ll`

The `Pin*` leaves of `LibOkExactLockGlue` had no instance at a reached head.

* **The witness** `PinWitF4 o`: on the corpus file `data/p3d-programs/F4/putchar.ll` (`main` calls
  `putchar` with 79, 75 and 10, then returns 3), at `@main()`'s real entry (Vellvm's
  `entry_main0_F4`, LLVM2Lean's `initModule`), `HeadF1`, `SegAt`, the globals invariants,
  `LibTable`, `MidBlockF4At` and `CurL` hold together at explicit witnesses: block `0`, `isp = []`,
  `isr = bW.insts` (the first instruction is `%a = call i32 @putchar(i32 79)`), `ρ = #[]`,
  `s = sE o` (`enterSt` after `initModule`'s run). It is the generic
  `RelF4LockPinExamples.pinMid_entry0_real` at `putchar.ll`, with `initModule`'s final state
  pinned (`sI o`, `init_eq`). It holds at every oracle where `initModule` returns (`initOk`), in
  particular at `o2` and at `oA` (`pinWitF4_o2`, `pinWitF4_oA`).
* **`LibCallOkAt` / `CurOk` at the witness cursor.**
  - Instance: at `o2` (environment answers `2`; `LibOk'`, not `LibOk`), `LibCallOkAt` holds at the
    cursor (`libCallOkAt_W_o2`, from `LibOkExactLockGlueExamples.curOk_cM`).
  - Mutation: at `oA` (environment answers `3`: `outAct 3 = abort`), the same block, instructions
    and environment are reached, at the state `sE oA` (`pinWitF4_oA`) and `LibCallOkAt` fails there (`not_libCallOkAt_W_oA`): the first `putchar`'s
    first environment answer aborts. So `CurOk` fails at `oA` (`not_curOk_W_oA`).
* **The leaves at the witness** (`o2`). The head instruction is a call of the declared `putchar`
  (`code_W`, `ni_putchar`, `decl_putchar`), not of a defined function (`not_def_putchar`: the
  dispatcher's split sends it to `PinLibCall4`, not `PinCallDef4`).
  - `pinLibCall4_step_W`: every premise of `PinLibCall4` is met at the witness, so any
    `LeafF4 PinLibCall4` gives `StepF4'` into `RPin` there. Its
    `LibCallOkAt` premise is false at `oA`, at the same block, instructions and environment
    (`not_libCallOkAt_W_oA`).
  - `lockStep_W`: `PinLeavesF4Stmt` gives the dispatcher's step (`blockLock_pin`) at the witness.
    Its `CurOk` premise fails at `oA` (`not_curOk_W_oA`).
  - `pinBlkWalk4_W`: the unconditional `RelF4WalkLibPin.leafF4_pinBlkWalk4'` at the
    witness, with `pre = []` (the walk up to the call).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LibOkExactLockPinWitExamples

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
open Equiv.Whole.RelF4 (R_F4 InvF4 nUCalls)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable GlobalsLogInv StepF4')
open Equiv.Whole.LibOkExactF4Stmt (PinF4 AtBlockF4At MidBlockF4At CurL LibCallOkAt hideIf_false)
open Equiv.Whole.LibOkExactLockGlue (RPin CurOk PinLibCall4 PinLeavesF4Stmt LeafF4 PinBlkWalk4
  WalkOut4At)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.ExamplesRunF4 (F4_putcharP F4_putcharV F4_putcharM inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)
open Equiv.Whole.PrefixLockLibLegExamples (putcharW corrWith_putchar mainDef b0 mainFn mainDef_get hb0
  b0_code arg79)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## `initModule`'s final state, pinned -/

/-- `initModule`'s run on `putchar.ll`. -/
def initR (o : Orc) : T Event (Except Outcome Unit × St) :=
  haveI : Who := Who.main; (initModule F4_putcharM : M Unit).run o { mem := Mem.empty }

/-- Its final state. -/
def sI (o : Orc) : St := match initR o with | .ret _ (.ok (), s) => s | _ => { mem := Mem.empty }

/-- It returns, with no event. -/
def initOk (o : Orc) : Bool := match initR o with | .ret [] (.ok (), _) => true | _ => false

theorem init_eq {o : Orc} (h : initOk o = true) : initR o = .ret [] (.ok (), sI o) := by
  unfold initOk at h; unfold sI; split at h <;> simp_all

/-- Environment answers `2` (`LibOk'`, not `LibOk`). -/
abbrev o2 : Orc := LibOkExactF4StmtExamples.o2
/-- Environment answers `3`: `outAct 3 = abort`. -/
abbrev oA : Orc := LibOkExactF4StmtExamples.oA

theorem initOk_o2 : initOk o2 = true := by decide +kernel
theorem initOk_oA : initOk oA = true := by decide +kernel

/-! ## The witness -/

/-- `main`'s entry block. -/
def bW : Block := mainFn.blocks[0]!
/-- The cursor's state: `main` entered after `initModule`. -/
def sE (o : Orc) : St := haveI : Who := Who.main; enterSt {} 0 (mainFn.attrs.meet {}) (sI o)

/-- The witness state's OS is unstarted at `o2`: `initModule` keeps it (llvm2lean
`IR/Spec/KeepsOs/Fn.lean`, `keepsOs_initModule`) from `St`'s default, and `enterSt` leaves it. -/
theorem os_sE_o2 : (sE o2).os.started = false :=
  Equiv.Whole.RelF4.os_of_run (s := { mem := Mem.empty }) (s' := sI o2)
    (LLVM2Lean.IR.keepsOs_initModule _) (init_eq initOk_o2) rfl

/-- LLVM2Lean's segment at the entry (`entryL4`, fuel `n`). -/
def clW (o : Orc) (n : Nat) : SegL := GlueF4.entryL4 F4_putcharM o 0 mainFn [] (sI o) n

theorem bW_get : mainFn.blocks[0]? = some bW := by
  show mainFn.blocks[0]? = some mainFn.blocks[0]!
  have h : mainFn.blocks.size = 1 := by decide +kernel
  rw [getElem!_pos mainFn.blocks 0 (by omega), getElem?_pos mainFn.blocks 0 (by omega)]

theorem mainFn_get : F4_putcharM.funcs[0]? = some mainFn := by
  show F4_putcharM.funcs[0]? = some F4_putcharM.funcs[0]!
  have h : F4_putcharM.funcs.size = 1 := by decide +kernel
  rw [getElem!_pos F4_putcharM.funcs 0 (by omega), getElem?_pos F4_putcharM.funcs 0 (by omega)]

/-- **The shared pinned witness** on `putchar.ll` at oracle `o`: the premises every pinned leaf
reads, together, at `main`'s entry cursor (block `0`, `isp = []`, `isr = bW.insts`, `ρ = #[]`,
`s = sE o`). -/
def PinWitF4 (o : Orc) : Prop :=
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
    (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit),
    HeadF1 F4_putcharV putcharW F4_putcharM F s0.2.2 w d (entryMainV mainDef b0 s0 σ2 va) (clW o n) ∧
    SegAt F (entryMainV mainDef b0 s0 σ2 va) (mainPos0 mainDef b0 s0 σ2 va) ∧
    GlobalsInv μ0 F4_putcharV s0.2.2 (clW o n).s0 ∧
    GlobalsLogInv μ0 F4_putcharV s0.2.2 (clW o n).s0.mem ∧
    LibTable F4_putcharV F s0.2.2 ∧
    MidBlockF4At F4_putcharV μ0 F F4_putcharM o s0.2.2 w d (Equiv.Corr.deadF4 F4_putcharV d)
      (entryMainV mainDef b0 s0 σ2 va) (clW o n)
      (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 mainDef b0 s0 σ2 va) (clW o n))
      (some (mainPos0 mainDef b0 s0 σ2 va)) 0 bW [] bW.insts #[] (sE o) ∧
    CurL F4_putcharM 0 (pure []) o (clW o n) 0 bW #[] bW.insts (sE o)

set_option maxRecDepth 10000 in
/-- **The witness holds** wherever `initModule` returns (`RelF4LockPinExamples.pinMid_entry0_real`
at `putchar.ll`). -/
theorem pinWitF4 (o : Orc) (hi : initOk o = true) : PinWitF4 o := by
  have h := RelF4LockPinExamples.pinMid_entry0_real F4_putcharP F4_putcharM inF4_F4_putchar
    scalarParams_F4_putchar corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0
    mainFn (by rw [lower_F4_putchar]; exact mainDef_get)
    (by rw [lower_F4_putchar]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rw [lower_F4_putchar]; decide +kernel)
    (by decide +kernel) (by rfl) (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel) o
  rw [lower_F4_putchar] at h
  obtain ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hrun, hb, hH, hS, hG, hGL, hLib, hM, hCur⟩ := h
  have he : (T.ret [] (.ok (), s1) : T Event (Except Outcome Unit × St)) = .ret [] (.ok (), sI o) :=
    hrun.symm.trans (init_eq hi)
  cases he
  rw [bW_get] at hb
  cases hb
  exact ⟨F, s0, σ2, va, μ0, n, d, w, hH, hS, hG, hGL, hLib, hM, hCur⟩

theorem pinWitF4_o2 : PinWitF4 o2 := pinWitF4 o2 initOk_o2
theorem pinWitF4_oA : PinWitF4 oA := pinWitF4 oA initOk_oA

/-! ## `LibCallOkAt` at the witness cursor -/

/-- `CurOk` on `putchar.ll` at `o2` (`LibOkExactLockGlueExamples.curOk_cM`: `cM` is the same file). -/
theorem curOk_W_o2 : CurOk F4_putcharM 0 (pure []) o2 := LibOkExactLockGlueExamples.curOk_cM

/-- **Instance**: at `o2`, `LibCallOkAt` at the witness cursor. -/
theorem libCallOkAt_W_o2 : LibCallOkAt F4_putcharM o2 mainFn #[] bW.insts (sE o2) := by
  obtain ⟨_, _, _, _, _, n, _, _, _, _, _, _, _, _, hCur⟩ := pinWitF4_o2
  exact curOk_W_o2 (clW o2 n) 0 bW #[] bW.insts (sE o2) mainFn_get hCur

/-! ## The mutation: `LibCallOkAt` fails at `oA` (same block, instructions, environment) -/

/-- The first call, `%a = call i32 @putchar(i32 79)`. -/
def cW : Call := match bW.insts with | .call c :: _ => c | _ => default

theorem bW_insts : bW.insts = .call ⟨.external 0, cW.fty, cW.args, {}, {}, .none, {}, cW.cc⟩ ::
    bW.insts.drop 1 := by rfl
theorem cW_args : cW.args.length = 1 := by decide +kernel
def atW : FnAttrs := (F4_putcharM.decls[0]!).attrs.meet {}
/-- The environment frame the call enters. -/
def EW : EnvFrame :=
  { decl := 0, args := [Val.int 32 (.val 79)], argTys := cW.args.map (·.ty), attrs := atW }

theorem eval_aW (o : Orc) : (haveI : Who := Who.main; ((cW.args[0]!).val.eval (#[] : Env) : M Val).run o (sE o))
    = .ret [] (.ok (.int 32 (.val 79)), sE o) := by rfl

/-- `putchar`'s environment step at `oA` from the cursor's state. -/
def envRW : T Event (Except Outcome StepRes × St) :=
  haveI : Who := Who.main; (envStep {} F4_putcharM EW : M StepRes).run oA (sE oA)

/-- It throws (the `abort` trap) after reading one environment answer. -/
def envChkW : Bool :=
  match envRW with
  | .ret _ (.error _, s') => decide (HasTicks.tick (sE oA) .env < HasTicks.tick s' .env)
  | _ => false

theorem envChkW_true : envChkW = true := by decide +kernel
theorem abort_W_oA : Libc.outAct atW (oA.env (HasTicks.tick (sE oA) .env)) = .abort := by decide +kernel

theorem machineT_EW (st : List CallFrame) :
    machineT {} F4_putcharM oA (.exec (.env EW) st, sE oA) =
      route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$> envRW := by
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  rfl

/-- **Mutation**: at `oA`, `LibCallOkAt` is false at the witness cursor (reached at `oA` too,
`pinWitF4_oA`): the first `putchar`'s first environment answer is `abort`. -/
theorem not_libCallOkAt_W_oA : ¬ LibCallOkAt F4_putcharM oA mainFn #[] bW.insts (sE oA) := by
  intro h
  obtain ⟨st, hst⟩ := h 0 (F4_putcharM.decls[0]!) cW.fty cW.args .none cW.cc (bW.insts.drop 1)
    [.int 32 (.val 79)] bW_insts
    (fun h => by cases h) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [cW_args]; rfl)
    (by
      intro p hp
      have hz : cW.args.zip [Val.int 32 (.val 79)] = [(cW.args[0]!, .int 32 (.val 79))] := by
        decide +kernel
      rw [hz, List.mem_singleton] at hp
      subst hp
      exact ⟨eval_aW oA, fun what pend => by rfl⟩)
    [] (sE oA) (hideIf_false _ _ _ _)
  replace hst : LibStepOk F4_putcharM oA (.exec (.env EW) st, sE oA) := hst
  have hm := machineT_EW st
  have hc := envChkW_true
  unfold envChkW at hc
  generalize envRW = r at hm hc
  rcases r with ⟨l, ⟨_ | _, s'⟩⟩ | _
  · rw [T.map_ret, T.map_ret] at hm
    have hok := hst rfl rfl _ rfl _ _ hm
    have hlt : HasTicks.tick (sE oA) .env < HasTicks.tick s' .env := of_decide_eq_true hc
    simp only [LibChoiceOk, postSt, route, Except.map] at hok
    exact (hok.1 hlt).1 abort_W_oA
  · simp at hc
  · simp at hc

/-- **Mutation**: `CurOk` fails on `putchar.ll` at `oA`, at the witness cursor. -/
theorem not_curOk_W_oA : ¬ CurOk F4_putcharM 0 (pure []) oA := by
  intro h
  obtain ⟨_, _, _, _, _, n, _, _, _, _, _, _, _, _, hCur⟩ := pinWitF4_oA
  exact not_libCallOkAt_W_oA (h (clW oA n) 0 bW #[] bW.insts (sE oA) mainFn_get hCur)


/-! ## The leaves at the witness -/

theorem inF4D_putchar : InF4D F4_putcharV :=
  lower_F4_putchar ▸ Equiv.Corr.lower_F4 F4_putcharP inF4_F4_putchar
theorem inF4L_putchar : InF4L F4_putcharM :=
  Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 F4_putcharP inF4_F4_putchar) inF4_F4_putchar
    scalarParams_F4_putchar corrP_F4_putchar

theorem nm_putchar : Name (string% "putchar") = Equiv.FragX.nm "putchar" := by decide +kernel

/-- The witness's head instruction: `%a = call i32 @putchar(i32 79)`, a call of a declared
function that is not an intrinsic. -/
theorem code_W (s0 : FusedS) (σ2 : state) (va : ptr) :
    ∃ md rest', (mainPos0 mainDef b0 s0 σ2 va).top.code =
      ((IId (Name (string% "a")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
        EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [arg79] [] []), md) :: rest' := by
  obtain ⟨md, rest, hc⟩ := b0_code
  rw [nm_putchar] at hc
  exact ⟨md, rest, hc⟩

theorem ni_putchar : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (EXP_Ident (ID_Global (Equiv.FragX.nm "putchar")) : exp dtyp) = none := by decide +kernel
theorem decl_putchar : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD F4_putcharV := by
  rw [← nm_putchar]; decide +kernel
/-- **Mutation** (the leaf split): `putchar` is not a defined function, so `PinCallDef4`'s name
premise fails at the witness and the dispatcher takes `PinLibCall4`. -/
theorem not_def_putchar : Equiv.FragX.nm "putchar" ∉ Equiv.Corr.defNamesD F4_putcharV :=
  LockCallF4Examples.putchar_not_def.2.2.2

/-- **Instance (leaf (ii), `PinLibCall4`)**: every premise of `PinLibCall4` holds at the witness at
`o2`, so any proof of the leaf family (`LeafF4 PinLibCall4`) steps there: `StepF4'` into `RPin`. -/
theorem pinLibCall4_step_W (hLf : LeafF4 PinLibCall4) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (μ0 : MemMap) (n : Nat),
      StepF4' F F4_putcharM o2 F4_putcharV (RPin F4_putcharV putcharW F4_putcharM F s0.2.2 o2 0 (pure []))
        μ0 (mainPos0 mainDef b0 s0 σ2 va) (entryMainV mainDef b0 s0 σ2 va) (clW o2 n) := by
  obtain ⟨F, s0, σ2, va, μ0, n, d, w, hH, hS, hG, hGL, hLib, hM, hCur⟩ := pinWitF4_o2
  obtain ⟨md, rest', hc⟩ := code_W s0 σ2 va
  exact ⟨F, s0, σ2, va, μ0, n,
    hLf F4_putcharV putcharW F4_putcharM corrWith_putchar inF4D_putchar inF4L_putchar F s0.2.2 o2 0 (pure [])
      curOk_W_o2 w d _ _ hH μ0 _ hH hS hG hGL hLib 0 bW [] bW.insts #[] (sE o2) hM hCur os_sE_o2
      libCallOkAt_W_o2 _ _ _ _ _ _ md rest' hc ni_putchar decl_putchar⟩

/-- **Instance (the dispatcher's step)**: from `PinLeavesF4Stmt`, `blockLock_pin` steps at the
witness at `o2` (`StepF4'` into `RPin`). Its `CurOk` premise fails at `oA` (`not_curOk_W_oA`). -/
theorem lockStep_W (hLv : PinLeavesF4Stmt) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (μ0 : MemMap) (n : Nat),
      StepF4' F F4_putcharM o2 F4_putcharV (RPin F4_putcharV putcharW F4_putcharM F s0.2.2 o2 0 (pure []))
        μ0 (mainPos0 mainDef b0 s0 σ2 va) (entryMainV mainDef b0 s0 σ2 va) (clW o2 n) := by
  obtain ⟨F, s0, σ2, va, μ0, n, d, w, hH, hS, hG, hGL, hLib, hM, hCur⟩ := pinWitF4_o2
  exact ⟨F, s0, σ2, va, μ0, n,
    LibOkExactLockGlue.blockLock_pin F4_putcharV putcharW F4_putcharM F s0.2.2 o2 inF4D_putchar curOk_W_o2
      hH hS hG hGL hLib hM hCur os_sE_o2
      (hLv F4_putcharV putcharW F4_putcharM corrWith_putchar inF4D_putchar inF4L_putchar F s0.2.2 o2 0
        (pure []) curOk_W_o2 w d _ _ hH)⟩

/-- **Instance (the walk family, `PinBlkWalk4`)**: the unconditional
`RelF4WalkLibPin.leafF4_pinBlkWalk4'` at the witness at `o2`, with `pre = []` (the head is the
call): the pinned walk outcome `WalkOut4At` at the call. -/
theorem pinBlkWalk4_W :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit),
      WalkOut4At F4_putcharV F4_putcharM F s0.2.2 o2 0 (pure []) μ0 (mainPos0 mainDef b0 s0 σ2 va) w d
        (entryMainV mainDef b0 s0 σ2 va) (clW o2 n) 0 bW (mainPos0 mainDef b0 s0 σ2 va).top.code := by
  obtain ⟨F, s0, σ2, va, μ0, n, d, w, hH, hS, hG, hGL, hLib, hM, hCur⟩ := pinWitF4_o2
  exact ⟨F, s0, σ2, va, μ0, n, d, w,
    RelF4WalkLibPin.leafF4_pinBlkWalk4' F4_putcharV putcharW F4_putcharM corrWith_putchar inF4D_putchar
      inF4L_putchar F s0.2.2 o2 0 (pure []) curOk_W_o2 w d _ _ hH μ0 _ hH hS hG hGL hLib 0 bW [] bW.insts
      #[] (sE o2) hM hCur os_sE_o2 [] _ rfl rfl⟩

end Equiv.Whole.LibOkExactLockPinWitExamples
