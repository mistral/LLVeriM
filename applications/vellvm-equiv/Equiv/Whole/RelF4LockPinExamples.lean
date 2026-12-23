import Equiv.Whole.RelF4WalkLibPin
import Equiv.Whole.RelF4MainEntry0AtExamples
import Equiv.Ops.MemIntrStepExamples
import Equiv.Whole.LibOkExactLockGlueExamples
import Equiv.Whole.LockCallF4

/-!
# Rule 6 for the pinned walk at a reached entry

No example has
`HeadF1 ∧ MidBlockF4At ∧ CurL` together at a reached cursor.

* `pinMid_entry0_real` (generic over F4 programs with `i32 @main()`): at every oracle, the real entry
  pair (Vellvm's `entry_main0_F4` and LLVM2Lean's `initModule` run to `s1`) meets every premise of
  `PinBlkWalk4` at explicit witnesses: block `0`, `isp = []`, `isr = b.insts`, `ρ = #[]`,
  `s = enterSt {} f (fn.attrs.meet {}) s1`, with `s1` given by its `initModule` run equation. The
  route is `RelF4MainEntry0AtExamples.pinF4_entry0_real`'s, with `R_F4_main_entry0_at`, then
  `curL_start_a` at `reachL_start_main0` and `LockCallF4.atBlock_mid4_at`. This is the shared
  entry witness.
* **Instance** on the corpus file `data/p3d-programs/F4/memset.ll` (`alloca`, `llvm.memset`,
  `getelementptr`, `load`, `zext`, `ret`). At every `LibOk'` oracle the walk over the whole
  call-free entry block, `RelF4WalkLibPin.leafF4_pinBlkWalk4'` at `pre = b0.blk_code`, gives
  `WalkOut4At … []` (`memset_walk`). Its five steps are four straight-line instructions (`PinWalk4`)
  and the `llvm.memset` intrinsic (`PinWalkLib4`). The `LibOk'` oracle is `Orc.zero`
  (`libOk'_memset`, kernel-checked).
* **Mutations**:
  - the program premise is needed: `memset.ll` with `isvolatile = true` is not in F4
    (`mut_volatile`), so `pinMid_entry0_real` does not apply to it;
  - the `CurOk` premise is needed: on `LibOkExactF4StmtExamples.pM` at `oA` it fails at pM's
    reached `putchar` cursor, the one where `CurOk` holds at `o2` (`mut_curOk`, from
    `LibOkExactLockGlueExamples.not_curOk_oA`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.RelF4LockPinExamples

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Equiv.Ops (MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF4 (R_F4 InvF4 nUCalls)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable GlobalsLogInv)
open Equiv.Whole.LibOkExactF4Stmt (PinF4 AtBlockF4At MidBlockF4At CurL)
open Equiv.Whole.LibOkExactLockGlue (WalkOut4At CurOk curOk_of_libOk')
open Equiv.Whole.RelF1 (HeadF1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **The pinned entry witness**: at `@main()`'s real entry, at every oracle, `HeadF1`, `SegAt`, the
globals invariants, `LibTable`, `MidBlockF4At` and `CurL` hold together at explicit witnesses
(module docstring). -/
theorem pinMid_entry0_real (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF4 p) (hsc : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m) (ws : List FnWit) (hcw : CorrWith ws (Equiv.Corr.lower p) m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hnd : (((Equiv.Corr.lower p).m_declarations ++ (Equiv.Corr.lower p).m_definitions.map df_prototype).map dc_name ++
        (Equiv.Corr.lower p).m_globals.map (·.g_ident)).Nodup)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hmi : mainIdx m = some f) (hfn : m.funcs[f]? = some fn) (hk : m.kernels = [])
    (b0 : block dtyp) (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty } =
        .ret [] (.ok (), s1)) ∧
      fn.blocks[0]? = some b ∧
      HeadF1 (Equiv.Corr.lower p) ws m F s0.2.2 w d (entryMainV df b0 s0 σ2 va)
        (GlueF4.entryL4 m o f fn [] s1 n) ∧
      SegAt F (entryMainV df b0 s0 σ2 va) (mainPos0 df b0 s0 σ2 va) ∧
      GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 (GlueF4.entryL4 m o f fn [] s1 n).s0 ∧
      GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 (GlueF4.entryL4 m o f fn [] s1 n).s0.mem ∧
      LibTable (Equiv.Corr.lower p) F s0.2.2 ∧
      MidBlockF4At (Equiv.Corr.lower p) μ0 F m o s0.2.2 w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n))
        (some (mainPos0 df b0 s0 σ2 va)) 0 b [] b.insts ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
      CurL m f (pure []) o (GlueF4.entryL4 m o f fn [] s1 n) 0 b ([] : List Val).toArray b.insts
        (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) := by
  letI : Who := Who.main
  have hd := Equiv.Corr.lower_F4 p hp
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hsc hc
  have hLa := Equiv.Corr.inF4aL_of_inF4L hL
  have hni := HniFX.hni_of_F4 p hp
  have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, s1, hi, hh1, ha1,
      hac1, hAF, hNS, hmem⟩ :=
    GlueF4.entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn hmi hfn hty hk o
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmem σ1 σ2 va hal hst
  have hMLG := EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
    (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hd) o s1 hi mainVaT 1 none
    (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  have hNF : GlueF4.NoFragG s1 :=
    fun b o' q' j as hfr _ _ _ _ => Equiv.Whole.NoFrag4Call.noFrag_of_initModule hM4 hi b o' q' j as hfr
  have hBK := BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0
  have hfa := RelF4.inF4L_attrs_a hLa hfn
  obtain ⟨n, hSA, d, w, b, hH, hG', hGL', hLib', hAt⟩ :=
    RelF4.R_F4_main_entry0_atBlock _ ws m hcw hd hLa df b0 f fn hdf hfn hb0
      hargs hty o F s0 σ2 va f' s1 μ0 hFT ha1 hf' hM hfa
      hAF hNS (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG hNF hBK hpadF hac1
  have hb : fn.blocks[0]? = some b := by
    obtain ⟨-, -, -, hb, -⟩ := hAt; exact hb
  have hok : Equiv.Sim.L.entryOKa m fn [] {} = true :=
    Equiv.Sim.L.entryOKa_F2 (RelF4.inF4L_norec_a hLa) rfl (Equiv.Corr.inertAttrsL.meet_speculatable hfa)
      (by rw [hty]; rfl) (by simp) (RelF4.hM_of_InF4L_a hLa f fn hfn).1 (by rw [hty])
  have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [ha1])
  have hCur := LibOkExactF4Entry.curL_start_a (args := pure []) n (GlueF4.reachL_start_main0 hi) hfn hok hnr hb
  exact ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hi, hb, hH, hSA, hG', hGL', hLib',
    LockCallF4.atBlock_mid4_at _ ws m F s0.2.2 o hH hAt, hCur⟩

/-! ## The instance on `data/p3d-programs/F4/memset.ll` -/

open Equiv.Ops.MemIntrStepExamples (memsetP memsetM memsetV lower_memset corrP_memset inF4_memset
  scalarParams_memset memsetVolatileP not_inF4_memsetVolatile)

/-- The correspondence witnesses of `memset.ll` (`inferWits`). -/
def memsetW : List FnWit :=
  match Equiv.Corr.inferWits memsetV memsetM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_memset : CorrWith memsetW memsetV memsetM :=
  Equiv.Corr.corrWith?_sound (by
    have h : (Equiv.Corr.corrWith? memsetW memsetV memsetM).toBool = true := by decide +kernel
    revert h; cases Equiv.Corr.corrWith? memsetW memsetV memsetM <;> simp [Except.toBool])

/-- Vellvm's `@main` (definition `0`). -/
def mainDef : VDef := memsetV.m_definitions[0]!
/-- Its entry block. -/
def b0 : block dtyp := (blks (df_instrs mainDef))[0]!
/-- LLVM2Lean's `@main` (function `0`). -/
def mainFn : Func := memsetM.funcs[0]!

set_option maxRecDepth 10000 in
theorem mainDef_get : memsetV.m_definitions[0]? = some mainDef := rfl
set_option maxRecDepth 10000 in
theorem mainFn_get : memsetM.funcs[0]? = some mainFn := by
  show memsetM.funcs[0]? = some memsetM.funcs[0]!
  have h : memsetM.funcs.size = 1 := by decide +kernel
  rw [getElem!_pos memsetM.funcs 0 (by omega), getElem?_pos memsetM.funcs 0 (by omega)]
set_option maxRecDepth 10000 in
theorem hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 := rfl

/-- `memset.ll`'s entry block is the whole body and holds no user call (`llvm.memset` is an
intrinsic). -/
theorem nUCalls_b0 : nUCalls b0.blk_code = 0 := by decide +kernel

theorem start_memset : startL memsetM "memset.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := mainFn) (by decide +kernel) mainFn_get (by decide +kernel)

/-- `LibOk'` at `Orc.zero` (kernel-checked run). -/
theorem libOk'_memset : LibOk' memsetM "memset.ll" Orc.zero :=
  LibOkExact.libOk'_of_checkStart start_memset 64 (by decide +kernel)

/-- **Instance (rule 6).** At `memset.ll`'s real entry and `Orc.zero`, the pinned entry witness
(`pinMid_entry0_real`) meets every premise of `PinBlkWalk4` (with `CurOk` from `LibOk'`), and
`leafF4_pinBlkWalk4'` walks the whole entry block (`alloca`, `llvm.memset`, `getelementptr`, `load`,
`zext`) to its terminator: `WalkOut4At … []`. -/
theorem memset_walk :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      (haveI : Who := Who.main; (initModule memsetM : M Unit).run Orc.zero { mem := Mem.empty } =
        .ret [] (.ok (), s1)) ∧
      HeadF1 memsetV memsetW memsetM F s0.2.2 w d (entryMainV mainDef b0 s0 σ2 va)
        (GlueF4.entryL4 memsetM Orc.zero 0 mainFn [] s1 n) ∧
      MidBlockF4At memsetV μ0 F memsetM Orc.zero s0.2.2 w d (Equiv.Corr.deadF4 memsetV d)
        (entryMainV mainDef b0 s0 σ2 va) (GlueF4.entryL4 memsetM Orc.zero 0 mainFn [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 mainDef b0 s0 σ2 va)
          (GlueF4.entryL4 memsetM Orc.zero 0 mainFn [] s1 n))
        (some (mainPos0 mainDef b0 s0 σ2 va)) 0 b [] b.insts ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} 0 (mainFn.attrs.meet {}) s1) ∧
      CurL memsetM 0 (pure []) Orc.zero (GlueF4.entryL4 memsetM Orc.zero 0 mainFn [] s1 n) 0 b
        ([] : List Val).toArray b.insts (haveI : Who := Who.main; enterSt {} 0 (mainFn.attrs.meet {}) s1) ∧
      CurOk memsetM 0 (pure []) Orc.zero ∧
      WalkOut4At memsetV memsetM F s0.2.2 Orc.zero 0 (pure []) μ0 (mainPos0 mainDef b0 s0 σ2 va) w d
        (entryMainV mainDef b0 s0 σ2 va) (GlueF4.entryL4 memsetM Orc.zero 0 mainFn [] s1 n) 0 b [] := by
  have hp := inF4_memset
  have h := pinMid_entry0_real memsetP memsetM hp scalarParams_memset corrP_memset memsetW
    (lower_memset ▸ corrWith_memset) mainDef 0 mainFn (by rw [lower_memset]; exact mainDef_get)
    (by rw [lower_memset]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_memset]; decide +kernel) (by decide +kernel) (by rw [lower_memset]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    Orc.zero
  rw [lower_memset] at h
  obtain ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hi, -, hH, hS, hG, hGLog, hLib, hM, hCur⟩ := h
  have hD : InF4D memsetV := lower_memset ▸ Equiv.Corr.lower_F4 memsetP hp
  have hL : InF4L memsetM :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 memsetP hp) hp scalarParams_memset corrP_memset
  have hOk : CurOk memsetM 0 (pure []) Orc.zero := curOk_of_libOk' libOk'_memset start_memset
  refine ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hi, hH, hM, hCur, hOk, ?_⟩
  -- the entry state's OS is unstarted: `initModule` keeps it (`keepsOs_initModule`) and `enterSt`
  -- leaves it as is
  have hos1 : (haveI : Who := Who.main; enterSt {} 0 (mainFn.attrs.meet {}) s1).os.started = false :=
    Equiv.Whole.RelF4.os_of_run (s := { mem := Mem.empty }) (s' := s1)
      (LLVM2Lean.IR.keepsOs_initModule _) hi rfl
  exact RelF4WalkLibPin.leafF4_pinBlkWalk4' memsetV memsetW memsetM corrWith_memset hD hL F s0.2.2 Orc.zero
    0 (pure []) hOk w d _ _ hH μ0 _ hH hS hG hGLog hLib 0 b [] b.insts _ _ hM hCur
    hos1 b0.blk_code []
    (by simp [mainPos0, Equiv.Whole.RunHypF3.entryFrm]) nUCalls_b0

/-! ## Mutations -/

/-- **Mutation (the program).** `memset.ll` with `isvolatile = true` is not in F4, so it does not
meet `pinMid_entry0_real`'s `InF4` premise. -/
theorem mut_volatile : ¬ Equiv.Fragment.InF4 memsetVolatileP := not_inF4_memsetVolatile

/-- **Mutation (`CurOk`).** On `LibOkExactF4StmtExamples.pM` at `oA` (the environment answers `3`
and `putchar` aborts), `CurOk` fails (`LibOkExactLockGlueExamples.not_curOk_oA`) at pM's reached `putchar`
cursor (`cur_oA`, the cursor where `curOk_o2_at` holds at `o2`), so `leafF4_pinBlkWalk4'` has no
input there. -/
theorem mut_curOk :
    ¬ CurOk LibOkExactF4StmtExamples.pM 0 (pure []) LibOkExactF4StmtExamples.oA :=
  LibOkExactLockGlueExamples.not_curOk_oA

end Equiv.Whole.RelF4LockPinExamples
