import Equiv.Whole.GlueF3ArgcExamples

/-!
# Instances of the F3 argc lock on the real entry states

`RelF3.lock_main_argc_F3` instantiated on `stage0/fidelity/mainargs.ll`
(`define i32 @main(i32 %argc, ptr %argv)`) at the harness's file name `"todo"` (H13), with every
runtime antecedent discharged from the states the two real runs reach: Vellvm's
`interpreter ["todo"]` (`interpreter_main_entry_F3`) and LLVM2Lean's `mainSetupL … "todo"`
(`mainSetupL_argc1`, `mainSetupL_argc1_af` for `accessFree` and `hkind`, `memInv_init_argc` +
`memF3_of_init` for `MemF3`, `NoPad.padG` for `PadG`).

* `mainargs_lock_runtime`: the lock's antecedents hold at every oracle on the real states.
* `mainargs_lock_argc_F3`: the lock's conclusion on those states, i.e. a relation `R` that holds at
  the real entry positions and is closed under `StepF3`.
* `mainargs_lock_static`: the lock's static premises on this pair.

The E1 instance through `e1_main_argc_F3` is `GlueF3ArgcExamples.mainargs_e1_argc_F3`; the run
hypothesis is `ExamplesRunF3Corpus.runHyp_s0_fidelity_mainargs`.

**Mutation.** At any other file name `memInv_init_argc`'s `hfile` and `ArgcFileOk` fail
(`GlueF3ArgcExamples.mainargs_not_argcFileOk_x`); `mainargs_not_argcFileOk_x'` restates it here
for the lock's premise set.
-/

namespace Equiv.Whole.RelF3ArgcExamples

open Equiv Equiv.Corr Equiv.Whole Equiv.Whole.GlueF3 Equiv.Whole.GlueF3ArgcExamples
open Equiv.Whole.GlueF1 (FunTable)
open Equiv.Bridge (PtrMap PtrRel MemMap)
open Equiv.Ops (MemF3)
open Equiv.Whole.GlueF1 (SegV SegL entryV entryL)
open Equiv.Whole.RunHypF3 (VPos)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr LLVM2Lean.IR FVM

set_option autoImplicit false

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem fileOk_todo : FileOk "todo" := ExamplesRunF3Corpus.fileOk_s0_fidelity_mainargs

theorem hni_V : ∀ d ∈ V.m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  decide +kernel

/-- **Instance (static premises of `lock_main_argc_F3`)** on `mainargs.ll`. -/
theorem mainargs_lock_static :
    (∃ ws, CorrWith ws V M) ∧ InF3D V ∧ InF3L M ∧ V.m_definitions[0]? = some df ∧
    M.funcs[0]? = some fn ∧
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 ∧
    (df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
    dc_name (df_prototype df) = Name (string.ofString "main") :=
  ⟨corr_V, inF3D_V, inF3L_M, df_get, fn_get, b0_find, df_len, fn_ty, df_name⟩

/-- **Instance (runtime antecedents of `lock_main_argc_F3`)** on `mainargs.ll` at file `"todo"`,
at every oracle: the states the two real runs reach satisfy every antecedent of the lock, in the
lock's order, with `argv = (8, some [1])`. -/
theorem mainargs_lock_runtime (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
      TauTo (interpreter [string.ofString "todo"] (link_all [P] []))
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      ∃ (pl : Ptr) (s1 : St) (μ0 : MemMap),
        (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL M 0 "todo" : M CallTarget).run o St.init) =
          .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
        FunTable V F s0.2.2 ∧
        (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
        s1.atexit.handlers = [] ∧ s1.active = [] ∧ (s1.mem.meta? pl.blk).isSome = true ∧
        (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) ∧
        (∃ a aid, ((Z.ofInt 8, some [N.ofNat 1]) : ptr) = (a, some [aid])) ∧ pl.tags = [] ∧
        MemF3 μ0 s0.1 s1.mem ∧ s1.accessFree = true ∧
        Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧ PadG μ0 s1.mem ∧
        PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) := by
  obtain ⟨F, fv, pa, s0, h1, -, -, hfs0, hls0, hpp, hnull, htab, ⟨μ, hV⟩, -⟩ :=
    Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [P] []) V V.m_definitions df
      Equiv.Examples.P3d.lower_s0_fidelity_mainargs (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) hni_V (by decide +kernel) (List.mem_of_getElem? df_get) df_name
  subst hpp
  letI : Who := Who.main
  obtain ⟨pl, s1, hs1, hh1, ha1, hm1, htg⟩ :=
    Equiv.Sim.L.mainSetupL_argc1 (m := M) 0 "todo" fileOk_todo (by decide +kernel)
      (by decide +kernel) o
  obtain ⟨hAF, hkind⟩ := Equiv.Sim.L.mainSetupL_argc1_af (m := M) 0 "todo" fileOk_todo
    (by decide +kernel) (by decide +kernel) o hs1
  obtain ⟨μ0, hM1, hSB, hNC, hpr, hPC, hVA, hNS, hNP⟩ :=
    Equiv.Ops.MemInvInitMain.memInv_init_argc (m := M) (by decide +kernel) (by decide +kernel)
      hV 0 "todo" rfl o pl s1 hs1
  have hM := Equiv.Ops.MemInvInitMain.memF3_of_init hM1 hSB hNC hPC hVA hNS hNP
  have hFT : FunTable V F s0.2.2 :=
    ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
  exact ⟨F, fv, s0, h1, pl, s1, μ0, hs1, hFT, hfs0, hls0, hh1, ha1, hm1, hkind, ⟨_, _, rfl⟩, htg,
    hM, hAF, hNS, hNP.padG s1.mem, hpr⟩

/-- **Instance (`lock_main_argc_F3`) on the real entry states**: at every oracle, from Vellvm's
`interpreter ["todo"]` and LLVM2Lean's `mainSetupL … "todo"` on `mainargs.ll`, the lock gives a
relation holding at `@main`'s entry positions and closed under `StepF3`. -/
theorem mainargs_lock_argc_F3 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
      TauTo (interpreter [string.ofString "todo"] (link_all [P] []))
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      ∃ (pl : Ptr) (s1 : St) (μ0 : MemMap),
        (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL M 0 "todo" : M CallTarget).run o St.init) =
          .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
        ∃ R : MemMap → VPos → SegV → SegL → Prop,
          (∃ n, R μ0 (mainPosArgc df b0 s0 (Z.ofInt 8, some [N.ofNat 1]))
            (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0)
            (entryL M o 0 fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
          ∀ μ x cv cl, R μ x cv cl → StepF3 V F M o R μ x cv cl := by
  obtain ⟨ws, hcw⟩ := corr_V
  obtain ⟨F, fv, s0, h1, pl, s1, μ0, hs1, hFT, hfs0, hls0, hh1, ha1, hm1, hkind, hpv, htg, hM, hAF,
    hNS, hPG, hpr⟩ := mainargs_lock_runtime o
  exact ⟨F, fv, s0, h1, pl, s1, μ0, hs1,
    RelF3.lock_main_argc_F3 V ws M hcw inF3D_V inF3L_M df b0 0 fn df_get fn_get b0_find df_len
      fn_ty df_name o F s0 _ pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hm1 hkind hpv htg hM hAF hNS hPG hpr⟩

/-- **Mutation**: at file `"x"`, `ArgcFileOk` fails for `mainargs.ll`'s argc `@main`, so neither
`memInv_init_argc`'s `hfile` nor the glue's `hargv` can be met. -/
theorem mainargs_not_argcFileOk_x' : ¬ ArgcFileOk M "x" := mainargs_not_argcFileOk_x

end Equiv.Whole.RelF3ArgcExamples
