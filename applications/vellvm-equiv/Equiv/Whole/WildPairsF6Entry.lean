import Equiv.Whole.GlueF6Step

/-!
# The pairing clause at `@main`'s entry

The entry pairs `GlueF6Step.R_F6_main_entry0`/`R_F6_entry_argc` are `R_F6 … false`. `R_F6.toWild`
(through `AtBlockF6.weaken`, whose pairing clause is `RelF6.wildPairs6_of_false` from the F6a block
invariant's (L0)/(L4)) moves them to any `wild`. So the entry is in `R_F6 … wild`, and in particular
its `EnvRel6 true` conjunct holds, from the entry premises F6 already has, **with no new premise**.

* `R_F6_main_entry0W`, `R_F6_entry_argcW`: the two entries at any `wild`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Ops (MemInv MemF3)
open Equiv.Whole.Glue (RetFrame)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter LogMatch StackKept FixedKept StackLogged AlignInv ArgsOKrP)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos VStep RunsTo SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4 RootsF4 ActsF4 LocalsInLogG maskSc)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Whole.RelF5 (S5 OracleFrom AtBlockF5 MidBlockF5)
open Equiv.Ops.FOracle (Req)
open Equiv.Bridge (VState)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.GlueF4 (VSteps4)
open Equiv.Whole.GlueF5Step (S5s StepF5G)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (MemF6 InvF6 CalleeKeep6 R_F6 AtBlockF6 MidBlockF6)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.GlueF1 (FunTable entryMainV entryV)
open Equiv.Whole.RelF6 (UnnamedOk6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WildPairsF6

/-- **`@main`'s entry, `i32 main()`, at any `wild`** (`GlueF6Step.R_F6_main_entry0` then
`R_F6.toWild`): the same premises, no new one. -/
theorem R_F6_main_entry0W (wild : Bool) (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable (Equiv.Corr.lower p) F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF6 μ0 σ2 s1.mem.pushFrame) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F s0.2.2) (hG : GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem)
    (hUO : UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = [])
    (hMP : MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPos0 df b0 s0 σ2 va) s1.mem)
    (hO : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o (mainPos0 df b0 s0 σ2 va)
      (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va)
      (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) wild := by
  obtain ⟨n, h⟩ := GlueF6Step.R_F6_main_entry0 p ws m hC hp df b0 f fn hdf hf hb0 hargs hty o F s0 σ2
    va f' s1 μ0 hT hact hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hUO hBK hPd hacts hMP hO hos
  exact ⟨n, h.toWild wild⟩

/-- **`@main`'s entry, `i32 main(i32, ptr)`, at any `wild`** (`GlueF6Step.R_F6_entry_argc` then
`R_F6.toWild`): the same premises, no new one. -/
theorem R_F6_entry_argcW (wild : Bool) (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap)
    (h1 : FunTable (Equiv.Corr.lower p) F s0.2.2)
    (h2 : ∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) (h3 : s0.2.1.2 = [])
    (h4 : s1.atexit.handlers = []) (h5 : s1.active = []) (h6 : s1.acts = [])
    (h7 : (s1.mem.meta? pl.blk).isSome = true)
    (h8 : ∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global)
    (h9 : ∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false)
    (h10 : ∃ a aid, pv = (a, some [aid])) (h11 : pl.tags = [])
    (h12 : MemF6 μ0 s0.1 s1.mem) (h13 : s1.accessFree = true)
    (h14 : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (h15 : Equiv.Ops.NoHeap s1.mem)
    (h16 : PadG μ0 s1.mem) (h17 : ∀ o, μ0.pad pl.blk o = false) (h18 : PtrRel μ0.ι pv (.val pl))
    (h19 : LibTable (Equiv.Corr.lower p) F s0.2.2) (h20 : GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1)
    (h21 : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (h22 : GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem)
    (h23 : GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv))
    (h24 : GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem)
    (h25 : UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem)
    (h26 : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (h27 : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (h28 : MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPosArgc df b0 s0 pv) s1.mem)
    (h29 : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o (mainPosArgc df b0 s0 pv)
      (FVM.HasTicks.tick s1 .int)) (h30 : s1.os.started = false) :
    ∃ n, R_F6 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPosArgc df b0 s0 pv)
      (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
      (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) wild := by
  obtain ⟨n, h⟩ := GlueF6Step.R_F6_entry_argc p ws m hC hp df b0 f fn hdf hf hb0 hlen hty hn o F s0 pv
    pl s1 μ0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25 h26 h27 h28 h29 h30
  exact ⟨n, h.toWild wild⟩

end Equiv.Whole.WildPairsF6
