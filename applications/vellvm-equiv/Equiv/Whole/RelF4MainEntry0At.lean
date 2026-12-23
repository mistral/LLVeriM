import Equiv.Whole.LibOkExactF4Entry

/-!
# `@main()`'s entry pair at pinned witnesses

`RelF4.R_F4_main_entry0_a` with `R_F4`'s `AtBlockF4` disjunct given at the witnesses its proof uses
(`LibOkExactF4Stmt.AtBlockF4At` at block 0, the empty environment `#[]` and the state
`enterSt {} f (fn.attrs.meet {}) s1`). Those are where `LibOkExactF4Entry.curL_start`
pins LLVM2Lean's cursor. This is the `@main()` analogue of `RelF4CalleeEntryAt`, and it gives the
pinned closure of `R_F4I (PinF4 …)` its entry pair for `LockMain0F4'`.

* `R_F4_main_entry0_atBlock` (in `RelF4`, beside `R_F4_main_entry0_a`, which is derived from it): the proof,
  concluding the pinned `AtBlockF4At` (with `SegAt` and the head facts);
* `R_F4_main_entry0_at`: `∃ n d w b, HeadF1 … ∧ fn.blocks[0]? = some b ∧
  AtBlockF4At … 0 b #[] (enterSt …) ∧ R_F4 …`;
* `LibOkExactF4Entry.pinF4_entry0`: `R_F4 ∧ PinF4` at the entry pair, from `ReachL` at the call of
  `@main` (any start `(fL, argsL)`), with the cursor from `LibOkExactF4Entry.curL_start_a`. Its
  binders mirror `pinF4_entry_argc`, and `LockMain0F4'` calls it at its entry.

Rule 6: `RelF4MainEntry0AtExamples` (`pinF4_entry0_real`, `recurse_pinF4_entry0`). Same premises as
`R_F4_main_entry0_a`, so its rule-6 instances apply too (`RelF4Lock.lock_main0_F4_a`
discharges them at corpus programs).
-/

namespace Equiv.Whole.RelF4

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

set_option autoImplicit false

/-! ## `@main()`'s entry at named witnesses -/


/-- **`RelF4.R_F4_main_entry0_at`** (for `LockMain0F4'` and `pinF4_entry0`):
`RelF4.R_F4_main_entry0_a`'s premises, with its conclusion `R_F4` kept alongside the pinned
`AtBlockF4At` at block 0 (`fn.blocks[0]? = some b`), the empty environment and the state
`enterSt {} f (fn.attrs.meet {}) s1`. The analogue of `R_F4_callee_entry_at`. -/
theorem R_F4_main_entry0_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF3 μ0 σ2 s1.mem.pushFrame) (hfa : Equiv.Corr.inertAttrsL fn.attrs = true) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable q F s0.2.2) (hG : GlobalsInv μ0 q s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem) (hNFG : GlueF4.NoFragG s1)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = [])
    (hos : s1.os.started = false) :
    ∃ (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      HeadF1 q ws m F s0.2.2 w d (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) ∧
      fn.blocks[0]? = some b ∧
      AtBlockF4At q μ0 m o s0.2.2 w d (Equiv.Corr.deadF4 q d) (entryMainV df b0 s0 σ2 va)
        (GlueF4.entryL4 m o f fn [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n))
        (some (mainPos0 df b0 s0 σ2 va)) 0 b ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
      R_F4 q ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
        (GlueF4.entryL4 m o f fn [] s1 n) := by
  obtain ⟨n, hSA, d, w, b, hH, hG', hGL', hLib', hAt⟩ :=
    R_F4_main_entry0_atBlock q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hT hact
      hσ hMF hfa hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hacts
  have hb : fn.blocks[0]? = some b := by
    obtain ⟨-, -, -, hb, -⟩ := hAt; exact hb
  exact ⟨n, d, w, b, hH, hb, hAt, hSA, d, w, hH, hG', hGL', hLib',
    Or.inl ⟨0, b, _, _, hAt, hos⟩⟩

end Equiv.Whole.RelF4

/-! ## `@main()`'s entry pair, related and pinned -/

namespace Equiv.Whole.LibOkExactF4Entry

open Equiv.Whole.RelF4
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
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
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.LibOkExactF4Stmt (CurL PinF4 AtBlockF4At)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`@main()`'s entry pair is in `R_F4 ∧ PinF4`** (the pinned closure's entry for `LockMain0F4'`;
the `i32 main()` twin of `pinF4_entry_argc`): `LockMain0F4'Stmt`'s entry premises, and LLVM2Lean's
machine at the call of `@main` (`ReachL … (.call ⟨.fn f, [], [], {}⟩ rootStack, s1)`), give `R_F4`
and `PinF4` at the entry pair. `R_F4_main_entry0_at` gives the pinned `AtBlockF4At` at block 0, `#[]`
and `enterSt {} f (fn.attrs.meet {}) s1`, and `curL_start_a` the cursor there (`entryOKa` from F4's
signature and attributes, `NorecOK` from the empty activation stack). -/
theorem pinF4_entry0 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      ∀ (fL : FnId) (argsL : M (List Val)),
      ReachL m fL argsL o (.call ⟨.fn f, [], [], {}⟩ rootStack, s1) →
      ∃ n, R_F4 q ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (GlueF4.entryL4 m o f fn [] s1 n) ∧
        PinF4 q ws m F s0.2.2 o fL argsL μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (GlueF4.entryL4 m o f fn [] s1 n) := by
  intro o F s0 σ2 va f' s1 μ0 hT _ _ _ hact hacts hos hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG
    hBK hPd fL argsL hR
  letI : Who := Who.main
  have hfa := inF4L_attrs_a hL hf
  obtain ⟨n, d, w, b, hH, hb, hAt, hRF4⟩ :=
    R_F4_main_entry0_at q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hT hact
      hσ hMF hfa hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hacts hos
  have hok : Equiv.Sim.L.entryOKa m fn [] {} = true :=
    Equiv.Sim.L.entryOKa_F2 (inF4L_norec_a hL) rfl (Equiv.Corr.inertAttrsL.meet_speculatable hfa)
      (by rw [hty]; rfl) (by simp) (hM_of_InF4L_a hL f fn hf).1 (by rw [hty])
  have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [hact])
  exact ⟨n, hRF4, d, w, hH, Or.inl ⟨0, b, _, _, hAt, curL_start_a n hR hf hok hnr hb, hos⟩⟩

end Equiv.Whole.LibOkExactF4Entry
