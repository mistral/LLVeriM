import Equiv.Whole.UBFreePrefixLockProofF4
import Equiv.Whole.UBFreeF4ConverseEntry
import Equiv.Whole.PrefixLockEntryX

/-!
# layer 4: the entry leg

The entry of the lock is `Lk` at `@main`'s entry position, `i32 @main()` case. Fact 1
(`R_F4X` at the entry pair) is `PrefixLockEntryX.R_F4X_main_entry0`, whose `hEx` premise
`hX_of_exact` restates at `mainPos0`. This file adds fact 2 and assembles `LockAt`:

* `runL_nil_call`: `runL m f (pure [])` is `initModule`'s events, then the call of `main`, then the
  start frame's exit continuation, which passes errors through.
* `lockAt_main0`: `LockAt` at `mainPos0` from `initModule`'s run and fact 1 (`GlueF1.callL_eq` and
  `GlueF4.restL_entryL4` turn the call into `restL` of the entry segment).
* `runL_argv_call`, `lockAt_main_argc`: the same at `i32 @main(i32, ptr)`'s `mainPosArgc`, from
  `main`'s set-up run (`initModule`, then `argvSetupL`); the call is `Sim.L.run_call_main_argv`.
  Fact 1 there (`R_F4X` at the argc entry pair) is a premise; it comes from
  `PrefixLockInvXFrame.R_F4X_callee_entry` as `RelF4.lock_main_argc_F4` gets it from
  `R_F4_callee_entry`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreePrefixLockEntryF4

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
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos IntrUnbound)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X InvX)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `R_F4X_main_entry0`'s `hX` from `memF3_init_F4_main0_log4_exact`'s last conjunct (at `sL = s1`):
`@main`'s entry position has an empty log and reads `s0`'s globals. -/
theorem hX_of_exact {q : mcfg dtyp} {μ0 : MemMap} {s0 : FusedS} {s1 : St}
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (σ2 : state) (va : ptr)
    (hE : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = s1.mem.meta? b) →
        LogExact q μ0 x mem ∧ ConstExact q μ0 x mem ∧ HeapAlivePos mem) :
    ∀ mem : Mem, (∀ b, mem.meta? b = s1.mem.meta? b) →
      LogExact q μ0 (mainPos0 df b0 s0 σ2 va) mem ∧ ConstExact q μ0 (mainPos0 df b0 s0 σ2 va) mem ∧
        HeapAlivePos mem :=
  fun mem hm => hE _ mem (Equiv.Whole.UBFreeF4ConverseEntry.mainPos0_log df b0 s0 σ2 va)
    (Equiv.Whole.UBFreeF4ConverseEntry.mainPos0_globals df b0 s0 σ2 va) hm

/-- **Fact 2 at the entry, generic part**: LLVM2Lean's run of `main` with no arguments is
`initModule`'s events, then the call of `main` from `initModule`'s state, then a continuation `K` (the
start frame's exit processing) that passes errors through. -/
theorem runL_nil_call (m : Module) (f : FnId) (o : Orc) {l₁ : List Event} {s₁ : St}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret l₁ (.ok (), s₁)) :
    ∃ K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St),
      (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
      Equiv.Whole.runL m f (pure []) o =
        FVM.T.prepend l₁ ((haveI : Who := Who.main
          (Module.call {} m ⟨.fn f, [], [], {}⟩ : M Ret).run o s₁) >>= K) := by
  haveI : Who := Who.main
  rw [Glue.runL_nil]
  unfold runAt LLVM2Lean.IR.run
  rw [SemM.run_bind, hi]
  simp only [T.ret_bind]
  rw [runM_call_rootStack, bind_assoc, SemM.run_bind]
  refine ⟨_, ?_, rfl⟩
  intro e s; rfl

/-- **The entry lock at `i32 @main()`** (facts 1 and 2 at `mainPos0`): from `initModule`'s run and
`R_F4X` at the entry pair (`PrefixLockEntryX.R_F4X_main_entry0`), `LockAt` holds at
`mainPos0`. Fact 2: `runL` of `main` is `initModule`'s events, then `restL` of the entry segment
(`GlueF1.callL_eq`, `GlueF4.restL_entryL4`), then the start frame's exit continuation. -/
theorem lockAt_main0 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (s0 : FusedS) (σ2 : state) (va : ptr) (s1 : St) (μ0 : MemMap) (l₁ : List Event)
    (hf : m.funcs[f]? = some fn) (hok : entryOK m fn [] {} = true) (hact : s1.active = [])
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret l₁ (.ok (), s1))
    (hR : ∃ n, R_F4X q ws m F genv o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
      (GlueF4.entryL4 m o f fn [] s1 n)) :
    Equiv.Whole.UBFreePrefixLockProofF4.LockAt q ws m F genv o f (pure []) (mainPos0 df b0 s0 σ2 va) := by
  obtain ⟨n, hR⟩ := hR
  obtain ⟨K, hK, hrun⟩ := runL_nil_call m f o hi
  have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [hact])
  have hcall : (haveI : Who := Who.main; (Module.call {} m ⟨.fn f, [], [], {}⟩ : M Ret).run o s1) =
      Equiv.Whole.GlueF1.restL m o (GlueF4.entryL4 m o f fn [] s1 n) :=
    (Equiv.Whole.GlueF1.callL_eq m o n hf (Equiv.Sim.L.entryOKa_of_entryOK hok) hnr).trans
      (GlueF4.restL_entryL4 m o f fn [] s1 n).symm
  exact ⟨μ0, _, _, hR, l₁, K, hK, by rw [hrun, hcall]⟩

/-- **Fact 2 at the entry, `i32 @main(i32, ptr)`, generic part**: once `main`'s set-up
(`initModule`, then `argvSetupL`) has run to `s₁` with no event, LLVM2Lean's run of `main` on
`(1, argv)` is the call from `s₁`, then a continuation `K` (the start frame's exit processing and
`Exec.finish`) that passes errors through. -/
theorem runL_argv_call (m : Module) (f : FnId) (file : String) (o : Orc) {c : CallTarget} {s₁ : St}
    (hs : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret [] (.ok c, s₁)) :
    ∃ K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St),
      (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
      Equiv.Whole.runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o =
        FVM.T.prepend [] ((haveI : Who := Who.main
          (Module.call {} m c : M Ret).run o s₁) >>= K) := by
  haveI : Who := Who.main
  rw [Glue.runL_argv]
  unfold Equiv.Sim.L.runMainL runSetup
  rw [SemM.run_bind, hs]
  simp only [T.ret_bind, T.prepend_nil]
  rw [runM_call_rootStack, SemM.run_bind, map_eq_pure_bind, bind_assoc]
  refine ⟨_, ?_, rfl⟩
  intro e s; rfl

/-- **The entry lock at `i32 @main(i32, ptr)`** (facts 1 and 2 at `mainPosArgc`): from `main`'s
set-up run (`Sim.L.mainSetupL_argc1`'s form) and `R_F4X` at the entry pair, `LockAt` holds at
`mainPosArgc`. Fact 2: `runL` of `main` is the call from the set-up state, which
`Sim.L.run_call_main_argv`, `GlueF1.runBM_run_eq` and `GlueF4.restL_entryL4` turn into `restL` of
the entry segment (as `GlueF4E1ok.e1ok_main_argc_F4_key`), then the exit continuation. -/
theorem lockAt_main_argc (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (file : String) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (s0 : FusedS) (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hs : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    (hact : s1.active = []) (hm1 : (s1.mem.meta? pl.blk).isSome = true)
    (hR : ∃ n, R_F4X q ws m F genv o μ0 (mainPosArgc df b0 s0 pv)
      (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
      (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) :
    Equiv.Whole.UBFreePrefixLockProofF4.LockAt q ws m F genv o f
      (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) (mainPosArgc df b0 s0 pv) := by
  letI : Who := Who.main
  obtain ⟨n, hR⟩ := hR
  obtain ⟨K, hK, hrun⟩ := runL_argv_call m f file o hs
  have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ : M Ret).run o s1 =
      Equiv.Whole.GlueF1.restL m o (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) :=
    ((Equiv.Sim.L.run_call_main_argv (cfg := {}) hf hty hlpa hnr hsp hmem hact (by simp [FrameRoom]) hm1).trans
      (Equiv.Whole.GlueF1.runBM_run_eq m o f fn _ _)).trans (GlueF4.restL_entryL4 m o f fn _ s1 n).symm
  refine ⟨μ0, _, _, hR, [], K, hK, ?_⟩
  rw [hrun, hcall]

end Equiv.Whole.UBFreePrefixLockEntryF4
