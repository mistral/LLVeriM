import Equiv.Whole.PrefixLockCallStepX
import Equiv.Whole.RelF4Lock
import Equiv.Whole.UBFreeF4ConverseEntry

/-!
# `@main(i32, ptr)`'s entry pair is in `R_F4X`

`RelF4.lock_main_argc_F4`'s entry (RelF4Lock.lean), at the widened invariant `InvX`: the same
argument facts (`ArgsRel`, `ArgsLiveF4`, `ArgvOnly4`, `LocalsInLogG`, `NoFrag4` at `mainPosArgc`)
fed to `PrefixLockInvXFrame.R_F4X_callee_entry` instead of `RelF4.R_F4_callee_entry`. The two
extras are premises, in the form `PrefixLockEntryX` takes them:

* `hEx`: `LogExact`/`ConstExact`/`HeapAlivePos` at every empty-log position over `s0`'s globals and
  every memory with `s1`'s block records (`enterSt` keeps them);
* `hIU`: `IntrUnbound q s0.2.2`.

Both have producers at the real entry (`UBFreeF4ConverseEntry`). `hEx` is the last conjunct of
`memF3_init_F4_argc_log4_exact`, at its `μ0` (`hEx_of_argc_exact` checks the form). `hIU` is
`intrUnbound_main_entry`, and `intrUnbound_argc_entry` shows it is about `mainPosArgc`'s globals.
`UBFreePrefixLockEntryF4.lockAt_main_argc` consumes it. Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockEntryArgcX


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
open Equiv.Whole.RelF4
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X InvX)
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos IntrUnbound)

set_option autoImplicit false

/-- **`@main(i32, ptr)`'s entry pair is in `R_F4X`**: `RelF4.lock_main_argc_F4`'s entry, by
`PrefixLockInvXFrame.R_F4X_callee_entry`, with `InvX`'s extras from `hEx` and `hIU`. -/
theorem R_F4X_main_argc (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hL : InF4L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap)
    (hT : FunTable q F s0.2.2) (hact : s1.active = []) (hacts : s1.acts = [])
    (hmeta : (s1.mem.meta? pl.blk).isSome = true)
    (hkind : ∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global)
    (hlive : ∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false)
    (hpvs : ∃ a aid, pv = (a, some [aid]))
    (hM : MemF3 μ0 s0.1 s1.mem) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hpad : ∀ o, μ0.pad pl.blk o = false) (hpr : PtrRel μ0.ι pv (.val pl))
    (hLib : LibTable q F s0.2.2) (hG : GlobalsInv μ0 q s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv)) (hCG : GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem)
    (hNFG : GlueF4.NoFragG s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hEx : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = s1.mem.meta? b) →
      LogExact q μ0 x mem ∧ ConstExact q μ0 x mem ∧ HeapAlivePos mem)
    (hIU : IntrUnbound q s0.2.2) (hos : s1.os.started = false) :
    ∃ n, R_F4X q ws m F s0.2.2 o μ0 (mainPosArgc df b0 s0 pv)
      (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
      (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) := by
  obtain ⟨a, aid, hpv⟩ := hpvs
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  have hA : ArgsRel μ0.ι (mainArgs pv) fn.ty.params [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨rfl, by rw [hty]; rfl, ?_⟩
    intro j x v t hx hv ht
    rw [hty] at hv
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.int 32, Equiv.Whole.RelInit.valRel_argc μ0.ι⟩
    | 1, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.ptr, .ptr _ _ hpr⟩
    | n+2, _, hv, _ => simp at hv
  -- argv's block: global, alive, visible and unpadded (`ArgsLiveF4`'s (L1) and its `GlobalConstAid`
  -- clause)
  have hgl : ∃ b r k, μ0.ι.blockOf aid = some (b, r) ∧ s1.mem.meta? b = some k ∧ k.kind = .global ∧
      k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ0.pad b o = false := by
    subst hpv
    cases hpr with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hmeta
      obtain ⟨hl, hh⟩ := hlive k hk
      exact ⟨b, base, k, hb, hk, hkind k hk, hl, hh, hpad⟩
  have hAL : ArgsLiveF4 μ0 (mainPosArgc df b0 s0 pv) s1.mem (mainArgs pv)
      [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨fun x hx p hp => ?_, fun w hw => ?_, fun x hx aid' ha => ?_⟩
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvPtrs] at hp
      · simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp hpv; exact Or.inl ⟨aid, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvAids] at ha
      · subst hpv
        simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha
        obtain ⟨b, r, k, hb, hk, hg, hl, hh, hp⟩ := hgl
        exact ⟨fun _ => ⟨b, r, k, hb, hk, hl, hh, hp⟩, Or.inl ⟨b, r, k, hb, hk, Or.inl hg⟩⟩
  -- `ArgvOnly`: the locals are `argc` (no allocation) and `argv`, which is `argvOf df`
  obtain ⟨x0, x1, hxs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  have hex : Equiv.Corr.argvOf df = some x1 := by
    simp [Equiv.Corr.argvOf, hxs, hn, Equiv.Fragment.isMain]; decide +kernel
  have hAO : ArgvOnly4 μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) s1.mem := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [RelF3.dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  -- `LocalsInLogG` at the entry: `argc` carries no allocation, and `argv` is the excepted `argvOf df`
  have hLG : LocalsInLogG q (mainPosArgc df b0 s0 pv) (Equiv.Corr.argvOf df) := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [RelF3.dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  -- `NoFrag4` at the entry: the globals' clause is `NoFragG`; the locals are `argc` (no pointer)
  -- and `argv`, which is the excepted `argvOf df`
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ0 s1 (Equiv.Corr.argvOf df)
      (locals (mainPosArgc df b0 s0 pv).st) := by
    refine fun b o q j as hfr => ⟨hNFG b o q j as hfr, fun i v hv hne p hp => ?_⟩
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; cases hp
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  exact Equiv.Whole.PrefixLockInvXFrame.R_F4X_callee_entry q ws m F s0.2.2 o μ0 hC hT hf hdf hb0 _ hret _ _
    hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (inF4L_attrs hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hPd hLG hMLG hCG hNF (actsF4_nil hacts) hBK
    (hEx _ _ (fun _ => rfl) rfl (fun bk => by
      simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]))
    hIU hos

/-- `R_F4X_main_argc`'s `hEx` is the last conjunct of
`UBFreeF4ConverseEntry.memF3_init_F4_argc_log4_exact` (`Exact3` unfolded). -/
theorem hEx_of_argc_exact {q : mcfg dtyp} {μ0 : MemMap} {s0 : FusedS} {s1 : St}
    (h : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = s1.mem.meta? b) →
      Equiv.Whole.UBFreeF4Converse4.Exact3 q μ0 x mem) :
    ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = s1.mem.meta? b) →
      LogExact q μ0 x mem ∧ ConstExact q μ0 x mem ∧ HeapAlivePos mem := h

end Equiv.Whole.PrefixLockEntryArgcX
