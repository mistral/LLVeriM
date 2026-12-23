import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# `@main`'s entry pair is in `R_F4X`

`RelF4.R_F4_main_entry0` (RelF4.lean:1211) with the widened invariant `InvX`
(`UBFreePrefixLockProofF4.InvX`, l.94): the block invariant at `@main`'s entry also carries
`LogExact`, `ConstExact`, `HeapAlivePos` and `IntrUnbound`. The proof is `R_F4_main_entry0`'s; the
four extras are premises in the form their producers give them:

* `hEx`: the last conjunct of `UBFreeF4ConverseEntry.memF3_init_F4_main0_log4_exact` (at every
  empty-log position over `s0`'s globals and every memory with `s1`'s block records; `enterSt`
  keeps them);
* `hIU`: `UBFreeF4Converse4.intrUnbound_main_entry` (the conjunct of
  `MemInvInitF4.interpreter_main_entry_F4_pre`).

The lock's entry leg and the rule-6 instance (`PrefixLockLkExamples`) consume it.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockEntryX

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

/-- **`@main`'s entry pair is in `R_F4X`**: `RelF4.R_F4_main_entry0` with `InvX`'s four extras
from `hEx` (at `enterSt`'s memory, which has `s1`'s block records) and `hIU`. -/
theorem R_F4X_main_entry0 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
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
    (hEx : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = s1.mem.meta? b) →
      LogExact q μ0 x mem ∧ ConstExact q μ0 x mem ∧ HeapAlivePos mem)
    (hIU : IntrUnbound q s0.2.2) (hos : s1.os.started = false) :
    ∃ n, R_F4X q ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) := by
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hdf] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ :=
    Equiv.Whole.RelInit.R_init0 μ0.ι hR hW hargs (by rw [hty]) s0 σ2
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock df.df_instrs.init df.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hty' : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by
    rw [hty]; exact TyRel.int 32
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨rfl, rfl, ?_⟩, df, w, ⟨hf, hdf, hw, hR, rfl, hty', hT⟩,
    hG, hGLog, hLib, Or.inl ?_⟩
  · intro T O r hr k
    simp only [entryMainV, mainPos0, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  refine ⟨0, b, (([] : List Val).toArray),
    (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1), ⟨vb, sc0, [],
    hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF4.phiVals4], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_, fun _ => rfl, Nat.le_refl _, ?_, ?_,
    actsF4_enter {} f hfa (actsF4_nil hacts), ?_, ?_⟩, hos⟩
  · exact EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryMainV, entryL] using hE)
  · exact ⟨⟨⟨f', hσ⟩, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons, hact] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hf).1
      · exact absurd hx List.not_mem_nil
    · obtain ⟨_, _, _, _, _, hfa⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hfa
      simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true'] at hAF ⊢
      refine ⟨hAF.1, ?_, ?_⟩
      · simp [enterSt, hfa, hAF.2.1]
        rfl
      · -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
        -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); the entered activation's `errnomem` is the
        -- default `readwrite` (`FnAttrs.act`, `Sem/Frame.lean:233`) and `enterSt` keeps `addrs`
        simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hAF ⊢
        simp [enterSt, hfa]
        exact hAF.2.2.imp_right fun h => ⟨rfl, h⟩
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · exact RelF3.memF3_setUsed _ _ hMF
  · have hnl : ∀ i v, Maps.lookup i (locals (mainPos0 df vb s0 σ2 va).st) ≠ some v := by
      intro i v hv
      have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
      rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
    refine ⟨?inv, ?ex⟩
    case ex =>
      have hE := hEx (mainPos0 df vb s0 σ2 va) (enterSt {} f (fn.attrs.meet {}) s1).mem
        (fun _ => rfl) rfl (fun bk => by simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?])
      exact ⟨hE.1, hE.2.1, hE.2.2, hIU⟩
    refine invF4_of_invF3 ⟨⟨RelF3.localsLive_of_noPtr _ _ _ (fun _ => rfl) (fun i v hv => (hnl i v hv).elim),
      ?_, ?_, ?_, ?_⟩, RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _⟩ ?_ ?_ ?_ ?_
    · intro aid b base k _ hk hs
      exact (hNS b k (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim
    · intro i v hv; exact (hnl i v hv).elim
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hs⟩
    · refine ⟨fun aid b base k _ hk hs => (hNS b k (by
          simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim,
        fun aid le h => by simp [mainPos0] at h, fun aid le h => by simp [mainPos0] at h⟩
    · intro aid b base k fam _ hk hs
      exact (hNH b k fam (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim
    · exact noFrag4_enterSt (noFrag4_of_noFragG hNFG hnl)
    · exact calleeKeep4_enterSt
    · exact fun aid b base k hb hk => hBK aid b base k hb
        (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk)
  · rintro _ ⟨⟩
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [hid]; rfl
  · -- No root is bound at `@main`'s entry: the locals are `callStV`'s empty map.
    refine rootsF4_of_lv fun i _ => ?_
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp [lvF4, addAll, locals, entryMainV, mainPos0, Equiv.Sim.VInstr.callStV, Maps.lookup, Maps.empty, h0]
  · -- `@main()` has no locals at entry
    rintro _ ⟨⟩
    refine ⟨fun i v hv => ?_, hMLG⟩
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
    rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  · exact GlueF4.constGlobals_of_meta hCG (fun bk => by
      simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?])


end Equiv.Whole.PrefixLockEntryX
