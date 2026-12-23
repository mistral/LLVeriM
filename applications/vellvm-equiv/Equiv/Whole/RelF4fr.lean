import Equiv.Whole.RelF4
import Equiv.Whole.GlueF4fr
import Equiv.Whole.F4
import Equiv.Whole.EntryF4fr
import Equiv.Whole.RelF4frWalk

/-!
# `R_F4` closed under `StepF4Fr`, the F4fr locks and `equiv_F4fr`

**Status: proved, no `sorry`.** `blockLockF4fr_of_sim`
is proved (via `RelF4frWalk`/`RelF4frCall`), and `GlueF4fr`'s two E2 glue
theorems are proved.
`entry_of_F4fr`, `inF4frL_attrs`, `R_F4_main_entry0_fr` and `lock_main_argc_F4fr` are proved as
`RelF4`'s/`F4`'s proofs at `Orc.zero`; `lock_main0_F4fr` and `equiv_F4fr` are
assembled from the leaves, as `RelF4`'s and `F4.lean`'s. This file is to `RelF4`/`F4` what
`RelF3fr` is to `RelF3`/`F3`:

* **No new relation.** The relation is `RelF4.R_F4` at `o = Orc.zero`, unchanged.
  `blockLockF4fr_of_sim` closes it under `GlueF4fr.StepF4Fr`; the code prefix adds `freeze` at
  `Orc.zero` to `blockLockF4_of_sim`'s steps.
* **Entries.** `R_F4_callee_entry_fr` and `R_F4_main_entry0_fr` are `RelF4`'s with
  `InF4frD`/`InF4frL` (and `Orc.zero`). `entry_of_F4fr` is `F4.entry_of_F4` for F4fr. They are
  stated here so that `RelF4.lean` and `F4.lean` stay unchanged.

```
equiv_F4fr : InF4fr p → scalarParamsD p → CorrP p m → FileOk file → RunHypF4fr p → E2 ι p m file
```

The notion is E2 (LLVM2Lean at `Orc.zero`), as for F0fr to F3fr. There is no `LibOk` premise:
`Orc.zero` is `LibOk` (`libOk_zero`), so `E2` needs none, and `equiv_F4_E2` (F4's E2 corollary)
is `equiv_F4fr` restricted to F4 ⊆ F4fr once both are proved. The premises are otherwise
`equiv_F4`'s with `InF4fr` for `InF4`, and `GlueF4fr.RunHypF4fr` for `RunHypF4`: the same six
clauses over F4fr's positions (`Reach4Fr`, F4's machine with every step over `F1fr.Good` runners, so
that the run crosses a `freeze`). `RunHypF4fr p → RunHypF4 p`
(`GlueF4fr.runHypF4_of_fr`), so `equiv_F4fr` assumes at least F4's hrun; it is stronger exactly by the
positions a real run reaches past a `freeze` (the converse holds where `Reach4Fr ⊆ Reach4`,
`GlueF4fr.runHypF4fr_of_reach`). `Equiv.Corr.scalarParamsD` is unchanged.
-/

namespace Equiv.Whole.RelF4fr

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock InF4frD InF4frL lower)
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
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF4fr (StepF4Fr)
open Equiv.Whole.RelF4 (R_F4 R_F4_main_entry0)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The F4fr side condition -/

/-- **The entry of `equiv_F4fr`**: `F4.entry_of_F4`'s conclusion, for a program of F4fr. -/
theorem entry_of_F4fr (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF4fr p) (hc : CorrP p m) (hd : InF4frD (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map dc_name ++
        (lower p).m_globals.map (·.g_ident)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.kernels = [] ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) :=
  EntryF4.entry_of_F4fr_ba p m hp hc hd (BaFX.mcfg_ba_F4fr p hp)

/-! ## Entries -/

/-- **The callee's entries are related, F4fr**: `RelF4.R_F4_callee_entry`, which takes no fragment
premise; `hD`/`hL` are kept so the statement matches the other F4fr entries. -/
theorem R_F4_callee_entry_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : RelF4.ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : RelF4.HeapLogged μ x s1.mem)
    (hAO : RelF4.ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : RelF3.PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : RelF4.LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals x.st))
    (hAc : RelF4.ActsF4 s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hos : s1.os.started = false) :
    ∃ n, R_F4 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) :=
  RelF4.R_F4_callee_entry q ws m F genv o μ hC hT hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF
    hfa hAF hG hGLog hLib x hx hxs hLM hAL hSL hHL hAO hPG hAI hGL hPd hLG hMLG hCG hNF hAc hBK hos

open Equiv.Whole.RelF4 in
/-- `R_F4_main_entry0_fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `R_F4_main_entry0_fr` is the case `sigL4a?_of_sigL4?`. -/
theorem R_F4_main_entry0_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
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
    ∃ n, R_F4 q ws m F s0.2.2 Orc.zero μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m Orc.zero f fn [] s1 n) := by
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
    · exact RelF3.accessFree_enterSt_empty _ _ _ hfa hAF
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · exact RelF3.memF3_setUsed _ _ hMF
  · have hnl : ∀ i v, Maps.lookup i (locals (mainPos0 df vb s0 σ2 va).st) ≠ some v := by
      intro i v hv
      have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
      rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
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

open Equiv.Whole.RelF4 in
/-- **`@main`'s entry pair is in `R_F4` at `Orc.zero`, F4fr**: `RelF4.R_F4_main_entry0` with
`InF4frD`/`InF4frL`, with `NoHeap`, `GlobalsLive4`, `GlobalsLogInv` and `MemInLogG` at the
entry, concluding at `GlueF4.entryL4`, plus the further entry premises
(`ConstGlobals`, `NoFragG`, `BlockSane4`, `padF4`, `s1.acts = []`). The proof is
`RelF4.R_F4_main_entry0`'s, which uses no fragment premise. -/
theorem R_F4_main_entry0_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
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
    ∃ n, R_F4 q ws m F s0.2.2 Orc.zero μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m Orc.zero f fn [] s1 n) :=
  R_F4_main_entry0_fr_a (q := q) (ws := ws) (m := m) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (df := df) (b0 := b0) (f := f) (fn := fn) (hdf := hdf)
    (hf := hf) (hb0 := hb0) (hargs := hargs) (hty := hty) (F := F) (s0 := s0) (σ2 := σ2) (va := va)
    (f' := f') (s1 := s1) (μ0 := μ0) (hT := hT) (hact := hact) (hσ := hσ) (hMF := hMF) (hfa := hfa)
    (hAF := hAF) (hNS := hNS) (hNH := hNH) (hPG := hPG) (hLib := hLib) (hG := hG) (hGL := hGL)
    (hGLog := hGLog) (hMLG := hMLG) (hCG := hCG) (hNFG := hNFG) (hBK := hBK) (hPd := hPd)
    (hacts := hacts) (hos := hos)

/-- `inF4frL_attrs` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `inF4frL_attrs` is the case `sigL4a?_of_sigL4?`. -/
theorem inF4frL_attrs_a {m : Module} (hL : Equiv.Corr.InF4afrL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

/-- An F4fr function's attributes are inert (`funcL4`'s `inertAttrsL`, as `RelF4.inF4L_attrs`).
Proved as `RelF4.inF4L_attrs`. -/
theorem inF4frL_attrs {m : Module} (hL : InF4frL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true :=
  inF4frL_attrs_a (m := m) (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (g := g) (fn := fn) (hg := hg)

/-! ## The block lock -/


/-- `blockLockF4fr_of_sim` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `blockLockF4fr_of_sim` is the case `sigL4a?_of_sigL4?`. -/
theorem blockLockF4fr_of_sim_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m) :
    ∀ μ x cv cl, R_F4 q ws m F genv Orc.zero μ x cv cl →
      StepF4Fr F m q (R_F4 q ws m F genv Orc.zero) μ x cv cl := by
  rintro μ x cv cl ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩
  have hSf : Equiv.Whole.RunHypF3fr.SegAtFr F cv x := Equiv.Whole.RunHypF3fr.segAt_fr hS
  have hM : RelF4frLock.MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (RelF4.InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) := by
    rcases hA with hA | hM
    · exact RelF4frLock.midBlock4_fr (RelF4.atBlock_mid4 q ws m F genv Orc.zero hH hA)
    · exact RelF4frLock.midBlock4_fr hM
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none ∧ RelF4.nUCalls pre = 0
  · obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hni, hnc⟩ := hc
    rcases RelF4frWalk.blk_walk4_fr_a q ws m F genv hC hD hL hH hSf hG hGLog hLib hM pre _ hcode hnc with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact stepF4Fr_pre hxx hcx hlx hμ
        (RelF4frCall.call_step4_fr_a q ws m F genv hC hD hL hH hS' (RelF4.globalsInv_mono hμ hG)
          (GlueF4.globalsLogInv_mono hμ hGLog) hLib hM' id dt fe args anns obs md rest' hcode' hni)
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)
  · rcases RelF4frWalk.blk_walk4_fr_a q ws m F genv hC hD hL hH hSf hG hGLog hLib hM x.top.code []
        (by simp) (RelF4.nUCalls_eq_zero_of_noCall _ hc) with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact stepF4Fr_pre hxx hcx hlx hμ
        (RelF4frLock.atTerm_step4_fr_a q ws m F genv hC hD hL hH (RelF4.globalsInv_mono hμ hG)
          (GlueF4.globalsLogInv_mono hμ hGLog) hLib (RelF4frWalk.mid_term4_fr hC hH hS' hM' hcode'))
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)

/-- **`R_F4` is closed under `StepF4Fr` at `Orc.zero`**, for `q` and `m` related by `CorrWith` and
in F4fr on both sides: `RelF4.blockLockF4_of_sim` with `freeze` at `Orc.zero` in the code prefix
(`RelF3fr.blockLockF3fr_of_sim`'s pattern). A library call at `Orc.zero` succeeds (`libOk_zero`,
`GlueF4.libOk_not_excusedL4`), so it is a `LibStepFr`; an allocation that would exhaust
LLVM2Lean's memory (H2) breaks `RunHypF3.MemBound` or `GlueF4.MallocBound` (`GlueF4fr.RunHypF4fr`'s clauses)
and is an excused Vellvm segment (`GlueF4fr.ExcusedV4Fr`). The walk steps over `GlueF4fr.VStep4Fr`,
which crosses a `freeze`. -/
theorem blockLockF4fr_of_sim (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m) :
    ∀ μ x cv cl, R_F4 q ws m F genv Orc.zero μ x cv cl →
      StepF4Fr F m q (R_F4 q ws m F genv Orc.zero) μ x cv cl :=
  blockLockF4fr_of_sim_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL)

/-! ## The locks -/

open Equiv.Whole.RelF4 in
/-- `lock_main0_F4fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `lock_main0_F4fr` is the case `sigL4a?_of_sigL4?`. -/
theorem lock_main0_F4fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m Orc.zero f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl := by
  intro F s0 σ2 va f' s1 μ0 hT _ _ _ hact hacts hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG
    hBK hPd hos
  exact ⟨R_F4 q ws m F s0.2.2 Orc.zero,
    R_F4_main_entry0_fr_a q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty F s0 σ2 va f' s1 μ0 hT hact
      hσ hMF (inF4frL_attrs_a hL hf) hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hacts hos,
    blockLockF4fr_of_sim_a q ws m F s0.2.2 hC hD hL⟩

open Equiv.Whole.RelF4 in
/-- **The lock for `i32 main()` in F4fr**: the `hlock` premise of `GlueF4fr.e2_main0_F4fr`
(`RelF4.lock_main0_F4` at `Orc.zero` under `StepF4Fr`). -/
theorem lock_main0_F4fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m Orc.zero f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl :=
  lock_main0_F4fr_a (q := q) (ws := ws) (m := m) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (df := df) (b0 := b0) (f := f) (fn := fn) (hdf := hdf)
    (hf := hf) (hb0 := hb0) (hargs := hargs) (hty := hty)

open Equiv.Whole.RelF4 in
/-- `lock_main_argc_F4fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `lock_main_argc_F4fr` is the case `sigL4a?_of_sigL4?`. -/
theorem lock_main_argc_F4fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl := by
  intro F s0 pv pl s1 μ0 hT _ _ _ hact hacts hmeta hkind hlive ⟨a, aid, hpv⟩ _ hM hAF hNS hNH hPG hpad hpr
    hLib hG hGL hGLog hMIL hCG hNFG hBK hPd hos
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  refine ⟨R_F4 q ws m F s0.2.2 Orc.zero, ?_, blockLockF4fr_of_sim_a q ws m F s0.2.2 hC hD hL⟩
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
  exact RelF4.R_F4_callee_entry q ws m F s0.2.2 Orc.zero μ0 hC hT hf hdf hb0 _ hret _ _ hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (inF4frL_attrs_a hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hPd hLG hMIL hCG hNF (actsF4_nil hacts) hBK hos

open Equiv.Whole.RelF4 in
/-- **The lock for `i32 main(i32, ptr)` in F4fr**: the `hlock` premise of
`GlueF4fr.e2_main_argc_F4fr` (`RelF4.lock_main_argc_F4` at `Orc.zero` under `StepF4Fr`), with
`lock_main_argc_F4`'s premises: `hn`, `hkind`, `hlive`, `hpad`, `NoHeap`, `GlobalsLive4`,
`GlobalsLogInv` and `MemInLogG`. The proof is `lock_main_argc_F4`'s; it depends
only on `blockLockF4fr_of_sim`. -/
theorem lock_main_argc_F4fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl :=
  lock_main_argc_F4fr_a (q := q) (ws := ws) (m := m) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (df := df) (b0 := b0) (f := f) (fn := fn) (hdf := hdf)
    (hf := hf) (hb0 := hb0) (hlen := hlen) (hty := hty) (hn := hn)

/-! ## The theorem -/

open Equiv.Fragment (InF4fr) in
/-- **F4fr: F4 with `freeze`** (E2 at `Orc.zero`, under `RunHypF4fr`): `equiv_F4`'s premises with
F4fr for F4, and no `LibOk` premise (`Orc.zero` is `LibOk`). The assembly is `F4.equiv_F4`'s with
F4fr's lowering, entry, `hni` and locks, and `GlueF4fr`'s E2 glue.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF4fr p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4fr.RunHypF4fr p) :
    E2 ι p m file := by
  have hd := Equiv.Corr.lower_F4fr p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F4fr p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF4frL m := Equiv.Corr.inF4frL_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F4fr p hp
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF4fr.e2_main0_F4fr ι p m file _ df b0 rfl hd hp hc hmain hn hba hni hnd hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hk hrun
      (lock_main0_F4fr _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF4fr.e2_main_argc_F4fr ι p m file _ df b0 rfl hd hp hc hmain hn hba hni hnd hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hk hrun
      (lock_main_argc_F4fr _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

end Equiv.Whole.RelF4fr
