import Equiv.Whole.RelF6EntryProof
import Equiv.Whole.CallArgsF6

/-!
# The callee's entry at F6 from `ArgsLiveF6` (CallDef6 part (a))

`R_F6_callee_entry6` is `RelF6EntryProof.R_F6_callee_entry` with the arguments' liveness
`CallArgsF6.ArgsLiveF6` in place of `RelF4.ArgsLiveF4`: a pointer argument into a stack block need not
be alive or owned by a frame (a dangling stack pointer passed to a callee, as `call_sim6` allows). This is
sound because the callee's `InvF6` reads arguments through `LocalsLiveF6`, whose stack disjunct has
exactly `ArgsLiveF6`'s conjuncts. There is no `NoFrag4` premise (`InvF6` has none). The memory part
(`MemF6` under `Mem.pushFrame`/`callSt`: lock, `AddrAgreeNoArgv`, `LiveAgree`, `StackOwned`,
`VFrameCover`) is `R_F6_callee_entry`'s, through `RelF6EntryProof`'s `lockF6_callSt`,
`stackOwned_pushFrame` and `vFrameCover_callSt`.

`CalleeEntry6` is the statement as a named `Prop`, the form `CallDefF6` (part (d)) consumes;
`calleeEntry6 : CalleeEntry6` is its proof. `R_F6_callee_entry` is the corollary at `ArgsLiveF6.of_F4`.
-/

namespace Equiv.Whole.CalleeEntryF6

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock)
open Equiv.Ops (MemInv MemF3 PtrBytesOk FragsIn)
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
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG ArgsLiveF4 ArgvOnly4 HeapLogged)
open Equiv.Whole.RelF6
open Equiv.Whole.F6 (OracleFrom6 VStep6 Rq6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
open Equiv.Whole.RelF6EntryProof (memF6_setUsed lockF6_callSt liveAid_callSt stackOwned_pushFrame
  vFrameCover_callSt)
open Equiv.Whole.CallArgsF6 (ArgsLiveF6)

/-- **The callee's entries are related, F6, from `ArgsLiveF6`** (CallDef6 part (a)):
`RelF6EntryProof.R_F6_callee_entry` with `hAL : ArgsLiveF6` in place of `ArgsLiveF4`, so a pointer
argument may name a dead stack block or one no frame owns. Same conclusion, other premises unchanged. -/
theorem R_F6_callee_entry6 {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [AdCarry Ad E New] (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF6 μ st1.1 s1.mem false Ad)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF6 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem) (hUO : UnnamedOk6 q μ st1 s1.mem)
    (hAc : ActsF6 m s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hMP : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s1.mem)
    (hO : OracleFrom6 (VStep6 q F) Rq6 o x (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) (Ad := Ad) := by
  -- F3's entry at the empty-argument liveness, then `InvF4` at the arguments' F4 liveness: the
  -- invariant is the only part of `R_F3_callee_entry`'s conclusion that reads `ArgsLive`/`ArgvOnly`.
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry μ.ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hmeta : ∀ bk, (enterSt {} g (fng.attrs.meet {}) s1).mem.meta? bk = s1.mem.meta? bk := by
    intro bk; simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩, dfg, w,
    ⟨hg, hd, hw, hR, rfl, hty, hT⟩, hG, hGLog, hLib, Or.inl ?_⟩
  · intro T O r hr k
    rw [hx, hxs]
    simp only [entryV, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  have hp := hMF.inv.push
  refine ⟨0, vs.toArray, (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1),
    ⟨b, vb, sc0, [], hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    RelF4.globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF6_enter {} g hg hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_, ?_⟩, hos⟩
  · exact RelF4.EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryL, entryV] using hE)
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hg).1
      · exact ha x hx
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
  · exact memF6_setUsed _ _
      { inv := ⟨Equiv.Bridge.MemRel.of_memory_stack (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
          hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
          ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
          hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩
        sb := SizeBound.push hMF.sb
        nc := Equiv.Ops.LiveBound.NoCopy.push hMF.nc
        lock := lockF6_callSt hMF.lock
        vab := ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩
        padG := fun b o hp => by simpa [Mem.pushFrame, Mem.meta?] using hMF.padG b o hp
        addr := AdCarry.pushFrame hMF.addr
        live := fun aid b base hb => by
          simpa [entryV, Mem.pushFrame, Mem.meta?] using liveAid_callSt (dfg := dfg) (args := args) (hMF.live aid b base hb)
        owned := stackOwned_pushFrame hMF.owned
        vcover := vFrameCover_callSt hMF.vcover
        place := hMF.place.of_fixed fun b k' hk' =>
          ⟨k', by simpa [Mem.pushFrame, Mem.meta?] using hk', rfl, id⟩
        glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_pushFrame hMF.glue.1,
          hMF.glue.2.fixedKept hMF.inv.rel.mapped fun b k hk =>
            ⟨k, by simpa [Mem.pushFrame, Mem.meta?] using hk, rfl⟩⟩
        heap := hMF.heap.pushFrame
        stackSz := hMF.stackSz.pushFrame }
  · obtain ⟨h0, h4, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact RelF3.lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _,
      calleeKeep6_enterSt, fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · exact h4 w (by simpa using hw)
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases (h1 a ha' aid ha).2 with ⟨b, r, k, hb, hk, hgk⟩ | ⟨b, r, k, fam, hb, hk, hh, hpd⟩ |
          ⟨le, b, k, h1, h2, h3, h5, h6, h7, h8⟩
      · exact Or.inl ⟨b, r, k, hb, by rw [hmeta]; exact hk, hgk⟩
      · exact Or.inr (Or.inl ⟨b, r, k, fam, hb, by rw [hmeta]; exact hk, hh, hpd⟩)
      · exact Or.inr (Or.inr ⟨le, b, k, h1, h2, by rw [hmeta]; exact h3, h5, h6, h7, h8⟩)
    · exact hLM
    · intro aid b base k hb hk hs
      exact hSL aid b base k hb (by rw [hmeta] at hk; exact hk) hs
    · intro aid b base k fam hb hk hs
      exact hHL aid b base k fam hb (by rw [hmeta] at hk; exact hk) hs
    · intro i v hv hex aid ha hGC
      obtain ⟨b, r, k, hb, hk, hgk⟩ := hGC
      obtain ⟨b', r', k', hb', hk', hl, hh, hpd⟩ :=
        hAO i v hv hex aid ha ⟨b, r, k, hb, by rw [hmeta] at hk; exact hk, hgk⟩
      exact ⟨b', r', k', hb', by rw [hmeta]; exact hk', hl, hh, hpd⟩
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by rw [hmeta]; exact hk, hs⟩
    · refine ⟨fun aid b base k hb hk hs => hAI.1 aid b base k hb ?_ hs, hAI.2⟩
      rw [hmeta] at hk; exact hk
    · exact hMP.of_meta hmeta
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩
    · rw [hx, hid]; rfl
    · rw [hxs]; rfl
  · -- No root has a slot at the entry scope (the arguments, `RelInit.entry_block`).
    obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
    rw [hsc] at hsc'
    have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
    subst e0
    exact RelF4.rootsF4_entry hR
  · exact GlueF4.constGlobals_of_meta hCG hmeta
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨⟩
      exact RelF6Unnamed.UnnamedOk6.of_meta (RelF6Unnamed.UnnamedOk6.of_genv hUO (by rw [hxs]; rfl)) hmeta
    · simpa [enterSt, StG.setMem, StG.setActive, StG.setActs, FVM.HasTicks.tick] using hO


/-- **CallDef6 part (a), as a named `Prop`**: `R_F6_callee_entry6`'s statement, the form `CallDefF6`
(part (d)) consumes. -/
def CalleeEntry6 : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap), CorrWith ws q m → FunTable q F genv →
    ∀ {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock},
    m.funcs[g]? = some fng → q.m_definitions[g]? = some dfg →
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
    ∀ (dt : dtyp), TyRel dt fng.ty.ret →
    ∀ (args : List (dtyp × dvalue)) (vs : List Val), ArgsRel μ.ι args fng.ty.params vs →
    ∀ (st1 : FusedS), globals st1 = genv → ∀ (s1 : St), activeOK m s1 →
    MemF6 μ st1.1 s1.mem →
    Equiv.Corr.inertAttrsL fng.attrs = true → s1.accessFree = true →
    GlobalsInv μ q genv s1 → GlueF4.GlobalsLogInv μ q genv s1.mem →
    LibTable q F genv →
    ∀ (x : VPos), x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)) →
    x.st = callSt st1 dfg args →
    RelF3.LogMatch μ x s1.mem → ArgsLiveF6 μ x s1.mem args vs →
    RelF3.StackLogged μ x s1.mem → HeapLogged μ x s1.mem →
    ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem → PadG μ s1.mem →
    RelF3.AlignInv μ x s1.mem → Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1 →
    μ.pad = Equiv.Ops.MemInvInitF4.padF4 m →
    LocalsInLogG q x (Equiv.Corr.argvOf dfg) → GlueF4.MemInLogG q x →
    GlueF4.ConstGlobals μ q genv s1.mem → UnnamedOk6 q μ st1 s1.mem →
    ActsF6 m s1 → Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem →
    Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s1.mem →
    OracleFrom6 (VStep6 q F) Rq6 o x (FVM.HasTicks.tick s1 .int) → s1.os.started = false →
    ∃ n, R_F6 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n)

/-- **CallDef6 part (a)**: `CalleeEntry6` holds. -/
theorem calleeEntry6 : CalleeEntry6 :=
  fun q ws m F genv o μ hC hT _ _ _ _ hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF hfa hAF hG hGLog
      hLib x hx hxs hLM hAL hSL hHL hAO hPG hAI hGL hPd hLG hMLG hCG hUO hAc hBK hMP hO hos =>
    R_F6_callee_entry6 q ws m F genv o μ hC hT hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF hfa hAF hG
      hGLog hLib x hx hxs hLM hAL hSL hHL hAO hPG hAI hGL hPd hLG hMLG hCG hUO hAc hBK hMP hO hos

/-- `R_F6_callee_entry6` gives `R_F6_callee_entry` (`ArgsLiveF6.of_F4`): the F6 entry only
weakens the arguments' premise. -/
theorem R_F6_callee_entry_of6 {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [AdCarry Ad E New] (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF6 μ st1.1 s1.mem false Ad)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem) (hUO : UnnamedOk6 q μ st1 s1.mem)
    (hAc : ActsF6 m s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hMP : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s1.mem)
    (hO : OracleFrom6 (VStep6 q F) Rq6 o x (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) (Ad := Ad) :=
  R_F6_callee_entry6 q ws m F genv o μ hC hT hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF hfa hAF hG
    hGLog hLib x hx hxs hLM (Equiv.Whole.CallArgsF6.ArgsLiveF6.of_F4 hAL) hSL hHL hAO hPG hAI hGL hPd hLG
    hMLG hCG hUO hAc hBK hMP hO hos

end Equiv.Whole.CalleeEntryF6
