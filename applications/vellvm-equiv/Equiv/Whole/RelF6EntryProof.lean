import Equiv.Whole.RelF6
import Equiv.Whole.EntryF1
import Equiv.Whole.RelF6Unnamed
import Equiv.Whole.RelF6AdCarry

/-!
# F6's entries are in `R_F6`

`R_F6_callee_entry`, `R_F6_main_entry0` and `R_F6_entry_argc` are `RelF4`'s `R_F4_callee_entry`,
`R_F4_main_entry0` and `RelF4Lock.R_F4_entry_argc` at F6: `MemF6` in place of `MemF3` (its `lock`,
`addr` and `live` fields are read through `meta?`, `byteAt` and Vellvm's byte map, which a frame push
and the stack counters `used`/`peak` do not change), `InvF6` in place of `InvF4` (no `NoFrag4`, so
no `NoFragG`), and the oracle invariant at the entry position (`hO`, at the caller's counter:
`enterSt` changes no counter). `GlueF6Step.R_F6_main_entry0`/`R_F6_entry_argc` are these.
`lower_attrs_inert_F6` gives `inertAttrsL` for an `InF6` program's definitions (`hfa`).
-/

namespace Equiv.Whole.RelF6EntryProof

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX

/-- **An F6 program's lowered definitions have inert attributes only** (`defX 6`'s
`dc_attrs.all (fnAttrOk p)` through `Lower.expand_inert`, as `LowerF5.def_ok5`). -/
theorem lower_attrs_inert_F6 (p : Prog) (hp : InF6 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions, d.df_prototype.dc_attrs.all inertFnAttr = true := by
  intro d hd
  rw [Equiv.Corr.Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  have h6 := hp
  simp only [InF6, f6?, f6fr?, fxfr?, Bool.and_eq_true, List.all_eq_true] at h6
  have h := h6.1.1.2 d0 hd0
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hat⟩, -⟩, -⟩, -⟩, -⟩ := h
  rcases d0 with ⟨dc, args, b0, bs⟩
  simp only [Equiv.Corr.Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    Equiv.Corr.Lower.endo_pa, Equiv.Corr.Lower.endo_fa]
  simpa [List.all_eq_true] using Equiv.Corr.Lower.expand_inert p _ (Equiv.Corr.Lower.groups_inert p) _
    (List.all_eq_true.2 hat)


end Equiv.Whole.RelF6EntryProof

namespace Equiv.Whole.RelF6EntryProof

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

/-- `MemF6` ignores LLVM2Lean's stack counters `used`/`peak` (`RelF3.memF3_setUsed` at F6). -/
theorem memF6_setUsed {μ : MemMap} {σ : VState} {mem : Mem} {wild : Bool}
    {Ad : PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] (u p : Nat)
    (h : MemF6 μ σ mem wild Ad) : MemF6 μ σ {mem with used := u, peak := p} wild Ad where
  inv := RelF3.memInv_setUsed u p h.inv
  sb := h.sb
  nc := h.nc
  lock := h.lock
  vab := ⟨h.vab.base, h.vab.zero⟩
  padG := h.padG
  addr := Equiv.Whole.RelF6.AdCarry.of_addr h.addr fun _ k' hk' => ⟨k', hk', rfl, rfl⟩
  live := h.live
  owned := h.owned
  vcover := h.vcover
  place := h.place
  glue := h.glue
  heap := h.heap
  stackSz := h.stackSz

/-- **`R_F6_callee_entry`'s memory**: Vellvm's `callSt` keeps the byte map (`MemRel.of_memory_stack`'s
`rfl`), and LLVM2Lean's `pushFrame` keeps block records and contents, so the lock is kept. -/
theorem lockF6_callSt {μ : MemMap} {st1 : FusedS} {m : Mem} {dfg : VDef} {args : List (dtyp × dvalue)}
    (h : LockF6 μ st1.1 m) : LockF6 μ (callSt st1 dfg args).1 m.pushFrame :=
  ⟨h.1, fun b k o q j as hk hb => h.2.1 b k o q j as (by simpa [Mem.pushFrame, Mem.meta?] using hk)
    (by simpa [Mem.pushFrame, Mem.byteAt] using hb),
    fun x p i aid b base k hr hb hk hl => by
      simpa [Mem.pushFrame, Mem.byteAt] using
        h.2.2 x p i aid b base k hr hb (by simpa [Mem.pushFrame, Mem.meta?] using hk) hl⟩

/-- Vellvm liveness is read on the byte map, which `callSt` keeps. -/
theorem liveAid_callSt {st1 : FusedS} {dfg : VDef} {args : List (dtyp × dvalue)} {aid : N} {P : Prop}
    (h : F6.VLiveAid st1.1 aid ↔ P) : F6.VLiveAid (callSt st1 dfg args).1 aid ↔ P := h

/-- `Mem.pushFrame` keeps block records and adds a frame, so `StackOwned` is kept. -/
theorem stackOwned_pushFrame {m : Mem} (h : StackOwned m) : StackOwned m.pushFrame := by
  intro b k hk hs ha
  obtain ⟨fr, hfr, hb⟩ := h b k (by simpa [Mem.pushFrame, Mem.meta?] using hk) hs ha
  exact ⟨fr, by simp [Mem.pushFrame, hfr], hb⟩

/-- `callSt` pushes the empty `initial_frame` over Vellvm's frames and keeps the byte map, so
`VFrameCover` is kept: the new frame names no pointer, the others are unchanged. -/
theorem vFrameCover_callSt {st1 : FusedS} {dfg : VDef} {args : List (dtyp × dvalue)}
    (h : VFrameCover st1.1) : VFrameCover (callSt st1 dfg args).1 := by
  intro f hf p hp aid ha a mb hr
  simp only [callSt, allocaSt, pushMS, mkMemoryStack, Equiv.Bridge.framesV, List.mem_cons] at hf hr
  rcases hf with rfl | hf
  · simp [initial_frame] at hp
  · exact h f hf p hp aid ha a mb hr

/-- **`StackOwned` at `@main`'s entry**: after `initModule` and `argv` there is no stack block
(`MemInvInitMain.NoStack`), so `StackOwned` holds vacuously; `stackOwned_pushFrame` then carries it to
`s1.mem.pushFrame`. -/
theorem stackOwned_of_noStack {m : Mem} (h : Equiv.Ops.MemInvInitMain.NoStack m) : StackOwned m :=
  fun b k hk hs _ => absurd hs (h b k hk)

/-- **The callee's entries are related, F6** (`RelF4.R_F4_callee_entry` at F6): `MemF6` for `MemF3`,
`InvF6` for `InvF4` (so no `NoFrag4` premise), and the oracle at the entry position (`hO`, at the
caller's counter, which `enterSt` keeps), at any request map `Rq` (`R_F6`'s parameter). -/
theorem R_F6_callee_entry {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : PtrMap → Mem → Prop}
    {E : N → Prop} {New : N → Z → BlockMeta → Prop} [AdCarry Ad E New] (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hMP : MemPtrsF6Defs.MemPtrsLive6 μ x s1.mem)
    (hO : OracleFrom6 (VStep6 q F) Rq o x (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n)
      (Rq := Rq) (Ad := Ad) := by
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
    · exact RelF3.accessFree_enterSt_empty _ _ _ hfa hAF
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
          ⟨le, b, k, h1, h2, h3, h4, h5, h6, h7, ⟨fr, hfr, hb⟩, h8⟩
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


/-- **`@main`'s entry pair is in `R_F6`**, `i32 main()`: `RelF4.R_F4_main_entry0` with `MemF6`, `InvF6`
(no `NoFragG`) and the oracle at the entry (`hO`), at any request map `Rq` (`R_F6`'s parameter). -/
theorem R_F6_main_entry0 {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : PtrMap → Mem → Prop}
    {E : N → Prop} {New : N → Z → BlockMeta → Prop} [AdCarry Ad E New] (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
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
    (hMF : MemF6 μ0 σ2 s1.mem.pushFrame false Ad) (hAF : s1.accessFree = true)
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
    (hO : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o (mainPos0 df b0 s0 σ2 va)
      (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va)
      (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) (Rq := Rq) (Ad := Ad) := by
  letI : Who := Who.main
  have hfa : Equiv.Corr.inertAttrsL fn.attrs = true :=
    EntryF1.attrs_inert hC (lower_attrs_inert_F6 p hp) fn (Array.mem_of_getElem? hf)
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
  have hmeta : ∀ bk, (enterSt {} f (fn.attrs.meet {}) s1).mem.meta? bk = s1.mem.meta? bk := by
    intro bk; simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  have hnl : ∀ i v, Maps.lookup i (locals (mainPos0 df vb s0 σ2 va).st) ≠ some v := by
    intro i v hv
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
    rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨rfl, rfl, ?_⟩, df, w, ⟨hf, hdf, hw, hR, rfl, hty', hT⟩,
    hG, hGLog, hLib, Or.inl ?_⟩
  · intro T O r hr k
    simp only [entryMainV, mainPos0, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  refine ⟨0, (([] : List Val).toArray), (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1),
    ⟨b, vb, sc0, [], hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    RelF4.globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_, fun _ => rfl, Nat.le_refl _, ?_, ?_,
    actsF6_enter {} f hf hfa (actsF6_nil hacts), ?_, ?_, ?_⟩, hos⟩
  · exact RelF4.EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryMainV, entryL] using hE)
  · exact ⟨⟨⟨f', hσ⟩, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons, hact] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hf).1
      · exact absurd hx List.not_mem_nil
    · exact RelF3.accessFree_enterSt_empty _ _ _ hfa hAF
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · exact memF6_setUsed _ _ hMF
  · refine ⟨⟨⟨fun i v hv => (hnl i v hv).elim, fun w hw => by simp at hw,
        fun i v hv => (hnl i v hv).elim, fun aid le h => by simp [mainPos0] at h⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _,
      calleeKeep6_enterSt,
      fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · intro aid b base k _ hk hs
      exact (hNS b k (by rw [hmeta] at hk; exact hk) hs).elim
    · intro aid b base k fam _ hk hs
      exact (hNH b k fam (by rw [hmeta] at hk; exact hk) hs).elim
    · intro i v hv; exact (hnl i v hv).elim
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by rw [hmeta]; exact hk, hs⟩
    · refine ⟨fun aid b base k _ hk hs => (hNS b k (by rw [hmeta] at hk; exact hk) hs).elim,
        fun aid le h => by simp [mainPos0] at h, fun aid le h => by simp [mainPos0] at h⟩
    · exact hMP.of_meta hmeta
  · rintro _ ⟨⟩
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [hid]; rfl
  · refine RelF4.rootsF4_of_lv fun i _ => ?_
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp [RelF4.lvF4, addAll, locals, entryMainV, Equiv.Sim.VInstr.callStV, Maps.lookup,
      Maps.empty, h0]
  · rintro _ ⟨⟩
    exact ⟨fun i v hv => (hnl i v hv).elim, hMLG⟩
  · exact GlueF4.constGlobals_of_meta hCG hmeta
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨⟩
      exact RelF6Unnamed.UnnamedOk6.of_meta (RelF6Unnamed.UnnamedOk6.of_genv hUO rfl) hmeta
    · simpa [enterSt, StG.setMem, StG.setActive, StG.setActs, FVM.HasTicks.tick] using hO

/-- **`llvm2lean-run`'s set-up for `main(i32, ptr)` keeps the OS state** (`Equiv.Sim.L.mainSetupL`:
`initModule`, llvm2lean `IR/Spec/KeepsOs/Fn.lean:932`, then `argvSetupL`'s two global allocations
and writes). From `St.init` (`os.started = false`) the entry state's OS is unstarted, which is
`R_F6_entry_argc`'s `hos` (`RelF4.os_of_run`). -/
theorem keepsOs_mainSetupL (m : Module) (f : FnId) (file : String) :
    Fixes StG.os (Equiv.Sim.L.mainSetupL m f file : M CallTarget) := by
  unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL
  keepsOs
  exact keepsOs_initModule m

/-- **`@main`'s entry pair is in `R_F6`**, `i32 main(i32, ptr)`: `RelF4Lock.R_F4_entry_argc` through
`R_F6_callee_entry`, without `NoFragG` and with the oracle at the entry (`hO`), at any request map
`Rq` (`R_F6`'s parameter). -/
theorem R_F6_entry_argc {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : PtrMap → Mem → Prop}
    {E : N → Prop} {New : N → Z → BlockMeta → Prop} [AdCarry Ad E New] (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable (Equiv.Corr.lower p) F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF6 μ0 s0.1 s1.mem false Ad →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable (Equiv.Corr.lower p) F s0.2.2 → GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 →
      GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem →
      GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv) →
      GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem →
      UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem →
      Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPosArgc df b0 s0 pv) s1.mem →
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o (mainPosArgc df b0 s0 pv)
        (FVM.HasTicks.tick s1 .int) → s1.os.started = false →
      ∃ n, R_F6 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPosArgc df b0 s0 pv)
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
        (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) (Rq := Rq) (Ad := Ad) := by
  intro o F s0 pv pl s1 μ0 hT _ _ _ hact hacts hmeta hkind hlive ⟨a, aid, hpv⟩ _ hM hAF hNS hNH hPG hpad hpr
    hLib hG hGL hGLog hMLG hCG hUO hBK hPd hMP hO hos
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
  have hLG : LocalsInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv) (Equiv.Corr.argvOf df) := by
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
  have hfa : Equiv.Corr.inertAttrsL fn.attrs = true :=
    EntryF1.attrs_inert hC (lower_attrs_inert_F6 p hp) fn (Array.mem_of_getElem? hf)
  exact R_F6_callee_entry (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 hC hT hf hdf hb0 _ hret _ _ hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    hfa hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hPd hLG hMLG hCG hUO (actsF6_nil hacts) hBK hMP hO hos


end Equiv.Whole.RelF6EntryProof
