import Equiv.Whole.PrefixLockGen

/-!
# `InvXJ` across a call frame

`PrefixLockInvXFrame` re-parametrised over the position invariant `J` (`PrefixLockGen.InvXJ`,
`logKXJ`, `R_F4XJ`), with an `ExactThread` in place of `exact_pop`/`exact_resume`:

* `invXJ_mk`/`invXJ_invF4`/`invXJ_j`/`invXJ_intrUnbound`: assembling and projecting `InvXJ`.
* `R_F4XJ_callee_entry`: `PrefixLockInvXFrame.R_F4X_callee_entry` with `J` at the entered memory
  (`hEx`) in place of `Exact3`.
* `logKXJ_of_pop`: `logKXJ` after the pop, from `J` before it (`ExactThread.pop`) and the return
  step's `J` (third conjunct) as a premise; `logKXJ_of_pop_step` discharges that premise by
  `ExactThread.step` at the popped memory (`Ctx`, `LocalsLiveF4`, `ProvBound` at `y`).
* `j_resume`: `J` at the caller's resume `x2` (`exact3_resume`'s shape) from `logKXJ` at `y`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenInvXFrame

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
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos IntrUnbound Exact3 exact_pop exact_resume)

open Equiv.Whole.PrefixLockGen (PosInv InvXJ R_F4XJ logKXJ)
open Equiv.Whole.PrefixLockExactThread (ExactThread ExactThread.pop)

set_option autoImplicit false

/-! ## `InvXJ` -/

/-- Assembling `InvXJ`. -/
theorem invXJ_mk {J : PosInv} {q : mcfg dtyp} {genv : rmap dvalue} {μ : MemMap} {d : VDef} {x : VPos}
    {cl : SegL} {ρ : Env} {mem : Mem} (hI : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem) (hE : J q μ x mem)
    (hU : IntrUnbound q genv) : InvXJ J q genv μ d x cl ρ mem :=
  ⟨hI, hE, hU⟩

/-- `InvXJ`'s `InvF4`. -/
theorem invXJ_invF4 {J : PosInv} {q : mcfg dtyp} {genv : rmap dvalue} {μ : MemMap} {d : VDef}
    {x : VPos} {cl : SegL} {ρ : Env} {mem : Mem} (h : InvXJ J q genv μ d x cl ρ mem) :
    InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem :=
  h.1

/-- `InvXJ`'s `J`. -/
theorem invXJ_j {J : PosInv} {q : mcfg dtyp} {genv : rmap dvalue} {μ : MemMap} {d : VDef} {x : VPos}
    {cl : SegL} {ρ : Env} {mem : Mem} (h : InvXJ J q genv μ d x cl ρ mem) : J q μ x mem :=
  h.2.1

/-- `InvXJ`'s `IntrUnbound`. -/
theorem invXJ_intrUnbound {J : PosInv} {q : mcfg dtyp} {genv : rmap dvalue} {μ : MemMap} {d : VDef}
    {x : VPos} {cl : SegL} {ρ : Env} {mem : Mem} (h : InvXJ J q genv μ d x cl ρ mem) :
    IntrUnbound q genv :=
  h.2.2

/-! ## The callee's entry -/

/-- **The callee's entries are in `R_F4XJ`**: `PrefixLockInvXFrame.R_F4X_callee_entry` with `J`
at the entry position and the entered memory (`hEx`) for `Exact3`. -/
theorem R_F4XJ_callee_entry (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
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
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals x.st))
    (hAc : ActsF4 s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hEx : J q μ x (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1).mem)
    (hIU : IntrUnbound q genv) (hos : s1.os.started = false) :
    ∃ n, R_F4XJ J q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) := by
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
  refine ⟨0, b, vs.toArray,
    (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1), ⟨vb, sc0, [],
    hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF4.phiVals4], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF4_enter {} g hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_⟩, hos⟩
  · exact EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryL, entryV] using hE)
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
  · refine ⟨RelF3.memInv_setUsed _ _ ⟨Equiv.Bridge.MemRel.of_memory_stack
        (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
      hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
      ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
      hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩, RelF3.sizeBound_setUsed _ _ (SizeBound.push hMF.sb),
      Equiv.Ops.LiveBound.NoCopy.push hMF.nc, RelF3.ptrFragCanon_setUsed _ _ hMF.canon,
      ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩, MemF3.nofrag_pushFrame hMF.nofrag,
      fun b o hp => by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hMF.padG b o hp⟩
  · refine ⟨?_, hEx, hIU⟩
    obtain ⟨h0, h4, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact RelF3.lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
      RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _, noFrag4_enterSt hNF,
      calleeKeep4_enterSt, fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · exact h4 w (by simpa using hw)
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases (h1 a ha' aid ha).2 with ⟨b, r, k, hb, hk, hgk⟩ | ⟨b, r, k, fam, hb, hk, hh, hpd⟩ |
          ⟨le, b, k, h1, h2, h3, h4, h5, h6, h7, ⟨fr, hfr, hb⟩, h8⟩
      · exact Or.inl ⟨b, r, k, hb, by rw [hmeta]; exact hk, hgk⟩
      · exact Or.inr (Or.inl ⟨b, r, k, fam, hb, by rw [hmeta]; exact hk, hh, hpd⟩)
      · exact Or.inr (Or.inr ⟨le, b, k, h1, h2, by rw [hmeta]; exact h3, h4, h5, h6, h7,
          ⟨fr, by simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, hfr], hb⟩, h8⟩)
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
    exact rootsF4_entry hR
  · exact GlueF4.constGlobals_of_meta hCG hmeta

/-! ## The return -/

/-- **`logKXJ` at a return**: `J` before the pop gives `J` after it (`ExactThread.pop`); the return
step's `J` (`logKXJ`'s third conjunct) is the premise `hR`. -/
theorem logKXJ_of_pop {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {Ctx : mcfg dtyp → Equiv.Whole.RunHypF3.FTab → VPos → Prop} {J : PosInv}
    (T : ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    {μ μ' : MemMap} {y : VPos} {mem mem' : Mem} (hle : μ.Le μ') (hp : mem.popFrame = .ok mem')
    (hH : GlueF4.HeapRetLog4 (Equiv.Corr.lower p) F μ' y mem') (hE : J (Equiv.Corr.lower p) μ y mem)
    (hR : ∀ x2, GlueF4.VStep4 (Equiv.Corr.lower p) F y x2 → x2.callers.length + 1 = y.callers.length →
      x2.log = y.log → J (Equiv.Corr.lower p) μ' x2 mem') :
    logKXJ J (Equiv.Corr.lower p) F μ' y mem' :=
  ⟨hH, T.pop hle hp hE, hR⟩

/-- **`logKXJ` at a return, by `ExactThread.step`**: at a `Ctx` position `y` with an empty code
(the returning position), `LocalsLiveF4` and `ProvBound` at the popped memory, the return step
carries `J` (`ExactThread.step`: the head is vacuously a call, the callers shrink). -/
theorem logKXJ_of_pop_step {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {Ctx : mcfg dtyp → Equiv.Whole.RunHypF3.FTab → VPos → Prop} {J : PosInv}
    (T : ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    {μ μ' : MemMap} {y : VPos} {mem mem' : Mem} {ρ : Env} (hle : μ.Le μ') (hp : mem.popFrame = .ok mem')
    (hH : GlueF4.HeapRetLog4 (Equiv.Corr.lower p) F μ' y mem') (hE : J (Equiv.Corr.lower p) μ y mem)
    (hC : Ctx (Equiv.Corr.lower p) F y) (hcode : y.top.code = [])
    (hLL : LocalsLiveF4 μ' y ρ mem') (hPB : Equiv.Ops.ProvBound μ' y.st.1) :
    logKXJ J (Equiv.Corr.lower p) F μ' y mem' := by
  have hJ' : J (Equiv.Corr.lower p) μ' y mem' := T.pop hle hp hE
  refine ⟨hH, hJ', fun x2 hS hc hl => T.step hC hS (fun i c h => by rw [hcode] at h; cases h)
    (fun h => by omega) hl hLL hPB hJ'⟩

/-- **`J` at the caller's resume** (`exact3_resume`'s shape): from `logKXJ` at the callee's
returning position `y`, `J` at the caller's `x2` after the `ret` step, at a larger `μ'`. -/
theorem j_resume {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {Ctx : mcfg dtyp → Equiv.Whole.RunHypF3.FTab → VPos → Prop} {J : PosInv}
    (T : ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    {μ μ' : MemMap} {y x2 : VPos} {mem : Mem}
    (hS : GlueF4.VStep4 (Equiv.Corr.lower p) F y x2) (hc : x2.callers.length + 1 = y.callers.length)
    (hl : x2.log = y.log) (hle : μ.Le μ') (hK : logKXJ J (Equiv.Corr.lower p) F μ y mem) :
    J (Equiv.Corr.lower p) μ' x2 mem :=
  T.frame hle (Equiv.Whole.UBFreeF4Converse4.fixedFwd_of_meta fun _ _ h => h)
    (Equiv.Whole.UBFreeF4Converse4.heapAliveBack_of_meta fun _ _ h => h) (hK.2.2 x2 hS hc hl)

end Equiv.Whole.PrefixLockGenInvXFrame
