import Equiv.Whole.WalkInstrF5
import Equiv.Corr.FragmentF5Examples

/-!
# F5's block lock and the two locks for `@main`

The F5 twins of `RelF4Lock.blockLockF4_of_sim`, `RelF4.R_F4_main_entry0`, `RelF4Lock.R_F4_entry_argc`,
`RelF4Lock.lock_main0_F4` and `RelF4Lock.lock_main_argc_F4`, at F5's relation
`GlueF5Step.R_F5 … RqF5` and step `GlueF5Step.StepF5 … RqF5` (`Rq := RqF5.RqF5`, the reads of one step
of F5's run).

* **`blockLockF5_of_sim`**: `R_F5` is closed under `StepF5`. F4's case split over F5's machine: a block
  entry is the middle of the block (`WalkInstrF5.atBlock_mid5`); if a user call is left in the block,
  the stretch before it (`WalkInstrF5.blk_walk5`) then the call (`WalkCallF5.call_step5_def_gen` for a
  defined callee, `call_step5_lib` for a declaration, split by `InF5Facts.callOkD5_of_f5frD`), else the
  rest of the code (`blk_walk5`), the terminator (`WalkInstrF5.mid_term5`) and its step
  (`WalkCallF5.atTerm_step5`), composed by `GlueF5Step.stepF5_pre`. A call or a terminator head reads
  nothing (`RqF5.rqF5_ucall`, `rqF5_term`).
* **`R_F5_main_entry0`, `R_F5_entry_argc`**: `@main`'s entry pair is in `R_F5`. They have F4's
  premises plus one: the oracle answers F5's run from `@main`'s entry position at LLVM2Lean's counter
  after `initModule` (`hOF`: `OracleFrom (S5 q F) RqF5 o x0 (tick s1 .int)`). The glue gets it from
  `GlueF5Step.oracleF5_spec` at `k0 := tick s1 .int`. Entering `@main` does not move the counter, so
  `AtBlockF5`'s `Tr` conjunct is `hOF`; the entry block has no φ nodes, so `phiVals5` is `some []`.
* **`lock_main0_F5`, `lock_main_argc_F5`**: the `hlock` premises of F5's glue (`Whole/GlueF5E3.lean`),
  F4's locks with `hOF` and `StepF5 … RqF5` in the conclusion.

Premises are F4's at `InF5D`/`InF5L` (`fr := false`), as in the walk twins.

* **`call_step5`** (helper): the user-call step, `RelF4.call_step4`'s dispatch over F5's machine.
* **`R_F5_callee_entry`** (helper): `RelF4.R_F4_callee_entry` at `R_F5 … RqF5`, with the counter premise
  `hOF` at the entry; `R_F5_entry_argc` goes through it, as F4's.

**Status:** proved, with no
open goal in this file (the stacked walk twins are still open). The entry proofs are F4's with
`phiVals5` for `phiVals4` and `hOF` for the `Tr` conjunct. Rule 6 is in section `Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemF3)
open Equiv.Corr (CorrWith FnWit VDef VBlock InF5D InF5L)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF5 (S5 OracleFrom)
open Equiv.Whole.GlueF5Step (StepF5 R_F5)
open Equiv.Whole.RqF5 (RqF5)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.LockF5

/-! ## The block lock -/

/-- **(c)/(d) A user call, F5** (`RelF4.call_step4` over F5's machine, at `Rq := RqF5`): the callee is
a definition (`WalkCallF5.call_step5_def_gen`) or a declaration (`WalkCallF5.call_step5_lib`), by
`InF5Facts.callOkD5_of_f5frD`; a user call head reads nothing (`RqF5.rqF5_ucall`). -/
theorem call_step5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF5D q) (hL : InF5L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : Equiv.Whole.RelF1.HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : Equiv.Whole.RelF5.MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (OracleFrom (S5 q F) RqF5 o x) (Equiv.Whole.RelF4.InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    StepF5 F m o q RqF5 (R_F5 q ws m F genv o RqF5) μ x cv cl := by
  have hu : Equiv.Whole.RelF4.isUCall ((id, .INSTR_Call (dt, fe) args anns obs), md) = true := by
    simp [Equiv.Whole.RelF4.isUCall, hni]
  have hRq : RqF5 x = [] :=
    Equiv.Whole.RqF5.rqF5_ucall hcode (Equiv.Whole.RqF5.libIntr_none_of_ucall hu) hu
  have hM' := hM
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hpos, -⟩, -⟩ := hM'
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hH.2.1
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0, ← hpcode, hcode]; simp
  have hok := Equiv.Whole.InF5Facts.callOkD5_of_f5frD (fr := false) hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  match fe, hok with
  | .EXP_Ident (.ID_Global f), hok =>
    simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hok
    rcases hok.1.1.1.1.1.1.1.1 with hfd | hfl
    · exact .inl (Equiv.Whole.WalkCallF5.call_step5_def_gen q ws m F genv o RqF5 hC (fr := false) hD hL hH hS
        hG hGLog hLib hM hRq (fun _ h => Equiv.Whole.RqF5.rqF5_term h) id dt f args anns obs md rest' hcode hni hfd)
    · exact Equiv.Whole.GlueF5Step.stepF5_of_lib (Equiv.Whole.WalkCallF5.call_step5_lib q ws m F genv o RqF5
        hC (fr := false) hD hL hH hS hG hGLog hLib hM hRq id dt f args anns obs md rest' hcode hni hfl)


/-- **`R_F5` is closed under `StepF5`** (`RelF4Lock.blockLockF4_of_sim` over F5's machine, at
`Rq := RqF5`): (a), then (c)+(d) if a user call is left in the block, else (b) and (e). -/
theorem blockLockF5_of_sim (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF5D q) (hL : InF5L m) (hLO : ∀ n, o.int n ≠ 1) :
    ∀ μ x cv cl, R_F5 q ws m F genv o RqF5 μ x cv cl →
      StepF5 F m o q RqF5 (R_F5 q ws m F genv o RqF5) μ x cv cl := by
  rintro μ x cv cl ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩
  have hM : Equiv.Whole.RelF5.MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (OracleFrom (S5 q F) RqF5 o x) (Equiv.Whole.RelF4.InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.WalkInstrF5.atBlock_mid5 q ws m F genv o hH hA
    · exact hM
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none ∧ Equiv.Whole.RelF4.nUCalls pre = 0
  · obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hni, hnc⟩ := hc
    rcases Equiv.Whole.WalkInstrF5.blk_walk5 q ws m F genv o hC hD hL hH hS hG hGLog hLib hM pre _ hcode
        hnc hLO with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact Equiv.Whole.GlueF5Step.stepF5_pre hxx hcx hlx hμ
        (call_step5 q ws m F genv o hC hD hL hH hS' (Equiv.Whole.RelF4.globalsInv_mono hμ hG)
          (GlueF4.globalsLogInv_mono hμ hGLog) hLib hM' id dt fe args anns obs md rest' hcode' hni)
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)
  · rcases Equiv.Whole.WalkInstrF5.blk_walk5 q ws m F genv o hC hD hL hH hS hG hGLog hLib hM x.top.code []
        (by simp) (Equiv.Whole.RelF4.nUCalls_eq_zero_of_noCall _ hc) hLO with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact Equiv.Whole.GlueF5Step.stepF5_pre hxx hcx hlx hμ
        (Equiv.Whole.WalkCallF5.atTerm_step5 q ws m F genv o RqF5 hC hD hL hH
          (Equiv.Whole.RelF4.globalsInv_mono hμ hG) (GlueF4.globalsLogInv_mono hμ hGLog) hLib
          (Equiv.Whole.WalkInstrF5.mid_term5 hC hH hS' hM' hcode') (Equiv.Whole.RqF5.rqF5_term hcode'))
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)

/-! ## `@main`'s entry -/

section Entries
open Equiv.Whole.RelF4 Equiv.Sim.Instr
open Equiv.Bridge (TyRel)
open Equiv.Ops (MemInv PtrFragCanon)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)

/-- **The callee's entries are related, F5** (`RelF4.R_F4_callee_entry` at `R_F5 … RqF5`), with the
counter premise `hOF` at the entry position: entering a function moves no oracle counter, so the
entry state's internal counter is `s1`'s. The proof is F4's, with `phiVals5` for `phiVals4` (the
entry block has no φ) and `hOF` for `AtBlockF5`'s `Tr` conjunct. -/
theorem R_F5_callee_entry (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hOF : OracleFrom (S5 q F) RqF5 o x (FVM.HasTicks.tick s1 .int))
    (hos : s1.os.started = false) :
    ∃ n, R_F5 q ws m F genv o RqF5 μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) := by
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
  refine ⟨0, b, vs.toArray, (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1),
    ⟨vb, sc0, [], hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF4_enter {} g hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_, hOF⟩, hos⟩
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
  · obtain ⟨h0, h4, h1⟩ := hAL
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


/-- **`@main()`'s entry pair is in `R_F5`** (`RelF4.R_F4_main_entry0` at `R_F5 … RqF5`). The extra
premise `hOF` is the counter conjunct of `AtBlockF5` at the entry: the oracle answers F5's run from
`mainPos0` at `s1`'s internal counter (entering `@main` reads nothing). -/
theorem R_F5_main_entry0 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF5D q) (hL : InF5L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF3 μ0 σ2 s1.mem.pushFrame) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable q F s0.2.2) (hG : GlobalsInv μ0 q s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem) (hNFG : GlueF4.NoFragG s1)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = [])
    (hOF : OracleFrom (S5 q F) RqF5 o (mainPos0 df b0 s0 σ2 va) (FVM.HasTicks.tick s1 .int))
    (hos : s1.os.started = false) :
    ∃ n, R_F5 q ws m F s0.2.2 o RqF5 μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
      (GlueF4.entryL4 m o f fn [] s1 n) := by
  have hfa := Equiv.Whole.InF5Facts.inF5L_attrs hL hf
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
  refine ⟨0, b, (([] : List Val).toArray), (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1),
    ⟨vb, sc0, [], hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_, fun _ => rfl, Nat.le_refl _, ?_, ?_,
    actsF4_enter {} f hfa (actsF4_nil hacts), ?_, ?_, hOF⟩, hos⟩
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
    simp [lvF4, addAll, locals, entryMainV, Equiv.Sim.VInstr.callStV, Maps.lookup, Maps.empty, h0]
  · -- `@main()` has no locals at entry
    rintro _ ⟨⟩
    refine ⟨fun i v hv => ?_, hMLG⟩
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
    rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  · exact GlueF4.constGlobals_of_meta hCG (fun bk => by
      simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?])

/-- **`@main(argc, argv)`'s entry pair is in `R_F5`** (`RelF4Lock.R_F4_entry_argc` at `R_F5 … RqF5`),
with the counter premise `hOF` at `mainPosArgc`. Like F4's, it has no `(∀ n, o.int n ≠ 1)`. -/
theorem R_F5_entry_argc (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF5D q) (hL : InF5L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      (s1.mem.meta? pl.blk).isSome = true →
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
      OracleFrom (S5 q F) RqF5 o (mainPosArgc df b0 s0 pv) (FVM.HasTicks.tick s1 .int) →
      ∃ n, R_F5 q ws m F s0.2.2 o RqF5 μ0 (mainPosArgc df b0 s0 pv)
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
        (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) := by
  intro o F s0 pv pl s1 μ0 hT _ _ _ hact hacts hos hmeta hkind hlive ⟨a, aid, hpv⟩ _ hM hAF hNS hNH hPG hpad hpr
    hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hOF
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
  exact R_F5_callee_entry q ws m F s0.2.2 o μ0 hC hT hf hdf hb0 _ hret _ _ hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (Equiv.Whole.InF5Facts.inF5L_attrs hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hPd hLG hMLG hCG hNF (actsF4_nil hacts) hBK hOF hos

end Entries

/-! ## The locks -/

/-- **The lock for `i32 main()` in F5** (`RelF4Lock.lock_main0_F4` at `R_F5 … RqF5`/`StepF5 … RqF5`):
F4's premises plus the counter premise at `mainPos0` (`R_F5_main_entry0`'s `hOF`). -/
theorem lock_main0_F5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF5D q) (hL : InF5L m)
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
      OracleFrom (S5 q F) RqF5 o (mainPos0 df b0 s0 σ2 va) (FVM.HasTicks.tick s1 .int) →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q RqF5 R μ x cv cl := by
  intro o F s0 σ2 va f' s1 μ0 hT _ _ _ hact hacts hos hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK
    hPd hOF hLO
  exact ⟨R_F5 q ws m F s0.2.2 o RqF5,
    R_F5_main_entry0 q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hT hact
      hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hacts hOF hos,
    blockLockF5_of_sim q ws m F s0.2.2 o hC hD hL hLO⟩

/-- **The lock for `i32 main(i32, ptr)` in F5** (`RelF4Lock.lock_main_argc_F4` at
`R_F5 … RqF5`/`StepF5 … RqF5`): F4's premises plus the counter premise at `mainPosArgc`
(`R_F5_entry_argc`'s). -/
theorem lock_main_argc_F5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF5D q) (hL : InF5L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      (s1.mem.meta? pl.blk).isSome = true →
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
      OracleFrom (S5 q F) RqF5 o (mainPosArgc df b0 s0 pv) (FVM.HasTicks.tick s1 .int) →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q RqF5 R μ x cv cl := by
  intro o F s0 pv pl s1 μ0 hT h1 h2 h3 hact hacts hos hmeta hkind hlive hpv htg hM hAF hNS hNH hPG hpad hpr
    hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hOF hLO
  exact ⟨R_F5 q ws m F s0.2.2 o RqF5,
    R_F5_entry_argc q ws m hC hD hL df b0 f fn hdf hf hb0 hlen hty hn o F s0 pv pl s1 μ0 hT h1 h2 h3 hact hacts hos
      hmeta hkind hlive hpv htg hM hAF hNS hNH hPG hpad hpr hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hOF,
    blockLockF5_of_sim q ws m F s0.2.2 o hC hD hL hLO⟩

/-! ## Rule 6 -/

namespace Examples

/-- **Instance of the new premise `hOF`**: on an `InF5D` program, the glue's oracle
`GlueF5Step.oracleF5 q F RqF5 x0 k0` meets it at `k0`, for every entry position `x0` and every
counter `k0` (in particular `tick s1 .int` after `initModule`). So `hOF` is dischargeable on every F5
corpus pair (`FragmentF5Examples.inF5D_*`). -/
theorem hOF_oracleF5 (m : Module) (file : String) {q : mcfg dtyp} (hq : InF5D q) (F : FTab)
    (x0 : VPos) (k0 : Nat) :
    OracleFrom (S5 q F) RqF5 (GlueF5Step.oracleF5 q F RqF5 x0 k0) x0 k0 :=
  (GlueF5Step.oracleF5_spec m file hq F RqF5 x0 k0).2.1

/-- **Instance on a corpus pair**: `hOF` at `F5_fadd_double`'s lowered program. -/
example (F : FTab) (x0 : VPos) (k0 : Nat) :
    OracleFrom (S5 Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleV F) RqF5
      (GlueF5Step.oracleF5 Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleV F RqF5 x0 k0) x0 k0 :=
  hOF_oracleF5 Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleM "fadd_double.ll"
    Equiv.Corr.FragmentF5Examples.inF5D_fadd_double F x0 k0

/-- **Mutation (the counter conjunct is read)**: `R_F5`'s block positions carry the counter
predicate; at `Tr := fun _ => False` there is none (`RelF5.AtBlockF5.not_false`), so `hOF` is what
`R_F5_main_entry0` must supply, and cannot be dropped. -/
example {q : mcfg dtyp} {μ : MemMap} {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit}
    {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop} {x? : Option VPos}
    (h : Equiv.Whole.RelF5.AtBlockF5 q μ m o genv w d dead cv cl (fun _ => False) inv x?) : False :=
  Equiv.Whole.RelF5.AtBlockF5.not_false h

end Examples

end Equiv.Whole.LockF5
