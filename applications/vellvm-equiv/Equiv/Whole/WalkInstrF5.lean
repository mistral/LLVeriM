import Equiv.Whole.RqF5
import Equiv.Whole.WalkOkF5
import Equiv.Whole.WalkOracleF5
import Equiv.Whole.ExcusedF5Walk
import Equiv.Whole.InF5Facts

/-!
# F5's non-call code walk

The F5 twins of the F4 code walk (`RelF4Walk.walk_step4_instr_gen`, `RelF4Lock.walk_step4_gen`,
`walk_step4`, `blk_walk4`, `atBlock_mid4`, `mid_term4`, `RelF4Walk.nofrz_walk4`). They have F4's
premises at `f5frD?`/`bodyL5?`/`sigL5?` (`InF5D`/`InF5L` at `fr := false`), `MidBlockF5` at
`Tr := OracleFrom (S5 q F) RqF5 o x` in place of `MidBlockF4`, and conclusions over F5's machine
(`GlueF5Step.S5s`, `GlueF5Step.ExcusedV5`) with the counter moved past the step's reads.

* **`walk_step5_instr_gen`**: a head that is neither a user call (`isUCall`) nor a library intrinsic
  (`libIntr?`). LLVM2Lean's step is `InstrF5.instr_sim5A`, or `InstrF5.alloca_sim5T` at an `alloca`
  (which holds at every oracle). The oracle premise `hO` of an operation comes from
  `WalkOracleF5.oracleAt_op5`, at `RqF5 x = reqI5 {} …` (`RqF5.rqF5_instr`). A `load` or `store`
  reads nothing. The ok case is `WalkOkF5.walk_ok5`: one `S5` step, whose counter count
  `tick s' = tick s + (RqF5 x).length` gives `OracleFrom … x'` (`oracleFrom_step`). The excused
  case is `ExcusedF5Walk.excusedI5_excusedV5`, whose global-pointer premise is `globPtr_head5`.
* **`walk_step5_gen`, `walk_step5`, `blk_walk5`**: the dispatch on `libIntr?` between
  `walk_step5_instr_gen` and `WalkLibF5.walk_step5_lib'` (at `Rq := RqF5`, `hRq := rqF5_lib`), and
  the stretch of code without user calls. At `fr := false` the head is not a `freeze`
  (`nofrz_walk5`: `opOkD5 false` rejects `OP_Freeze`, `FragmentF5.lean:124`).
* **`atBlock_mid5`, `mid_term5`**: a block entry is the middle of its block, and the end of a
  block's code is at its terminator. `Tr` is carried unchanged: neither moves LLVM2Lean's state.
  `atBlock_mid5` uses F5's φ values (`TermF5.VRun_phis5`, as `AtBlockF5` uses `phiVals5`).

Consumer: the lock twin `blockLockF5_of_sim`.

**Status:** proved. Rule 6 is in section
`Examples`, including `walk_step5_fadd`, an instance at an `fadd double` head.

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
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4 isUCall nUCalls)
open Equiv.Whole.RelF5 (S5 OracleFrom AtBlockF5 MidBlockF5 AtBlockF5Os MidBlockF5Os)
open Equiv.Whole.GlueF5Step (S5s ExcusedV5 AtTermF5)
open Equiv.Whole.RqF5 (RqF5)
open Equiv.Ops.FOracle (Req)
open Equiv.Sim.InstrF4Mem (CodeOk4A)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkInstrF5

/-! ## Helpers of `walk_step5_instr_gen` -/

/-- **A non-`freeze` operation of F5fr is one of F5's** (`WalkSideF4.opOkD4_false_of_nofrz` at F5):
`opOkD5 fr` reads `fr` only through `opOkD fr` and its `freeze` arm. -/
theorem opOkD5_false_of_nofrz {fr : Bool} {gl : List global_id} {e : exp dtyp}
    (h : Equiv.Corr.opOkD5 fr gl e = true) (hnf : ∀ x, e ≠ OP_Freeze x) :
    Equiv.Corr.opOkD5 false gl e = true := by
  cases fr
  · exact h
  · unfold Equiv.Corr.opOkD5 at h ⊢
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact Bool.or_eq_true_iff.2 (.inl (Equiv.Whole.WalkSideF4.opOkD_false_of_nofrz h hnf))
    · refine Bool.or_eq_true_iff.2 (.inr ?_)
      cases e with
      | OP_Freeze x => exact absurd rfl (hnf x)
      | OP_Conversion conv t a t' =>
        cases conv with
        | CONV_Pure c =>
          cases c <;> first
            | exact h
            | (cases t with
               | DTYPE_Base bt => cases bt <;> exact h
               | _ => exact h)
        | _ => exact h
      | _ => exact h

/-- **A non-`freeze` instruction of F5fr is one of F5's** (`WalkSideF4.instrOkD4_false_of_nofrz`
at F5). -/
theorem instrOkD5_false_of_nofrz {fr : Bool} {names libs : List function_id} {gl : List global_id}
    {ha : Bool} {id : instr_id} {ins : instr dtyp}
    (h : Equiv.Corr.instrOkD5 fr names libs gl ha (id, ins) = true)
    (hnf : ∀ x, ins ≠ INSTR_Op (OP_Freeze x)) :
    Equiv.Corr.instrOkD5 false names libs gl ha (id, ins) = true := by
  cases id <;> cases ins
  all_goals first
    | exact h
    | (simp only [Equiv.Corr.instrOkD5] at h ⊢
       exact opOkD5_false_of_nofrz h (fun x hx => hnf x (by rw [hx])))

/-- **The head address `@g` of an F5 instruction is a live global** (`RelF4.globPtr_walk4` at
`instrOkD5`): it names a global of `q` (`InF5Facts.opd_glob_of_instrOkD5`), whose `genv` pointer is a
`GlobalPtr` (`GlobalsLive4`, `CorrWith`'s `GlobalRel`). `excusedI5_excusedV5`'s `hGg`. -/
theorem globPtr_head5 {ws : List FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {s : St} (hC : CorrWith ws q m) (hGL : GlobalsLive4 μ m genv s)
    {fr : Bool} {names libs : List function_id} {ha : Bool} {id : instr_id} {ins : instr dtyp}
    (hF : Equiv.Corr.instrOkD5 fr names libs (Equiv.Corr.globNamesD q) ha (id, ins) = true) :
    ∀ g, Equiv.Whole.RelF4.headAddr4 ins = some (EXP_Ident (ID_Global g)) → ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv := by
  intro g he
  have hy : ∃ t, (t, EXP_Ident (ID_Global g)) ∈ Equiv.Corr.instrOpdsD ins := by
    cases ins with
    | INSTR_Load t pe anns =>
      obtain ⟨pt, p⟩ := pe
      simp only [Equiv.Whole.RelF4.headAddr4, Option.some.injEq] at he; subst he
      exact ⟨pt, by simp [Equiv.Corr.instrOpdsD]⟩
    | INSTR_Store tv pe anns =>
      obtain ⟨pt, p⟩ := pe
      simp only [Equiv.Whole.RelF4.headAddr4, Option.some.injEq] at he; subst he
      exact ⟨pt, by simp [Equiv.Corr.instrOpdsD]⟩
    | INSTR_Op op =>
      cases op with
      | OP_GetElementPtr fl t pe idxs =>
        obtain ⟨pt, p⟩ := pe
        simp only [Equiv.Whole.RelF4.headAddr4, Option.some.injEq] at he; subst he
        exact ⟨pt, by simp [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD]⟩
      | _ => simp [Equiv.Whole.RelF4.headAddr4] at he
    | _ => simp [Equiv.Whole.RelF4.headAddr4] at he
  obtain ⟨t, hy⟩ := hy
  have hs := Equiv.Whole.InF5Facts.opd_glob_of_instrOkD5 hF hy rfl
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hs
  obtain ⟨g0, hg0, hid⟩ := hs
  refine ⟨g0, hg0, hid, ?_⟩
  obtain ⟨gl, hgl, hr⟩ := Equiv.Whole.RelF4.forall2_left' hC.globals hg0
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hgl
  have hgi' : m.globals[i]? = some gl := by
    rw [Array.getElem?_eq_getElem (by simpa using hi)]; simp [← hgi]
  obtain ⟨pv, pl, hpv, -, -, hGP⟩ := hGL i gl hgi'
  have hn := hr.1; rw [hid] at hn; subst hn
  exact ⟨pv, hpv, hGP⟩

/-! ## (b) One code step, not a call -/

/-- **(b) One code step, F5, not a call of an intrinsic** (`RelF4Walk.walk_step4_instr_gen` over
F5's machine). The head is not a user call (`isUCall`), not an intrinsic call (`libIntr?`) and not a
`freeze` (`hnf`). The step is an `S5s` run to the rest of the code, with `MidBlockF5` at the new
position and the counter past the head's reads (`Tr := OracleFrom (S5 q F) RqF5 o x'`), or UB on both
sides, or an excused Vellvm segment (`ExcusedV5`). -/
theorem walk_step5_instr_gen (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none)
    (hnf : ∀ x0, i.1.2 ≠ INSTR_Op (OP_Freeze x0)) :
    (∃ μ' x', μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x')
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV5 q F x cv := by
  letI : Who := Who.main
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hT⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := Equiv.Whole.WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hF := instrOkD5_false_of_nofrz (Equiv.Whole.InF5Facts.instrOk_walk5 hD hH hvb hcodeV) hnf
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := Equiv.Whole.InF5Facts.argvFree_walk5 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hgo := Equiv.Whole.InF5Facts.globalOpd_walk5 hC hD hH hvb hcodeV
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := Equiv.Whole.RelF4.noFrag4_walk4 hinv hAd; rwa [hst] at this
  -- the head instruction mentions no dead local (D-0019), and an `alloca` has no count
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Whole.InF5Facts.noDead_of_f5frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm hcnt hI
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  -- the counter: `RqF5 x` is the head's reads, and `R_F5`'s `OracleFrom` answers them
  have hRq : RqF5 x = Equiv.Sim.InstrF5.reqI5 ({} : LLVM2Lean.IR.FpCfg) (locals x.st) (globals x.st)
      (id, ins) := Equiv.Whole.RqF5.rqF5_instr hcode hli hnc
  have hsim : Equiv.Sim.InstrF5.CodeSim5A (RqF5 x).length {} m cl.f cl.fn lb o genv μ
      (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] := by
    rw [hRq, hst, hFV.2.1]
    cases hIm with
    | @op x0 e _ _ hER =>
      refine Equiv.Sim.InstrF5.instr_sim5A {} cl.f cl.fn lb o genv rfl rfl hE (.op hER) hnc' hF hN hw
        hL4 hxa hGL hgo (Equiv.Whole.InF5Facts.opdPtrOk_walk5 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr ?_
      have hF' := hF
      simp only [Equiv.Corr.instrOkD5] at hF'
      rw [← hFV.2.1, ← hst]
      exact Equiv.Whole.WalkOracleF5.oracleAt_op5 hcode hT (by rw [hst]; exact hE) hER hF' hw rfl
    | alloca ht hann hcount hal =>
      exact Equiv.Sim.InstrF5.alloca_sim5T {} cl.f cl.fn lb o genv rfl hE
        (.alloca ht hann hcount hal) (Equiv.Sim.InstrF5Mem.hF_alloca5 hF) (by
          intro hm
          simp only [List.filterMap_append, Equiv.Corr.slotOf, List.filterMap_cons,
            List.filterMap_nil] at hN
          exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp) rfl) hw hMF3 hL4 hA hVf hfr
    | load ht hann hp hal hmd =>
      refine Equiv.Sim.InstrF5.instr_sim5A {} cl.f cl.fn lb o genv rfl rfl hE
        (.load ht hann hp hal hmd) hnc' hF hN hw hL4 hxa hGL hgo
        (Equiv.Whole.InF5Facts.opdPtrOk_walk5 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr ?_
      intro j hj; simp [Equiv.Sim.InstrF5.reqI5, Equiv.Ops.FOracle.ansList] at hj
    | store ht hann hvo hp hal =>
      refine Equiv.Sim.InstrF5.instr_sim5A {} cl.f cl.fn lb o genv rfl rfl hE
        (.store ht hann hvo hp hal) hnc' hF hN hw hL4 hxa hGL hgo
        (Equiv.Whole.InF5Facts.opdPtrOk_walk5 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr ?_
      intro j hj; simp [Equiv.Sim.InstrF5.reqI5, Equiv.Ops.FOracle.ansList] at hj
    | call _ => exact absurd rfl (hnc' _ _ _ _ _)
  have hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a := by
    intro id' t pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases hIm with
    | load ht hann hO hal hmd =>
      obtain ⟨-, -, hae, -⟩ := Equiv.Sim.InstrF5Mem.hF_load5 hF hO
      obtain ⟨hwo, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) _ (.ptr 0) = .ok () :=
        hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO hae hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      refine ⟨hmd, a, ?_⟩
      rw [hst, hFV.2.1]; exact hav
  have hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [] := by
    intro n t v pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases hIm with
    | store ht hann hvo hO hal =>
      rename_i tL vo pL aL
      obtain ⟨-, hd, hav5, hae, -⟩ := Equiv.Sim.InstrF5Mem.hF_store5 hF hO
      have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
      have hsh := hwf.2
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
        hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
        hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
      obtain ⟨dv, wL, hdv, -, hvr⟩ := Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem)
        (genv := globals st) (gl := Equiv.Corr.globNamesD q) hE hvo
        (by simp [Equiv.Corr.tatomD5, Equiv.Corr.memTyD5_tyD5 _ hd, hav5])
        (Equiv.Sim.InstrF5Mem.ptrFreeD_of_memTyD5 _ hd) ht hcv
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO hae hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
          exact this.2))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      have hsz : tL.sized = true := hsh.1
      obtain ⟨-, hstor⟩ := Equiv.Sim.MemF5Helpers.layEq_of5 ht hd hsz
      obtain ⟨hla, hbv⟩ := Equiv.Sim.MemF5Helpers.layAgree_ofS5 ht hd hsz
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr tL hla.1 hla.2 hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t dv none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      refine ⟨dv, a, ?_, ?_, ?_⟩
      · rw [hst]; exact hdv
      · rw [hst, hFV.2.1]; exact hav
      · intro bs hbs
        rw [hdvb] at hbs; cases hbs
        exact Equiv.Whole.RelF4.mbAids_of_bytesRel hbr
          (Equiv.Sim.InstrF3.encode_bits tL (Equiv.Sim.MemF5Helpers.bitsTy_of_memTyD5 ht hd) wL)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok, htk⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · obtain ⟨x', hμ, hS5, hcal, hlog, hc', hS', hM'⟩ := Equiv.Whole.WalkOkF5.walk_ok5 q ws m F genv o
      hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd
      hinv hrunL hfuel hpos' hRt hAc hcode hnc hli hF (hLG x rfl) hCG hos hld hsv hok
    refine .inl ⟨μ', x', hμ, S5s.single hS5, hcal, hlog, hc', hS', hM' _ ?_⟩
    rw [htk]
    exact Equiv.Whole.RelF5.oracleFrom_step hT hS5
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex.1 rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact Equiv.Whole.ExcusedF5Walk.excusedI5_excusedV5 hS hcx hF hnc' hMF3 hinv hL4 hxa hGL
      (by rw [hst]; exact hFV.2.1) hGLog (hLG x rfl).1 hCG (globPtr_head5 hC hGL hF)
      (fun _ _ _ _ hb hk _ => hinv.2.2.2.2.2.align_pos hb hk) hex.2

/-- **The head instruction of an F5 walk position is not a `freeze`** (`RelF4Walk.nofrz_walk4` at
F5): `InF5D`'s `opOkD5 false` rejects `OP_Freeze` (`FragmentF5.lean:124`, the arm's `fr &&`), so the
premise `hnf` of `walk_step5_instr_gen` holds at `fr := false`. -/
theorem nofrz_walk5 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    (hD : Equiv.Corr.InF5D q) {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV}
    {cl : SegL} {Tr : Nat → Prop} (hH : HeadF1 q ws m F genv w d cv cl)
    (hM : MidBlockF5 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hcode : x.top.code = i :: c) :
    ∀ x0, i.1.2 ≠ INSTR_Op (OP_Freeze x0) := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, -⟩ := hM
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  have hF := Equiv.Whole.InF5Facts.instrOk_walk5 hD hH hvb hcodeV
  rintro x0 rfl
  cases id with
  | IId _ => simp [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF

/-- **(b) One code step, F5, generic in the freeze flag** (`RelF4Lock.walk_step4_gen` over F5's
machine): a head that is not a user call and not a `freeze` (`hnf`) goes to `walk_step5_instr_gen`
when it is not an intrinsic call, and to `WalkLibF5.walk_step5_lib'` (at `Rq := RqF5`,
`hRq := RqF5.rqF5_lib`) when it is. -/
theorem walk_step5_gen (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false)
    (hnf : ∀ x0, i.1.2 ≠ INSTR_Op (OP_Freeze x0)) (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x')
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV5 q F x cv := by
  cases hli : GlueF4.libIntr? i with
  | none => exact walk_step5_instr_gen q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc hli hnf
  | some n =>
    exact Equiv.Whole.WalkLibF5.walk_step5_lib' q ws m F genv o RqF5 hC hD hL hH hS hG hGLog hLib hM i c
      hcode hnc n hli (Equiv.Whole.RqF5.rqF5_lib hcode hli) hLO

/-- **(b) One code step, F5** (`RelF4Lock.walk_step4` over F5's machine): `walk_step5_gen` at
`fr := false` (`InF5D`/`InF5L`), whose `hnf` is `nofrz_walk5`. -/
theorem walk_step5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : Equiv.Corr.InF5D q) (hL : Equiv.Corr.InF5L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x')
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV5 q F x cv := by
  exact walk_step5_gen q ws m F genv o hC (fr := false) hD hL hH hS hG hGLog hLib hM i c hcode hnc
    (nofrz_walk5 hD hH hM.toMid hcode) hLO

/-- **(b) A stretch of code without user calls, F5** (`RelF4Lock.blk_walk4` over F5's machine), by
`walk_step5`: the `S5s` runs compose (`S5s.trans`) and the counter predicate is the one at the
position reached. -/
theorem blk_walk5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : Equiv.Corr.InF5D q) (hL : Equiv.Corr.InF5L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nUCalls pre = 0)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAt F cv x' ∧
      MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x')
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV5 q F x cv := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : isUCall i = false := by
      cases h : isUCall i with
      | false => rfl
      | true => simp [nUCalls, h] at hnc
    have hpre : nUCalls pre = 0 := by
      simpa [nUCalls, List.filter_cons, hi] using hnc
    rcases walk_step5 q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i (pre ++ rest) (by simpa using hcode)
        hi hLO with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 (Equiv.Whole.RelF4.globalsInv_mono hμ1 hG) (GlueF4.globalsLogInv_mono hμ1 hGLog) hM1
          hcode1 hpre with
        ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-! ## Block entry and block end -/

/-- **A block entry is the middle of the block, F5** (`RelF4Lock.atBlock_mid4` over `AtBlockF5`):
Vellvm runs the φ nodes (`TermF5.VRun_phis5`, at `AtBlockF5`'s `phiVals5`) and LLVM2Lean's state is
unchanged, so `Tr` carries. -/
theorem atBlock_mid5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {Tr : Nat → Prop} {inv : Env → Mem → Prop}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtBlockF5Os q μ m o genv w d dead cv cl Tr inv (some x)) :
    MidBlockF5Os q μ F m o genv w d dead cv cl Tr inv (some x) := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨lb, b, ρ, s, ⟨vb, sc0, vs, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hMF, hGL, hAd, hPd, hinv,
    hrun, hfuel, hpos, hRt, hAc, hLG, hCG, hT⟩, hos⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨lb, b, [], b.insts, ρ, s, ⟨vb, sc0', [], vb.blk_code,
    withLocals cv.st (addAll (locals cv.st) vs), hb, hvb, hcur, hsc, rfl, rfl,
    by simpa [Equiv.Corr.codeSlots] using hcode,
    by simpa [Equiv.Corr.codeSlots] using hE, fun r _ k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hinv, fun X => ?_, hfuel,
    hpos, by simpa [Equiv.Corr.codeSlots] using hRt, hAc, hLG, hCG, hT⟩, hos⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.TermF5.VRun_phis5 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [Equiv.Whole.GlueF1.blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

/-- **The end of a block's code, F5** (`RelF4Lock.mid_term4` over `MidBlockF5`/`AtTermF5`): no step
is taken, so `Tr` carries. -/
theorem mid_term5 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {Tr : Nat → Prop}
    (hC : CorrWith ws q m) (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hx : x.top.code = []) :
    AtTermF5 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl Tr := by
  letI : Who := Who.main
  obtain ⟨hf, -, -, -, -, -, -⟩ := hH
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hLL, hrun, -, hpos, hRt, hAc, hLG, hCG, hT⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  refine ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, ?_, fun r hr k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hLL,
    fun X => ?_, hS, fun y hy => ?_, by rw [hcode]; simpa using hRt, hAc, (hLG x rfl).1, (hLG x rfl).2, hCG,
    hos, hT⟩
  · have hctx : cl.fn.endCtx lb = cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray := by
      rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
      simp only [LLVM2Lean.IR.Block.ctx]
      rw [hins]
      simp [Array.append_assoc, List.take_of_length_le]
    rw [hctx, hcode]
    simpa [Equiv.Corr.codeSlots] using hE
  · refine (hV r hr k).trans ?_
    rw [denote_code_nil, bind_ret_l]
    exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; rfl
  · cases hy
    exact ⟨hpc, hx, hpt, hpst⟩

/-! ## Rule 6 -/

namespace Examples

/-- An `alloca double` head. -/
def allocaI (md : Equiv.Corr.VMd) : Equiv.Whole.RunHypF3.VInstrT :=
  ((IId (Name (string% "p")), INSTR_Alloca (.DTYPE_Base (.DTYPE_FP .FP_double)) []), md)

/-- **Instance**: at an `alloca` head (not a call, not an intrinsic), `RqF5` is the instruction's
own read, one placement (`InstrF5.reqI5`'s `[.free]`). So `walk_step5_instr_gen`'s conclusion
moves the counter by one: its `OracleFrom … x'` is at `tick s + 1`, not at `tick s`. -/
theorem rqF5_alloca {x : VPos} {c : code dtyp} {md : Equiv.Corr.VMd}
    (h : x.top.code = allocaI md :: c) : RqF5 x = [.free] := by
  rw [Equiv.Whole.RqF5.rqF5_instr h (by rfl) (by rfl)]
  rfl

/-- A `malloc(8)` head, a call of a library intrinsic. -/
def mallocI (md : Equiv.Corr.VMd) : Equiv.Whole.RunHypF3.VInstrT :=
  ((IId (Name (string% "h")),
    INSTR_Call (.DTYPE_Base .DTYPE_Pointer, EXP_Ident (ID_Global (Name (string% "malloc"))))
      [((.DTYPE_Base (.DTYPE_I 64), EXP_Integer (.IntDecimal (.Pos (.D8 .Nil)))), [])] [] []), md)

/-- **Mutation**: the dispatch on `libIntr?` in `walk_step5_gen` matters. At a `malloc` head,
`RqF5` is the library's two reads (`WalkLibF5.libReq`), while the instruction reads that
`walk_step5_instr_gen` would use (`reqI5` of a call) are none: an instruction step there would leave
the counter two reads short. -/
theorem rqF5_malloc_ne_instr {x : VPos} {c : code dtyp} {md : Equiv.Corr.VMd}
    (h : x.top.code = mallocI md :: c) :
    RqF5 x = [.free, .free] ∧
      Equiv.Sim.InstrF5.reqI5 ({} : LLVM2Lean.IR.FpCfg) (locals x.st) (globals x.st) (mallocI md).1 = [] := by
  refine ⟨?_, rfl⟩
  rw [Equiv.Whole.RqF5.rqF5_lib h (n := string% "malloc") (by rfl)]
  simp only [WalkLibF5.libReq]
  split
  · rfl
  · rename_i hne; exact absurd (by decide +kernel) hne

/-- **Mutation**: `nofrz_walk5` needs `fr = false`. A `freeze i32 7` passes `opOkD5 true` and fails
`opOkD5 false`, so at `f5frD? true` the head can be a `freeze`, and `walk_step5_gen`'s `hnf` is a
real premise there. -/
theorem freeze_fr_only :
    Equiv.Corr.opOkD5 true [] (OP_Freeze (.DTYPE_Base (.DTYPE_I 32), EXP_Integer (.IntDecimal (.Pos (.D7 .Nil)))))
      = true ∧
    Equiv.Corr.opOkD5 false [] (OP_Freeze (.DTYPE_Base (.DTYPE_I 32), EXP_Integer (.IntDecimal (.Pos (.D7 .Nil)))))
      = false := by
  decide +kernel

/-- The literal `1.0`. -/
def oneF : float_syntax := .FS_decimal (Decimal.decimal.Decimal
  (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)) (Decimal.uint.D0 Decimal.uint.Nil))
/-- The literal `2.0`. -/
def twoF : float_syntax := .FS_decimal (Decimal.decimal.Decimal
  (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)) (Decimal.uint.D0 Decimal.uint.Nil))

/-- `%z = fadd double 1.0, 2.0`, an F5 float head. -/
def faddI (md : Equiv.Corr.VMd) : Equiv.Whole.RunHypF3.VInstrT :=
  ((IId (Name (string% "z")), INSTR_Op (OP_FBinop FAdd [] (.DTYPE_Base (.DTYPE_FP .FP_double))
    (EXP_Float oneF) (EXP_Float twoF))), md)

/-- **Instance**: at an `fadd double 1.0, 2.0` head, `RqF5` reads
nothing. The result `3.0` is not a NaN, so `pick` has one candidate and does not read at `{}`
(`reqF`/`nanReq`). -/
theorem rqF5_fadd {x : VPos} {c : code dtyp} {md : Equiv.Corr.VMd}
    (h : x.top.code = faddI md :: c) : RqF5 x = [] := by
  rw [Equiv.Whole.RqF5.rqF5_instr h (by rfl) (by rfl)]
  rfl

/-- **Instance of `walk_step5_instr_gen`** at the `fadd double` head (N1). Its head premises
(`isUCall`, `libIntr?`, not a `freeze`) hold by computation. By `rqF5_fadd`, the ok branch's
`OracleFrom … x'` is at the same counter as the premise's `OracleFrom … x`, so the counter does not
move. -/
theorem walk_step5_fadd (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    {md : Equiv.Corr.VMd} {c : code dtyp} (hcode : x.top.code = faddI md :: c) :
    RqF5 x = [] ∧
    ((∃ μ' x', μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) RqF5 o x')
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV5 q F x cv) :=
  ⟨rqF5_fadd hcode, walk_step5_instr_gen q ws m F genv o hC hD hL hH hS hG hGLog hLib hM _ c hcode
    rfl rfl (fun _ h => by cases h)⟩

/-- **Mutation**: the counter conjunct of the conclusions is not vacuous (`RelF5.MidBlockF5.not_false`):
at `Tr := fun _ => False` there is no F5 position, so `atBlock_mid5`/`mid_term5` carry a real
`Tr`. -/
example {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV}
    {cl : SegL} {inv : Env → Mem → Prop} {x? : Option VPos} :
    ¬ MidBlockF5 q μ F m o genv w d dead cv cl (fun _ => False) inv x? :=
  fun h => h.not_false

end Examples

end Equiv.Whole.WalkInstrF5
