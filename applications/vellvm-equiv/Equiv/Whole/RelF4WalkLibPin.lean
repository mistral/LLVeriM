import Equiv.Whole.RelF4LockPin
import Equiv.Whole.MallocOkPin
import Equiv.Whole.WalkPin4Alloca
import Equiv.Whole.WalkPin4Call

/-!
# The pinned library-intrinsic walk leaf

LibOk' .f4 (iii): `LibOkExactLockGlue.PinWalkLib4`, the walk's library-intrinsic
leaf at a pinned cursor (`MidBlockF4At ∧ CurL` at the same `lb b isp isr ρ s`).

* `walk_lib_ok4_at`: `RelF4.walk_lib_ok4_a`'s proof with the successor `MidBlockF4` witnesses kept.
  It concludes `MidBlockF4At … lb b (isp ++ [iL]) isr ρ' s'` at the `μ' ρ' s'` of the given
  `CodeOk4`, as `RelF4WalkPin.walk_ok4_at` does for `walk_ok4_a`.
* `walk_step4_lib_pin`: `WalkLibF4At.walk_step4_lib_at`'s proof at `MidBlockF4At`, with `CurL` and
  `LibOk'`'s per-call premise `LibCallOkAt` at the cursor. `malloc`'s answer comes from
  `MallocOkPin.mallocOk_pin`. In the ok case, the call's machine run `InstsRunL … [.call cc] ρ' s'`
  is read off `CodeOk4`'s block-step equation by `InstsRunCall`
  (`WalkPin4Call.instsRunL_call_of_run`; `instsRunCall_holds`). The successor `CurL` is
  then `WalkPin4.curL_insts`. UB and the excuses are the original's.
* `pinWalkLib4`: `PinWalkLib4` from it. `leafF4_pinWalkLib4`, `leafF4_pinWalk4` (from
  `WalkPin4Alloca.instrSim4AP_holds`) and `leafF4_pinBlkWalk4` give the families at every F4 pair
  (`LeafF4`), the walk input of `LibOkExactLockGlue.pinLeavesF4_of`. `leafF4_pinWalkLib4'` and
  `leafF4_pinBlkWalk4'` are the closed forms, at `instsRunCall_holds`.

Additive: `WalkLibF4`, `WalkLibF4At` and `RelF4LockPin` are unchanged.
-/

namespace Equiv.Whole.RelF4WalkLibPin

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Whole.RelF4
open Equiv.Whole.LibOkExactF4Stmt (MidBlockF4At CurL LibCallOkAt)
open Equiv.Whole.LibOkExactLockGlue (WalkOut4At PinWalk4 PinWalkLib4 PinBlkWalk4 CurOk LeafF4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A call's machine run from `CodeOk4`'s block-step equation** (the statement of
`WalkPin4Call.instsRunL_call_of_run`): if the block step over `.call c :: rest` from `ρ, s` equals
the one over `rest` from `ρ', s'` for every `DeclCallOk` callee table, terminator and rest, then the
call runs from `ρ, s` to `ρ', s'` on the machine. -/
def InstsRunCall : Prop :=
  ∀ {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc} {b : Block} {ρ ρ' : Env} {s s' : St}
    {c : Call}, fn.blocks[lb]? = some b →
    (haveI : Who := Who.main;
      ∀ (call : CallTarget → M Ret), Equiv.Sim.CodeSim4.DeclCallOk m o call → ∀ (t : Term) (rest : List Inst),
        (blockStep (instsB {} m call f fn lb t ρ ([.call c] ++ rest))).run o s =
          (blockStep (instsB {} m call f fn lb t ρ' rest)).run o s') →
    WalkPin4.InstsRunL m fn lb o ρ s [.call c] ρ' s'

/-- **`walk_lib_ok4_a` at the pinned post-state** (module docstring). -/
theorem walk_lib_ok4_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb) (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : Equiv.Ops.MemF3 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (n : string) (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      Equiv.Sim.CodeSim4.CodeOk4 {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    (hsite : Equiv.Sim.CodeSim4.SiteFrag μ s (Equiv.Corr.argvOf d) (locals st) μ' l' s')
    (hmal : (n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
      (n ≠ string.ofString "malloc" → μ' = μ))
    (hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64) :
    ∃ x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s' := by
  letI : Who := Who.main
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hok0 := hok
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL'⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  have hInv := hinv
  obtain ⟨hLive, hSK, hFK, hNF0, hCK0⟩ := hinv
  -- (W7a) the call keeps `argv` (a parameter, so not `id`: SSA), as in `walk_ok4_a`
  have hex : ∀ y, Equiv.Corr.argvOf d = some y →
      Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
    intro y hy
    obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
    obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
    rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
    have hargs : ∃ a0, d.df_args = [a0, y] := by
      unfold Equiv.Corr.argvOf at hy
      split at hy
      · split at hy
        · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
        · cases hy
      · cases hy
    obtain ⟨a0, hargs⟩ := hargs
    obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
    rw [hvb] at hvb'; cases hvb'
    obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
      (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
    rw [hsc] at hsc'
    have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
    subst hsc0
    have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
    have hy' : some y ∉ Equiv.Corr.codeSlots [i] := by
      intro hm
      rw [hcodeV] at hNd
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd hm
      have hm' : y ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1) (i :: c)).filterMap _root_.id := by
        simp only [List.map_cons, List.filterMap_cons]
        simp only [List.map_nil, List.mem_singleton] at hm
        rw [← hm]; simp
      have hy0 : y ∈ sc0'.filterMap _root_.id :=
        List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
      exact (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
    rw [hst]; exact hK.1 y hy'
  have hMFx : Equiv.Ops.MemF3 μ x.st.1 s.mem := by rw [hst]; exact hMF
  -- the frames keep their blocks: the top one by `CodeKeep4`, the rest by `LFrameStep`
  have hfrK : ∀ fr ∈ s.mem.frames, ∀ bk ∈ fr.blks, ∃ fr' ∈ s'.mem.frames, bk ∈ fr'.blks := by
    obtain ⟨⟨fr0, fr0', frs, e, e'⟩, -⟩ := hLF
    intro fr hfr bk hbk
    rw [e] at hfr
    rcases List.mem_cons.1 hfr with rfl | hfr
    · obtain ⟨fr2, hfr2, hb2⟩ := hK.2.2.1 fr (by rw [e]; rfl) bk hbk
      rw [e'] at hfr2; cases hfr2
      exact ⟨_, by rw [e']; exact List.mem_cons_self .., hb2⟩
    · exact ⟨fr, by rw [e']; exact List.mem_cons_of_mem _ hfr, hbk⟩
  obtain ⟨log', hlog, hext, hLive'⟩ := libLive4 F μ μ' x id ins md st' s s' ρ ρ'
    (Equiv.Corr.argvOf d) n hli hrun hMFx hLive hle hMF' hLL' hnew (by rw [hst]; exact hK) hfrK
    (by rw [hst]; exact hsite) hmal hshape hex
  obtain ⟨hVS, hSeg, hPos⟩ := lib_pos4 q F x i c st' log' n hcode hli hrun hlog
    (by simp only [st', hst]; rfl)
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := hsite.2.1
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Sim.LocalsLive4.GlobalsLive4.mono hGL hle (Equiv.Sim.CodeSim4.RecKeep4.metaKeep4 hK.2.1)
      (congrArg (·.globals) hAs')
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hInv hAd; rwa [hst] at this
  refine ⟨RelF3.nextPos x c st' log', hle, hVS, rfl, hext, rfl, hSeg cv hS, ?_⟩
  refine ⟨vb, sc0, pre ++ [i], c, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
    ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
      hMF'.padG⟩, hGL', by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_, ?_,
      actsF4_recKeep4 hAc hLF.2.2.1 hK.2.1, ?_, ?_⟩
  · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR'
  · have hE2 := EnvRel.mask (Equiv.Corr.deadF4 q d) hE'
    rw [maskSc_append, maskSc_maskSc] at hE2
    simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st']
      using hE2
  · intro T O r hr k
    have h := (hSeg cv hS).2.2 r hr k
    simpa [RelF3.nextPos, hLx, hpt] using h
  · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
    obtain ⟨f', hf'⟩ := hVF _ _ hf0
    exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
      by simpa [st', withLocals, globals] using h2, h3⟩
  · obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, her⟩ := hLF
    obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
    rw [h0] at e; cases e
    refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
    · intro g hg; rw [ha] at hg; exact h4 g hg
    · simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
      rw [hacts, htg, her]; exact h5
    · intro fn hfn hna
      obtain ⟨fr1, frs1, e1, hbl⟩ := h6 fn hfn hna
      rw [h0] at e1
      obtain ⟨rfl, rfl⟩ := List.cons.inj e1
      refine ⟨fr', cl.s0.mem.frames, e', List.eq_nil_iff_forall_not_mem.2 fun bk hbk => ?_⟩
      have hna' : ∀ y t anns md', ((IId y, INSTR_Alloca t anns), md') ∉ [i] := by
        intro y t anns md' hm
        simp only [List.mem_singleton, i, Prod.mk.injEq] at hm
        obtain ⟨⟨-, rfl⟩, -⟩ := hm
        simp [GlueF4.libIntr?] at hli
      obtain ⟨fr2, hfr2, hb2⟩ := hK.2.2.2 hna' fr' (by rw [e']; rfl) bk hbk
      rw [h0] at hfr2
      cases hfr2
      rw [hbl] at hb2; cases hb2
  · refine ⟨hLive' c, stackKept_recKeep4 hSK hK.2.1, fixedKept_recKeep4 hFK hK.2.1, ?_,
      calleeKeep4_lib' hCK0.1 hok0 hsite.1, ?_⟩
    · -- `InvF4`'s `NoFrag4` conjunct: `SiteFrag`'s `NoFrag4` clause, at `cl.s0.setMem`
      exact noFrag4_setMem (hsite.2.2.2.1 hNF) (by rw [hAs']; exact hAd)
    · -- `InvF4`'s `BlockSane4` conjunct: `blockSane4_recKeep4`, a new
      -- block being `malloc`'s heap block (`HeapLogged` after the step)
      refine blockSane4_recKeep4 hMF.inv.rel.mapped hCK0.2 hle hK.2.1 ?_
      intro aid b' base h0 h1 k hk
      rcases hnew aid b' base h0 h1 with ⟨y, dt, anns, md', k', hm, -⟩ | ⟨-, k', hk', hkind⟩
      · exfalso
        simp only [List.mem_singleton, i, Prod.mk.injEq] at hm
        obtain ⟨⟨-, rfl⟩, -⟩ := hm
        simp [GlueF4.libIntr?] at hli
      · rw [hk] at hk'; cases hk'
        obtain ⟨-, hh, ha, -⟩ := (hLive' c).2.2.1 aid b' base k _ h1 hk hkind
        exact ⟨ha, hh, fun _ hf => by rw [hkind] at hf; injection hf with hf; exact hf.symm⟩
  · intro X; rw [hrunL X]
    exact hrunL' (GlueF4.declFix m X) (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · simpa [st'] using
      rootsF4_lib4 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI n hli hRt hAc hok0 hsite hmal hshape
  · intro y hy; cases hy
    obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
    exact localsInLogG_lib4 F x i c st' log' n hli hrun hlog hLG.1 hLG.2
      (WalkSideF4.argvFree_walk4 hD hH hvb hcodeV) hD ⟨d, vb, hdm, hbm, him⟩
      (by rw [hst]; exact hMF) hLive.1.1 (globalsProv_of_log hG hGLog (by rw [hst]; exact hFV.2.1))
      hext
  · -- `ConstGlobals`: records kept up to `free` (a heap block), a newly mapped block is `malloc`'s
    refine constGlobals_recKeep4 hCG hle hMF.inv.rel.mapped hK.2.1 ?_
    intro aid b' r h0 h1
    rcases hnew aid b' r h0 h1 with ⟨y, dt, anns, md', k, hm, -⟩ | ⟨-, k', hk', hkind⟩
    · exfalso
      simp only [List.mem_singleton, i, Prod.mk.injEq] at hm
      obtain ⟨⟨-, rfl⟩, -⟩ := hm
      simp [GlueF4.libIntr?] at hli
    · exact ⟨k', hk', by rw [hkind]; decide⟩


/-- **(ii) One library intrinsic at a pinned cursor** (module docstring): `walk_step4_lib_at` at
`MidBlockF4At ∧ CurL`, with `LibCallOkAt` at the cursor and `InstsRunCall`, concluding
`WalkOut4At`. -/
theorem walk_step4_lib_pin (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hRC : InstsRunCall)
    {f : FnId} {args : M (List Val)} (hfn : m.funcs[cl.f]? = some cl.fn)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hCur : CurL m f args o cl lb b ρ isr s) (hos : s.os.started = false)
    (hLC : LibCallOkAt m o cl.fn ρ isr s)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n) :
    WalkOut4At q m F genv o f args μ x w d cv cl lb b c := by
  letI : Who := Who.main
  have hLO : n = string.ofString "malloc" → o.int (HasTicks.tick s .int) ≠ 1 := fun hn =>
    MallocOkPin.mallocOk_pin q ws m F genv o hC hD hL hH hM hLC i c hcode (hn ▸ hli)
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  -- a library call is a `call`: `InstRel.call`
  have hcall : ∃ dt fv args anns obs, ins = INSTR_Call (dt, fv) args anns obs := by
    cases ins with
    | INSTR_Call fv args anns obs => obtain ⟨dt, f⟩ := fv; exact ⟨dt, f, args, anns, obs, rfl⟩
    | _ => simp [GlueF4.libIntr?] at hli
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; obtain ⟨_, _, _, _, _, h'⟩ := hcall; rw [h'] at h; cases h
  have hIm := instRel_mask hnm hcnt hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    obtain ⟨_, _, _, _, _, rfl⟩ := hcall
    cases hI with
    | call => exact ⟨_, rfl⟩
  have hpad := padOf_padF4 hPd
  have hplain : Equiv.Ops.HeapSite.PlainActs s.acts := hAc.1
  obtain ⟨hrepM, hrepF, hthr⟩ := Equiv.Sim.HeapEnvF4.heapEnv_of_corr hC hD
  obtain ⟨hdc, hdeclM, hdeclF⟩ := heapDecl_walk4_a q ws m hC hD hL
  obtain ⟨hokM, hokF⟩ := heapCallOk_walk4 q d hD hdm hbm him
  -- a `malloc` site's argument: an `i64` literal
  have hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 := by
    intro hm; subst hm
    exact mallocArg_i64 hI hli hw hdc (hokM hli)
  -- one `CodeSim4X` with `SiteFrag`, by the callee
  -- a `free` of a non-null pointer that is no live heap block's start: `BadFree`, excused
  by_cases hbf : n = string.ofString "free" ∧ GlueF4.BadFree F x
  · exact Or.inr (Or.inr (GlueF4.badFreeV_excused ⟨x, .refl x, hS, hbf.2⟩))
  have hsim : Equiv.Sim.CodeSim4.CodeSim4X
      (fun μ' l' s' => Equiv.Sim.CodeSim4.SiteFrag μ s (Equiv.Corr.argvOf d) (locals st) μ' l' s' ∧
        ((n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
          (n ≠ string.ofString "malloc" → μ' = μ)))
      {} m cl.f cl.fn lb o genv μ (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [.call cc] := by
    by_cases hm : n = string.ofString "malloc"
    · subst hm
      exact (Equiv.Sim.NoFrag4Sites.mallocCall_sim4X_at {} cl.f cl.fn lb o genv (gsF4 m) hE hIm hli hN hw
        hL4 hMF hfr hpad hplain hdc hrepM hthr (hLO rfl) (hokM hli) hdeclM).mono
        (fun _ _ _ h => ⟨h.1, fun _ => h.2, fun hn => absurd rfl hn⟩)
    by_cases hf : n = string.ofString "free"
    · subst hf
      have hNsc : ((sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id).Nodup :=
        hN0.sublist (by rw [List.filterMap_append (l := sc0 ++ _)]; exact List.sublist_append_left _ _)
      have hE' : EnvRel μ.ι (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
          (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals x.st) ρ := by
        rw [hst]; exact hE
      have hMi : MemInv μ x.st.1 s.mem := by rw [hst]; exact hMF.inv
      by_cases hp : ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧
          Maps.lookup y (locals st) = some (DVALUE_Base DVALUE_Poison)
      · -- `free(poison)`: UB on both sides
        exact Equiv.Sim.FreePoison.freeCall_poison4X {} cl.f cl.fn lb o genv hE hIm hli hw hdc
          (hokF hli) hdeclF hp
      obtain ⟨y, hy, hr⟩ := freeRoot_walk4 (F := F) hD hdm hbm him hli (hokF hli) hcode hNsc hE'
        hIm hw hL4.2 hMi (by rw [hst]; exact hRt) (fun h => hbf ⟨rfl, h⟩)
        (fun y hy h => hp ⟨y, hy, by rw [← hst]; exact h⟩)
      rw [hst] at hr
      exact (Equiv.Sim.NoFrag4Sites.freeCall_sim4X {} cl.f cl.fn lb o genv (gsF4 m) hE hIm hli hw
        hL4 hMF hfr hpad hplain hdc hrepF hthr (hokF hli) hdeclF ⟨y, hy, hr⟩).mono
        (fun _ _ _ h => ⟨h.1, fun e => absurd e hm, fun _ => h.2⟩)
    · exact memIntr_sim4X {} cl.f cl.fn lb o genv n rfl rfl hE hIm hli ⟨hm, hf⟩
        (memIntrCallOk_walk4 q d hD hdm hbm him n hli ⟨hm, hf⟩) hN hw hL4 hxa hMF hA hVf hfr (gsF4 m) hpad
        hGL hgo hNF hinv.2.2.2.2.2 |>.mono (fun _ _ _ h => ⟨h.1, fun e => absurd e hm, fun _ => h.2⟩)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok, hsite, hmal⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex1, hex⟩
  · obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4_at q ws m F genv o hC hD hL hH hS hG hGLog
      hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc
      (hLG x rfl) hCG hcode n hli hok hsite hmal hshape
    have hRun : WalkPin4.InstsRunL m cl.fn lb o ρ s [.call cc] ρ' s' :=
      hRC hb hok.2.2.2.2.2.2.2.2.2.2
    -- the OS state stays unstarted across the call (`RelF4WalkPin.os_of_instRun` at the callee
    -- `declFix m (ub "")`: a declaration runs `Module.call`, which keeps it, condition C2)
    have hm := noOsCalls_of_setting hC hD hL.1
    have hcall : ∀ ct, Fixes StG.os (GlueF4.declFix m (fun _ => ub "") ct) := by
      intro ct; unfold GlueF4.declFix; split
      · exact Module.call_keepsOs {} m hm _
      · exact keepsOs_ub _
    have hos' : s'.os.started = false :=
      RelF4WalkPin.os_of_instRun hm hfn hb (by rw [hins]; simp) _ hcall
        (hok.2.2.2.2.2.2.2.2.2.2 _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o _) .unreachable []) hos
    exact .inl ⟨μ', x', _, _, ρ', s', h1, h2, h3, h4, h5, h6, h7,
      WalkPin4.curL_insts (isp := [.call cc]) hfn hCur hRun, hos'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]
      exact hLub (GlueF4.declFix m X) (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr'
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex1 rfl
    refine Or.inr (Or.inr ?_)
    obtain ⟨dt, fv, args, anns, obs, rfl⟩ := hcall
    rw [← hst] at hex
    rcases excusedI4_call hex with h | h
    · exact mallocBound_excused4 hS hcode h
    · rw [← hst] at hMF
      -- `hK` (`ConstBlocksGlobal`) from `MidBlockF4`'s `ConstGlobals` conjunct (`hCG`):
      -- the same body (`ConstGlobalsExamples.constGlobals_iff_cbg`, `EntryConjF4.cbgE_of_constGlobals`).
      -- `GlobalLoggedX` from `InvF4` and `hGLog` (`excused_memIntr4`), the operands' `logG`
      -- entries from `LocalsInLogG` (`hLG`) and `globalLogE` (`opdsInLogG_memIntr`).
      have hgx : globals x.st = genv := by rw [hst]; exact hFV.2.1
      exact excused_memIntr4 hC hS hcode hMF hinv hGL hgx hGLog
        (opdsInLogG_memIntr (mcfg_ctx F) (globPtrs_of_inv hG x hgx) hgx (hLG x rfl).1
          hxa (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV)
          h)
        (fun aid b r k hb hk hc => by
          obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
          exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) h

/-- **`PinWalkLib4`** (`LibOkExactLockGlue`) at every segment of an F4 pair. -/
theorem pinWalkLib4 (hRC : InstsRunCall) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (f : FnId) (args : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    PinWalkLib4 q ws m F genv o f args w d cv cl :=
  fun _ _ hH hS hG hGLog hLib _ _ _ _ _ _ hM hCur hos hLC i c hcode hnc n hli =>
    walk_step4_lib_pin q ws m F genv o hC (fr := false) hD hL hH hS hG hGLog hLib hRC hH.1 hM hCur hos hLC
      i c hcode hnc n hli

/-- `PinWalkLib4` at every F4 pair (`LeafF4`). -/
theorem leafF4_pinWalkLib4 (hRC : InstsRunCall) : LeafF4 PinWalkLib4 :=
  fun q ws m hC hD hL F genv o f args _ w d cv cl _ =>
    pinWalkLib4 hRC q ws m F genv o hC hD (Equiv.Corr.inF4aL_of_inF4L hL) f args w d cv cl

/-- `PinWalk4` at every F4 pair (`LeafF4`): `RelF4LockPin.pinWalk4_of_instrSim` at
`WalkPin4Alloca.instrSim4AP_holds`. -/
theorem leafF4_pinWalk4 : LeafF4 PinWalk4 :=
  fun q ws m hC hD hL F genv o f args _ w d cv cl _ =>
    RelF4LockPin.pinWalk4_of_instrSim q ws m F genv o hC hD (Equiv.Corr.inF4aL_of_inF4L hL)
      WalkPin4Alloca.instrSim4AP_holds f args w d cv cl

/-- **`PinBlkWalk4` at every F4 pair** (`LeafF4`), the walk input of
`LibOkExactLockGlue.pinLeavesF4_of`: `RelF4LockPin.pinBlkWalk4` from the two families above and
`LeafF4`'s `CurOk`. -/
theorem leafF4_pinBlkWalk4 (hRC : InstsRunCall) : LeafF4 PinBlkWalk4 :=
  fun q ws m hC hD hL F genv o f args hOk w d cv cl hH =>
    RelF4LockPin.pinBlkWalk4 q ws m F genv o f args w d cv cl
      (leafF4_pinWalk4 q ws m hC hD hL F genv o f args hOk w d cv cl hH)
      (leafF4_pinWalkLib4 hRC q ws m hC hD hL F genv o f args hOk w d cv cl hH) hOk

/-! ## Closed: `InstsRunCall` from `WalkPin4Call.instsRunL_call_of_run` -/

/-- **`InstsRunCall` holds**: `WalkPin4Call.instsRunL_call_of_run`. -/
theorem instsRunCall_holds : InstsRunCall := fun hb h => WalkPin4Call.instsRunL_call_of_run hb h

/-- `PinWalkLib4` at every F4 pair, closed. -/
theorem leafF4_pinWalkLib4' : LeafF4 PinWalkLib4 := leafF4_pinWalkLib4 instsRunCall_holds

/-- **`PinBlkWalk4` at every F4 pair, closed**: the `hW` of `LibOkExactLockGlue.pinLeavesF4_of`. -/
theorem leafF4_pinBlkWalk4' : LeafF4 PinBlkWalk4 := leafF4_pinBlkWalk4 instsRunCall_holds

end Equiv.Whole.RelF4WalkLibPin
