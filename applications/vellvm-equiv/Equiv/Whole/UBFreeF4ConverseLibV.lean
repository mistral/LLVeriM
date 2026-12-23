import Equiv.Whole.UBFreeF4ConverseLib
import Equiv.Whole.UBFreeF4ConverseExactE
import Equiv.Whole.RelF4WalkPin

/-!
# A library call's step at a fixed ghost set `V`

`UBFreeF4ConverseLib`'s `walk_lib_ok4E1`/`walk_lib_ok4E`/`walk_step4_lib_exact1`/`walk_step4_lib_exact`
with `InvX` replaced by `InvXV V` (`InvF4 ∧ Exact3V V ∧ IntrUnbound`, `UBFreeF4ConverseExactE.Exact3V`),
in the premise and the conclusion, at the same `V`. A library step logs at most `malloc`'s block,
which never enters `V`, so `V` is unchanged. The proofs are the `InvX` ones verbatim, except the
`Exact3` block: `exact_malloc`/`exact_frame` become `exactV_malloc` (below, `exact_malloc`'s proof
through `exactV_extend`) and `exactV_frame`. `VecPadOnly` is not part of `InvXV`: a library step keeps it
by `UBFreeF4VecPadOnly.vecPadOnly_lib_stmt`, in the assembly.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.RelF4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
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
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.UBFreeF4Converse4 (Exact3 FixedFwd HeapAliveBack InvX exact_frame exact_malloc)
open Equiv.Whole.UBFreeF4Converse4 (FixedFwd HeapAliveBack IntrUnbound)
open Equiv.Whole.UBFreeF4ConverseExactE (Exact3V exactV_frame exactV_extend)

set_option autoImplicit false

/-- **`InvX` at a fixed ghost set `V`**: `UBFreePrefixLockProofF4.InvX` with `LogExact` relaxed to
`LogExactE V` (flat, in `InvX`'s order). -/
def InvXV (q : mcfg dtyp) (genv : rmap dvalue) (V : N → Prop) (μ : MemMap) (d : VDef) (x : VPos)
    (cl : Equiv.Whole.GlueF1.SegL) : LLVM2Lean.IR.Env → Mem → Prop :=
  fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧
    Equiv.Whole.UBFreeF4AllocEndVecE.LogExactE V q μ x mem ∧
    Equiv.Whole.UBFreeF4Converse4.ConstExact q μ x mem ∧
    Equiv.Whole.UBFreeF4Converse4.HeapAlivePos mem ∧ IntrUnbound q genv

/-- `UBFreeF4ConverseExact.exact_malloc` at `Exact3V V`, `V` unchanged. -/
theorem exactV_malloc (q : mcfg dtyp) {V : N → Prop} {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {aid : N} {bN : LLVM2Lean.IR.BlockId} {base : Z} {kN : LLVM2Lean.IR.BlockMeta}
    {n : N}
    (hle : μ.Le μ') (hF : FixedFwd mem mem')
    (hH : ∀ b k' fam', mem'.meta? b = some k' → k'.kind = .heap fam' → k'.live = .alive →
      b = bN ∨ ∃ k, mem.meta? b = some k ∧ k.fixed = k'.fixed ∧ k.live = .alive)
    (hι : μ'.ι.blockOf aid = some (bN, base))
    (hk : mem'.meta? bN = some kN) (hsz : kN.size = n.toNat)
    (hal : kN.align = 16) (hpos : 0 < n.toNat)
    (hlog : x'.log = fun a => if a = aid then some ⟨base, n, GlueF4.mallocAlign⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3V q V μ x mem → Exact3V q V μ' x' mem' := by
  intro h3
  refine exactV_extend q (fun _ h => h) hle hF hlog hg ⟨bN, kN, hι, hk, .inl hsz, .inl ?_⟩ ?_ h3
  · intro al hal' hd
    rw [hal] at hd
    simp only [GlueF4.mallocAlign]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hal'
    rcases hal' with rfl | rfl | rfl | rfl <;> decide
  · intro b k' fam' hk' hkind' hlive
    rcases hH b k' fam' hk' hkind' hlive with rfl | ⟨k, hk0, hf, hl⟩
    · rw [hk] at hk'; cases hk'; rw [hsz]; exact hpos
    · have h1 : k.size = k'.size := congrArg LLVM2Lean.IR.Fixed.size hf
      have h2 : k.kind = k'.kind := congrArg LLVM2Lean.IR.Fixed.kind hf
      rw [← h1]; exact h3.2.2 b k fam' hk0 (h2.trans hkind') hl

/-- **`walk_lib_ok4V1` at the pinned post-state**:
its proof with the successor's `MidBlockF4` witnesses kept, as `WalkLibF4.walk_lib_ok4_a_at` does for
`walk_lib_ok4_a`: `MidBlockF4At … lb b (isp ++ [iL]) isr ρ' s'` at the `μ' ρ' s'` of the given
`CodeOk4`. `walk_lib_ok4V1` is its wrapper (`midBlockF4_iff`). -/
theorem walk_lib_ok4V1_at (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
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
    (hinv : InvXV q genv V μ d x cl ρ s.mem)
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
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64)
    (hX : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st (withLocals (σ', st.2) l') x.log log' →
      LibMemX n μ' x log' s.mem s'.mem) :
    ∃ x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvXV q genv V μ' d x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s' := by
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
  obtain ⟨hinv, hLE, hCE, hHA, hIU⟩ := hinv
  have hInv := hinv
  obtain ⟨hLive, hSK, hFK, hNF0, hCK0⟩ := hinv
  -- (W7a) the call keeps `argv` (a parameter, so not `id`: SSA), as in `walk_ok4`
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
  obtain ⟨-, hSeg, hPos⟩ := lib_pos4 q F x i c st' log' n hcode hli hrun hlog
    (by simp only [st', hst]; rfl)
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := hsite.2.1
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Sim.LocalsLive4.GlobalsLive4.mono hGL hle (Equiv.Sim.CodeSim4.RecKeep4.metaKeep4 hK.2.1)
      (congrArg (·.globals) hAs')
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hInv hAd; rwa [hst] at this
  refine ⟨RelF3.nextPos x c st' log', hle,
    lib_step4 q F x i c st' log' n hcode hli hrun hlog (by simp only [st', hst]; rfl), rfl, hext, rfl, hSeg cv hS, ?_⟩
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
  · obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, -⟩ := hLF
    obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
    rw [h0] at e; cases e
    refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
    · intro g hg; rw [ha] at hg; exact h4 g hg
    · -- `accessFree` reads `addrs.errno` too (`StG.accessFree`,
      -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`): the step keeps the address table (`hAs'`)
      simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
      rw [hacts, htg, hAs']; exact h5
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
  · -- `Exact3`: `exact_frame` (`free`, `llvm.mem*`) or `exact_malloc`, from `RecKeep4` and `hX`
    have hE3 : Exact3V q V μ' (RelF3.nextPos x c st' log') s'.mem := by
      have hg : globals (RelF3.nextPos x c st' log').st = globals x.st := by
        simp [RelF3.nextPos, st', withLocals, globals, hst]
      have hFF := fixedFwd_of_recKeep4 hK.2.1
      by_cases hmN : n = string.ofString "malloc"
      · obtain ⟨aid, bN, base, kN, L, hl, hι, hk, hsz, hal, hpos0, hH⟩ := (hX log' hlog).2 hmN
        exact exactV_malloc q hle hFF hH hι hk hsz hal hpos0 hl hg ⟨hLE, hCE, hHA⟩
      · exact exactV_frame q hle hFF ((hX log' hlog).1 hmN)
          (logAfterLib_not_malloc_eq F i x.st st' x.log log' n hli hmN hlog) hg ⟨hLE, hCE, hHA⟩
    refine ⟨⟨hLive' c, stackKept_recKeep4 hSK hK.2.1, fixedKept_recKeep4 hFK hK.2.1, ?_,
      calleeKeep4_lib' hCK0.1 hok0 hsite.1, ?_⟩, hE3.1, hE3.2.1, hE3.2.2, hIU⟩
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

/-- **`walk_lib_ok4E` as one machine step** (walk1's `PrefixLockWalk1.WalkLib4X1`, ok alternative):
the same statement with `GlueF4.VStep4` for `VSteps4`; `walk_lib_ok4E` below is its `.single`. -/
theorem walk_lib_ok4V1 (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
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
    (hinv : InvXV q genv V μ d x cl ρ s.mem)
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
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64)
    (hX : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st (withLocals (σ', st.2) l') x.log log' →
      LibMemX n μ' x log' s.mem s'.mem) :
    ∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvXV q genv V μ' d x' cl) (some x') := by
  obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4V1_at q V ws m F genv o hC hD hL hH hS hG hGLog
    hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hLG
    hCG hcode n hli hok hsite hmal hshape hX
  exact ⟨μ', x', h1, h2, h3, h4, h5, h6,
    (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨_, _, _, _, _, _, h7⟩⟩

theorem walk_lib_ok4V (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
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
    (hinv : InvXV q genv V μ d x cl ρ s.mem)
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
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64)
    (hX : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st (withLocals (σ', st.2) l') x.log log' →
      LibMemX n μ' x log' s.mem s'.mem) :
    ∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvXV q genv V μ' d x' cl) (some x') := by
  obtain ⟨μ₁, x₁, h1, h2, h3⟩ := walk_lib_ok4V1 q V ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hLG hCG hcode n hli hok hsite hmal hshape hX
  exact ⟨μ₁, x₁, h1, GlueF4.VSteps4.single h2, h3⟩

/-- **`walk_step4_lib_exactV1` at pinned block witnesses**:
the shared proof of `walk_step4_lib_exactV1` and `walk_step4_lib_exactV1_os`. `MidBlockF4At` at
`lb b isp isr ρ s` in; on the ok side, `MidBlockF4At` at the successor's witnesses (through
`walk_lib_ok4V1_at`), and an unstarted OS state stays unstarted across the call
(`RelF4WalkPin.os_of_instRun`: a declaration runs `Module.call`, which keeps `StG.os`, condition C2,
`noOsCalls_of_setting`), as in `WalkLibF4At.walk_step4_lib_at`. -/
theorem walk_step4_lib_exactV1_at (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x)
      lb b isp isr ρ s)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x' isp' isr' ρ' s', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ' d x' cl) (some x')
        lb b isp' isr' ρ' s' ∧
      (s.os.started = false → s'.os.started = false)) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x := by
  letI : Who := Who.main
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
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1.1; rwa [hst] at this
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
    have := noFrag4_walk4 hinv.1 hAd; rwa [hst] at this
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
  obtain ⟨hdc, hdeclM, hdeclF⟩ := heapDecl_walk4 q ws m hC hD hL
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
  · exact Or.inr (Or.inr (.inr (.inr (.inr (.inr (.inr hbf.2))))))
  have hsim : Equiv.Sim.CodeSim4.CodeSim4X
      (fun μ' l' s' => Equiv.Sim.CodeSim4.SiteFrag μ s (Equiv.Corr.argvOf d) (locals st) μ' l' s' ∧
        ((n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
          (n ≠ string.ofString "malloc" → μ' = μ)) ∧
        (n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocMemAt (id, ins) s μ' l' s') ∧
        (n = string.ofString "free" → ∃ p : LLVM2Lean.IR.Ptr, s.mem.free .malloc (.val p) = .ok s'.mem) ∧
        (n ≠ string.ofString "malloc" → n ≠ string.ofString "free" → Equiv.Ops.MetaSame s.mem s'.mem))
      {} m cl.f cl.fn lb o genv μ (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [.call cc] := by
    by_cases hm : n = string.ofString "malloc"
    · subst hm
      exact (Equiv.Sim.NoFrag4Sites.mallocCall_sim4E {} cl.f cl.fn lb o genv (gsF4 m) hE hIm hli hN hw
        hL4 hMF hfr hpad hplain hdc hrepM hthr hLO (hokM hli) hdeclM).mono
        (fun _ _ _ h => ⟨h.1, ⟨fun _ => h.2.1, fun hn => absurd rfl hn⟩, fun _ => h.2.2,
          fun e => absurd (Equiv.Corr.ofString_inj e) (by decide), fun hn => absurd rfl hn⟩)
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
      exact (Equiv.Sim.NoFrag4Sites.freeCall_sim4E {} cl.f cl.fn lb o genv (gsF4 m) hE hIm hli hw
        hL4 hMF hfr hpad hplain hdc hrepF hthr (hokF hli) hdeclF ⟨y, hy, hr⟩).mono
        (fun _ _ _ h => ⟨h.1, ⟨fun e => absurd e hm, fun _ => h.2.1⟩, fun e => absurd e hm, fun _ => h.2.2,
          fun _ hn => absurd rfl hn⟩)
    · exact memIntr_sim4E {} cl.f cl.fn lb o genv n rfl rfl hE hIm hli ⟨hm, hf⟩
        (memIntrCallOk_walk4 q d hD hdm hbm him n hli ⟨hm, hf⟩) hN hw hL4 hxa hMF hA hVf hfr (gsF4 m) hpad
        hGL hgo hNF hinv.1.2.2.2.2.2 |>.mono (fun _ _ _ h => ⟨h.1.1, ⟨fun e => absurd e hm, fun _ => h.1.2⟩,
          fun e => absurd e hm, fun e => absurd e hf, fun _ _ => h.2⟩)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok, hsite, hmal, hmm, hfree, hms⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex1, hex⟩
  · -- `LibMemX`: `malloc` by `MallocMemAt` (`libMemX_malloc`), `free` by `Mem.free`
    -- (`heapAliveBack_free`), `llvm.mem*` by `memIntr_sim4E`'s `MetaSame` (`heapAliveBack_metaSame`)
    have hXs : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st (withLocals (σ', st.2) l') x.log log' →
        LibMemX n μ' x log' s.mem s'.mem := by
      intro log' hlog
      by_cases hmN : n = string.ofString "malloc"
      · subst hmN
        obtain ⟨y, dt, sz, nn, anns, pa, rfl, rfl, hs64, hpos0⟩ := hshape rfl
        exact libMemX_malloc hs64 hpos0 (hmm rfl y dt _ _ nn anns pa rfl rfl) hlog
      · refine ⟨fun _ => ?_, fun h => absurd h hmN⟩
        by_cases hfN : n = string.ofString "free"
        · obtain ⟨p, hfr⟩ := hfree hfN
          exact heapAliveBack_free hfr
        · exact heapAliveBack_metaSame (hms hmN hfN)
    obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4V1_at q V ws m F genv o hC hD hL hH hS hG hGLog
      hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc
      (hLG x rfl) hCG hcode n hli hok hsite hmal hshape hXs
    -- the OS state stays unstarted across the call (`RelF4WalkPin.os_of_instRun` at the callee
    -- `declFix m (ub "")`: a declaration runs `Module.call`, which keeps it, condition C2)
    have hm := noOsCalls_of_setting hC hD hL.1
    have hcall : ∀ ct, Fixes StG.os (GlueF4.declFix m (fun _ => ub "") ct) := by
      intro ct; unfold GlueF4.declFix; split
      · exact Module.call_keepsOs {} m hm _
      · exact keepsOs_ub _
    exact .inl ⟨μ', x', _, _, ρ', s', h1, h2, h3, h4, h5, h6, h7, fun hos =>
      RelF4WalkPin.os_of_instRun hm hH.1 hb (by rw [hins]; simp) _ hcall
        (hok.2.2.2.2.2.2.2.2.2.2 _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o _) .unreachable []) hos⟩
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
    · exact mallocBound_bad4 hcode h
    · rw [← hst] at hMF
      -- `hK` (`ConstBlocksGlobal`) from `MidBlockF4`'s `ConstGlobals` conjunct (`hCG`):
      -- the same body (`ConstGlobalsExamples.constGlobals_iff_cbg`, `EntryConjF4.cbgE_of_constGlobals`).
      -- `GlobalLoggedX` from `InvF4` and `hGLog` (`excused_memIntr4`), the operands' `logG`
      -- entries from `LocalsInLogG` (`hLG`) and `globalLogE` (`opdsInLogG_memIntr`).
      have hgx : globals x.st = genv := by rw [hst]; exact hFV.2.1
      exact memIntr_bad4 hC hcode hMF hinv.1 hGL hgx hGLog
        (opdsInLogG_memIntr (mcfg_ctx F) (globPtrs_of_inv hG x hgx) hgx (hLG x rfl).1
          hxa (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV)
          h)
        (fun aid b r k hb hk hc => by
          obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
          exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) h
/-- **`walk_step4_lib_exact` as one machine step** (walk1's `PrefixLockWalk1.WalkLib4X1`, with no
site premise): `GlueF4.VStep4` for `VSteps4`, and the excused alternative as `GlueF4.Bad4` at `x` itself.
Every excuse of the library walk is at the head (`.refl x`): `BadFree`, `BadBoundMalloc`
(`mallocBound_bad4`), `BadIntrAccess` (`memIntr_bad4`). `walk_step4_lib_exact` below is its
`.single` / `⟨x, .refl x, hS, ·⟩`. Proved from `walk_step4_lib_exactV1_at` (`midBlockF4_iff`). -/
theorem walk_step4_lib_exactV1 (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x := by
  obtain ⟨lb, b, isp, isr, ρ, s, h⟩ := (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).1 hM
  rcases walk_step4_lib_exactV1_at q V ws m F genv o hC hD hL hH hS hG hGLog hLib h i c hcode hnc n hli hLO with
    ⟨μ', x', _, _, _, _, h1, h2, h3, h4, h5, h6, h7, -⟩ | h | h
  · exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6,
      (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨_, _, _, _, _, _, h7⟩⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`walk_step4_lib_exactV1` with the OS pin**:
`MidBlockF4Os` in and on the ok side. Proved from `walk_step4_lib_exactV1_at`, whose ok side
carries the pin across the call (`RelF4WalkPin.os_of_instRun`, condition C2). -/
theorem walk_step4_lib_exactV1_os (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x := by
  obtain ⟨lb, b, isp, isr, ρ, s, h, hos⟩ := hM
  rcases walk_step4_lib_exactV1_at q V ws m F genv o hC hD hL hH hS hG hGLog hLib h i c hcode hnc n hli hLO with
    ⟨μ', x', _, _, _, _, h1, h2, h3, h4, h5, h6, h7, hos'⟩ | h | h
  · exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, h7, hos' hos⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`walk_step4_lib'` at `InvX`**: a library call keeps `InvX`, or is UB on both sides, or is
excused, with no site premise: `malloc`/`free`/`llvm.mem*` carry their memory fact in the site
predicate (`mallocCall_sim4E`, `freeCall_sim4E`, `memIntr_sim4E`). For `malloc`, `p ≠ null` comes from
`hLO` (a `LibOk` oracle: the site's succeed bit is `true`, so `Mem.malloc` answers a fresh block),
not from a premise (module docstring). -/
theorem walk_step4_lib_exactV (q : mcfg dtyp) (V : N → Prop) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXV q genv V μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv := by
  rcases walk_step4_lib_exactV1 q V ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO with
    ⟨μ₁, x₁, h1, h2, h3⟩ | h | h
  · exact .inl ⟨μ₁, x₁, h1, GlueF4.VSteps4.single h2, h3⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨x, .refl x, hS, h⟩)


end Equiv.Whole.RelF4
