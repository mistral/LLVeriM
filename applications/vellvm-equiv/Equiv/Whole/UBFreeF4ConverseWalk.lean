import Equiv.Whole.UBFreeF4ConverseBlkWalk
import Equiv.Whole.UBFreeF4ConverseAlloca
import Equiv.Whole.UBFreeF4ConverseExactCall
import Equiv.Whole.UBFreeF4ConverseAllocSize
import Equiv.Whole.UBFreeF4ConverseAllocaRun
import Equiv.Whole.UBFreeF4ConverseWalkInstr
import Equiv.Whole.RelF4Walk

/-!
# `walk_ok4_exact`, the instruction step at `InvX`

This is the ok branch of one
non-call code step at the converse's invariant `InvX` (`UBFreeF4ConverseBlkWalk`):
`RelF4Walk.walk_ok4`'s statement with `InvF4` replaced by `InvX` in the conclusion. It also takes
the two extra conjuncts of `InvX` at the start (`Exact3`, `IntrUnbound`) and one fact of the program
(`AllocSzOk`). The witnesses are `walk_ok4`'s (`μ'`, `RelF3.nextPos x c st' log'`).

* `InvF4`, the walk's other conjuncts, `VSteps4`: `walk_ok4` itself.
* `IntrUnbound q genv` reads only `genv`, which no step changes.
* `Exact3` (`LogExact ∧ ConstExact ∧ HeapAlivePos`) after the step:
  * an `alloca`: `UBFreeF4ConverseAlloca.exact_step_alloca`, with its `hsz` from `AllocSzOk`;
  * any other instruction (load, store, operation): `UBFreeF4ConverseWalkInstr`'s
    `exact_step_instr`. The log is unchanged (`logAfter`), the globals are unchanged, old records
    are kept (`CodeKeep`), and no block is added (`heapAliveBack_of_instsB_eq`).
    The cases, by `InstRel` constructor other than `alloca`
    and `call`:
    - `load`: LLVM2Lean reads bytes;
    - `store`: it writes bytes into an existing block;
    - `op`: `ExpInstRel` covers binops, icmp/fcmp, conversions, gep, select, freeze and
      extract/insert, which are register effects.
    None of them adds or rewrites a block record. This is not a case split on a list: the arm
    takes `CodeKeep` (old records kept) from `CodeOk4A` and the unchanged block count from the
    block-step equation (`blocks_size_of_instsB_eq`, `szK_stepI` under `hc`/`ha`). An
    instruction that added a block would fail `szK_stepI`, so nothing can fall silently into
    this arm.
* The conclusion is `walk_ok4`'s, with `InvX ⊇ InvF4` for `InvF4` and the same witnesses
  (`μ'`, `RelF3.nextPos x c st' log'`, built exactly as in `walk_ok4`). So `walk_ok4_exact`
  implies `walk_ok4` at the same position.
* `AllocSzOk q`: every `alloca` of `q` has LLVM2Lean's alloc size equal to Vellvm's store size.
  For `q = lower p` this is `allocSzOk_lower` (from `Kept`'s `AllocEndVec` conjunct, through
  `hsz_lower`).
-/

namespace Equiv.Whole.UBFreeF4Converse4

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4 isUCall RootsF4 ActsF4 LocalsInLogG GlobPtrs)
open Equiv.Sim.InstrF4Mem (CodeOk4A)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)
open LLVM2Lean.IR (Module Mem St Label Block Inst Env Who)
open Equiv.Whole.Glue
open Equiv.Whole.RelF4 Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.GlueF1
open Equiv.Whole.Scope (vblockOf)
open Equiv.Corr (VBlock InstRel CodeRel)

set_option autoImplicit false

/-- **`walk_ok4_exact1` at the post-state**: the proof of
`walk_ok4_exact1` with the successor `MidBlockF4` witnesses kept, i.e. `MidBlockF4At … lb b (isp ++ [iL]) isr ρ' s'`
at the `ρ' s'` of the given `hok` (the `walk_ok4_a_at` pattern). The walk reads the OS fact at that `s'`. -/
theorem walk_ok4_exact1_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : Equiv.Corr.VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : Equiv.Corr.InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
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
      FVM.blockStep (LLVM2Lean.IR.instsB {} m (Equiv.Whole.GlueF4.declFix m X) cl.f cl.fn lb b.term ρ
        (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ Equiv.Whole.GlueF4.MemInLogG q x)
    (hCG : Equiv.Whole.GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    -- `InvX`'s other conjuncts at the start, and the program's alloca sizes
    (hX : Exact3 q μ x s.mem) (hIU : IntrUnbound q genv) (hAS : AllocSzOk q) :
    ∃ x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvX q genv μ' d x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s' := by
  letI : Who := Who.main
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  have hgp : GlobPtrs q x := globPtrs_of_inv hG x (by rw [hst, hFV.2.1])
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hi : Equiv.Whole.RunHypF3.isCall i = false := by
    cases ins with
    | INSTR_Call fv args anns obs => obtain ⟨dt, f⟩ := fv; exact absurd rfl (hnc' dt f args anns obs)
    | _ => rfl
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | call => exact absurd rfl (hnc' _ _ _ _ _)
    | op hx => cases hx
  have hok0 := hok
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL', hCF⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  have hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro y t anns h
    simp only [i, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
    exact Equiv.Corr.count_none_of_allocaAnnD hF.2
  have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      anns.all Equiv.Corr.allocaAnnD = true := by
    intro y t anns h
    simp only [i, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
    exact hF.2
  obtain ⟨log', hlog⟩ := RelF3.logAfter_exists F i x.top.va x.st st' x.log hrun hcnt
  obtain ⟨-, hSeg, hPos⟩ := RelF3.prefix_pos3 q F x i c st' log' hcode hi hrun hlog
  have hMFx : Equiv.Ops.MemF3 μ x.st.1 s.mem := by rw [hst]; exact hMF
  have hmeta : RelF3.MetaKept s.mem s'.mem := RelF3.MetaKept.of_codeKeep hK hLF.1
  have hInv := hinv
  obtain ⟨hLive, hSK, hFK, hNF0, hCK0, hBK0⟩ := hinv
  -- (W7a) the step keeps `argv` (a parameter, so not `id`: SSA)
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
      have := (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
      exact this
    rw [hst]; exact hK.1 y hy'
  obtain ⟨hLM', hLL'', hSL', hHL'⟩ := logMatch_step4 F μ μ' x i c st' log' s.mem s'.mem ρ ρ'
    (Equiv.Corr.argvOf d) hle hi hrun hlog hMFx hLive.2.1 hLive.2.2.1 hcnt hex hLive.1 hLL' hnew hmeta
  have hAI' := RelF3.alignInv_step3 F μ μ' x i c st' log' s.mem s'.mem hle hrun hlog hMFx hann hnew
    hmeta hLive.2.2.2.2.2
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := Equiv.Ops.AddrsKeep.addrs_of_instsB_eq' hcI hb hrunL'
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Sim.LocalsLive4.GlobalsLive4.mono hGL hle (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hK.2.1)
      (congrArg (·.globals) hAs')
  -- `VStep4`'s restriction (vstep4-intr): the head `i` is not an intrinsic call (`hli`)
  have hNI : GlueF4.NoLibHead q x := by
    intro i' c' h; rw [hcode] at h; cases h
    refine ⟨hli, ?_⟩
    unfold GlueF4.libIO?; split
    · rename_i dt _ args anns obs heq; exact absurd heq (hnc' dt _ args anns obs)
    · rfl
  have hVS4 : GlueF4.VStep4 q F x (RelF3.nextPos x c st' log') :=
    ⟨.inl ⟨Equiv.Whole.RunHypF3.VStep.instr x.top i c x.callers x.st st'
      x.log log' hcode hi hrun hlog, hNI⟩, by simp only [RelF3.nextPos, st', hst]; rfl⟩
  -- `Exact3` after the step (the converse's extra conjuncts)
  have hExact' : Exact3 q μ' (RelF3.nextPos x c st' log') s'.mem := by
    have hg' : globals (RelF3.nextPos x c st' log').st = globals x.st := by
      simp [RelF3.nextPos, st', hst, withLocals, globals]
    cases hxa : Equiv.Corr.isAllocaL iL
    · -- not an `alloca`: the log and the block count are unchanged
      have hnotA : ∀ y t anns, (id, ins) ≠ (IId y, INSTR_Alloca t anns) := by
        rintro y t anns h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hI
        simp [Equiv.Corr.isAllocaL] at hxa
      have hlog' : log' = x.log := by
        simp only [Equiv.Whole.RunHypF3.logAfter, i] at hlog
        first
          | exact hlog
          | (split at hlog
             · rename_i y t anns heq; exact absurd heq (hnotA y t anns)
             · exact hlog)
      exact exact_step_instr q hmeta.1
        (heapAliveBack_of_instsB_eq hcI hxa hb hMF.inv.wf hmeta.1 hrunL')
        hle (by simp only [RelF3.nextPos]; exact hlog') hg' hX
    · -- an `alloca`: `exact_step_alloca` at LLVM2Lean's `Mem.alloca` on the charged memory
      cases hI
      case alloca =>
        rename_i x0 dt anns t cw count a ht hann0 hcount hal
        have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := hcnt x0 dt anns rfl
        rw [hne] at hcount
        cases hcount
        obtain ⟨n1, c1, p, s1, hm, hstep⟩ := UBFreeF4ConverseAllocaRun.alloca_of_instsB_eq hb hrunL'
        -- LLVM2Lean's environment after the step is `ρ` with the pointer pushed
        have hρ' : ρ' = ρ.push (.ptr (.val p)) := by
          apply Array.ext_getElem?; intro k
          cases h1 : ρ'[k]? with
          | some w => exact (env_read_of_instsB_nil (fun _ => ub "") hb (fun tm => hstep _ tm) h1).symm
          | none =>
            cases h2 : (ρ.push (.ptr (.val p)))[k]? with
            | none => rfl
            | some w =>
              rw [env_read_of_instsB_nil (fun _ => ub "") hb (fun tm => (hstep _ tm).symm) h2] at h1
              cases h1
        -- the new slot relates `x0`'s Vellvm pointer to `p`
        have hslot : (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
            Equiv.Corr.codeSlots [((IId x0, INSTR_Alloca dt anns), md)])[(sc0 ++
              Equiv.Corr.codeSlots pre).length]? = some (some x0) := by
          rw [List.getElem?_append_right (by simp)]; simp [Equiv.Corr.codeSlots, Equiv.Corr.slotOf]
        obtain ⟨dvx, wx, tx, hlx, hρx, -, dtx, -, hvx⟩ := hE'.2.2 _ _ hslot
        have hLs : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
          have := hE'.1; rw [hρ'] at this; simp [Equiv.Corr.codeSlots] at this ⊢; omega
        rw [hρ', Array.getElem?_push, if_pos hLs] at hρx
        cases hρx
        obtain rfl := valRel_ptr_val_ty hvx
        simp only [Equiv.Whole.RunHypF3.logAfter, i] at hlog
        obtain ⟨n, v, base, aid, hn, hlk, hptr, hlog'⟩ := hlog
        simp only [Equiv.Whole.RunHypF3.AllocaCount, hne] at hn
        subst hn
        have hlk' : Maps.lookup x0 l' = some v := by
          simpa only [st', locals_withLocals] using hlk
        obtain rfl := Option.some.inj (hlk'.symm.trans hlx)
        generalize hw : (Val.ptr (.val p) : Val) = w at hvx
        cases hvx with
        | ptr pv pq hq =>
          cases hw
          cases hq with
          | alloc a' aid' b' base' hι' =>
            simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at hptr
            obtain ⟨rfl, rfl⟩ := hptr
            -- the map entry is new (`AllocaFresh`), so `AllocaNew` reads its base off `x0`'s pointer
            have hfresh := hok0.2.2.2.2.2.1 x0 dt anns md a' aid' (List.mem_singleton_self _) hlx
            obtain ⟨y, dty, annsy, mdy, ky, hmy, hly, -⟩ := hnew aid' b' base' hfresh hι'
            simp only [List.mem_singleton, Prod.mk.injEq, instr_id.IId.injEq] at hmy
            obtain ⟨⟨hy, -⟩, -⟩ := hmy
            rw [hy, hlx] at hly
            simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
              Prod.mk.injEq] at hly
            obtain ⟨rfl, -⟩ := hly
            obtain ⟨hd, hbv, hiv⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
            have hsh := (Equiv.Sim.Instr.Inst.wf_ok (WalkSideF3.wf_walk3 hC hH.1 hb hins)).2
            simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
            obtain ⟨hsized, hpow⟩ := hsh
            have hsz : t.allocSize = ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
              rw [hAS d hd vb hbv (IId x0) dt anns md hiv t ht hsized]; simp
            have hpos : a ≠ 0 := by rintro rfl; simp [LLVM2Lean.IR.isPow2] at hpow
            have hal' : (∀ a' ∈ [1, 2, 4, 8], a' ∣ LLVM2Lean.IR.alignOr t a →
                a' ∣ (Equiv.Whole.RunHypF3.declAlign dt anns).toNat) ∨
                (Vellvm.Semantics.Attributes.explicit_alignment anns = none ∧
                  ∃ u, Equiv.Bridge.toTy? dt = some u ∧ LLVM2Lean.IR.alignOr t a = u.prefAlign) := by
              simp only [LLVM2Lean.IR.alignOr, hpos, if_false]
              unfold Equiv.Corr.AlignRel at hal
              cases hfa : Vellvm.Utils.ListUtil.find_option ann_align anns with
              | some y =>
                left
                intro a' _ hda
                rw [hfa] at hal
                unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment
                rw [hfa]
                simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some,
                  Equiv.Bridge.Num.Z_to_N_toNat, Vellvm.Semantics.Attributes.denote_int_syntax]
                simp only [Equiv.Corr.litInt] at hal
                have e : ∀ k : Nat, k = a → a' ∣ k := fun k h => h ▸ hda
                apply e; omega
              | none =>
                right
                rw [hfa] at hal
                simp only [List.mem_singleton] at hal
                refine ⟨?_, t, Equiv.Bridge.toTy?_complete ht, hal⟩
                unfold Vellvm.Semantics.Attributes.explicit_alignment; rw [hfa]; rfl
            exact UBFreeF4ConverseAlloca.exact_step_alloca q hm hle hι' hd hbv hiv hsz hal'
              (by simp only [RelF3.nextPos]; exact hlog') hg' hX
          | _ => simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at hptr
        | poison dt t _ =>
          exfalso
          cases t <;> simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill] at hw
        | _ => cases hw
      case op hx => cases hx <;> simp [Equiv.Corr.isAllocaL] at hxa
      all_goals simp [Equiv.Corr.isAllocaL] at hxa
  refine ⟨RelF3.nextPos x c st' log', hle, hVS4, rfl,
    RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog, rfl,
    hSeg cv hS, ?_⟩
  refine ⟨vb, sc0, pre ++ [i], c, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
    ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
      hMF'.padG⟩, hGL', by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_,
    by simpa [RelF3.nextPos, st', i] using
      rootsF4_step4 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI hnc' hRt hok0,
    actsF4_step hAc hLF.2.2.1 hK.2.1, ?_, ?_⟩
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
      have hfe : cl.fn = fn := by rw [hH.1] at hfn; exact Option.some.inj hfn
      subst hfe
      have hnaI : Equiv.Corr.isAllocaL iL = false := by
        cases hx : Equiv.Corr.isAllocaL iL
        · rfl
        · exfalso
          have : Equiv.Corr.hasAllocaL cl.fn = true :=
            List.any_eq_true.2 ⟨b, Array.mem_toList_iff.2 (Array.mem_of_getElem? hb),
              List.any_eq_true.2 ⟨iL, by rw [hins]; simp, hx⟩⟩
          rw [this] at hna; cases hna
      have hfr := RelF3.frames_of_instsB_eq hcI hnaI hb hrunL'
      exact ⟨fr1, frs1, hfr.trans e1, hbl⟩
  · refine ⟨⟨⟨hLL'', hSL', hHL', ?_, hMF'.padG, hAI'⟩, (RelF3.keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).1,
      (RelF3.keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).2,
      -- `InvF4`'s `NoFrag4` conjunct after the step: `noFrag4_ok4`
      by simpa [RelF3.nextPos, st', hst] using (noFrag4_ok4 hI hF hnc'
        (WalkSideF4.argvFree_walk4 hD hH hvb hcodeV) (by simpa [hst] using hNF0)
        (addrs_glob_of_inv hC hG hGL) hok0),
      -- `InvF4`'s `CalleeKeep4` conjunct after the step: `calleeKeep4_ok4`
      calleeKeep4_ok4 hI hF hnc' hCK0 hok0,
      -- `InvF4`'s `BlockSane4` conjunct after the step: `blockSane4_ok4`
      blockSane4_ok4 hMF.inv.rel.mapped hBK0 hok0.1 hok0.2.2.2.2.1 hok0.2.2.2.2.2.2.1.2.1⟩,
      hExact'.1, hExact'.2.1, hExact'.2.2, hIU⟩
    intro j v hv hej aid ha hgc
    have hv' : Maps.lookup j l' = some v := by simpa [RelF3.nextPos, st'] using hv
    obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
    obtain ⟨b', r, k', hb', hk', hg⟩ := hgc
    rcases hLL'.1 j v hv' hej p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp) with
      ⟨addr, aid', b0, base, k, rfl, hb0, hk, hs, -⟩ |
      ⟨addr, aid', b0, base, k, fam, rfl, hb0, hk, hs, -⟩ |
      ⟨addr, aid', b0, base, k, rfl, hb0, hk, -, hlive, hhid, hpad⟩ | h0
    · simp at hpa; subst hpa
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
    · simp at hpa; subst hpa
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
    · simp at hpa; subst hpa
      exact ⟨b0, base, k, hb0, hk, hlive, hhid, hpad⟩
    · rw [hpa] at h0; cases h0
  · intro X; rw [hrunL X]; exact hrunL' (GlueF4.declFix m X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · intro y hy; cases hy
    have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
      RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog
    obtain ⟨hleaf, hbyte⟩ := localsInLogG_leaf4 (q := q) F x i c st' log' (Equiv.Corr.argvOf d)
      hF hnc' hrun hlog hMFx hLG.1 hLG.2 (WalkSideF4.argvFree_walk4 hD hH hvb hcodeV) hld hsv hgp
    exact localsInLogG_step4 x c st' log' (by rw [hst]; first | rfl | simp [st', withLocals, globals]) hext
      (localsInLogG_fresh F x i st' log' hrun hlog hMFx) hleaf hbyte hLG.1 hLG.2
  · -- `ConstGlobals`: kinds are kept, and a newly mapped block is an `alloca`'s (stack)
    refine GlueF4.constGlobals_step hCG hle hMF.inv.rel.mapped hK.2.1 ?_
    intro aid b' r hn hb'
    obtain ⟨-, -, -, -, k, -, -, hk, hks, -⟩ := hnew aid b' r hn hb'
    exact ⟨k, hk, by rw [hks]; decide⟩

/-- **`walk_ok4_exact` as one machine step** (walk1's `PrefixLockWalk1.WalkOk4X1`): the same
statement with `GlueF4.VStep4 q F x x'` for `VSteps4`. `walk_ok4_exact` below is its `.single`.
It is `walk_ok4_exact1_at` with the successor witnesses existential. -/
theorem walk_ok4_exact1 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : Equiv.Corr.VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : Equiv.Corr.InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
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
      FVM.blockStep (LLVM2Lean.IR.instsB {} m (Equiv.Whole.GlueF4.declFix m X) cl.f cl.fn lb b.term ρ
        (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ Equiv.Whole.GlueF4.MemInLogG q x)
    (hCG : Equiv.Whole.GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    -- `InvX`'s other conjuncts at the start, and the program's alloca sizes
    (hX : Exact3 q μ x s.mem) (hIU : IntrUnbound q genv) (hAS : AllocSzOk q) :
    ∃ μ' x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvX q genv μ' d x' cl) (some x') :=
  let ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_ok4_exact1_at q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb
    hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hcode
    hnc hli hF hLG hCG hld hsv hok hX hIU hAS
  ⟨μ', x', h1, h2, h3, h4, h5, h6,
    (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨lb, b, isp ++ [iL], isr, ρ', s', h7⟩⟩

/-- **The ok branch of one non-call code step at `InvX`**: `RelF4Walk.walk_ok4` with `InvX` for
`InvF4` in the conclusion, from `Exact3` and `IntrUnbound` at the start, and `AllocSzOk q`. -/
theorem walk_ok4_exact (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : Equiv.Corr.VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : Equiv.Corr.InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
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
      FVM.blockStep (LLVM2Lean.IR.instsB {} m (Equiv.Whole.GlueF4.declFix m X) cl.f cl.fn lb b.term ρ
        (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ Equiv.Whole.GlueF4.MemInLogG q x)
    (hCG : Equiv.Whole.GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    -- `InvX`'s other conjuncts at the start, and the program's alloca sizes
    (hX : Exact3 q μ x s.mem) (hIU : IntrUnbound q genv) (hAS : AllocSzOk q) :
    ∃ μ' x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvX q genv μ' d x' cl) (some x') := by
  obtain ⟨μ'', x', h1, h2, h3⟩ := walk_ok4_exact1 q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hcode hnc hli hF hLG hCG hld hsv hok hX hIU hAS
  exact ⟨μ'', x', h1, GlueF4.VSteps4.single h2, h3⟩

end Equiv.Whole.UBFreeF4Converse4
