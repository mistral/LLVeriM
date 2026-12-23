import Equiv.Whole.WalkLibF4
import Equiv.Whole.UBFreeF4ConverseBlkWalk
import Equiv.Whole.UBFreeF4ConversePres
import Equiv.Whole.RelF4WalkPin

/-!
# Invariant: a library call's ok step at `InvX`

`walk_lib_ok4E` is `RelF4.walk_lib_ok4` (the ok alternative of `walk_step4_lib'`) with the block
invariant `InvF4` replaced by `InvX` (`UBFreeF4ConverseBlkWalk.InvX`: `InvF4 ∧ Exact3 ∧ IntrUnbound`)
in the premise and the conclusion. The `InvF4` part is `walk_lib_ok4`'s proof verbatim. `Exact3`
moves by `exact_frame` (`free`, `llvm.mem*`) or `exact_malloc` (`malloc`): the walk gives
`FixedFwd` (`CodeKeep4`'s `RecKeep4`), the log (`logAfterLib_not_malloc_eq`) and the globals.

**The site's memory fact `LibMemX`** (`walk_lib_ok4E`'s premise `hX`): what the walk does not carry,
namely `HeapAliveBack` for `free`/`llvm.mem*`, and LLVM2Lean's new `malloc` block (size, alignment
16, the only new alive heap block) at the logged allocation. `walk_step4_lib_exact` gives it from
the `E`-copies of the site lemmas in `NoFrag4Sites` (additive):
* `malloc`: `mallocCall_sim4E`'s `MallocMemAt` (`Mem.malloc … 16 … = .ok (q, s'.mem)`, `q ≠ null`,
  the result's `aid` at `q.blk`), through `libMemX_malloc` (`Mem.malloc_fresh`, `logAfterLib_malloc'`,
  `logAfterLib_det`). **Where `q ≠ null` comes from**: `hLO : ∀ n, o.int n ≠ 1` is `LibOk`'s first
  conjunct (`Whole/Defs.lean`). At a
  `LibOk` oracle the malloc site's succeed bit is `true` (`mallocCall_sim4E`'s `hok`), and
  `Mem.malloc … 16 true` answers a fresh block, so `q ≠ null` (`memF3_malloc`). It is not a premise.
  An LLVM2Lean null `malloc` (succeed `false`) while Vellvm's `logAfterLib` logs a block is not a
  related step. No `Exact3` leaf covers it: `exact_step_meta` applies only when Vellvm's log is
  unchanged, and at an F4 `malloc` it never is. Such a step is outside `LibOk`;
* `free`: `freeCall_sim4E`'s `Mem.free … = .ok s'.mem`, through `heapAliveBack_free`;
* `llvm.mem*`: `memIntr_sim4E`'s `MetaSame` (every block's meta unchanged), through
  `heapAliveBack_metaSame`. `walk_step4_lib_exact` has no site premise.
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

set_option autoImplicit false

/-- **The site's memory fact** (named gap, module docstring): at `free`/`llvm.mem*` no alive heap
block appears; at `malloc`, the log entry `logAfterLib` adds is LLVM2Lean's new block `bN`, of the
logged size, alignment 16, and the only new alive heap block. The log entry itself stores
`GlueF4.mallocAlign = 8`, not 16: `Exact3`/`exact_malloc` compare only the base and the size with
LLVM2Lean's block, and LogExact's alignment clause only needs the logged alignment to divide the
block's (8 divides 16), so the log is conservative as `mallocAlign`'s docstring says. -/
def LibMemX (n : string) (μ' : MemMap) (x : VPos) (log' : N → Option Equiv.Whole.RunHypF3.LogE)
    (mem mem' : Mem) : Prop :=
  (n ≠ string.ofString "malloc" → HeapAliveBack mem mem') ∧
  (n = string.ofString "malloc" → ∃ (aid : N) (bN : LLVM2Lean.IR.BlockId) (base : Z)
      (kN : LLVM2Lean.IR.BlockMeta) (L : N),
    log' = (fun a => if a = aid then some ⟨base, L, GlueF4.mallocAlign⟩ else x.log a) ∧
    μ'.ι.blockOf aid = some (bN, base) ∧ mem'.meta? bN = some kN ∧ kN.size = L.toNat ∧
    kN.align = 16 ∧ 0 < L.toNat ∧
    ∀ b k' fam', mem'.meta? b = some k' → k'.kind = .heap fam' → k'.live = .alive →
      b = bN ∨ ∃ k, mem.meta? b = some k ∧ k.fixed = k'.fixed ∧ k.live = .alive)

/-- `logAfterLib` is a function of the step: two logs it allows after the same step are equal
(Vellvm's operand evaluation is deterministic, `RunHypF3Reach.EvalTo.det`). -/
theorem logAfterLib_det {F : Equiv.Whole.RunHypF3.FTab} {i : Equiv.Whole.RunHypF3.VInstrT}
    {s s' : FusedS} {log l1 l2 : N → Option Equiv.Whole.RunHypF3.LogE}
    (h1 : GlueF4.logAfterLib F i s s' log l1) (h2 : GlueF4.logAfterLib F i s s' log l2) : l1 = l2 := by
  unfold GlueF4.logAfterLib at h1 h2
  split at h1
  · rename_i heq
    simp only [heq] at h2
    split at h1
    · rename_i hmal
      simp only [hmal, ite_true] at h2
      obtain ⟨v, vb, w, base, aid, he, hvb, hw, hp, rfl⟩ := h1
      obtain ⟨v', vb', w', base', aid', he', hvb', hw', hp', rfl⟩ := h2
      obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det he he'
      rw [hvb] at hvb'; cases hvb'
      rw [hw] at hw'; cases hw'
      rw [hp] at hp'; cases hp'
      rfl
    · rename_i hmal
      simp only [hmal] at h2
      rw [h1, h2]
  · rename_i hne
    split at h2
    · rename_i heq; exact absurd heq (hne _ _ _ _ _ _ _ _)
    · rw [h1, h2]

/-- **`free`**: `Mem.free` makes no block alive (`UBFreeF4ConversePres.free_shape`). -/
theorem heapAliveBack_free {mem mem' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (hf : mem.free fam p = .ok mem') : HeapAliveBack mem mem' := by
  rcases Equiv.Whole.UBFreeF4ConversePres.free_shape hf with rfl | ⟨b0, rfl⟩
  · exact fun b k' _ hk _ hl => ⟨k', hk, rfl, hl⟩
  · intro b k' fam' hk _ hl
    by_cases h : b0 = b
    · subst h
      simp only [Mem.setLive, Mem.meta?_modifyMeta_self, Option.map_eq_some_iff] at hk
      obtain ⟨k0, -, rfl⟩ := hk
      cases hl
    · rw [Mem.setLive, Mem.meta?_modifyMeta_ne _ _ h] at hk
      exact ⟨k', hk, rfl, hl⟩

/-- **`llvm.mem*`**: the block array's metadata is unchanged (`MemIntrF3.MetaSame`). -/
theorem heapAliveBack_metaSame {mem mem' : Mem} (h : Equiv.Ops.MetaSame mem mem') :
    HeapAliveBack mem mem' :=
  fun b k' _ hk _ hl => ⟨k', by rw [← h b]; exact hk, rfl, hl⟩

/-- **`malloc`**: `LibMemX` from the site's `MallocMem` (`NoFrag4Sites.mallocSite_core4E`):
`Mem.malloc` of the literal's size at alignment 16 answered the non-null `q` (`Mem.malloc_fresh`:
a fresh alive heap block, the others unchanged), the result local holds `(base, some [aid])` with
`aid` at `q`'s block, and `logAfterLib`'s new entry is at that `aid` (`logAfterLib_malloc'`, unique
by `logAfterLib_det`). -/
theorem libMemX_malloc {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ' : MemMap} {l' : local_env}
    {s1 : FusedS} {s s' : St} {y : local_id} {dt : dtyp} {sz : positive}
    {nn : int_syntax} {anns : List (annotation dtyp)} {pa : List param_attr} {md : Equiv.Corr.VMd}
    {log' : N → Option Equiv.Whole.RunHypF3.LogE}
    (hs : sz.toNat = 64) (hpos : 0 < Equiv.Corr.litInt nn % 2 ^ 64)
    (hM : Equiv.Sim.NoFrag4Sites.MallocMem y (Equiv.Corr.litInt nn % 2 ^ 64).toNat s μ' l' s')
    (hlog : GlueF4.logAfterLib F ((.IId y, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns []), md) x.st (withLocals s1 l') x.log log') :
    LibMemX (string.ofString "malloc") μ' x log' s.mem s'.mem := by
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  obtain ⟨q, c, base, aid, hl, hι, hqn, hr⟩ := hM
  obtain ⟨L, hL, hlog'⟩ := logAfterLib_malloc' F y dt sz nn anns pa md x.st (withLocals s1 l')
    x.log base aid hs (by simpa using hl)
  obtain rfl := logAfterLib_det hlog hlog'
  obtain ⟨-, -, ⟨a, hnew⟩, hold, -, -⟩ := Mem.malloc_fresh hr hqn
  refine ⟨aid, q.blk, base, _, L, rfl, hι, hnew, hL.symm, rfl, by omega, ?_⟩
  intro b k' fam' hk _ hl
  by_cases hb : b = q.blk
  · exact .inl hb
  · rw [hold b hb] at hk
    exact .inr ⟨k', hk, rfl, hl⟩

/-- `RecKeep4` (a record kept, or a heap record freed) keeps every block's fixed fields. -/
theorem fixedFwd_of_recKeep4 {mem mem' : Mem} (h : Equiv.Sim.CodeSim4.RecKeep4 mem mem') :
    FixedFwd mem mem' := by
  intro b k hk
  rcases h b k hk with h | ⟨-, -, h⟩
  · exact ⟨k, h, rfl⟩
  · exact ⟨_, h, rfl⟩

open Equiv.Whole.RunHypF3 (RunsTo) in
/-- **`lib_pos4`'s step as one `VStep4`** (`GlueF4.LibCallStep.intr`; `lib_pos4`'s first conjunct
is its `.single`). -/
theorem lib_step4 (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hc : x.top.code = i :: c) (hli : GlueF4.libIntr? i = some n)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log') (hg : st'.2.2 = x.st.2.2) :
    GlueF4.VStep4 q F x (RelF3.nextPos x c st' log') := by
  obtain ⟨fr, cs, s, log⟩ := x
  exact ⟨Or.inr ⟨GlueF4.LibCallStep.intr fr i c cs s st' log log' n hc hli hrun hlog,
    GlueF4.LibHeadOK.of_intr hc hli⟩, hg⟩

/-- **`walk_lib_ok4E1` at the pinned post-state**: the proof of
`walk_lib_ok4E1` with the successor `MidBlockF4` witnesses kept, i.e. `MidBlockF4At … lb b (isp ++ [iL]) isr ρ' s'`
at the `ρ' s'` of the given `hok` (the `walk_ok4_a_at` pattern). The walk reads the OS fact at that `s'`. -/
theorem walk_lib_ok4E1_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hinv : InvX q genv μ d x cl ρ s.mem)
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
        (InvX q genv μ' d x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s' := by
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
    have hE3 : Exact3 q μ' (RelF3.nextPos x c st' log') s'.mem := by
      have hg : globals (RelF3.nextPos x c st' log').st = globals x.st := by
        simp [RelF3.nextPos, st', withLocals, globals, hst]
      have hFF := fixedFwd_of_recKeep4 hK.2.1
      by_cases hmN : n = string.ofString "malloc"
      · obtain ⟨aid, bN, base, kN, L, hl, hι, hk, hsz, hal, hpos0, hH⟩ := (hX log' hlog).2 hmN
        exact exact_malloc q hle hFF hH hι hk hsz hal hpos0 hl hg ⟨hLE, hCE, hHA⟩
      · exact exact_frame q hle hFF ((hX log' hlog).1 hmN)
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
the same statement with `GlueF4.VStep4` for `VSteps4`; `walk_lib_ok4E` below is its `.single`.
It is `walk_lib_ok4E1_at` with the successor witnesses existential. -/
theorem walk_lib_ok4E1 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hinv : InvX q genv μ d x cl ρ s.mem)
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
        (InvX q genv μ' d x' cl) (some x') :=
  let ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4E1_at q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb
    hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hLG
    hCG hcode n hli hok hsite hmal hshape hX
  ⟨μ', x', h1, h2, h3, h4, h5, h6,
    (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨lb, b, isp ++ [iL], isr, ρ', s', h7⟩⟩

theorem walk_lib_ok4E (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hinv : InvX q genv μ d x cl ρ s.mem)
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
        (InvX q genv μ' d x' cl) (some x') := by
  obtain ⟨μ₁, x₁, h1, h2, h3⟩ := walk_lib_ok4E1 q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hLG hCG hcode n hli hok hsite hmal hshape hX
  exact ⟨μ₁, x₁, h1, GlueF4.VSteps4.single h2, h3⟩

/-- **`mallocBound_excused4` at the head**: `MallocBoundI` at `x`'s next instruction is
`BadBoundMalloc` at `x` itself, so `Bad4 q F x` (`mallocBound_excused4` is `⟨x, .refl x, hS, ·⟩` of it). -/
theorem mallocBound_bad4 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos}
    {vi : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hc : x.top.code = vi :: c)
    (h : Equiv.Sim.CodeSim4.MallocBoundI x.st.1 (locals x.st) vi) :
    GlueF4.Bad4 q F x := by
  refine .inr (.inr (.inl ?_))
  obtain ⟨⟨id, ins⟩, md⟩ := vi
  cases ins with
  | INSTR_Call fv args anns obs =>
    obtain ⟨dt, f⟩ := fv
    match args, h with
    | [((t, e), pa)], h =>
      obtain ⟨hm, v, vb, hv, hvb, hno⟩ := h
      refine ⟨t, e, v, vb, ?_, evalTo_atom2 hv, hvb, hno⟩
      simp [GlueF4.headMalloc, hc, hm]
    | [], h => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
    | _ :: _ :: _, h => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
  | _ => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h

/-- **`excused_memIntr4` at the head**: a bad memory-intrinsic access at `x`'s next instruction is
`BadIntrAccess` at `x` itself (`memIntrExcusedI_bad`), so `Bad4 q F x`. -/
theorem memIntr_bad4 {ws : List FnWit} {q : mcfg dtyp} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos}
    {vi : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {μ : MemMap} {s : St} {genv : rmap dvalue}
    {ρ : Env} {ex : Option local_id}
    (hC : CorrWith ws q m) (hc : x.top.code = vi :: c)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hOL : OpdsInLogG q x genv vi)
    (hK : ConstBlocksGlobal q μ s.mem genv)
    (h : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem (locals x.st) vi) :
    GlueF4.Bad4 q F x :=
  .inr (.inr (.inr (.inr (.inl
    (memIntrExcusedI_bad hC hc hM hI hG hg
      (fun aid b r k fam hb hk hkind => (hI.1.2.2.1 aid b r k fam hb hk hkind).1)
      (globalLoggedX_of hI.1.1.2.2.2 hI.1.2.2.2.2.2.2.1 hI.1.2.2.2.2.2.2.2 hGLog hI.2.2.1 hg) hOL hK h)))))

/-- **`walk_step4_lib_exact` as one machine step** (walk1's `PrefixLockWalk1.WalkLib4X1`, with no
site premise): `GlueF4.VStep4` for `VSteps4`, and the excused alternative as `GlueF4.Bad4` at `x` itself.
Every excuse of the library walk is at the head (`.refl x`): `BadFree`, `BadBoundMalloc`
(`mallocBound_bad4`), `BadIntrAccess` (`memIntr_bad4`). `walk_step4_lib_exact` below is its
`.single` / `⟨x, .refl x, hS, ·⟩`. -/
theorem walk_step4_lib_exact1 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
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
    exact .inl (walk_lib_ok4E1 q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI
      hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc (hLG x rfl) hCG hcode n hli hok hsite
      hmal hshape hXs)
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

/-- **`walk_step4_lib_exact1` on `MidBlockF4Os`**: the same
dispatch, with the block relation's OS state unstarted (`s.os.started = false`) in and out. The ok
alternative is `walk_lib_ok4E1_at`'s pinned post-state, and the OS fact carries across the call by
`RelF4WalkPin.os_of_instRun` (condition C2), as in `WalkLibF4At.walk_step4_lib_at`. -/
theorem walk_step4_lib_exact1_os (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x := by
  letI : Who := Who.main
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩, hos⟩ := hM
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
    obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4E1_at q ws m F genv o hC hD hL hH hS hG hGLog
      hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc
      (hLG x rfl) hCG hcode n hli hok hsite hmal hshape hXs
    -- the OS state stays unstarted across the call (`RelF4WalkPin.os_of_instRun` at the callee
    -- `declFix m (ub "")`: a declaration runs `Module.call`, which keeps it, condition C2), as in
    -- `WalkLibF4At.walk_step4_lib_at`
    have hm := noOsCalls_of_setting hC hD hL.1
    have hcall : ∀ ct, Fixes StG.os (GlueF4.declFix m (fun _ => ub "") ct) := by
      intro ct; unfold GlueF4.declFix; split
      · exact Module.call_keepsOs {} m hm _
      · exact keepsOs_ub _
    have hos' : s'.os.started = false :=
      RelF4WalkPin.os_of_instRun hm hH.1 hb (by rw [hins]; simp) _ hcall
        (hok.2.2.2.2.2.2.2.2.2.2 _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o _) .unreachable []) hos
    exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6, _, _, _, _, ρ', s', h7, hos'⟩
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

/-- **`walk_step4_lib'` at `InvX`**: a library call keeps `InvX`, or is UB on both sides, or is
excused, with no site premise: `malloc`/`free`/`llvm.mem*` carry their memory fact in the site
predicate (`mallocCall_sim4E`, `freeCall_sim4E`, `memIntr_sim4E`). For `malloc`, `p ≠ null` comes from
`hLO` (a `LibOk` oracle: the site's succeed bit is `true`, so `Mem.malloc` answers a fresh block),
not from a premise (module docstring). -/
theorem walk_step4_lib_exact (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv := by
  rcases walk_step4_lib_exact1 q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO with
    ⟨μ₁, x₁, h1, h2, h3⟩ | h | h
  · exact .inl ⟨μ₁, x₁, h1, GlueF4.VSteps4.single h2, h3⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨x, .refl x, hS, h⟩)

end Equiv.Whole.RelF4
