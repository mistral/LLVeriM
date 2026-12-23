import Equiv.Whole.WalkLibLocalsF5
import Equiv.Whole.WalkCallF5

/-!
# The ok alternative of a library call at F5 (statements)

`WalkLibF4.walk_lib_ok4` over F5's machine: from `CodeOk4` at a call of `malloc`, `free` or an
`llvm.mem*` intrinsic (`GlueF4.libIntr?`), at `f5frD?`/`bodyL5?`/`sigL5?`, the run machine takes one
`RelF5.S5` step (its `LibCallStep` alternative: the head is a library call, so not `NoLibHead`) and
the block invariant `MidBlockF5` holds at the next instruction. LLVM2Lean's post-call state `s'` is
`hok`'s, a named variable, not an existential: `MidBlockF5`'s counter clause is any `Tr` that holds
at `tick s' .int`. The consumer (`WalkLibF5.walk_step5_lib'`) picks `x'` first and then
`Tr := OracleFrom (S5 q F) Rq o x'`; the count `tick s' .int = tick s .int + (libReq n).length` is
proved by the site lemmas for `malloc`, `free`, and `llvm.mem*`.

The proof is `walk_lib_ok4`'s, with F4's three `f4frD?` uses replaced by F5 twins:

* `rootsF5_lib5` (here): `rootsF4_lib4` at `f5frD?` (`rootsF4_lib4` does not use `hD`).
* `WalkLibLocalsF5.localsInLogG_lib5`: `localsInLogG_lib4` at `f5frD?`, over
  `LibIntrInvF5.libIntr_run_inv5`, whose arguments are `callOkD5`'s `tatomD5`.
* `InF5Facts.argvFree_walk5`: `WalkSideF4.argvFree_walk4` at `f5frD?`.

The step is `S5.of_lib` on `GlueF4.LibCallStep.intr` (`lib_pos4`'s), and `MidBlockF5` is
`MidBlockF4`'s 23 conjuncts with `Tr (tick s' .int)`. There is no bridge
`InF5D → InF4D` (`atomD5` admits floating-point literals at any type, which `callOkD4` rejects:
`InF5Facts.Examples.not_callOkD4_dblMem`).

**Status:** this file's proofs are complete and use the two helper files' statements
(`LibIntrInvF5`, `WalkLibLocalsF5`). Rule 6 is in section `Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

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
open Equiv.Whole.RelF4
open Equiv.Whole.RelF5 (S5 MidBlockF5 MidBlockF5Os)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLibOkF5

/-- **A library call keeps `RootsF4`, F5** (`WalkLibF4.rootsF4_lib4` at `f5frD?`; the proof is
F4's, which does not read `hD`). -/
theorem rootsF5_lib5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    {μ : MemMap} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (n : string) (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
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
    RootsF4 μ' d (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) l' ρ' s' := by
  haveI : Who := Who.main
  obtain ⟨hle, hE', hMF', -, hnew, -, hK, -, hLF, -, hrunL⟩ := hok
  rw [RootsF4Walk.codeSlots_snoc]
  have hlen := hE'.1
  simp only [List.length_append, maskSc_length, Equiv.Corr.codeSlots, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil] at hlen
  refine RootsF4Walk.rootsF4_push hRt (by simpa [Equiv.Corr.codeSlots] using hlen)
    (@RootsF4Walk.env_prefix_of_instsB_eq Who.main {} m cl.f cl.fn lb b ρ ρ' iL o s s' _ hb
      (fun t rest => hrunL _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o (fun _ => pure default)) t rest))
    (Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV)
    (fun y hy => hK.1 y (by simpa [Equiv.Corr.codeSlots] using fun h => hy h.symm))
    (fun v q h => RootsF4Walk.rootVal_keep hle hK.2.1 hLF.2.2.1 h) ?_
  intro x hx hroot
  have hid : id = .IId x := by cases id <;> simp_all [Equiv.Corr.slotOf]
  subst hid
  have hm : ((IId x, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
  by_cases hn : n = string.ofString "malloc"
  · obtain ⟨y, dt, sz, nn, anns, pa, hy, rfl, -⟩ := hshape hn
    cases hy
    have hN := hmal.1 hn x dt (string.ofString "malloc") (DTYPE_Base (DTYPE_I sz)) nn anns pa rfl rfl
    have hE2 : Equiv.Sim.Instr.EnvRel μ'.ι
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++ [some x])
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray ++ ([iL].map Inst.resultTy).toArray) l' ρ' := by
      simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf] using hE'
    intro v q hv hq
    refine rootVal_mallocNew hE2 hMF' hN ?_ hAc.2 hLF.2.2.1 v q hv (by simpa using hq)
    intro aid b' base h0 h1
    rcases hnew aid b' base h0 h1 with ⟨x', dt', anns', md', k, hmem, -⟩ | ⟨hb', -⟩
    · simp at hmem
    · exact hb'
  · rcases RootsF4Walk.root_shape hH.2.2.2.1 (Equiv.Whole.Scope.vblockOf_mem hvb).1 hm hroot with
      ⟨dt, f, args, anns, obs, rfl, rfl⟩ | ⟨fm, c, t1, a, t2, b, rfl⟩
    · apply absurd _ hn
      simp only [GlueF4.libIntr?, Equiv.FragX.nm, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
        Equiv.Sim.MallocSim4.lookup_malloc, Option.some.injEq] at hli
      exact hli.symm
    · simp [GlueF4.libIntr?] at hli


/-- **The ok alternative of a library call, F5** (`WalkLibF4.walk_lib_ok4` at `f5frD?`,
`bodyL5?`/`sigL5?`; module docstring). The premises are F4's, word for word, except `hD`/`hL`. The
conclusion has one `S5` step (not `VSteps4`), keeps `hok`'s `μ'` (F4 has `∃ μ'`), and gives
`MidBlockF5` at every counter predicate `Tr` that holds at `tick s' .int`, `s'` being `hok`'s
post-call state. -/
theorem walk_lib_ok5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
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
    (hCG : GlueF4.ConstGlobals μ q genv s.mem) (hos : s.os.started = false)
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
    ∃ x', μ.Le μ' ∧ S5 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      ∀ Tr : Nat → Prop, Tr (FVM.HasTicks.tick s' .int) →
        MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
          (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') := by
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
  -- F5's run machine: the library call as one `LibCallStep.intr` at a library head
  have hVS : S5 q F x (RelF3.nextPos x c st' log') := by
    have hNL : ¬ GlueF4.NoLibHead q x := fun h => by
      have := (h _ _ hcode).1
      rw [hli] at this
      cases this
    have hg : st'.2.2 = x.st.2.2 := by simp only [st', hst]; rfl
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    exact Equiv.Whole.RelF5.S5.of_lib
      (GlueF4.LibCallStep.intr xtop i c xcs xst st' xlog log' n hcode hli hrun hlog) hNL hg
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := hsite.2.1
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Sim.LocalsLive4.GlobalsLive4.mono hGL hle (Equiv.Sim.CodeSim4.RecKeep4.metaKeep4 hK.2.1)
      (congrArg (·.globals) hAs')
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hInv hAd; rwa [hst] at this
  refine ⟨RelF3.nextPos x c st' log', hle, hVS, rfl, hext, rfl, hSeg cv hS, ?_⟩
  intro Tr hT
  -- the OS state stays unstarted across the call (`WalkCallF5.os_of_stepRun` at the callee
  -- `declFix m (ub "")`: a declaration runs `Module.call`, which keeps it, condition C2)
  have hm := Equiv.Whole.WalkCallF5.noOsCalls_of_setting5 hC hD hL.1
  have hcall : ∀ ct, Fixes StG.os (GlueF4.declFix m (fun _ => ub "") ct) := by
    intro ct; unfold GlueF4.declFix; split
    · exact Module.call_keepsOs {} m hm _
    · exact keepsOs_ub _
  have hos' : s'.os.started = false :=
    Equiv.Whole.WalkCallF5.os_of_stepRun hm hH.1 hb (by rw [hins]; simp) _ hcall
      (hrunL' _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o _) .unreachable []) hos
  refine ⟨lb, b, isp ++ [iL], isr, ρ', s', ⟨vb, sc0, pre ++ [i], c, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
    ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
      hMF'.padG⟩, hGL', by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_, ?_,
      actsF4_recKeep4 hAc hLF.2.2.1 hK.2.1, ?_, ?_, hT⟩, hos'⟩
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
      rootsF5_lib5 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI n hli hRt hAc hok0 hsite hmal hshape
  · intro y hy; cases hy
    obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
    exact WalkLibLocalsF5.localsInLogG_lib5 F x i c st' log' n hli hrun hlog hLG.1 hLG.2
      (Equiv.Whole.InF5Facts.argvFree_walk5 hD hH hvb hcodeV) hD ⟨d, vb, hdm, hbm, him⟩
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

/-! ## Rule 6

Instance: `data/f5-corr/malloc_double.ll` (`mallocDblV`/`mallocDblM`, Vellvm's `-i` result 2):
`@main` calls `malloc`, `llvm.memset` and `free` around a `store double 2.5`. It is in `InF5D` and
in `InF5L`, so `walk_lib_ok5`'s `hD`/`hL` hold at it (`fr := false`), and its three library calls
are `libIntr?` heads (`malloc`, `llvm.memset.p0.i64`, `free`). It is not in `InF4D` (the `double`
store), so `walk_lib_ok4` does not apply to it. Mutations: `not_inF4D_mallocDbl` (the F4 lemma's
`hD` fails on it), the `fptosi` head is not a `libIntr?` head (`walk_lib_ok5`'s `hli` fails), and
`MidBlockF5.not_false` (the conclusion at `Tr := fun _ => False` is impossible, so the `Tr` clause
is not vacuous). -/

namespace Examples

def mallocDblV : Equiv.Corr.VProg := vellvm_prog% "data/f5-corr/malloc_double.ll.v.ast"
def mallocDblM : LLVM2Lean.IR.Module := ll_file% "data/f5-corr/malloc_double.ll"

/-- **Instance**: `hD` at `fr := false`. -/
theorem inF5D_mallocDbl : Equiv.Corr.InF5D mallocDblV := by decide +kernel

/-- **Instance**: `hL` at `fr := false`. -/
theorem inF5L_mallocDbl : Equiv.Corr.InF5L mallocDblM := by decide +kernel

/-- **Mutation (F4)**: the program is outside `InF4D`, so `walk_lib_ok4`'s `hD` fails on it. -/
theorem not_inF4D_mallocDbl : ¬ Equiv.Corr.InF4D mallocDblV := by decide +kernel

/-- `@main` (the only definition). -/
def mallocDblMain : VDef := mallocDblV.m_definitions[0]'(by decide +kernel)

/-- `@main`'s block. -/
def mallocDblBlk : VBlock := mallocDblMain.df_instrs.blks[0]'(by decide +kernel)

/-- **Instance**: the code's three library heads (`hli`): `malloc` (index 0), `llvm.memset`
(index 1) and `free` (index 4). -/
theorem libIntr_mallocDbl :
    GlueF4.libIntr? (mallocDblBlk.blk_code[0]'(by decide +kernel)) =
      some (string.ofString "malloc") ∧
    GlueF4.libIntr? (mallocDblBlk.blk_code[1]'(by decide +kernel)) =
      some (string.ofString "llvm.memset.p0.i64") ∧
    GlueF4.libIntr? (mallocDblBlk.blk_code[4]'(by decide +kernel)) =
      some (string.ofString "free") := by
  decide +kernel

/-- **Mutation (`hli`)**: the `fptosi` (index 5) is not a library head. -/
theorem not_libIntr_mallocDbl_fptosi :
    GlueF4.libIntr? (mallocDblBlk.blk_code[5]'(by decide +kernel)) = none := by
  decide +kernel

/-- **Mutation (`Tr`)**: `MidBlockF5` at `Tr := fun _ => False` is impossible. -/
example {q μ F m o genv w d dead cv cl inv x?}
    (h : MidBlockF5 q μ F m o genv w d dead cv cl (fun _ => False) inv x?) : False :=
  Equiv.Whole.RelF5.MidBlockF5.not_false h

end Examples

end Equiv.Whole.WalkLibOkF5
