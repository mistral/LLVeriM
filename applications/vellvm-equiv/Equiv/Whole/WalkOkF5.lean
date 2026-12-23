import Equiv.Whole.RootsF5Step
import Equiv.Whole.RelF5Det
import Equiv.Whole.RelF5
import Equiv.Sim.OpdF5
import Equiv.Sim.InstrF5MemExamples
import Equiv.Whole.WalkLeafF5
import Equiv.Whole.WalkCallF5

/-!
# The ok branch of a non-call F5 step

`RelF4Walk.walk_ok4` at `f5frD?`/`bodyL5?`/`sigL5?`/`instrOkD5`, for
`WalkInstrF5.walk_step5_instr_gen`'s ok case. After one non-call code step
(`CodeOk4A`, `InstrF5.CodeSim5A`'s ok alternative's `.1`), `MidBlockF5`/`InvF4` hold at
`pre ++ [i]`, one `S5` step later (`RelF5.S5.of_noncall`).

Changes from F4:
* `hD`/`hL`/`hF` at F5; `hsv`'s stored value at `OpdF5.atomVal5` (it can be a float literal);
  the addresses (`hld`'s and `hsv`'s) stay at `LocalsLive4.atomVal4`, as in
  `WalkLeafF5.localsInLogG_leaf5`.
* The conclusion keeps `hok`'s `μ'` (F4 has `∃ μ'`), has one `S5` step (not `VSteps4`), and gives
  `MidBlockF5` at every counter predicate `Tr` that holds at `tick s' .int`, `s'` being `hok`'s
  post-step state (as `WalkLibOkF5.walk_lib_ok5`). The caller takes
  `Tr := OracleFrom (S5 q F) RqF5 o x'` with `CodeSim5A`'s count.
* `rootsF4_step4` → `RootsF5Step.rootsF5_step5`; `localsInLogG_leaf4` → its F5 twin;
  `noFrag4_ok4`/`calleeKeep4_ok4` → `noFrag_ok5`/`calleeKeep_ok5`, the same
  proofs without the `InstRel`/`instrOkD4` premises (which they never read).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Equiv.Whole.RelF4 Equiv.Whole.GlueF1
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

set_option autoImplicit false

namespace Equiv.Whole.WalkOkF5

open Equiv.Whole.RelF5 (S5 MidBlockF5 MidBlockF5Os)

/-- **`InvF4`'s `NoFrag4` conjunct across one non-call step** (`RelF4Walk.noFrag4_ok4` without its
unread `InstRel`/`instrOkD4`/`hnc`/`hxa` premises, so it applies at F5). -/
theorem noFrag_ok5 {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s s0 : St} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hN : NoFrag4 μ (s0.setMem s.mem) ex l)
    (hA : ∀ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr), m.globals[g]? = some gl →
      s.addrs.globals[g]? = some pl → s0.addrs.globals[g]? = some pl)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    NoFrag4 μ' (s0.setMem s'.mem) ex l' := by
  obtain ⟨hle, -, hMF', -, -, -, -, -, -, -, -, hB, hfresh, hleaf⟩ := hok
  refine Equiv.Sim.NoFrag4Code.noFrag4_step hN hle rfl hB (fun b k hk hks => hMF'.nofrag b k hk hks)
    hfresh ?_
  intro y v hy hey addr aid hp
  rcases hleaf y v hy hey addr aid hp with h | ⟨g, gl, pl, base, hg, hpl, hb⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨g, pl, base, hA g gl pl hg hpl, hb⟩)
  · exact .inr (.inr h)

/-- **`InvF4`'s `CalleeKeep4` conjunct across one non-call step** (`RelF4Walk.calleeKeep4_ok4`
without its unread `InstRel`/`instrOkD4`/`hnc` premises). -/
theorem calleeKeep_ok5 {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s s0 : St} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hK : GlueF4.CalleeKeep4 s0 (s0.setMem s.mem))
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    GlueF4.CalleeKeep4 s0 (s0.setMem s'.mem) := by
  obtain ⟨-, -, -, -, -, -, hK', -, -, -, -, hB, -, -⟩ := hok
  refine ⟨fun b o q j as h => hK.1 b o q j as (hB b o q j as h), rfl, ?_⟩
  intro b k hk hg hl hh
  obtain ⟨k', hk', hkk, hl', hh'⟩ := hK.2.2 b k hk hg hl hh
  exact ⟨k', hK'.2.1 b k' hk', hkk, hl', hh'⟩

/-- **The ok branch of `walk_step5_instr_gen`** (module docstring). The premises are
`RelF4Walk.walk_ok4`'s, word for word, except `hD`/`hL`/`hF` (F5) and `hsv`'s stored value (`atomVal5`). -/
theorem walk_ok5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false) (hli : GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD5 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem) (hos : s.os.started = false)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    ∃ x', μ.Le μ' ∧ S5 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      ∀ Tr : Nat → Prop, Tr (FVM.HasTicks.tick s' .int) →
        MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
          (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') := by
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
    simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
    exact Equiv.Corr.count_none_of_allocaAnnD hF.2
  have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      anns.all Equiv.Corr.allocaAnnD = true := by
    intro y t anns h
    simp only [i, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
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
  -- F5's run machine: a non-call head is one `S5` step (`S5.of_noncall`)
  have hVS : S5 q F x (RelF3.nextPos x c st' log') :=
    Equiv.Whole.RelF5.S5.of_noncall
      (Equiv.Whole.RunHypF3.VStep.instr x.top i c x.callers x.st st' x.log log' hcode hi hrun hlog)
      hNI (fun i' c' h => by rw [hcode] at h; cases h; exact hi)
      (by simp only [RelF3.nextPos, st', hst]; rfl)
  refine ⟨RelF3.nextPos x c st' log', hle, hVS, rfl,
    RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog, rfl,
    hSeg cv hS, ?_⟩
  intro Tr hT
  -- the OS state stays unstarted across the step (`WalkCallF5.os_of_stepRun`, condition C2)
  have hos' : s'.os.started = false :=
    Equiv.Whole.WalkCallF5.os_of_stepRun (Equiv.Whole.WalkCallF5.noOsCalls_of_setting5 hC hD hL.1)
      hH.1 hb (by rw [hins]; simp) _ (fun _ => keepsOs_ub _) (hrunL' (fun _ => ub "") .unreachable []) hos
  refine ⟨lb, b, isp ++ [iL], isr, ρ', s', ⟨vb, sc0, pre ++ [i], c, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
    ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
      hMF'.padG⟩, hGL', by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_,
    by simpa [RelF3.nextPos, st', i] using
      RootsF5Step.rootsF5_step5 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI hnc' hRt hok0,
    actsF4_step hAc hLF.2.2.1 hK.2.1, ?_, ?_, hT⟩, hos'⟩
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
  · refine ⟨⟨hLL'', hSL', hHL', ?_, hMF'.padG, hAI'⟩, (RelF3.keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).1,
      (RelF3.keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).2,
      -- `InvF4`'s `NoFrag4` conjunct after the step: `noFrag4_ok4`
      by simpa [RelF3.nextPos, st', hst] using (noFrag_ok5
        (by simpa [hst] using hNF0)
        (addrs_glob_of_inv hC hG hGL) hok0),
      -- `InvF4`'s `CalleeKeep4` conjunct after the step: `calleeKeep4_ok4`
      calleeKeep_ok5 hCK0 hok0,
      -- `InvF4`'s `BlockSane4` conjunct after the step: `blockSane4_ok4`
      blockSane4_ok4 hMF.inv.rel.mapped hBK0 hok0.1 hok0.2.2.2.2.1 hok0.2.2.2.2.2.2.1.2.1⟩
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
    obtain ⟨hleaf, hbyte⟩ := Equiv.Whole.WalkLeafF5.localsInLogG_leaf5 (q := q) F x i c st' log' (Equiv.Corr.argvOf d)
      hF hnc' hrun hlog hMFx hLG.1 hLG.2 (Equiv.Whole.InF5Facts.argvFree_walk5 hD hH hvb hcodeV) hld hsv hgp
    exact localsInLogG_step4 x c st' log' (by rw [hst]; first | rfl | simp [st', withLocals, globals]) hext
      (localsInLogG_fresh F x i st' log' hrun hlog hMFx) hleaf hbyte hLG.1 hLG.2
  · -- `ConstGlobals`: kinds are kept, and a newly mapped block is an `alloca`'s (stack)
    refine GlueF4.constGlobals_step hCG hle hMF.inv.rel.mapped hK.2.1 ?_
    intro aid b' r hn hb'
    obtain ⟨-, -, -, -, k, -, -, hk, hks, -⟩ := hnew aid b' r hn hb'
    exact ⟨k, hk, by rw [hks]; decide⟩

namespace Examples

/-! Rule 6. The premises that differ from F4's are `hD`, `hL`, `hF` and `hsv`'s value form; the others are `walk_ok4`'s, whose instances are `RelF4Walk`'s. The conclusion's `Tr`
clause is not vacuous: `MidBlockF5` at `Tr := fun _ => False` is impossible (as in
`WalkLibOkF5`). -/

/-- **Instance (`hD`)**: `fadd_double.ll` is in F5 at `fr := false`. -/
example : Equiv.Corr.f5frD? false Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleV = true :=
  Equiv.Corr.FragmentF5Examples.inF5D_fadd_double

/-- **Instance (`hL`)**: its LLVM2Lean module is in F5 at `fr := false`. -/
example : Equiv.Corr.bodyL5? false Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleM = true ∧
    Equiv.Corr.sigL5? Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleM = true :=
  Equiv.Corr.FragmentF5Examples.inF5L_fadd_double

/-- **Mutation (F4)**: the same program is outside `InF4D`, so `walk_ok4`'s `hD` fails on it. -/
example : ¬ Equiv.Corr.InF4D Equiv.Whole.ExamplesRunF5F6.F5_fadd_doubleV :=
  Equiv.Corr.FragmentF5Examples.not_inF4D_fadd_double

/-- **Instance (`hF`)**: `store double 2.0, ptr null, align 8` passes `instrOkD5 false`. -/
example : Equiv.Corr.instrOkD5 false [] [] [] false
    (.IVoid 0, .INSTR_Store (Equiv.Sim.InstrF5MemExamples.dblT, .EXP_Float Equiv.Sim.InstrF5MemExamples.two)
      (Equiv.Sim.InstrF5MemExamples.ptrT, .EXP_Null) [Equiv.Sim.InstrF5MemExamples.al8]) = true := by
  decide +kernel

/-- **Mutation (`hF` at F4)**: `instrOkD4 false` rejects the same store. -/
example : Equiv.Corr.instrOkD4 false [] [] [] false
    (.IVoid 0, .INSTR_Store (Equiv.Sim.InstrF5MemExamples.dblT, .EXP_Float Equiv.Sim.InstrF5MemExamples.two)
      (Equiv.Sim.InstrF5MemExamples.ptrT, .EXP_Null) [Equiv.Sim.InstrF5MemExamples.al8]) = false := by
  decide +kernel

/-- **Instance (`hsv`'s value form)**: the stored literal `2.0` has an `atomVal5` value ... -/
example : Equiv.Sim.OpdF5.atomVal5 Maps.empty Maps.empty (some Equiv.Sim.InstrF5MemExamples.dblT)
    (.EXP_Float Equiv.Sim.InstrF5MemExamples.two) ≠ none := by
  rw [Equiv.Sim.InstrF5MemExamples.atomVal5_two]; simp

/-- **Mutation (`hsv` at F4's `atomVal4`)**: ... and none at F4's `atomVal4`, so `walk_ok4`'s `hsv`
is false on this store. -/
example : Equiv.Sim.LocalsLive4.atomVal4 Maps.empty Maps.empty (some Equiv.Sim.InstrF5MemExamples.dblT)
    (.EXP_Float Equiv.Sim.InstrF5MemExamples.two) = none :=
  Equiv.Sim.InstrF5MemExamples.atomVal3_two

/-- **Mutation (`Tr`)**: `MidBlockF5` at `Tr := fun _ => False` is impossible. -/
example {q μ F m o genv w d dead cv cl inv x?}
    (h : MidBlockF5 q μ F m o genv w d dead cv cl (fun _ => False) inv x?) : False :=
  Equiv.Whole.RelF5.MidBlockF5.not_false h

end Examples

end Equiv.Whole.WalkOkF5
