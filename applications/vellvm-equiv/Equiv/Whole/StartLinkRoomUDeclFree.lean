import Equiv.Whole.StartLinkRoomUDecl
import Equiv.Whole.ArgvStrChainPinDeclFreePin
import Equiv.Whole.RelF4WalkLibPin

/-!
# Case 6: the `free` decl-resume arm

`declResumeArm4_free : DeclResumeArm4 (· = .free)` (`StartLinkRoomUDecl`), consumed by
`StartLinkRoomUCase6Close.chainStep6_4_of_heap`. Model: `ArgvStrChainPinDeclFree.declResumeArm_free_of`
with `ArgvStrChainPinDeclFreePin.freeRunPin`.

The split:
* `FreeTie4` (`ArgvStrEq.declCallTie_heap` at `free`, `w := .unit`): in
  `DeclResumeArm4`'s setting, when the premise run of `Module.call {} m c` at `s0` returns `.ret .unit`
  at `s'` with no event, the caller's head `.call c'` steps its block to the continuation at `.unit`
  and `s'`.
* `declResumeArm4_free_of (hT : FreeTie4)`: the run is `FreeRun.freeCall_unit` (event-free,
  `.ret .unit`); the caller's `MidF4RL` is walked across the head by the `free` case of
  `RelF4WalkLibPin.walk_step4_lib_pin` (no `CurL`/`LibCallOkAt`: those serve `malloc` only) and
  `walk_lib_ok4_at`, and `CodeOk4`'s block equation is tied to `FreeTie4`'s.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt SegAt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The block-step tie of a `free` declaration call, F4** (F6 `ArgvStrEq.declCallTie_heap` at
`free`, `w := .unit`). In `DeclResumeArm4`'s setting at the chain's oracle `o'`, for a declaration
`dc` whose built-in is `free`: if the premise run of `Module.call {} m c` at `s0` returns `.ret .unit`
at `s'` with no event, the caller's head `.call c'` steps its block to the continuation at `.unit`
and `s'`. -/
def FreeTie4 : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o o' : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file → LibOk m file o' →
    ∀ (ws : List FnWit) (F : FTab) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St),
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      c.code = .decl d → m.decls[d]? = some dc → dc.builtin? = some .free →
      cl.f = fc.fn → isp.length = fc.pc →
      Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret [] (.ok (.ret .unit), s') →
      ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run o' s0 =
        (haveI : Who := Who.main; blockStep (k .unit)).run o' s'

section Arm
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open Equiv.Whole.RelF4
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RelF4WalkLibPin

/-- **The `free` arm, from the block-step tie** (`FreeTie4`; F6 `ArgvStrEq.declResumeArm_free_of`).
The run is event-free and returns `.ret .unit` (`FreeRun.freeCall_unit`). The caller's head is the
related call of `free` (`InstRel.call`, `CalleeRel.external`), so the `free` case of
`RelF4WalkLibPin.walk_step4_lib_pin` (`FreePoison.freeCall_poison4X` / `freeRoot_walk4` +
`NoFrag4Sites.freeCall_sim4X`; `BadFree` and the excused branch refuted by `RunHypF4` at the reached
`x`) gives `CodeSim4X`. Its ok branch's block equation is tied to `FreeTie4`'s (state `s'`,
registers `fc.env.push .unit`), and `walk_lib_ok4_at` gives the resumed `MidBlockF4At`. The UB
branch contradicts the tie's ok run. -/
theorem declResumeArm4_free_of (hT : FreeTie4) : DeclResumeArm4 fun b => b = .free := by
  intro p m lm file f args o o' hHy hA hLo ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hC hc hdc
    hB hfn hlen hhead hcal hbc hMid hrun
  obtain ⟨b0, hb0, rfl⟩ := hB
  letI : Who := Who.main
  have hD0 : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hHy.inF4
  have hL0 : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP hD0 hHy.inF4 hHy.sp hHy.corr
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := hD0
  have hL : Equiv.Corr.bodyL4? false m = true ∧ Equiv.Corr.sigL4a? m = true :=
    ⟨hL0.1, Equiv.Corr.sigL4a?_of_sigL4? hL0.2⟩
  obtain ⟨hdcOk, -, hdeclF⟩ := heapDecl_walk4_a (Equiv.Corr.lower p) ws m hC hD hL
  -- the run: no event, `.ret .unit`
  obtain ⟨rfl, rfl⟩ : l = [] ∧ r = .ret .unit := by
    obtain ⟨code, vs, tys, site⟩ := c
    simp only at hc
    subst hc
    exact Equiv.Whole.ArgvStrEq.FreeRun.freeCall_unit m hdc hb0 (hdeclF d dc hdc hb0).2.2 vs tys site
      hrun
  -- the tie's block equation at the head, continued by the rest of the block
  have hK : ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t fc.env ([.call c'] ++ rest))).run
          o' s0 =
        (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push .unit) rest)).run
          o' s' := by
    intro t rest
    exact hT p m lm file f args o o' hHy hA hLo ws F genv μ x d dc c c' fc cv cl isp s0 s' hC hc hdc hb0
      hfn hlen hhead hcal hbc hMid hrun
      (fun v => instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push v) rest)
  obtain ⟨hS, dd, ww, hH, hG, hGLog, hLib, ⟨b, isr, hMB⟩, hos0, hR⟩ := hMid
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE, hrunV, hFV, hFL, hMF,
    hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hMB
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL' : b.insts[fc.pc]? = some (.call c') := by
    simpa [Equiv.Whole.ArgvStrEq.headInst, hf, hb] using hhead
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c0 := hcx
  have hname : dc.name = "free" := Equiv.Sim.HeapDeclF4.name_free hb0
  have hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") := by
    cases hI with
    | op h => cases h
    | call hCl =>
      obtain ⟨s0', hf0, -, hCe, -⟩ := hCl
      rw [hcal] at hCe
      cases hCe with
      | external hd' hnm =>
        rw [hdc] at hd'
        cases hd'
        rw [hname] at hnm
        subst hnm
        subst hf0
        simp [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
          Equiv.Sim.FreeSim4.lookup_free]
  have hfm : string.ofString "free" ≠ string.ofString "malloc" := by decide +kernel
  -- the side facts of the `free` site, as in `walk_step4_lib_pin`
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s0.mem (Equiv.Corr.argvOf dd) (locals st) fc.env := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hw : LLVM2Lean.IR.Inst.wf m
      (cl.fn.inCtx fc.blk ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (.call c') = .ok () :=
    WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hfr : s0.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) dd, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcall : ∃ dt fv args anns obs, ins = INSTR_Call (dt, fv) args anns obs := by
    cases ins with
    | INSTR_Call fv args anns obs => obtain ⟨dt, f⟩ := fv; exact ⟨dt, f, args, anns, obs, rfl⟩
    | _ => simp [GlueF4.libIntr?] at hli
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; obtain ⟨_, _, _, _, _, h'⟩ := hcall; rw [h'] at h; cases h
  have hIm := instRel_mask hnmD hcnt hI
  have hpad := padOf_padF4 hPd
  have hplain : Equiv.Ops.HeapSite.PlainActs s0.acts := hAc.1
  obtain ⟨-, hrepF, hthr⟩ := Equiv.Sim.HeapEnvF4.heapEnv_of_corr hC hD
  obtain ⟨-, hokF⟩ := heapCallOk_walk4 (Equiv.Corr.lower p) dd hD hdm hbm him
  have hshape : string.ofString "free" = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 := fun h => absurd h hfm
  -- a `free` of a non-null pointer that is no live heap block's start: excused, refuted by `RunHypF4`
  have hbf : ¬ GlueF4.BadFree F x := fun h =>
    GlueF4.runHypF4_not_excused hHy.run hR (GlueF4.badFreeV_excused (cv := cv) ⟨x, .refl x, hS, h⟩)
  have hsim : Equiv.Sim.CodeSim4.CodeSim4X
      (fun μ' l' s' => Equiv.Sim.CodeSim4.SiteFrag μ s0 (Equiv.Corr.argvOf dd) (locals st) μ' l' s' ∧
        ((string.ofString "free" = string.ofString "malloc" →
            Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
          (string.ofString "free" ≠ string.ofString "malloc" → μ' = μ)))
      {} m cl.f cl.fn fc.blk o' genv μ
      (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) dd) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx fc.blk ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      (Equiv.Corr.argvOf dd) (locals st) fc.env st.1 s0 [((id, ins), md)] [.call c'] := by
    have hNsc : ((sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id).Nodup :=
      hN0.sublist (by rw [List.filterMap_append (l := sc0 ++ _)]; exact List.sublist_append_left _ _)
    have hE' : EnvRel μ.ι (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) dd) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx fc.blk ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals x.st) fc.env := by
      rw [hst]; exact hE
    have hMi : Equiv.Ops.MemInv μ x.st.1 s0.mem := by rw [hst]; exact hMF.inv
    by_cases hp : ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧
        Maps.lookup y (locals st) = some (DVALUE_Base DVALUE_Poison)
    · exact Equiv.Sim.FreePoison.freeCall_poison4X {} cl.f cl.fn fc.blk o' genv hE hIm hli hw hdcOk
        (hokF hli) hdeclF hp
    obtain ⟨y, hy, hr⟩ := freeRoot_walk4 (F := F) hD hdm hbm him hli (hokF hli) hcode hNsc hE'
      hIm hw hL4.2 hMi (by rw [hst]; exact hRt) hbf
      (fun y hy h => hp ⟨y, hy, by rw [← hst]; exact h⟩)
    rw [hst] at hr
    exact (Equiv.Sim.NoFrag4Sites.freeCall_sim4X {} cl.f cl.fn fc.blk o' genv (gsF4 m) hE hIm hli hw
      hL4 hMF hfr hpad hplain hdcOk hrepF hthr (hokF hli) hdeclF ⟨y, hy, hr⟩).mono
      (fun _ _ _ h => ⟨h.1, fun e => absurd e hfm, fun _ => h.2⟩)
  rcases hsim with ⟨μ', l', ρ', σ', s'', hok, hsite, hmal⟩ | ⟨msg, why, s'', -, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen1, hok1, hex1, hex⟩
  · have hblk := hok.2.2.2.2.2.2.2.2.2.2 (Module.call {} m)
      (Equiv.Sim.CodeSim4.declCallOk_self m o')
    have hE2 : ∀ (t : Term),
        (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push .unit) [])).run
            o' s' =
          (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t ρ' [])).run o' s'' := by
      intro t
      rw [← hK t [], hblk t []]
    have hss : s'' = s' := by
      have e0 := hE2 (.br ⟨fc.blk, []⟩)
      rw [Equiv.Whole.ArgvStrEq.instsB_br_nil hb, Equiv.Whole.ArgvStrEq.instsB_br_nil hb] at e0
      injection e0 with _ e1
      injection e1 with _ e2
      exact e2.symm
    subst hss
    have hρ : ρ' = fc.env.push .unit := by
      apply Array.ext_getElem?; intro k
      cases h1 : ρ'[k]? with
      | some v =>
        exact (env_read_of_instsB_nil _ hb (fun tm => hE2 tm) h1).symm
      | none =>
        cases h2 : (fc.env.push .unit)[k]? with
        | none => rfl
        | some v =>
          rw [env_read_of_instsB_nil _ hb (fun tm => (hE2 tm).symm) h2] at h1
          cases h1
    subst hρ
    obtain ⟨x', hμ, hVS, hcal', hlog, -, hS', hM'⟩ := Equiv.Whole.RelF4WalkLibPin.walk_lib_ok4_at
      (Equiv.Corr.lower p) ws m F genv o' hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI
      hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc (hLG x rfl) hCG hcode _ hli hok
      hsite hmal hshape
    exact ⟨.unit, μ', x', cv, cl, rfl,
      Equiv.Sim.CallF3.plainVS_of_plainV Equiv.Sim.InstrF2.plainV_unit, hμ, hVS, hcal', hlog,
      rfl, rfl, rfl, rfl, hS', dd, ww, hH, globalsInv_mono hμ hG, GlueF4.globalsLogInv_mono hμ hGLog,
      hLib, ⟨b, isr', hM'⟩,
      os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) c) hrun hos0,
      hR.steps hVS⟩
  · exfalso
    have e0 := hLub (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m o') (.br ⟨fc.blk, []⟩) []
    rw [hK, Equiv.Whole.ArgvStrEq.instsB_br_nil hb] at e0
    cases e0
  · exfalso
    apply GlueF4.runHypF4_not_excused hHy.run hR (cv := cv)
    have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex1 rfl
    obtain ⟨dt, fv, args, anns, obs, rfl⟩ := hcall
    rw [← hst] at hex
    have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
    rcases excusedI4_call hex with h | h
    · exact mallocBound_excused4 hS hcode h
    · rw [← hst] at hMF
      have hgx : globals x.st = genv := by rw [hst]; exact hFV.2.1
      exact excused_memIntr4 hC hS hcode hMF hinv hGL hgx hGLog
        (opdsInLogG_memIntr (mcfg_ctx F) (globPtrs_of_inv hG x hgx) hgx (hLG x rfl).1
          hxa (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV)
          h)
        (fun aid b r k hb hk hc => by
          obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
          exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) h

end Arm

end Equiv.Whole.StartLinkRoomUDecl
