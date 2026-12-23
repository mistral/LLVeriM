import Equiv.Whole.StartLinkRoomUDecl
import Equiv.Whole.ArgvStrChainPinDeclMalloc
import Equiv.Whole.RelF4WalkLibPin
import Equiv.Sim.NoFrag4SitesAt

/-!
# Case 6: the `malloc` arm

`declResumeArm4_malloc : DeclResumeArm4 fun b => b = .malloc` (`StartLinkRoomUDecl`), consumed by
`StartLinkRoomUCase6Close.chainStep6_4_of_heap` with the `free` arm. Split as
`ArgvStrChainPinDeclMalloc`:

* `MallocRunPin4` (L only; `StartLinkRoomUDeclMallocPin.lean`): `ArgvStrEq.MallocRunPin`
  (`ArgvStrChainPinDeclMalloc.lean:62`) at `DeclResumeArm4`'s setting: the chain's oracle `o'`
  (with `LibOk m file o'`) in place of `oracleOf6`, `MidF4RL` in place of `MidF6R`,
  `Hyp`/`ArgcFileOk`/`CorrWith` in place of `ChainSetting`/`ChainCtx`. The premise run of
  `Module.call {} m c` at `s0` has no event and returns `.ret w` (plain at `s'`), and the caller's
  call instruction `c'` steps its block to the continuation at `w` and `s'`.
* `declResumeArm4_malloc_of (hPin : MallocRunPin4)`: `declResumeArm_malloc_of` with
  `walk_step4_lib_pin`'s `malloc` site (`mallocCall_sim4X_at`, at `o'.int ≠ 1` from `LibOk`) and
  `walk_lib_ok4_at` in place of `libStep6_heapW`/`walk_lib_ok6_at`.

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

/-- **A `malloc` declaration call's run, pinned, F4** (L only; F6 `ArgvStrEq.MallocRunPin` at
`DeclResumeArm4`'s setting): at the arm's premises for a built-in `malloc`, the premise run of
`Module.call {} m c` at `s0` has no event and returns `.ret w`, `w` is `PlainVS` at `s'`, and the
caller's call instruction `c'` steps its block to the continuation at `w` and `s'`. -/
def MallocRunPin4 : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o o' : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file → LibOk m file o' →
    ∀ (ws : List FnWit) (F : FTab) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      c.code = .decl d → m.decls[d]? = some dc →
      dc.builtin? = some .malloc → cl.f = fc.fn → isp.length = fc.pc →
      Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret l (.ok r, s') →
      l = [] ∧ ∃ w, r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o') s' w) ∧
        ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run o' s0 =
        (haveI : Who := Who.main; blockStep (k w)).run o' s'


section Arm

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RelF4
open Equiv.Whole.ArgvStrEq (instsB_br_nil name_malloc' headInst)

/-- **The `malloc` arm, from the L-side pin** (F6 `ArgvStrEq.declResumeArm_malloc_of` at F4): the
caller's head is related (`InstRel.call`, `CalleeRel.external` at `dc`, named `malloc`) to Vellvm's
call of the `malloc` intrinsic, so `NoFrag4Sites.mallocCall_sim4X_at` (at `o'.int ≠ 1`, `LibOk`'s
first conjunct; as `walk_step4_lib_pin`'s `malloc` case) gives `CodeSim4X` there. Its ok branch's
block equation (`CodeOk4` at `Module.call {} m`, `declCallOk_self`) is tied to the pin's: registers
`fc.env.push w` (`env_read_of_instsB_nil`), state `s'` (at a `br`); `walk_lib_ok4_at` then gives
`MidBlockF4At` at `isp ++ [.call c']`. The UB branch's block equation contradicts the pin's ok run.
The excused branch is a `malloc` over the budget, refuted by `RunHypF4` at `Reach4`
(`runHypF4_not_excused`), or a memory-intrinsic access, impossible for `malloc`
(`memIntr? "malloc" = none`). -/
theorem declResumeArm4_malloc_of (hPin : MallocRunPin4) : DeclResumeArm4 fun b => b = .malloc := by
  intro p m lm file f args o o' hHy hA hLo ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc hdc
    hB hfn hlen hhead hcal hbc hMid hrun
  obtain ⟨b0, hb0, rfl⟩ := hB
  obtain ⟨-, w, rfl, hPV, hstep⟩ := hPin p m lm file f args o o' hHy hA hLo ws F genv μ x d dc c c' fc
    cv cl isp s0 s' l _ hCW hc hdc hb0 hfn hlen hhead hcal hbc hMid hrun
  letI : Who := Who.main
  let q := Equiv.Corr.lower p
  have hD0 : Equiv.Corr.InF4D q := Equiv.Corr.lower_F4 p hHy.inF4
  have hL0 : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP hD0 hHy.inF4 hHy.sp hHy.corr
  have hD : Equiv.Corr.f4frD? false q = true := hD0
  have hL : Equiv.Corr.bodyL4? false m = true ∧ Equiv.Corr.sigL4a? m = true :=
    ⟨hL0.1, Equiv.Corr.sigL4a?_of_sigL4? hL0.2⟩
  obtain ⟨hS, dd, ww, hH, hG, hGLog, hLib, ⟨b, isr, hMB⟩, hos0, hR⟩ := hMid
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hMB
  have hpos' := hpos
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL' : b.insts[fc.pc]? = some (.call c') := by
    simpa [headInst, hf, hb] using hhead
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c0 := hcx
  have hname : dc.name = "malloc" := name_malloc' hb0
  have hnm : isUCall ((id, ins), md) = false ∧
      GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc") := by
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
        refine ⟨?_, ?_⟩
        · simp [isUCall, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
            Equiv.Sim.MallocSim4.lookup_malloc]
        · simp [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
            Equiv.Sim.MallocSim4.lookup_malloc]
  obtain ⟨hnc, hli⟩ := hnm
  -- side facts (as `walk_step4_lib_pin`)
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : Equiv.Sim.LocalsLive4.LocalsLive4 μ s0.mem (Equiv.Corr.argvOf dd) (locals st) fc.env := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hCW hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q dd) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx fc.blk ++ b.params.toArray ++
      (isp.map Inst.resultTy).toArray) (.call c') = .ok () := WalkSideF3.wf_walk3 hCW hH.1 hb hins
  have hfr : s0.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q dd, Equiv.Corr.instrMentionsD y ins = false := by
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
  obtain ⟨hrepM, -, hthr⟩ := Equiv.Sim.HeapEnvF4.heapEnv_of_corr hCW hD
  obtain ⟨hdcs, hdeclM, -⟩ := heapDecl_walk4_a q ws m hCW hD hL
  obtain ⟨hokM, -⟩ := heapCallOk_walk4 q dd hD hdm hbm him
  have hshape : string.ofString "malloc" = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 := fun _ =>
    mallocArg_i64 hI hli hw hdcs (hokM hli)
  have hsim := (Equiv.Sim.NoFrag4Sites.mallocCall_sim4X_at {} cl.f cl.fn fc.blk o' genv (gsF4 m) hE hIm
    hli hN hw hL4 hMF hfr hpad hplain hdcs hrepM hthr (hLo.1 _) (hokM hli) hdeclM).mono
    (Q := fun μ' l' s' => Equiv.Sim.CodeSim4.SiteFrag μ s0 (Equiv.Corr.argvOf dd) (locals st) μ' l' s' ∧
        ((string.ofString "malloc" = string.ofString "malloc" →
            Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
          (string.ofString "malloc" ≠ string.ofString "malloc" → μ' = μ)))
    (fun _ _ _ h => ⟨h.1, fun _ => h.2, fun hn => absurd rfl hn⟩)
  -- the pin's block equation at the head, continued by the rest of the block
  have hK : ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t fc.env ([.call c'] ++ rest))).run
          o' s0 =
        (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push w) rest)).run
          o' s' := by
    intro t rest
    exact hstep (fun v => instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push v) rest)
  rcases hsim with ⟨μ', l', ρ', σ', s'', hok, hsite, hmal⟩ | ⟨msg, why, s'', -, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen1, hok1, hex1, hex⟩
  · have hblk := hok.2.2.2.2.2.2.2.2.2.2 (Module.call {} m)
      (Equiv.Sim.CodeSim4.declCallOk_self m o')
    have hE2 : ∀ (t : Term),
        (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push w) [])).run o' s' =
          (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t ρ' [])).run o' s'' := by
      intro t
      rw [← hK t [], hblk t []]
    have hss : s'' = s' := by
      have e0 := hE2 (.br ⟨fc.blk, []⟩)
      rw [instsB_br_nil hb, instsB_br_nil hb] at e0
      injection e0 with _ e1
      injection e1 with _ e2
      exact e2.symm
    subst hss
    have hρ : ρ' = fc.env.push w := by
      apply Array.ext_getElem?; intro k
      cases h1 : ρ'[k]? with
      | some v =>
        exact (env_read_of_instsB_nil _ hb (fun tm => hE2 tm) h1).symm
      | none =>
        cases h2 : (fc.env.push w)[k]? with
        | none => rfl
        | some v =>
          rw [env_read_of_instsB_nil _ hb (fun tm => (hE2 tm).symm) h2] at h1
          cases h1
    subst hρ
    obtain ⟨x', hμ, hVS, hcal', hlog, -, hS', hM'⟩ := RelF4WalkLibPin.walk_lib_ok4_at q ws m F genv o'
      hCW hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd
      hinv hrunL hfuel hpos' hRt hAc (hLG x rfl) hCG hcode _ hli hok hsite hmal hshape
    exact ⟨w, μ', x', cv, cl, rfl, hPV, hμ, hVS, hcal', hlog, rfl, rfl, rfl,
      rfl, hS', dd, ww, hH, globalsInv_mono hμ hG, GlueF4.globalsLogInv_mono hμ hGLog, hLib,
      ⟨b, _, hM'⟩,
      os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hCW hD hL.1) c) hrun hos0,
      hR.steps hVS⟩
  · exfalso
    have e0 := hLub (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m o')
      (.br ⟨fc.blk, []⟩) []
    rw [hK, instsB_br_nil hb] at e0
    cases e0
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex1 rfl
    exfalso
    obtain ⟨y, dt, sz, nn, anns, pa, rfl, rfl, -, -⟩ := hshape rfl
    rw [← hst] at hex
    rcases excusedI4_call hex with h | h
    · exact GlueF4.runHypF4_not_excused hHy.run hR (mallocBound_excused4 hS hcode h)
    · -- `malloc` is no memory intrinsic
      obtain ⟨i, -, -, -, -, -, -, -, hi, -⟩ := h
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by decide +kernel
      rw [h0] at hi; cases hi



end Arm

end Equiv.Whole.StartLinkRoomUDecl
