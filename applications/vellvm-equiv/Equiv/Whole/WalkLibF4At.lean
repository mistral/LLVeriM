import Equiv.Whole.RelF4LockAt
import Equiv.Sim.NoFrag4SitesAt
import Equiv.Whole.RelF4WalkPin

/-!
# The F4 library walk step at a per-position `malloc` answer (malloc leaf)

`WalkLibF4.walk_step4_lib_a'` takes `LibOk`'s pointwise `hLO : ∀ n, o.int n ≠ 1`; its only use is
`NoFrag4Sites.mallocCall_sim4X` at a `malloc` call, which reads the answer `o.int (tick s .int)` at
LLVM2Lean's state `s` of the cursor (`allocSucceeds`, `Libc/Base.lean:136`; the call's argument is an
`i64` literal, so the read always happens: `mallocArg_i64`). Here:

* `MidBlockF4S … s`: `RelF4.MidBlockF4` with LLVM2Lean's state `s` a parameter instead of an
  existential witness, and `midBlockF4S_iff`: `MidBlockF4 ↔ ∃ s, MidBlockF4S … s`. Per-call facts are
  stated at this explicit `s`.
* `walk_step4_lib_at`: `walk_step4_lib_a'` at `MidBlockF4S … s`, with
  `hLO : n = "malloc" → o.int (tick s .int) ≠ 1` (`LibChoiceOk`'s `malloc` arm, at the position read).
  The proof is the original's, through `NoFrag4SitesAt.mallocCall_sim4X_at`. It takes the OS pin
  `hos : s.os.started = false` and its ok side is `MidBlockF4Os`: the library call runs a
  declaration (`Module.call`), which keeps `StG.os` (condition C2, `RelF4.noOsCalls_of_setting`), so
  the pin carries to the post-state (`RelF4WalkPin.os_of_instRun`, at the pinned cursor of
  `WalkLibF4.walk_lib_ok4_a_at`).
* `walk_step4_lib_a'_of_at`: the original is the instance at the pointwise premise (Os form: the
  `MidBlockF4Os` premise gives `MidBlockF4S … s` and `hos`).
* `MallocOkAt`: the per-position `malloc` premise of a segment: at every `MidBlockF4S … s` cursor of
  `cv`/`cl` whose next instruction is a `malloc` call, `o.int (tick s .int) ≠ 1`. `walkLib4_at`:
  `RelF4LockAt.WalkLib4` from it, the per-position replacement of `walkLib4_of_int`
  (`mallocOkAt_of_int` gives it back from `hLO`).
-/

namespace Equiv.Whole.WalkLibF4At

open Equiv.Whole.RelF4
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
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`MidBlockF4` at an explicit LLVM2Lean state `s`**: `RelF4.MidBlockF4`'s body with its last
witness `s` a parameter (`midBlockF4S_iff`). -/
def MidBlockF4S (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (cv : SegV)
    (cl : SegL) (inv : Env → Mem → Prop) (x? : Option VPos) (s : St) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem

theorem midBlockF4S_iff (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop) (x? : Option VPos) :
    MidBlockF4 q μ F m o genv w d dead cv cl inv x? ↔
      ∃ s, MidBlockF4S q μ F m o genv w d dead cv cl inv x? s :=
  ⟨fun ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩ =>
      ⟨s, lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, h⟩,
   fun ⟨s, lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, h⟩ =>
      ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩⟩

/-- **(b) One code step, F4, library call, at the cursor's `malloc` answer**: `walk_step4_lib_a'`
at `MidBlockF4S … s` with `o.int (tick s .int) ≠ 1` at a `malloc` call only. The OS pin `hos` at `s`
carries to the ok side's `MidBlockF4Os`. -/
theorem walk_step4_lib_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {s : St}
    (hM : MidBlockF4S q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) s)
    (hos : s.os.started = false)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : n = string.ofString "malloc" → o.int (HasTicks.tick s .int) ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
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
  · obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4_a_at q ws m F genv o hC hD hL hH hS hG hGLog
      hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc
      (hLG x rfl) hCG hcode n hli hok hsite hmal hshape
    -- the OS state stays unstarted across the call (`RelF4WalkPin.os_of_instRun` at the callee
    -- `declFix m (ub "")`: a declaration runs `Module.call`, which keeps it, condition C2)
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

/-- `walk_step4_lib_a'` is the instance of `walk_step4_lib_at` at the pointwise premise. -/
theorem walk_step4_lib_a'_of_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h⟩, hos⟩ := hM
  exact walk_step4_lib_at q ws m F genv o hC hD hL hH hS hG hGLog hLib
    ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, h⟩ hos i c hcode hnc n hli (fun _ => hLO _)

/-- **The per-position `malloc` premise at a segment**: at every `MidBlockF4` cursor `x` of
`cv`/`cl`, at its explicit LLVM2Lean state `s` (`MidBlockF4S`), whose next instruction is a call of
`malloc`, the answer `malloc` reads (`allocSucceeds`) is not the failing `1`. -/
def MallocOkAt (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos) (s : St), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    MidBlockF4S q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) s →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
      GlueF4.libIntr? i = some (string.ofString "malloc") → o.int (HasTicks.tick s .int) ≠ 1

/-- `LibOk`'s pointwise `hLO` gives `MallocOkAt` at every segment. -/
theorem mallocOkAt_of_int (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hLO : ∀ n, o.int n ≠ 1) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    MallocOkAt q ws m F genv o w d cv cl :=
  fun _ _ _ _ _ _ _ _ _ _ => hLO _

/-- **The walk's library leaf at the per-position `malloc` premise**: `RelF4LockAt.WalkLib4` from
`MallocOkAt` (`walk_step4_lib_at`). -/
theorem walkLib4_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL)
    (hMal : MallocOkAt q ws m F genv o w d cv cl) :
    RelF4LockAt.WalkLib4 q ws m F genv o w d cv cl :=
  fun μ x hH hS hG hGLog hLib hM i c hcode hnc n hli => by
    obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h⟩, hos⟩ := hM
    have hMs : MidBlockF4S q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) s :=
      ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, h⟩
    exact walk_step4_lib_at q ws m F genv o hC hD hL hH hS hG hGLog hLib hMs hos i c hcode hnc n hli
      (fun hn => hMal μ x s hH hS hMs i c hcode (hn ▸ hli))

end Equiv.Whole.WalkLibF4At
