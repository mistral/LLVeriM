import Equiv.Whole.RelF4WalkLibPin
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.StartLinkRoomUStack

/-!
# case 2 of `ChainF4` at a memory-intrinsic call

The intrinsic-call arm of RoomU's chain case 2 (`ChainStep2Intr4`): the reached function frame `fr`
of `ReachL` is at an L `.call c` with `c.callee = .intrinsic i` (`llvm.memcpy`/`memmove`/`memset`;
LLVM2Lean's `malloc`/`free` are `.external` callees, Corr's `callNameOk`), related to Vellvm's
position `x` by `RelF4.MidBlockF4At … (some x) fr.blk b isp isr fr.env s` with `isp.length = fr.pc`.

`chainBlock_intr4` is the F4 form of F6's `ArgvStrEq.chainBlock_intr_class`
(`ArgvStrChainBlock.lean`), with the F4 walk of `RelF4WalkLibPin.walk_step4_lib_pin`:

* `CodeRel`'s head is `InstRel.call`; `CalleeRel.intrinsic` gives `memIntr? s0 = some i`, so the
  Vellvm head is a call of a memory intrinsic (`ArgvStrEq.memIntr_name`): not a user call,
  `libIntr? = some n`, and `n` is neither `malloc` nor `free`.
* `WalkLibF4.memIntr_sim4X` gives `CodeSim4X` (its side facts as in `walk_step4_lib_pin`).
  - ok: `RelF4WalkLibPin.walk_lib_ok4_at` gives `MidBlockF4At` at `isp ++ [.call c]`, `ρ'`, `s'`;
    the L bridge `ArgvStrEq.beginCall_of_instsB_eq` / `machineT_call_ok` identifies the machine's
    step (`l = []`, `pc + 1`, `ρ' = fr.env.push v`), and `RelF4WalkPin.os_of_instRun` keeps the OS
    state unstarted.
  - UB: `beginCall_of_instsB_ub` / `machineT_call_ub` contradict the `.inl` step.
  - excused: `ExcusedV4` at `x`, refuted by the premise `hnx` (at a `Reach4 p F x`, it is
    `GlueF4.runHypF4_not_excused` under `RunHypF4 p`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF4Mem (NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Whole.RelF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Case 2 of `ChainF4` at a memory-intrinsic call** (module docstring): from `MidBlockF4At` at the
frame's cursor and the machine's `.inl` step over `.call c` (`c.callee = .intrinsic i`), Vellvm moves
`x → x'` (same callers, `μ ≤ μ'`, log extension) and the relation holds after the call, at the
machine's registers and state. `hnx` refutes the excused alternative. -/
theorem chainBlock_intr4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {frb : Bool} (hD : Equiv.Corr.f4frD? frb q = true)
    (hL : Equiv.Corr.bodyL4? frb m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hnx : ¬ GlueF4.ExcusedV4 q F x cv)
    {fr : FnFrame} {st : List CallFrame} {b : Block} {isp isr : List Inst} {s : St}
    {c : Call} {i : Intrinsic}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hiL : b.insts[fr.pc]? = some (.call c)) (hci : c.callee = .intrinsic i)
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)) (hos : s.os.started = false) :
    ∃ μ' x' ρ' s', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s') ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') fr.blk b (isp ++ [.call c]) isr.tail ρ' s' ∧
      s'.os.started = false := by
  letI : Who := Who.main
  have hM0 := hM
  obtain ⟨vb, sc0, pre, rest, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hiL' := hiL
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c' iL' isr'
  have e : iL' = .call c := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c' := hcx
  -- the Vellvm head is a call of the memory intrinsic `s0` that Corr relates to `i`
  have hnm : isUCall ((id, ins), md) = false ∧
      ∃ n, GlueF4.libIntr? ((id, ins), md) = some n ∧
        Equiv.Whole.WalkStepF6.memIntrName6 n = true := by
    cases hI with
    | op h => cases h
    | call hCl =>
      obtain ⟨s0, hf0, -, hCe, -⟩ := hCl
      rw [hci] at hCe
      cases hCe with
      | intrinsic hmi =>
        obtain ⟨hl, hn⟩ := Equiv.Whole.ArgvStrEq.memIntr_name hmi
        subst hf0
        refine ⟨?_, s0, ?_, hn⟩
        · simp only [isUCall, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
          cases h : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 with
          | none => rw [h] at hl; cases hl
          | some _ => rfl
        · simp only [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
          cases h : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 with
          | none => rw [h] at hl; cases hl
          | some _ => rfl
  obtain ⟨hnc, n, hli, hmn⟩ := hnm
  have hnmf : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free" := by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;>
      simp [Equiv.Whole.WalkStepF6.memIntrName6, Equiv.Sim.MallocSim4.lookup_malloc,
        Equiv.Sim.FreeSim4.lookup_free] at hmn
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  -- the side facts of `memIntr_sim4X`, as in `walk_step4_lib_pin`
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals stV) fr.env := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx fr.blk ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      (.call c) = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, stV.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals stV) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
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
  have hsim := memIntr_sim4X {} cl.f cl.fn fr.blk o genv n rfl rfl hE hIm hli hnmf
    (memIntrCallOk_walk4 q d hD hdm hbm him n hli hnmf) hN hw hL4 hxa hMF hA hVf hfr (gsF4 m) hpad
    hGL hgo hNF hinv.2.2.2.2.2
  rcases hsim with ⟨μ', l', ρ', σ', s', hok, hsite, hμ⟩ | ⟨msg, why, s', -, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen1, hok1, hex1, hex⟩
  · -- ok: the walk's successor relation, and the machine's step
    have hmal : (n = string.ofString "malloc" →
          Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
        (n ≠ string.ofString "malloc" → μ' = μ) :=
      ⟨fun e => absurd e hnmf.1, fun _ => hμ⟩
    have hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
        ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
          [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
        sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 := fun e => absurd e hnmf.1
    obtain ⟨x', h1, h2, h3, h4, -, h6, h7⟩ := RelF4WalkLibPin.walk_lib_ok4_at q ws m F genv o hC hD hL
      hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv
      hrunL hfuel hpos hRt hAc (hLG x rfl) hCG hcode n hli hok hsite hmal hshape
    have hblk := hok.2.2.2.2.2.2.2.2.2.2 (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m o)
    obtain ⟨v, hBC, rfl⟩ := Equiv.Whole.ArgvStrEq.beginCall_of_instsB_eq (f := cl.f) hci hb hblk
    have hEq := Equiv.Whole.ArgvStrEq.machineT_call_ok (st := st) hf hb hiL hBC
    rw [hEq] at hstep
    injection hstep with hl hy
    injection hy with hy
    have hm := noOsCalls_of_setting hC hD hL.1
    have hcallK : ∀ ct, Fixes StG.os (GlueF4.declFix m (fun _ => ub "") ct) := by
      intro ct; unfold GlueF4.declFix; split
      · exact Module.call_keepsOs {} m hm _
      · exact keepsOs_ub _
    have hos' : s'.os.started = false :=
      RelF4WalkPin.os_of_instRun (iL := .call c) (ρ := fr.env) (ρ' := fr.env.push v) (s := s) (s' := s') hm hf hb (by rw [hins]; simp) _ hcallK
        (hok.2.2.2.2.2.2.2.2.2.2 _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o _) .unreachable []) hos
    exact ⟨μ', x', _, s', h1, h2, h3, h4, h6, hl.symm, hy.symm, by simpa using h7, hos'⟩
  · -- UB: contradicts the `.inl` step
    have hBC := Equiv.Whole.ArgvStrEq.beginCall_of_instsB_ub (f := cl.f) hci hb
      (hLub (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m o))
    rw [Equiv.Whole.ArgvStrEq.machineT_call_ub (st := st) hf hb hiL hBC] at hstep
    cases hstep
  · -- excused: refuted by `hnx`
    exfalso
    apply hnx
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

end Equiv.Whole.StartLinkRoomUChain
