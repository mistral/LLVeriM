import Equiv.Whole.WalkCallF5
import Equiv.Whole.WalkLibOkF5
import Equiv.Whole.LibSiteF5
import Equiv.Whole.LibSiteF5b
import Equiv.Sim.FreePoisonSite

/-!
# Part 2: F5's library-intrinsic step (statements)

The twin of `RelF4.walk_step4_lib'` (`WalkLibF4.lean`) over F5's machine: a call of one of
Vellvm's intrinsics `malloc`, `free`, `llvm.memcpy`/`memmove`/`memset` (`GlueF4.libIntr?`), at
`f5frD?`/`bodyL5?`/`sigL5?`, from `MidBlockF5` at `Tr := OracleFrom (S5 q F) Rq o x`. The step is an
`S5s` run (`S5`'s `LibCallStep` alternative, at a library head), and the counter moves past the
intrinsic's own reads, `libReq n`:

* **`malloc`** reads two internal answers on LLVM2Lean's side (`Libc.heapAlloc`,
  `Sem/Libc/Stdlib.lean:25-28`): `allocOk`'s `allocSucceeds` (`Sem/Libc/Base.lean:136,153`, answer
  `1` fails) and the block's placement (`chooseInt`). Vellvm's `malloc` draws neither, so both are
  `Req.free` (answer `0`, F4's `Orc.zero` convention; `0 ≠ 1`, so the allocation succeeds, as in
  Vellvm).
* **`free`** and **`llvm.mem*`** read none (`Libc.execAlloc`'s `free` arm, `Libc.execString`).

`Rq` stays generic: the premise `hRq : Rq x = libReq n` is all the lemma needs, as for the call and
terminator twins (`WalkCallF5`). An `alloca` head (one placement read, `Step.lean:903`) is an
instruction head and belongs to the instruction step.

**Status:** proved.
`walk_step5_lib'` follows F4's `RelF4.walk_step4_lib'`: the callee's site twin with the counter
(`LibSiteF5.mallocCall_sim5X`, `LibSiteF5b.freeCall_sim5X`/`memIntr_sim5X`, `FreePoison.freeCall_poison4X`),
then `WalkLibOkF5.walk_lib_ok5` and `RelF5.oracleFrom_step` on the ok branch. Rule 6 is in section
`Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4 isUCall)
open Equiv.Whole.RelF5 (S5 OracleFrom MidBlockF5 MidBlockF5Os)
open Equiv.Whole.GlueF5Step (S5s)
open Equiv.Ops.FOracle (Req)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLibF5

/-- **The reads of a library intrinsic** (module docstring): `malloc` makes two `Req.free` reads
(`allocSucceeds`, then the placement), every other intrinsic none. -/
def libReq (n : string) : List Req :=
  if string.eqb n (string.ofString "malloc") then [.free, .free] else []


/-! ## Helpers for `walk_step5_lib'` -/

section Proofs

open Equiv.Whole.RelF4 (maskSc lvF4 llF4 LocalsInLogG GlobPtrs OpdsInLogG)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Corr (InstRel)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.InstrF4Mem (NoFrag4)

/-- A non-`malloc` intrinsic reads nothing. -/
theorem libReq_of_ne {n : string} (h : n ≠ string.ofString "malloc") : libReq n = [] := by
  unfold libReq
  cases hb : string.eqb n (string.ofString "malloc")
  · rfl
  · exact absurd (Equiv.Whole.RelF4.string_eqb_true' hb) h

/-- `malloc` reads two answers. -/
theorem libReq_malloc_len : (libReq (string.ofString "malloc")).length = 2 := by
  simp [libReq, Equiv.Whole.RelF4.string_eqb_refl']

/-- **`MallocBoundI` at the head is `BadBoundMalloc`** (`RelF4.mallocBound_excused4`'s body, at the
position itself). -/
theorem mallocBound_bad {F : FTab} {x : VPos} {vi : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hc : x.top.code = vi :: c)
    (h : Equiv.Sim.CodeSim4.MallocBoundI x.st.1 (locals x.st) vi) :
    GlueF4.BadBoundMalloc F x := by
  obtain ⟨⟨id, ins⟩, md⟩ := vi
  cases ins with
  | INSTR_Call fv args anns obs =>
    obtain ⟨dt, f⟩ := fv
    match args, h with
    | [((t, e), pa)], h =>
      obtain ⟨hm, v, vb, hv, hvb, hno⟩ := h
      refine ⟨t, e, v, vb, ?_, Equiv.Whole.RelF4.evalTo_atom2 hv, hvb, hno⟩
      simp [GlueF4.headMalloc, hc, hm]
    | [], h => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
    | _ :: _ :: _, h => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
  | _ => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h

/-- **A memory intrinsic's operands are in `logG`, F5** (`RelF4.opdsInLogG_memIntr` at `instrOkD5`):
each argument is an F5 atom (`tatomD5`); `atomVal4`'s value is `atomVal5`'s, whose pointer leaves are
`null`'s (no allocation), a global's `genv` pointer's (`globalLogE`) or a mentioned local's (not
`argv`, so `LocalsInLogG`), by `WalkCallF5.ptrOrigin_atomVal5`. -/
theorem opdsInLogG_memIntr5 {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {genv : rmap dvalue} {μ : MemMap} {mem : LLVM2Lean.IR.Mem} {names libs : List function_id}
    {ha fr : Bool} {vi : Equiv.Whole.RunHypF3.VInstrT} (hgp : GlobPtrs q x) (hg : globals x.st = genv)
    (hLG : LocalsInLogG q x ex)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hF : Equiv.Corr.instrOkD5 fr names libs (Equiv.Corr.globNamesD q) ha vi.1 = true)
    (h : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ mem (locals x.st) vi) :
    OpdsInLogG q x genv vi := by
  unfold Equiv.Sim.CodeSim4.MemIntrExcusedI at h
  split at h
  · rename_i id t sn args anns obs md
    intro a hmem av hav aid haid
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at hmem
    obtain ⟨⟨⟨ta, e⟩, pa⟩, hp, rfl⟩ := hmem
    have hA : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true := by
      have hc : Equiv.Corr.callOkD5 names libs (Equiv.Corr.globNamesD q) ha id
          (INSTR_Call (t, EXP_Ident (ID_Global (Name sn))) args anns obs) = true := by
        simpa [Equiv.Corr.instrOkD5] using hF
      have := List.all_eq_true.1 (Equiv.Whole.InF5Facts.callOkD5_parts hc).argsOk _ hp
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this
      exact this.1.2
    have hv5 := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hav
    obtain ⟨p, hp', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids haid
    rcases Equiv.Whole.WalkCallF5.ptrOrigin_atomVal5 _ _ _ _ _ hA hv5 p hp' with
      h0 | ⟨g, gv, hgm, hgl, hpg⟩ | ⟨y, v', hy, hl, hpy⟩
    · rw [hpa] at h0; cases h0
    · have hag := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hpg
      rcases Equiv.Whole.RelF4.aidOrig_global hgp hgm (by rw [hg]; exact hgl) (fun _ => false) hag
        with ⟨_, _, _, hf, _⟩ | hgl'
      · cases hf
      · simp only [GlueF4.logG]
        cases hx : x.log aid <;> simp [hgl']
    · have hag := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hpy
      refine hLG y v' hl (fun he => ?_) aid hag
      have := hxa y he
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
      have := this.2 _ hp
      simp_all
  · exact h.elim

/-- **`free`'s argument is a live heap root, F5** (`RelF4.freeRoot_walk4` at `f5frD?`): the root
from `InF5Facts.freeArg_root_of_inF5D`, the rest as in F4. -/
theorem freeRoot_walk5 {F : Equiv.Whole.RunHypF3.FTab} {q : mcfg dtyp} {fr : Bool}
    (hD : Equiv.Corr.f5frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hok : Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true)
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {dead : List local_id} {Γ : Ctx} {ρ : Env}
    {s : St} {x : VPos} {c : code dtyp} {cc : LLVM2Lean.IR.Call}
    (hcode : x.top.code = ((id, ins), md) :: c) (hN : (sc.filterMap _root_.id).Nodup)
    (hE : EnvRel μ.ι (maskSc dead sc) Γ (locals x.st) ρ)
    (hI : InstRel m (maskSc dead sc) id ins md (.call cc))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call cc) = .ok ()) (hNN : Equiv.Sim.InstrF3.NoNoprov ρ)
    (hM : Equiv.Ops.MemInv μ x.st.1 s.mem)
    (hR : Equiv.Ops.HeapSite.RootsInv μ s (Equiv.Corr.mallocRootsD d) (lvF4 (locals x.st))
      (llF4 sc ρ))
    (hbf : ¬ GlueF4.BadFree F x)
    (hnp : ∀ y, Equiv.Sim.FreeSim4.freeArg? ins = some y →
      Maps.lookup y (locals x.st) ≠ some (DVALUE_Base DVALUE_Poison)) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧
      Equiv.Sim.FreeSim4.FreeRoot μ x.st.1 s (locals x.st) y := by
  obtain ⟨y0, hy0, hroot⟩ := Equiv.Whole.InF5Facts.freeArg_root_of_inF5D hD hd hvb him hli
  obtain ⟨n0, fname, y, anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hok
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy0
  subst hy0
  refine ⟨y, rfl, ?_⟩
  -- the argument's slot
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, ccc⟩ := cc
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  cases hI with
  | call hC =>
  obtain ⟨fs, hfe0, -, -, -, hA, -⟩ := hC
  cases hfe0
  simp only at hA
  cases hA with
  | @cons _ _ _ _ a _ as _ _ hta hO _ =>
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t, hl, hρ, hΓ, dt, ht, hv⟩ := hE.2.2 lvl y hsc
  have hat : a.ty = .ptr 0 := by generalize a.ty = u at hta; cases hta; rfl
  have hck := hops (a.val, a.ty) (by
    simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
  rw [hav, hat] at hck
  simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
  have ht0 : t = .ptr 0 := by
    cases hq : (t == LLVM2Lean.IR.Ty.ptr 0)
    · simp [hq] at hck
    · exact beq_iff_eq.1 hq
  have hdt := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht ht0
  have hnn : Equiv.Whole.RelF3.valNoprov w = false :=
    hNN w (Array.mem_toList_iff.2 (Array.mem_of_getElem? hρ))
  obtain ⟨p, q0, rfl, rfl⟩ := Equiv.Whole.RelF4.freeArgPtr_walk4 hv hdt hnn
    (fun h => hnp y rfl (h ▸ hl))
  have hidx : sc.idxOf? (some y) = some lvl :=
    Equiv.Whole.RelF4.idxOf?_of_getElem? hN (Equiv.Whole.RelF4.maskSc_getElem? hsc).1
  have hll : llF4 sc ρ y = some q0 := by simp [llF4, hidx, hρ]
  have hlv : lvF4 (locals x.st) y = some p := by simp [lvF4, hl]
  obtain ⟨aid, hpv, -, -, hpos, -⟩ := hR y hroot p q0 hlv hll
  obtain ⟨addr, pr⟩ := p
  simp only [Prod.mk.injEq, true_and] at hpv
  subst hpv
  have hfe : GlueF4.isFreeExp (EXP_Ident (ID_Global (Name fname))) = true := by
    simp only [GlueF4.libIntr?] at hli
    simp only [GlueF4.isFreeExp, hli, Equiv.Whole.RelF4.string_eqb_refl']
  have hhf : GlueF4.headFree x =
      some (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y)) := by
    simp only [GlueF4.headFree, hcode, hfe, ite_true]
  have hev : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer))
      (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    Equiv.Whole.RelF4.evalTo_atom2
      (by simpa [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hl)
  have hlh : ∃ aid', Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) =
      some (addr, aid') ∧ GlueF4.LiveHeapStart x.st.1 addr aid' := by
    refine Classical.byContradiction fun hn => ?_
    exact hbf ⟨_, _, _, addr, hhf, hev, ⟨_, rfl, rfl⟩, Int.ne_of_gt hpos, hn⟩
  obtain ⟨aid', hpo, hlh⟩ := hlh
  simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, true_and] at hpo
  subst hpo
  exact Equiv.Sim.FreeRootF4.freeRoot_of_rootsInv hR hM hroot hl hlv hll hlh

end Proofs

/-- **(b) One code step, F5: a call of `malloc`, `free` or `llvm.mem*`** (`WalkLibF4.walk_step4_lib'`
over F5's machine): an `S5s` run to the rest of the code with `MidBlockF5` at the new position (the
counter past `libReq n`, by `Tr := OracleFrom (S5 q F) Rq o x'`), or UB on both sides, or an
excused Vellvm segment (`ExcusedV5`). -/
theorem walk_step5_lib' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (n : string) (hli : GlueF4.libIntr? i = some n)
    (hRq : Rq x = libReq n)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF5Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x')
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.GlueF5Step.ExcusedV5 q F x cv := by
  letI : Who := Who.main
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hTr⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := Equiv.Whole.WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := Equiv.Whole.InF5Facts.argvFree_walk5 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hgo := Equiv.Whole.InF5Facts.globalOpd_walk5 hC hD hH hvb hcodeV
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := Equiv.Whole.RelF4.noFrag4_walk4 hinv hAd; rwa [hst] at this
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Whole.InF5Facts.noDead_of_f5frD hD hdm hy hbm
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
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm hcnt hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    obtain ⟨_, _, _, _, _, rfl⟩ := hcall
    cases hI with
    | call => exact ⟨_, rfl⟩
  have hpad := Equiv.Whole.RelF4.padOf_padF4 hPd
  have hplain : Equiv.Ops.HeapSite.PlainActs s.acts := hAc.1
  obtain ⟨hrepM, hrepF, hthr⟩ := Equiv.Whole.InF5Facts.heapEnv_of_corr5 hC hD
  obtain ⟨hdc, hdeclM, hdeclF⟩ := Equiv.Whole.InF5Facts.heapDecl_walk5 hC hD
  obtain ⟨hokM, hokF⟩ := Equiv.Whole.InF5Facts.heapCallOk_walk5 hD hdm hbm him
  -- a `malloc` site's argument: an `i64` literal
  have hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 := by
    intro hm; subst hm
    exact Equiv.Whole.RelF4.mallocArg_i64 hI hli hw hdc (hokM hli)
  -- a `free` of a non-null pointer that is no live heap block's start: `BadFree`, excused
  by_cases hbf : n = string.ofString "free" ∧ GlueF4.BadFree F x
  · exact Or.inr (Or.inr ⟨x, .refl x, hS, .inr (.inr (.inr (.inr (.inr hbf.2))))⟩)
  -- one `CodeSim4X` with `SiteFrag` and the counter, by the callee
  have hsim : Equiv.Sim.CodeSim4.CodeSim4X
      (fun μ' l' s' => Equiv.Sim.CodeSim4.SiteFrag μ s (Equiv.Corr.argvOf d) (locals st) μ' l' s' ∧
        ((n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
          (n ≠ string.ofString "malloc" → μ' = μ)) ∧
        FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (libReq n).length)
      {} m cl.f cl.fn lb o genv μ
      (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [.call cc] := by
    by_cases hm : n = string.ofString "malloc"
    · subst hm
      exact (Equiv.Whole.LibSiteF5.mallocCall_sim5X {} cl.f cl.fn lb o genv (Equiv.Whole.RelF4.gsF4 m)
        hE hIm hli hN hw hL4 hMF hfr hpad hplain hdc hrepM hthr hLO (hokM hli) hdeclM).mono
        (fun _ _ _ h => ⟨h.1.1, ⟨fun _ => h.1.2, fun hn => absurd rfl hn⟩,
          by rw [libReq_malloc_len]; exact h.2⟩)
    have hR0 : libReq n = [] := libReq_of_ne hm
    by_cases hf : n = string.ofString "free"
    · subst hf
      have hNsc : ((sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id).Nodup :=
        hN0.sublist (by rw [List.filterMap_append (l := sc0 ++ _)]; exact List.sublist_append_left _ _)
      have hE' : Equiv.Sim.Instr.EnvRel μ.ι
          (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
          (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals x.st) ρ := by
        rw [hst]; exact hE
      have hMi : Equiv.Ops.MemInv μ x.st.1 s.mem := by rw [hst]; exact hMF.inv
      by_cases hp : ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧
          Maps.lookup y (locals st) = some (DVALUE_Base DVALUE_Poison)
      · -- `free(poison)`: UB on both sides
        exact Equiv.Sim.FreePoison.freeCall_poison4X {} cl.f cl.fn lb o genv hE hIm hli hw hdc
          (hokF hli) hdeclF hp
      obtain ⟨y, hy, hr⟩ := freeRoot_walk5 (F := F) hD hdm hbm him hli (hokF hli) hcode hNsc hE'
        hIm hw hL4.2 hMi (by rw [hst]; exact hRt) (fun h => hbf ⟨rfl, h⟩)
        (fun y hy h => hp ⟨y, hy, by rw [← hst]; exact h⟩)
      rw [hst] at hr
      exact (Equiv.Whole.LibSiteF5b.freeCall_sim5X {} cl.f cl.fn lb o genv (Equiv.Whole.RelF4.gsF4 m)
        hE hIm hli hw hL4 hMF hfr hpad hplain hdc hrepF hthr (hokF hli) hdeclF ⟨y, hy, hr⟩).mono
        (fun _ _ _ h => ⟨h.1.1, ⟨fun e => absurd e hm, fun _ => h.1.2⟩, by rw [hR0]; exact h.2⟩)
    · exact (Equiv.Whole.LibSiteF5b.memIntr_sim5X {} cl.f cl.fn lb o genv n rfl rfl hE hIm hli ⟨hm, hf⟩
        (Equiv.Whole.InF5Facts.memIntrCallOk_walk5 hD hdm hbm him n hli ⟨hm, hf⟩) hN hw hL4 hxa hMF hA
        hVf hfr (Equiv.Whole.RelF4.gsF4 m) hpad hGL hgo hNF hinv.2.2.2.2.2).mono
        (fun _ _ _ h => ⟨h.1.1, ⟨fun e => absurd e hm, fun _ => h.1.2⟩, by rw [hR0]; exact h.2⟩)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok, hsite, hmal, htick⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex1, hex⟩
  · obtain ⟨x', hle, hS5, hcal, hlog, hc', hseg, hMid⟩ := Equiv.Whole.WalkLibOkF5.walk_lib_ok5 q ws m F
      genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd
      hPd hinv hrunL hfuel hpos' hRt hAc (hLG x rfl) hCG hos hcode n hli hok hsite hmal hshape
    refine .inl ⟨μ', x', hle, .step hS5 (.refl x'), hcal, hlog, hc', hseg, hMid _ ?_⟩
    have h := Equiv.Whole.RelF5.oracleFrom_step hTr hS5
    rw [hRq, ← htick] at h
    exact h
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
    rcases Equiv.Whole.RelF4.excusedI4_call hex with h | h
    · exact ⟨x, .refl x, hS, .inr (.inr (.inl (mallocBound_bad hcode h)))⟩
    · rw [← hst] at hMF
      have hgx : globals x.st = genv := by rw [hst]; exact hFV.2.1
      have hOL := opdsInLogG_memIntr5 (Equiv.Whole.RelF4.globPtrs_of_inv hG x hgx) hgx (hLG x rfl).1
        hxa (Equiv.Whole.InF5Facts.instrOk_walk5 hD hH hvb hcodeV) h
      exact ⟨x, .refl x, hS, .inr (.inr (.inr (.inr (.inl
        (Equiv.Whole.RelF4.memIntrExcusedI_bad hC hcode hMF hinv hGL hgx
          (fun aid b r k fam hb hk hkind => (hinv.1.2.2.1 aid b r k fam hb hk hkind).1)
          (Equiv.Whole.RelF4.globalLoggedX_of hinv.1.1.2.2.2 hinv.1.2.2.2.2.2.2.1
            hinv.1.2.2.2.2.2.2.2 hGLog hinv.2.2.1 hgx) hOL
          (fun aid b r k hb hk hc => by
            obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
            exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) h)))))⟩

/-! ## Rule 6 -/

namespace Examples

/-- **Instance**: `malloc` makes two reads, both answered `0`. -/
theorem libReq_malloc : libReq (string.ofString "malloc") = [.free, .free] := by
  simp [libReq, Equiv.Whole.RelF4.string_eqb_refl']

/-- **Mutation**: `free` makes none, so a `malloc`'s request list at a `free` head would move the
counter by two where LLVM2Lean's `free` moves it by none. -/
theorem libReq_free : libReq (string.ofString "free") = [] ∧
    (libReq (string.ofString "free")).length ≠ (libReq (string.ofString "malloc")).length := by
  have h : libReq (string.ofString "free") = [] := by
    have : string.eqb (string.ofString "free") (string.ofString "malloc") = false := by
      decide +kernel
    simp [libReq, this]
  refine ⟨h, ?_⟩
  rw [libReq_malloc, h]
  decide

end Examples

end Equiv.Whole.WalkLibF5
