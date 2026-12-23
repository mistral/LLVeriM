import Equiv.Whole.RelF4Walk
import Equiv.Sim.NoFrag4Sites
import Equiv.Sim.MemIntrSim4
import Equiv.Sim.HeapDeclF4
import Equiv.Sim.MemIntrSim4Dispatch
import Equiv.Sim.HeapEnvF4
import Equiv.Sim.FreeRootF4
import Equiv.Sim.FreePoisonSite
import Equiv.Sim.HeapCallDecF4
import Equiv.Sim.MemIntrCallWalk
import Equiv.Corr.MemIntrDec
import Equiv.Sim.MemTransferKept
import Equiv.Whole.RootsF4Walk

/-!
# `RelF4.walk_step4_lib`: one F4 library-call code step

`RelF4.walk_step4`'s second case: the head instruction `i` is a call of `malloc`, `free` or a
memory intrinsic (`GlueF4.libIntr? i = some n`), which F4's run machine steps by
`GlueF4.LibCallStep.intr`. `walk_step4_lib'` has `RelF4.walk_step4_lib`'s statement, except that `hM`'s
invariant also carries `ConstBlocksGlobal q μ mem genv` (`memIntrExcusedI_bad`'s `hK`; see below). It builds the
callee lemmas' common premises like `RelF4Walk.walk_step4_instr'` does, then dispatches on `n`:

* `malloc`: `NoFrag4Sites.mallocCall_sim4X`;
* `free`: `NoFrag4Sites.freeCall_sim4X`;
* otherwise (`llvm.memcpy`/`memmove`/`memset`): `MemIntrSim4.memIntr_sim4`.

Each result is `CodeSim4`'s three alternatives at the instruction:

* **UB**: composed with the segment's runs, as `walk_step4_instr'` does, at the callees
  `GlueF4.declFix m X` (`CodeSim4.declCallOk_declFix`);
* **excused**: a call is not an `ExcusedI3`/`ExcusedRest4` instruction, so the excuse is
  `MallocBoundI` (to `GlueF4.mallocBoundFails_excused`, proved here) or `MemIntrExcusedI`
  (`excused_memIntr4`: `RelF4Walk.memIntrExcusedI_bad`, at the position itself);
* **ok**: the block invariant at the next instruction (`walk_lib_ok4`, proved).

`malloc`'s oracle choice is `hLO : ∀ n, o.int n ≠ 1`, `LibOk`'s first conjunct (`Whole/Defs.lean`),
a premise of `walk_step4_lib` and of the walk above it: the
locks' `hlock` take it, and `E1ok` quantifies only over `LibOk` oracles, so the `GlueF4.e1ok_*_F4`
bodies supply it from `LibOk m file o`'s `.1`.

## Named gaps

Premises of the callee lemmas that `walk_step4_lib`'s hypotheses do not carry yet:
* none: `heapShapesD q = true` is `HeapCallDecF4.heapShapes_of_inF4D hD`,
  applied inside `heapCallOk_walk4`.
And of the composition:
* none for `memIntrExcusedI_bad`'s `hGL : GlobalLoggedX q μ s.mem x`: `excused_memIntr4`
  builds it with `RelF4.globalLoggedX_of` from
  `walk_step4_lib'`'s `hGLog : GlobalsLogInv` (the same premise as `RelF4.walk_step4_lib`), and its `hOL`
  (the intrinsic's operand aids are in `logG`) by `opdsInLogG_memIntr` from `LocalsInLogG`;
* and none: `memIntrExcusedI_bad`'s `hK : ConstBlocksGlobal q μ s.mem genv` is `MidBlockF4`'s
  `ConstGlobals` conjunct (`hCG`; the same body, `ConstGlobalsExamples.constGlobals_iff_cbg`),
  converted at the call in `walk_step4_lib'`.

The ok alternative, `walk_lib_ok4`, is proved: the step `LibCallStep.intr` (`lib_pos4`), the log and
`LiveF4` by `libLive4` (`logAfterLib` keeps the log except at `malloc`, where it logs the result's
allocation at the literal's size and `mallocAlign`: `logAfterLib_malloc'`, with the argument shape
`mallocArg_i64`; `LiveF4` by `liveF4_lib`), `StackKept`/`FixedKept` through `RecKeep4`, `NoFrag4`
from `SiteFrag`, `CalleeKeep4` by `calleeKeep4_lib'`, the frames by `LFrameStep`.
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

set_option autoImplicit false

/-! ## Premises without a source yet (named gaps) -/

/-- **The globals' padding table, F4**: global `j` at block `j + 1` with its type, the `gs` of
`MemMap.PadOf` that `padF4 m` describes (`MemInvInitF4Defs.padF4`). -/
def gsF4 (m : Module) : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty) :=
  m.globals.toList.mapIdx fun j g => (j + 1, g.ty)

/-- **`PadOf` from `padF4`**: the block relations' `μ.pad = padF4 m` conjunct (from
`MemInvInitF4.post_init` at the entry, kept by `MemMap.Le.pad`) gives the `PadOf` the library
sites take. -/
theorem padOf_padF4 {μ : MemMap} {m : Module} (h : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m) :
    μ.PadOf (gsF4 m) := by
  intro b o hp
  rw [h] at hp
  match b, hp with
  | 0, hp => simp [Equiv.Ops.MemInvInitF4.padF4] at hp
  | j + 1, hp =>
    simp only [Equiv.Ops.MemInvInitF4.padF4] at hp
    split at hp
    · rename_i g hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      refine ⟨g.ty, ?_, hp.2⟩
      apply List.mem_of_getElem? (i := j)
      simp [gsF4, List.getElem?_mapIdx, hg]
    · simp at hp

/-- `heapDecl_walk4` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `heapDecl_walk4` is the case `sigL4a?_of_sigL4?`. -/
theorem heapDecl_walk4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module) (hC : CorrWith ws q m)
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) :
    (∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true) ∧
    (∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) ∧
    (∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {}) := by
  exact Equiv.Sim.HeapDeclF4.heapDecl_walk4_of q ws m hC hD

/-- **`malloc`/`free`'s declarations are plain**: `HeapDeclF4.heapDecl_walk4_of`, from
`CorrWith`'s `DeclRel` and `InF4D`'s `declOkD`; `hL` unused. -/
theorem heapDecl_walk4 (q : mcfg dtyp) (ws : List FnWit) (m : Module) (hC : CorrWith ws q m)
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) :
    (∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true) ∧
    (∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) ∧
    (∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {}) :=
  heapDecl_walk4_a (q := q) (ws := ws) (m := m) (hC := hC) (fr := fr) (hD := hD)
    (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩)

/-- **A `malloc`/`free` call of the walk is of the sites' shape**: `HeapCallDecF4.heapCallOk_walk4_of`
with `heapShapesD q` from `InF4D` (`HeapCallDecF4.heapShapes_of_inF4D`: `heapNoTail`,
`heapShapeD`, the wrapped malloc literal). -/
theorem heapCallOk_walk4 (q : mcfg dtyp) (d : VDef) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code) :
    (GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc") →
      Equiv.Sim.MallocSim4.mallocCallOk (id, ins) = true) ∧
    (GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") →
      Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true) :=
  Equiv.Sim.HeapCallDecF4.heapCallOk_walk4_of hD (Equiv.Sim.HeapCallDecF4.heapShapes_of_f4frD hD) hd hvb him

/-- **A memory-intrinsic call of the walk is of the site's shape**:
`MemIntrCallWalk.memIntrCallOk_walk4_of` with `memIntrCallsOkD q` from `InF4D`
(`Corr.memIntrCallsOk_of_inF4D`; `callOkD4` carries `memIntrNoTail`/`memIntrShapeD`). -/
theorem memIntrCallOk_walk4 (q : mcfg dtyp) (d : VDef) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code) (n : string)
    (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    Equiv.Corr.memIntrCallOk (id, ins) = true :=
  Equiv.Sim.MemIntrCallWalk.memIntrCallOk_walk4_of hD (Equiv.Corr.memIntrCallsOk_of_f4frD hD) hd hvb
    him n hli hn

/-! ### `free`'s argument

`freeRoot_walk4` (`FreeRoot` of the argument from `InvF4` alone) is false: after
`free(p); free(p)`, or a root freed in a callee and again in the caller, the argument is no live
block's start. A `free` whose argument is a non-null pointer that is not a live heap block's
start is `GlueF4.BadFree`, which `walk_step4_lib'` sends to `ExcusedV4` (`badFreeV_excused`, run
hypothesis `GlueF4.FreeOk`). Otherwise `freeRoot_walk4` proves `FreeRoot` from the roots
invariant (`MidBlockF4`'s `RootsF4` conjunct `hRt`), `¬ BadFree` and
`FreeRootF4.freeRoot_walk4_of`, with the argument's value from `freeArgPtr_walk4`. -/

/-- **`free`'s argument holds a pointer with a block on LLVM2Lean's side**: a related value at the
pointer type (`hdt`, from `Inst.wf`'s operand check of `free`'s `ptr` argument) that is not poison
(`hnp`) and has no pointer without provenance (`hnn`, `LocalsLive4`'s `NoNoprov`) is a pointer whose
LLVM2Lean side is `.val`. A poison argument is UB on both sides: `walk_step4_lib'` sends it to
`FreePoison.freeCall_poison4X` (`CodeSim4X`'s UB alternative) before calling `freeRoot_walk4`. -/
theorem freeArgPtr_walk4 {ι : PtrMap} {dt : dtyp} {dv : dvalue} {w : Val} (hv : ValRel ι dt dv w)
    (hdt : dt = DTYPE_Base DTYPE_Pointer) (hnn : Equiv.Whole.RelF3.valNoprov w = false)
    (hnp : dv ≠ DVALUE_Base DVALUE_Poison) :
    ∃ p q, dv = DVALUE_Base (DVALUE_Pointer p) ∧ w = .ptr (.val q) := by
  subst hdt
  cases hv with
  | ptr p q hp =>
    cases hp with
    | alloc => exact ⟨_, _, rfl, rfl⟩
    | nullBlock => exact ⟨_, _, rfl, rfl⟩
    | nullBlockWild => exact ⟨_, _, rfl, rfl⟩
    | noprovNil => simp [Equiv.Whole.RelF3.valNoprov] at hnn
    | noprovWild => simp [Equiv.Whole.RelF3.valNoprov] at hnn
  | poison => exact absurd rfl hnp

/-! ## The excused alternative -/

/-- `atomVal2` of a non-`null` atom is `atomVal3`'s, so its value is `EvalTo`. -/
theorem evalTo_atom2 {F : Equiv.Whole.RunHypF3.FTab} {t : Option dtyp} {e : exp dtyp}
    {s : FusedS} {v : dvalue}
    (h : Equiv.Sim.InstrF2.atomVal2 (Equiv.Sim.VInstr.locals s) t e = some v) :
    Equiv.Whole.RunHypF3.EvalTo F t e s v := by
  apply RelF3Excused.evalTo_atom3
  cases e <;> first
    | exact h
    | (simp [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h)

/-- **`MallocBoundI` at the head is `MallocBoundFails`** (no step: the position itself). -/
theorem mallocBound_excused4 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {cv : SegV} {x : VPos}
    {vi : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: c)
    (h : Equiv.Sim.CodeSim4.MallocBoundI x.st.1 (locals x.st) vi) :
    GlueF4.ExcusedV4 q F x cv := by
  apply GlueF4.mallocBoundFails_excused
  refine ⟨x, .refl x, hS, ?_⟩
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

/-- **A memory intrinsic's operands are in `logG`** (`RelF4Walk.OpdsInLogG`): at a
`MemIntrExcusedI` call, each argument is an F4 atom
(`callOkD4`'s `tatomD4`), so an allocation of its value is a non-`argv` local's (`atomAids4`; `hxa`, the
call does not mention `argv`), which `LocalsInLogG` puts in `logG`, or a global's `genv` pointer's,
which is `globalLogE`'s. -/
theorem opdsInLogG_memIntr (ctx : CallE ~> CFGtop) {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {genv : rmap dvalue} {μ : MemMap} {mem : Mem} {names libs : List function_id} {ha : Bool}
    {vi : Equiv.Whole.RunHypF3.VInstrT} (hgp : GlobPtrs q x) (hg : globals x.st = genv)
    (hLG : LocalsInLogG q x ex)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hF : Equiv.Corr.instrOkD4 false names libs (Equiv.Corr.globNamesD q) ha vi.1 = true)
    (h : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ mem (locals x.st) vi) :
    OpdsInLogG q x genv vi := by
  unfold Equiv.Sim.CodeSim4.MemIntrExcusedI at h
  split at h
  · rename_i args _ _ _
    intro a hmem av hav aid haid
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at hmem
    obtain ⟨⟨⟨t, e⟩, pa⟩, hp, rfl⟩ := hmem
    have hA : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) e = true := by
      simp only [Equiv.Corr.instrOkD4, Equiv.Corr.callOkD4, Bool.and_eq_true,
        List.all_eq_true] at hF
      have := hF.1.1.1.1.1.2 _ hp
      simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at this
      exact this.1.2
    rw [← hg] at hav
    have hev := Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner ctx dvalue) (some t) e Ret x.st av hav
    simp only [VRunner, ITree.bind_ret_r, VRun_ret] at hev
    rcases atomAids4 ctx q x hgp t e hA x.st av hev aid haid with ⟨y, u, hl, hm, hu⟩ | hgl
    · refine hLG y u hl (fun he => ?_) aid hu
      have := hxa y he
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
      have := this.2 _ hp
      simp_all
    · simp only [GlueF4.logG]
      cases hx : x.log aid <;> simp [hgl]
  · exact h.elim

/-- **A bad memory-intrinsic access at the head is excused**: `RelF4Walk.memIntrExcusedI_bad`
at the position itself (`VSteps4.refl`), with `HeapLoggedX` from `InvF4`'s `HeapLogged` and
`GlobalLoggedX` from `InvF4`'s `LogMatch`/`AlignInv`/`FixedKept` and the segment entry's
`GlobalsLogInv` (`globalLoggedX_of`). `hOL` (the
operands' allocations are in `logG`) is `opdsInLogG_memIntr`'s and `hK` is the caller's
(`walk_step4_lib'`'s `hM` invariant). -/
theorem excused_memIntr4 {ws : List FnWit} {q : mcfg dtyp} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {cv : SegV} {cl : SegL} {x : VPos}
    {vi : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {μ : MemMap} {s : St} {genv : rmap dvalue}
    {ρ : Env} {ex : Option local_id}
    (hC : CorrWith ws q m) (hS : SegAt F cv x) (hc : x.top.code = vi :: c)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hOL : OpdsInLogG q x genv vi)
    (hK : ConstBlocksGlobal q μ s.mem genv)
    (h : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem (locals x.st) vi) :
    GlueF4.ExcusedV4 q F x cv :=
  GlueF4.intrAccessV_excused ⟨x, .refl x, hS,
    memIntrExcusedI_bad hC hc hM hI hG hg
      (fun aid b r k fam hb hk hkind => (hI.1.2.2.1 aid b r k fam hb hk hkind).1)
      (globalLoggedX_of hI.1.1.2.2.2 hI.1.2.2.2.2.2.2.1 hI.1.2.2.2.2.2.2.2 hGLog hI.2.2.1 hg) hOL hK h⟩

/-- A call's `ExcusedI4` is `MallocBoundI` or `MemIntrExcusedI`. -/
theorem excusedI4_call {genv : rmap dvalue} {μ : MemMap} {σ : Equiv.Bridge.VState}
    {mem : Mem} {l : local_env} {id : instr_id} {dt : dtyp} {f : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    (h : Equiv.Sim.CodeSim4.ExcusedI4 genv μ σ mem l ((id, INSTR_Call (dt, f) args anns obs), md)) :
    Equiv.Sim.CodeSim4.MallocBoundI σ l ((id, INSTR_Call (dt, f) args anns obs), md) ∨
      Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ mem l ((id, INSTR_Call (dt, f) args anns obs), md) := by
  rcases h with (h | h) | h | h | h
  · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
  · simp [Equiv.Sim.InstrF3.ExcusedRest] at h
  · exact .inl h
  · simp [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
  · exact .inr h

/-! ## The ok alternative -/

open Equiv.Whole.RunHypF3 (RunsTo) in
/-- **The position after a library call** (`RelF3.prefix_pos3` for `GlueF4.LibCallStep.intr`): if
`x`'s code is `i :: c` with `i` a call of Vellvm's intrinsic `n`, `i` runs from `x.st` to `st'`
and `logAfterLib` gives `log'`, then F4's run machine steps to `nextPos x c st' log'`; a segment at
`x` is at the new position, and so is `PosAt`'s block, code `c`, terminator and state. -/
theorem lib_pos4 (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hc : x.top.code = i :: c) (hli : GlueF4.libIntr? i = some n)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log') (hg : st'.2.2 = x.st.2.2) :
    GlueF4.VSteps4 q F x (RelF3.nextPos x c st' log') ∧
    (∀ cv, SegAt F cv x → SegAt F cv (RelF3.nextPos x c st' log')) ∧
    RelF3.PosAt (some (RelF3.nextPos x c st' log')) x.top.cur c x.top.term st' := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨fr, cs, s, log⟩ := x
    exact GlueF4.VSteps4.single
      ⟨Or.inr ⟨GlueF4.LibCallStep.intr fr i c cs s st' log log' n hc hli hrun hlog,
        GlueF4.LibHeadOK.of_intr hc hli⟩, hg⟩
  · rintro cv ⟨hb, hva, hseg⟩
    refine ⟨hb, hva, ?_⟩
    intro T O r hr k
    have h1 := hseg r hr k
    rw [hc, denote_code_cons] at h1
    simp only [bind_bind] at h1
    have h2 := hrun r hr (fun _ => ITree.bind (ITree.bind (denote_code c x.top.va)
      (fun _ => denote_terminator x.top.term)) k)
    exact TauTo.trans h1 (by simpa [RelF3.nextPos, bind_bind] using h2)
  · intro y hy
    cases hy
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `StackKept` across an F4 code step: a stack record is not a heap record, so `RecKeep4` keeps it
exactly (`RecKeep4.nonheap`). -/
theorem stackKept_recKeep4 {m0 m m' : Mem} (h : Equiv.Whole.GlueF3.StackKept m0 m)
    (hK : Equiv.Sim.CodeSim4.RecKeep4 m m') : Equiv.Whole.GlueF3.StackKept m0 m' := by
  intro fr hfr b hb k hk hl hh hs
  obtain ⟨k', hk', hl', hh', hf'⟩ := h fr hfr b hb k hk hl hh hs
  have hkind : k'.kind = .stack := by rw [← hs]; exact congrArg (·.kind) hf'
  exact ⟨k', Equiv.Sim.CodeSim4.RecKeep4.nonheap hK hk' (fun fam e => by rw [hkind] at e; cases e),
    hl', hh', hf'⟩

/-- `ActsF4` across an F4 library call: the activations are kept
(`LFrameStep`'s `acts`), and `RecKeep4` keeps every block (a `free` only marks it freed), so the
block count does not shrink (`HeapSite.liveMarks_mono`). -/
theorem actsF4_recKeep4 {s s' : St} (h : ActsF4 s) (ha : s'.acts = s.acts)
    (hK : Equiv.Sim.CodeSim4.RecKeep4 s.mem s'.mem) : ActsF4 s' := by
  refine ⟨by rw [ha]; exact h.1,
    (haveI : Who := Who.main; Equiv.Ops.HeapSite.liveMarks_mono h.2 ha ?_)⟩
  rcases Nat.eq_zero_or_pos s.mem.blocks.size with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · have hlt : s.mem.blocks.size - 1 < s.mem.blocks.size := Nat.sub_lt hp Nat.one_pos
    have hk : s.mem.meta? (s.mem.blocks.size - 1) = some s.mem.blocks[s.mem.blocks.size - 1] := by
      simp [LLVM2Lean.IR.Mem.meta?, hlt]
    rcases hK _ _ hk with hk' | ⟨-, -, hk'⟩
    · exact Nat.le_of_pred_lt (LLVM2Lean.IR.Mem.meta?_lt hk')
    · exact Nat.le_of_pred_lt (LLVM2Lean.IR.Mem.meta?_lt hk')

/-- **The new block of a `malloc` is a root value** at the result's slot: `MallocNew` names the
allocation and its block, `EnvRel` relates the slot (`PtrRel.alloc` at offset 0), `MemF3`'s `vab`
gives `0 < base`, and the block is new (`hbig`), so every live mark is at most it (`LiveMarks`). -/
theorem rootVal_mallocNew {μ μ' : Equiv.Bridge.MemMap} {σ' : Equiv.Bridge.VState} {s s' : St}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l' : local_env} {ρ' : Env} {x : local_id} {L : Nat}
    (hE : Equiv.Sim.Instr.EnvRel μ'.ι (sc ++ [some x]) Γ l' ρ') (hMF : Equiv.Ops.MemF3 μ' σ' s'.mem)
    (hN : Equiv.Sim.NoFrag4Sites.MallocNew x L μ μ' l' s')
    (hbig : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s.mem.blocks.size ≤ b)
    (hLM : Equiv.Ops.HeapSite.LiveMarks s) (ha : s'.acts = s.acts) :
    ∀ v q, lvF4 l' x = some v → ρ'[sc.length]? = some (.ptr (.val q)) → Equiv.Ops.HeapSite.RootVal μ' s' v q := by
  intro v q hv hq
  obtain ⟨base, aid, b, k, hlk, hι0, hι, hk, hkind, -, -, -, -⟩ := hN
  simp only [lvF4, hlk, Option.some.injEq] at hv
  subst hv
  obtain ⟨dv, w, t, hdv, hw, -, dt, -, hvr⟩ := hE.2.2 sc.length x (by simp)
  rw [hlk, Option.some.injEq] at hdv
  subst hdv
  rw [hq, Option.some.injEq] at hw
  subst hw
  cases hvr with
  | ptr _ _ hp =>
    cases hp with
    | alloc _ _ b' base' hι' =>
      rw [hι, Option.some.injEq, Prod.mk.injEq] at hι'
      obtain ⟨rfl, rfl⟩ := hι'
      refine ⟨aid, rfl, hι, rfl, (hMF.vab.base aid b base k hι hk).1, ⟨⟨k, hk, hkind⟩, ?_⟩⟩
      intro a hm _
      rw [ha] at hm
      exact Nat.le_trans (hLM a hm) (hbig aid b base hι0 hι)

/-- **A library call keeps `RootsF4`** (proved). As `RelF4Walk.rootsF4_step4`: the old slots
by `RootsF4Walk.env_prefix_of_instsB_eq` (at `declFix`, `CodeSim4.declCallOk_declFix`), the other
locals by `CodeKeep4`, scope `Nodup`, the old roots by `RootsF4Walk.rootVal_keep` (`RecKeep4`: a root
block `free` marks freed keeps its kind). A new root at a library call is a `malloc` call
(`RootsF4Walk.root_shape`; the call names `n`, so `n = malloc`): `hshape` gives its literal shape,
`hmal` its `MallocNew`, and `rootVal_mallocNew` the root value (`0 < base` from `MemF3`'s `vab.base`,
the block is new, `AllocaNew4`'s second disjunct, so `LiveMarks` from `hAc.2`
bounds every live mark by it). `hD`/`hI`/`hins`/`hsite` are not needed. -/
theorem rootsF4_lib4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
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

/-- `FixedKept` across an F4 code step (`RecKeep4.fixed`). -/
theorem fixedKept_recKeep4 {m0 m m' : Mem} (h : Equiv.Whole.GlueF3.FixedKept m0 m)
    (hK : Equiv.Sim.CodeSim4.RecKeep4 m m') : Equiv.Whole.GlueF3.FixedKept m0 m' :=
  h.trans fun _ _ hk => Equiv.Sim.CodeSim4.RecKeep4.fixed hK hk

/-- `NoFrag4` at the walk state moves to `cl.s0.setMem`: `NoFrag4` reads the memory and the
globals' address slots only, and those agree (`ha`). -/
theorem noFrag4_setMem {μ : MemMap} {s s0 : St} {ex : Option local_id} {l : local_env}
    (h : NoFrag4 μ s ex l) (ha : s.addrs.globals = s0.addrs.globals) :
    NoFrag4 μ (s0.setMem s.mem) ex l := by
  intro b o q j as hf
  obtain ⟨h1, h2⟩ := h b o q j as hf
  refine ⟨fun g pl hg => h1 g pl ?_, h2⟩
  rw [ha]; exact hg

/-- `ascii.eqb` is equality. -/
theorem ascii_eqb_true' {a b : ascii} (h : ascii.eqb a b = true) : a = b := by
  cases a; cases b
  simp only [ascii.eqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

/-- `string.eqb` is equality. -/
theorem string_eqb_true' : ∀ {a b : string}, string.eqb a b = true → a = b
  | .EmptyString, .EmptyString, _ => rfl
  | .String c s, .String c' s', h => by
    simp only [string.eqb, Bool.and_eq_true] at h
    rw [ascii_eqb_true' h.1, string_eqb_true' h.2]
  | .EmptyString, .String _ _, h => by simp [string.eqb] at h
  | .String _ _, .EmptyString, h => by simp [string.eqb] at h

/-- `string.eqb` is reflexive. -/
theorem string_eqb_refl' : ∀ a : string, string.eqb a a = true
  | .EmptyString => rfl
  | .String c s => by
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := c
    simp [string.eqb, ascii.eqb, string_eqb_refl' s]

/-- `logAfterLib` keeps the log at a library call other than `malloc`. -/
theorem logAfterLib_not_malloc' (F : Equiv.Whole.RunHypF3.FTab) (i : Equiv.Whole.RunHypF3.VInstrT)
    (s s' : FusedS) (log : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n) (hm : n ≠ string.ofString "malloc") :
    GlueF4.logAfterLib F i s s' log log := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  unfold GlueF4.logAfterLib
  split
  · rename_i y dt f t e pa anns obs heq
    simp only at heq
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f = some n := by
      simpa [GlueF4.libIntr?] using hli
    have : GlueF4.isMallocExp f = false := by
      unfold GlueF4.isMallocExp; rw [hf]
      cases h : string.eqb n (string.ofString "malloc")
      · exact h
      · exact absurd (string_eqb_true' h) hm
    simp [this]
  · rfl

/-- At a library call other than `malloc`, `logAfterLib` forces the log to stay. -/
theorem logAfterLib_not_malloc_eq (F : Equiv.Whole.RunHypF3.FTab) (i : Equiv.Whole.RunHypF3.VInstrT)
    (s s' : FusedS) (log log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n) (hm : n ≠ string.ofString "malloc")
    (h : GlueF4.logAfterLib F i s s' log log') : log' = log := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  unfold GlueF4.logAfterLib at h
  split at h
  · rename_i y dt f t e pa anns obs heq
    simp only at heq
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f = some n := by
      simpa [GlueF4.libIntr?] using hli
    have : GlueF4.isMallocExp f = false := by
      unfold GlueF4.isMallocExp; rw [hf]
      cases h : string.eqb n (string.ofString "malloc")
      · exact h
      · exact absurd (string_eqb_true' h) hm
    simpa [this] using h
  · exact h

/-- `logAfterLib` at a `malloc` call `%x = call @malloc(i64 n)`: the new entry at the result's
allocation `aid` and base, of `handle_malloc`'s size `L` (the literal's unsigned value, `L = n`). -/
theorem logAfterLib_malloc' (F : Equiv.Whole.RunHypF3.FTab) (x : local_id) (dt : dtyp)
    (sz : positive) (n : int_syntax) (anns : List (annotation dtyp)) (pa : List param_attr)
    (md : Equiv.Corr.VMd) (s s' : FusedS)
    (log : N → Option Equiv.Whole.RunHypF3.LogE) (base : Z) (aid : N)
    (hs : sz.toNat = 64)
    (hx : Maps.lookup x (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid])))) :
    ∃ L : N, L.toNat = (Equiv.Corr.litInt n % 2 ^ 64).toNat ∧
    GlueF4.logAfterLib F ((IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer n), pa)] anns []), md) s s' log
      (fun a => if a = aid then some ⟨base, L, GlueF4.mallocAlign⟩ else log a) := by
  have hun : (Vellvm.Numeric.Integers.unsigned sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))).toInt =
      Equiv.Corr.litInt n % 2 ^ 64 := by
    rw [Equiv.Bridge.Int.unsigned_repr_toInt]
    simp only [Equiv.Corr.litInt]
    simp only [Vellvm.Semantics.Attributes.denote_int_syntax, hs]
  refine ⟨Z.to_N (dvalue_base_int_unsigned (.DVALUE_I sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n)))), ?_, ?_⟩
  · rw [dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
    exact congrArg Int.toNat hun
  have hm : GlueF4.isMallocExp (.EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))) : exp dtyp) = true := by
    simp only [GlueF4.isMallocExp, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
      Equiv.Sim.MallocSim4.lookup_malloc]
    exact string_eqb_refl' _
  unfold GlueF4.logAfterLib
  simp only [hm, ite_true]
  refine ⟨DVALUE_Base (.DVALUE_I sz (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))), _, _, base, aid, Equiv.Whole.RelF3Excused.evalTo_atom3 ?_, rfl, hx, ?_, rfl⟩
  · simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
      denote_int_syntax_as_int, coerce_integer_to_int]
    rfl
  · simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]

open Equiv.Whole.RelF3 (nextPos) in
/-- **`LiveF4` after a call that allocates no stack block** (`libLive4`'s core): the old locals'
pointers stay live (`RecKeep4`: stack records exact, a heap record possibly freed), the frames keep
their blocks (`hfr`), the new allocations are heap blocks (`AllocaNew4` with no `alloca`, `hia`),
which are logged (`hnewL`) at their block, size and `mallocAlign` (`hlog'`), and not hidden, aligned
and of a record covering their size (`hheap`, `SiteFrag`'s fresh heap clause). -/
theorem liveF4_lib (μ μ' : MemMap) (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
    (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE) (s s' : St) (ρ ρ' : Env)
    (ex : Option local_id)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 s.mem) (hLive : LiveF4 μ ex x ρ s.mem) (hle : μ.Le μ')
    (hpadG : RelF3.PadG μ' s'.mem)
    (hLL' : LocalsLive4 μ' s'.mem ex (locals st') ρ')
    (hnew : Equiv.Sim.CodeSim4.AllocaNew4 μ μ' s.mem s'.mem [i] (locals st'))
    (hia : ∀ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∉ [i])
    (hK : Equiv.Sim.CodeSim4.RecKeep4 s.mem s'.mem)
    (hfr : ∀ fr ∈ s.mem.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ s'.mem.frames, b ∈ fr'.blks)
    (hheap : ∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s'.mem.meta? b = some k → k.kind = .heap fam →
      k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st))
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hnewL : ∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e → (log' aid).isSome = true)
    (hlog' : ∀ a le, x.log a = none → log' a = some le → ∃ b k, μ'.ι.blockOf a = some (b, le.base) ∧
      s'.mem.meta? b = some k ∧ le.size.toNat = μ'.size a ∧ le.align = GlueF4.mallocAlign ∧
      8 ∣ k.align ∧ (8 : Int) ∣ le.base.toInt) :
    LiveF4 μ' ex (nextPos x c st' log') ρ' s'.mem := by
  obtain ⟨⟨hL0, hL4, hL1, hLM⟩, hSL, hHL, -, -, hSA, hLP, hLA⟩ := hLive
  -- the old records, through `RecKeep4`
  have hstk : ∀ b k, s.mem.meta? b = some k → (∀ fam, k.kind ≠ .heap fam) → s'.mem.meta? b = some k :=
    fun b k hk hn => Equiv.Sim.CodeSim4.RecKeep4.nonheap hK hk hn
  -- an allocation mapped by `μ'` and to a stack block was mapped by `μ`, to the same record
  have hold : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → s'.mem.meta? b = some k →
      (μ.ι.blockOf aid = some (b, base) ∧
        ∃ k0, s.mem.meta? b = some k0 ∧ (k = k0 ∨ ((∃ fam, k0.kind = .heap fam) ∧
          k = { k0 with live := .freed }))) ∨ μ.ι.blockOf aid = none := by
    intro aid b base k hb hk
    cases h0 : μ.ι.blockOf aid with
    | none => exact .inr rfl
    | some e =>
      have he := hle.ι _ _ h0; rw [hb] at he; cases he
      obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
      refine .inl ⟨rfl, k0, hk0, ?_⟩
      rcases hK b k0 hk0 with h' | ⟨hh, -, h'⟩
      · rw [hk] at h'; exact .inl (Option.some.inj h')
      · rw [hk] at h'; exact .inr ⟨hh, Option.some.inj h'⟩
  -- a newly mapped allocation is a heap block
  have hnewHeap : ∀ aid b base k, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s'.mem.meta? b = some k → ∃ fam, k.kind = .heap fam := by
    intro aid b base k h0 h1 hk
    rcases hnew aid b base h0 h1 with ⟨y, dt, anns, md, -, hm, -⟩ | ⟨-, k', hk', hkind⟩
    · exact absurd hm (hia y dt anns md)
    · rw [hk] at hk'; cases hk'; exact ⟨_, hkind⟩
  -- the log entries
  have hLM' : RelF3.LogMatch μ' (nextPos x c st' log') s'.mem := by
    intro a le h
    simp only [nextPos] at h
    cases h0 : x.log a with
    | some le0 =>
      have := hext a le0 h0; rw [h] at this; cases this
      obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLM a le h0
      obtain ⟨k', hk', hf⟩ := Equiv.Sim.CodeSim4.RecKeep4.fixed hK hk
      have hal' : k'.align = k.align := congrArg (·.align) hf
      exact ⟨b, k', hle.ι _ _ hb, hk', hsz.trans (hle.size _ _ hb).symm, by rw [hal']; exact hal⟩
    | none =>
      obtain ⟨b, k, hb, hk, hsz, hal, h8, -⟩ := hlog' a le h0 h
      refine ⟨b, k, hb, hk, hsz, fun al hal' hd => Nat.dvd_trans ?_ h8⟩
      rw [hal] at hd
      exact hd
  have hSL' : RelF3.StackLogged μ' (nextPos x c st' log') s'.mem := by
    intro aid b base k hb hk hkind
    simp only [nextPos]
    rcases hold aid b base k hb hk with ⟨h0, k0, hk0, rfl | ⟨⟨fam, hf⟩, rfl⟩⟩ | h0
    · obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL aid b base k h0 hk0 hkind)
      rw [hext aid le hl]; rfl
    · simp only at hkind; rw [hf] at hkind; cases hkind
    · exact hnewL aid _ h0 hb
  have hHL' : HeapLogged μ' (nextPos x c st' log') s'.mem := by
    intro aid b base k fam hb hk hkind
    simp only [nextPos]
    rcases hold aid b base k hb hk with ⟨h0, k0, hk0, hkk⟩ | h0
    · have hk0k : k0.kind = .heap fam := by
        rcases hkk with rfl | ⟨-, rfl⟩
        · exact hkind
        · exact hkind
      obtain ⟨hl, hh, ha, hs⟩ := hHL aid b base k0 fam h0 hk0 hk0k
      obtain ⟨le, hl'⟩ := Option.isSome_iff_exists.mp hl
      rw [hle.size _ _ h0]
      rcases hkk with rfl | ⟨-, rfl⟩
      · exact ⟨by rw [hext aid le hl']; rfl, hh, ha, hs⟩
      · exact ⟨by rw [hext aid le hl']; rfl, hh, ha, hs⟩
    · exact ⟨hnewL aid _ h0 hb, hheap aid b base k fam h0 hb hk hkind⟩
  refine ⟨⟨?_, hLL'.2, ?_, hLM'⟩, hSL', hHL', ?_, hpadG, ?_, ?_, ?_⟩
  · intro z v hz p hpv
    simp only [nextPos] at hz
    by_cases hz' : ex = some z
    · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
    · rcases hLL'.1 z v hz hz' p (RelF3.ptrIn_of_mem_dvPtrs hpv) with
        ⟨addr, aid, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, he, -⟩ | h
      · exact .inl ⟨aid, by rw [he]⟩
      · exact .inl ⟨aid, by rw [he]⟩
      · exact .inl ⟨aid, by rw [he]⟩
      · exact .inr h
  · intro z v hz aid ha
    simp only [nextPos] at hz ⊢
    by_cases hz' : ex = some z
    · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with ⟨b, r, k, hb, hk, hkind⟩ |
        ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ |
        ⟨le, b, k, hl, hb, hk, h1, h2, h3, h4, ⟨fr, hfr0, hbf⟩, h5⟩
      · refine .inl ⟨b, r, k, hle.ι _ _ hb, hstk b k hk ?_, hkind⟩
        intro fam e; rcases hkind with h | h <;> rw [h] at e <;> cases e
      · obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp hlog
        have hlog'' : (log' aid).isSome = true := by rw [hext aid le hl]; rfl
        rcases hK b k hk with h' | ⟨-, -, h'⟩
        · exact .inr (.inl ⟨b, r, k, fam, hle.ι _ _ hb, h', hkind, by rw [hle.pad]; exact hpad, hlog''⟩)
        · exact .inr (.inl ⟨b, r, _, fam, hle.ι _ _ hb, h', hkind, by rw [hle.pad]; exact hpad, hlog''⟩)
      · obtain ⟨fr', hfr', hbf'⟩ := hfr fr hfr0 b hbf
        refine .inr (.inr ⟨le, b, k, hext aid le hl, hle.ι _ _ hb, hstk b k hk ?_, h1, h2, h3, h4,
          ⟨fr', hfr', hbf'⟩, by rw [hle.pad]; exact h5⟩)
        intro fam e; rw [h4] at e; cases e
    · obtain ⟨a0, hpa⟩ := RelF3.ptrIn_of_mem_dvAids ha
      rcases hLL'.1 z v hz hz' _ hpa with
        ⟨addr, aid', b, base, k, he, hb, hk, hkind, hlive, hhid, hfr', hpad⟩ |
        ⟨addr, aid', b, base, k, fam, he, hb, hk, hkind, hpad⟩ |
        ⟨addr, aid', b, base, k, he, hb, hk, hkind, -, -, -⟩ | h
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL' _ b base k hb hk hkind)
        obtain ⟨b2, k2, hb2, -⟩ := hLM' _ le hl
        rw [hb] at hb2; cases hb2
        exact .inr (.inr ⟨le, b, k, hl, hb, hk, hlive, hhid, by simp [BlockMeta.readOnly, hkind], hkind,
          hfr', hpad⟩)
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        exact .inr (.inl ⟨b, base, k, fam, hb, hk, hkind, hpad, (hHL' _ b base k fam hb hk hkind).1⟩)
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · simp at h
  · intro j v hv hej aid ha hgc
    have hv' : Maps.lookup j (locals st') = some v := by simpa [nextPos] using hv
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
  · intro aid b base k hb hk hkind
    rcases hold aid b base k hb hk with ⟨h0, k0, hk0, rfl | ⟨⟨fam, hf⟩, rfl⟩⟩ | h0
    · exact hSA aid b base k h0 hk0 hkind
    · simp only at hkind; rw [hf] at hkind; cases hkind
    · obtain ⟨fam, hf⟩ := hnewHeap aid b base k h0 hb hk
      rw [hf] at hkind; cases hkind
  · intro a le h
    simp only [nextPos] at h
    cases h0 : x.log a with
    | some le0 =>
      have := hext a le0 h0; rw [h] at this; cases this
      exact hLP a le h0
    | none =>
      obtain ⟨-, -, -, -, -, hal, -⟩ := hlog' a le h0 h
      rw [hal]; decide
  · intro a le h hpos
    simp only [nextPos] at h
    cases h0 : x.log a with
    | some le0 =>
      have := hext a le0 h0; rw [h] at this; cases this
      exact hLA a le h0 hpos
    | none =>
      obtain ⟨-, -, -, -, -, hal, -, h8⟩ := hlog' a le h0 h
      rw [hal]; exact h8

open Equiv.Sim.MallocSim4 in
/-- **A `malloc` site's argument is an `i64` literal in `(0, 2^64)`**: from `mallocCallOk` (the
literal's range) and `InstRel.call` against `malloc`'s declaration `i64 → ptr` (the type). -/
theorem mallocArg_i64 [Who] {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    (hI : InstRel m sc id ins md (.call c))
    (hlib : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hcall : mallocCallOk (id, ins) = true) :
    ∃ x dt sz n anns pa, id = .IId x ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer n), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt n % 2 ^ 64 := by
  obtain ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, -⟩ := mallocCallOk_parts hcall
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_malloc
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "malloc" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "malloc" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  simp only [Equiv.Corr.calleeAttrs, hd] at hA
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  generalize hav : a.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  exact ⟨x, dt, sz, n, anns, pa, rfl, rfl, h64, hn0⟩

open Equiv.Whole.RunHypF3 (RunsTo) in
/-- **The log and the locals after a library call**:
`RelF4Walk.logMatch_step4` and `RelF3.alignInv_step3` for `GlueF4.LibCallStep.intr`. The log after
the call (`logAfterLib`) extends the old one, and `LiveF4` holds at the next position.
* not `malloc` (`hmal.2`: `μ' = μ`): no new allocation; `logAfterLib` keeps the log. The locals
  change at the call's result only (`hK.1`), which `LocalsLive4` (`hLL'`) covers; a `free`d heap
  record keeps its kind (`RecKeep4`), so `HeapAid` stays, and stack records are kept exactly
  (`RecKeep4.nonheap`).
* `malloc` (`hmal.1`: `MallocNewAt`): the one new allocation is the result's heap block, which
  `logAfterLib` logs at `handle_malloc`'s size (the literal's unsigned value, `MallocNew`'s
  `μ'.size aid = L`) and `mallocAlign = 8` (`MallocNew`'s `8 ∣ k.align`, `8 ∣ base`);
  `HeapLogged` from `SiteFrag`'s fresh heap clause (`hsite.2.2.2.2.1`).
`hex`: the call keeps `argv` (SSA), as in `walk_ok4`. -/
theorem libLive4 (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (id : instr_id) (ins : instr dtyp) (md : Equiv.Corr.VMd) (st' : FusedS) (s s' : St)
    (ρ ρ' : Env) (ex : Option local_id) (n : string)
    (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    (hrun : RunsTo F (denote_instr ((id, ins), md) x.top.va) x.st () st')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 s.mem) (hLive : LiveF4 μ ex x ρ s.mem) (hle : μ.Le μ')
    (hMF' : Equiv.Ops.MemF3 μ' st'.1 s'.mem)
    (hLL' : LocalsLive4 μ' s'.mem ex (locals st') ρ')
    (hnew : Equiv.Sim.CodeSim4.AllocaNew4 μ μ' s.mem s'.mem [((id, ins), md)] (locals st'))
    (hK : Equiv.Sim.CodeSim4.CodeKeep4 s.mem s'.mem [((id, ins), md)] (locals x.st) (locals st'))
    (hfr : ∀ fr ∈ s.mem.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ s'.mem.frames, b ∈ fr'.blks)
    (hsite : Equiv.Sim.CodeSim4.SiteFrag μ s ex (locals x.st) μ' (locals st') s')
    (hmal : (n = string.ofString "malloc" →
        Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' (locals st') s') ∧
      (n ≠ string.ofString "malloc" → μ' = μ))
    (hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st)) :
    ∃ log', GlueF4.logAfterLib F ((id, ins), md) x.st st' x.log log' ∧
      Equiv.Whole.RunHypF3.LogExt x.log log' ∧
      ∀ c, LiveF4 μ' ex (RelF3.nextPos x c st' log') ρ' s'.mem := by
  have hia : ∀ y t anns md', ((IId y, INSTR_Alloca t anns), md') ∉ [((id, ins), md)] := by
    intro y t anns md' hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨⟨-, rfl⟩, -⟩ := hm
    simp [GlueF4.libIntr?] at hli
  have hLM : ∀ aid le, x.log aid = some le → ∃ e, μ.ι.blockOf aid = some e := by
    intro aid le h
    obtain ⟨b', k', hb', -⟩ := hLive.1.2.2.2 aid le h
    exact ⟨_, hb'⟩
  by_cases hm : n = string.ofString "malloc"
  · obtain ⟨y, dt, sz, nn, anns, pa, rfl, rfl, hs, -⟩ := hshape hm
    obtain ⟨base, aid, b, k, hx, h0, h1, hk, -, hsz, h8, h8b, huniq⟩ :=
      hmal.1 hm y dt _ _ nn anns pa rfl rfl
    obtain ⟨L, hL, hlog⟩ :=
      logAfterLib_malloc' F y dt sz nn anns pa md x.st st' x.log base aid hs hx
    have hlogN : x.log aid = none := by
      cases h : x.log aid with
      | none => rfl
      | some le => obtain ⟨e, he⟩ := hLM aid le h; rw [h0] at he; cases he
    have hext : Equiv.Whole.RunHypF3.LogExt x.log
        (fun a => if a = aid then some ⟨base, L, GlueF4.mallocAlign⟩ else x.log a) := by
      intro a le ha
      by_cases haid : a = aid
      · subst haid; rw [hlogN] at ha; cases ha
      · simp [haid, ha]
    refine ⟨_, hlog, hext, fun c => liveF4_lib μ μ' x _ c st' _ s s' ρ ρ' ex hMF hLive hle hMF'.padG
      hLL' hnew hia hK.2.1 hfr hsite.2.2.2.2.1 hex hext ?_ ?_⟩
    · intro a e ha he
      rw [huniq a e ha he]; simp
    · intro a le ha hle'
      by_cases haid : a = aid
      · subst haid
        simp only [ite_true, Option.some.injEq] at hle'
        subst hle'
        refine ⟨b, k, h1, hk, ?_, rfl, h8, h8b⟩
        simp only; rw [hL, hsz]
      · simp only [haid, ite_false] at hle'; rw [ha] at hle'; cases hle'
  · have hμ := hmal.2 hm
    subst hμ
    refine ⟨x.log, logAfterLib_not_malloc' F _ x.st st' x.log n hli hm,
      Equiv.Whole.RunHypF3.LogExt.refl _, fun c => liveF4_lib _ _ x _ c st' _ s s' ρ ρ' ex hMF hLive
      hle hMF'.padG hLL' hnew hia hK.2.1 hfr hsite.2.2.2.2.1 hex
      (Equiv.Whole.RunHypF3.LogExt.refl _) ?_ ?_⟩
    · intro a e ha he; rw [ha] at he; cases he
    · intro a le ha hle'; rw [ha] at hle'; cases hle'

/-- **`ConstGlobals` across a step that keeps records up to `free`** (`RecKeep4`):
`GlueF4.constGlobals_step` with the record clause relaxed: a freed block is a heap block, so its
kind is not `.const`. -/
theorem constGlobals_recKeep4 {μ μ' : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {mem mem' : Mem}
    (h : GlueF4.ConstGlobals μ q genv mem) (hle : μ.Le μ')
    (hmapped : ∀ aid b r, μ.ι.blockOf aid = some (b, r) → ∃ k, mem.meta? b = some k)
    (hK : Equiv.Sim.CodeSim4.RecKeep4 mem mem')
    (hnew : ∀ aid b r, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, r) →
      ∃ k, mem'.meta? b = some k ∧ k.kind ≠ .const) :
    GlueF4.ConstGlobals μ' q genv mem' := by
  intro aid b r k hb hk hc
  cases ho : μ.ι.blockOf aid with
  | none =>
    obtain ⟨k', hk', hc'⟩ := hnew aid b r ho hb
    rw [hk] at hk'; cases hk'; exact absurd hc hc'
  | some e =>
    have he := hle.ι aid e ho
    rw [hb] at he; cases he
    obtain ⟨k0, hk0⟩ := hmapped aid b r ho
    rcases hK b k0 hk0 with h' | ⟨⟨fam, hf⟩, -, h'⟩
    · have e := Option.some.inj (hk.symm.trans h'); subst e
      exact h aid b r k ho hk0 hc
    · have e := Option.some.inj (hk.symm.trans h'); subst e
      simp [hf] at hc

/-- **`BlockSane4` across a library-call step** (`blockSane4_ok4` for `walk_lib_ok4`):
an old mapped block keeps its record up to `free` (`RecKeep4`, which changes only
`live`), and a newly mapped block is `malloc`'s, a heap block, whose alignment and visibility
`HeapLogged` gives after the step, and whose family is `malloc` (`hnew`'s third clause). -/
theorem blockSane4_recKeep4 {μ μ' : MemMap} {mem mem' : Mem}
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ mem) (hle : μ.Le μ')
    (hK : Equiv.Sim.CodeSim4.RecKeep4 mem mem')
    (hnew : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      ∀ k, mem'.meta? b = some k → 0 < k.align ∧ k.hidden = false ∧
        ∀ fam, k.kind = .heap fam → fam = .malloc) :
    Equiv.Sim.BlockSane4.BlockSane4 μ' mem' := by
  intro aid b base k hb hk
  cases h0 : μ.ι.blockOf aid with
  | none =>
    obtain ⟨ha, hh, hm⟩ := hnew aid b base h0 hb k hk
    exact ⟨ha, fun _ _ => hh, hm⟩
  | some e =>
    have he := hle.ι _ _ h0; rw [hb] at he; cases he
    obtain ⟨k0, hk0⟩ := hmap aid b base h0
    obtain ⟨ha, hh, hm⟩ := hBK aid b base k0 h0 hk0
    rcases hK b k0 hk0 with h' | ⟨-, -, h'⟩
    · have e := Option.some.inj (hk.symm.trans h'); subst e; exact ⟨ha, hh, hm⟩
    · have e := Option.some.inj (hk.symm.trans h'); subst e; exact ⟨ha, hh, hm⟩

namespace LibInv
theorem tauTo_bind_ret_inv4 {E : Type → Type} {A B : Type} {t : itree E A} {k : A → itree E B} {r : B}
    (h : TauTo (ITree.bind t k) (Ret r)) : ∃ a, TauTo t (Ret a) ∧ TauTo (k a) (Ret r) := by
  generalize hb : ITree.bind t k = u at h
  generalize hr : (Ret r : itree E B) = w at h
  induction h generalizing t with
  | refl =>
    subst hr
    rw [← go_observe t] at hb ⊢
    cases ho : observe t with
    | RetF a =>
      rw [ho] at hb
      have : ITree.bind (Ret a) k = _ := hb; rw [bind_ret_l] at this
      exact ⟨a, .refl _, this ▸ .refl _⟩
    | TauF t' =>
      rw [ho] at hb
      have : ITree.bind (Tau t') k = _ := hb; rw [bind_tau] at this
      exact absurd this ((fun h => by have := congrArg observe h; simp at this))
    | VisF e k' =>
      rw [ho] at hb
      have : ITree.bind (Vis e k') k = _ := hb; rw [bind_vis] at this
      exact absurd this.symm ((fun h => by have := congrArg observe h; simp at this))
  | @tau u v h' ih =>
    subst hr
    rw [← go_observe t] at hb ⊢
    cases ho : observe t with
    | RetF a =>
      rw [ho] at hb
      have : ITree.bind (Ret a) k = _ := hb; rw [bind_ret_l] at this
      exact ⟨a, .refl _, this ▸ .tau h'⟩
    | TauF t' =>
      rw [ho] at hb
      have : ITree.bind (Tau t') k = _ := hb; rw [bind_tau] at this
      obtain ⟨a, h1, h2⟩ := ih ((by have := congrArg observe this; simpa using this)) rfl
      exact ⟨a, .tau (by simpa using h1), h2⟩
    | VisF e k' =>
      rw [ho] at hb
      have : ITree.bind (Vis e k') k = _ := hb; rw [bind_vis] at this
      exact absurd this.symm ((fun h => by have := congrArg observe h; simp at this))
section OpState4
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

/-- `t` keeps Vellvm's state: every run of `t` that returns, returns in the state it started from.
`opState4` below shows it for an F4 pure operation (`opLeaves4`'s state
half). -/
def KeepS (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : Prop :=
  ∀ s s1 v, Equiv.Sim.VInstr.TauTo (VRun ctx t s) (Ret (s1, v)) → s1 = s

theorem KeepS.ret (ctx : CallE ~> CFGtop) {X : Type} (x : X) : KeepS ctx (Ret x : CFGtop X) := by
  intro s s1 v h; rw [VRun_ret] at h; cases Equiv.Whole.RunHypF3.TauTo.ret_ret h; rfl

theorem KeepS.bind {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : KeepS ctx t) (hk : ∀ a, KeepS ctx (k a)) : KeepS ctx (ITree.bind t k) := by
  intro s s1 v h
  rw [VRun_bind] at h
  obtain ⟨p, h1, h2⟩ := tauTo_bind_ret_inv4 h
  obtain ⟨s', a⟩ := p
  cases ht s s' a h1
  exact hk a s s1 v h2

theorem KeepS.eou (ctx : CallE ~> CFGtop) {X : Type} (r : EOU X) : KeepS ctx (EOU_to_itree r : CFGtop X) := by
  intro s s1 v h
  cases r with
  | raise_ret x => exact KeepS.ret ctx x s s1 v h
  | raise_ub m =>
    have e : (EOU_to_itree (raise_ub m) : CFGtop X) = raiseUB m := rfl
    rw [e, VRun_raiseUB] at h
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim
  | _ =>
    simp only [EOU_to_itree, raise, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', VRun, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_mrec_bind, interp_vis,
      interp_state_vis, interp_bind, interp_state_bind, subevent, ReSum.resum,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq,
      bind_ret_l, bind_vis, bind_bind, fused_trigger, ITree.trigger] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem KeepS.lread (ctx : CallE ~> CFGtop) (x : raw_id) : KeepS ctx (Vis (lrE x) Ret) := by
  intro s s1 v h
  cases hl : Maps.lookup x (locals s) with
  | some w =>
    rw [VRun_read ctx x Ret s w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem KeepS.gread (ctx : CallE ~> CFGtop) (x : raw_id) : KeepS ctx (Vis (glE (GlobalRead x)) Ret) := by
  intro s s1 v h
  cases hl : Maps.lookup x (globals s) with
  | some w =>
    rw [VRun_gread ctx x Ret s w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem KeepS.mapM {ctx : CallE ~> CFGtop} (es : List (dtyp × exp dtyp))
    (h : ∀ te ∈ es, KeepS ctx (denote_exp' (some te.1) te.2)) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  induction es with
  | nil => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | cons a es ih =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (h a (by simp)) fun _ =>
      KeepS.bind (ih fun te hte => h te (by simp [hte])) fun _ => KeepS.ret ctx _
open Equiv.Sim.InstrF2 in
mutual
theorem KeepS.atom4 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD4 gl e = true) : KeepS ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact KeepS.gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact KeepS.lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact KeepS.eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact KeepS.ret ctx _
                  · rw [denote_exp'_true]; exact KeepS.ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact KeepS.ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact KeepS.eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact KeepS.ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact KeepS.ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD] at h
theorem KeepS.atom4L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD4L gl es = true) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD4L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (KeepS.atom4 ctx gl t e h.1.2) fun _ =>
      KeepS.bind (KeepS.atom4L ctx gl es h.2) fun _ => KeepS.ret ctx _
end
end OpState4
section RunRet
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

theorem vrun_bind_ret {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    {s s1 : FusedS} {v : Y} (h : TauTo (VRun ctx (ITree.bind t k) s) (Ret (s1, v))) :
    ∃ s' a, TauTo (VRun ctx t s) (Ret (s', a)) ∧ TauTo (VRun ctx (k a) s') (Ret (s1, v)) := by
  rw [VRun_bind] at h
  obtain ⟨⟨s', a⟩, h1, h2⟩ := tauTo_bind_ret_inv4 h
  exact ⟨s', a, h1, h2⟩

theorem vrun_ret_ret {ctx : CallE ~> CFGtop} {X : Type} {x : X} {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (Ret x) s) (Ret (s1, v))) : x = v ∧ s1 = s := by
  rw [VRun_ret] at h
  cases Equiv.Whole.RunHypF3.TauTo.ret_ret h; exact ⟨rfl, rfl⟩

theorem vrun_eou_ret {ctx : CallE ~> CFGtop} {X : Type} {r : EOU X} {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (EOU_to_itree r : CFGtop X) s) (Ret (s1, v))) : r = raise_ret v ∧ s1 = s := by
  cases r with
  | raise_ret x =>
    obtain ⟨rfl, rfl⟩ := vrun_ret_ret (ctx := ctx) (x := x) h; exact ⟨rfl, rfl⟩
  | raise_ub m =>
    have e : (EOU_to_itree (raise_ub m) : CFGtop X) = raiseUB m := rfl
    rw [e, VRun_raiseUB] at h
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim
  | _ =>
    simp only [EOU_to_itree, raise, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', VRun, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_mrec_bind, interp_vis,
      interp_state_vis, interp_state_bind, interp_bind, subevent, ReSum.resum,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq,
      bind_ret_l, bind_vis, bind_bind, fused_trigger, ITree.trigger] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem vrun_lread_ret {ctx : CallE ~> CFGtop} {x : raw_id} {s s1 : FusedS} {v : dvalue}
    (h : TauTo (VRun ctx (Vis (lrE x) Ret) s) (Ret (s1, v))) : Maps.lookup x (locals s) = some v := by
  have hk := KeepS.lread ctx x s s1 v h; subst hk
  cases hl : Maps.lookup x (locals s1) with
  | some w =>
    rw [VRun_read ctx x Ret s1 w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s1
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem vrun_gread_ret {ctx : CallE ~> CFGtop} {x : raw_id} {s s1 : FusedS} {v : dvalue}
    (h : TauTo (VRun ctx (Vis (glE (GlobalRead x)) Ret) s) (Ret (s1, v))) :
    Maps.lookup x (globals s) = some v := by
  have hk := KeepS.gread ctx x s s1 v h; subst hk
  cases hl : Maps.lookup x (globals s1) with
  | some w =>
    rw [VRun_gread ctx x Ret s1 w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s1
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim
end RunRet
section LibRun
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Equiv.Sim.Call
set_option linter.unusedSimpArgs false

theorem denote_intrCall_eq (id : instr_id) (dt : dtyp) (n : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some fam)
    (hfa : ann_fun_attributes anns = []) (k : Unit → CFGtop Unit) :
    ∃ msg, ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) va) k =
      ITree.bind (denote_call_args args msg)
        (fun vs => Vis (intrE (Intrinsic dt n vs va)) (fun y => ITree.bind (callPost id dt anns md y) k)) := by
  refine ⟨set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
    string% ": Call argument violates noundef.", ?_⟩
  simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
  congr 1; funext vs
  simp only [intrinsic, ITree.trigger, bind_vis, bind_ret_l, callPost, hfa, bind_bind, intrE]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

set_option linter.unusedSimpArgs false in
theorem VRun_intr_inv (ctx : CallE ~> CFGtop) {R : Type} (t : dtyp) (f : string) (args : List (dtyp × dvalue))
    (va : Option _) (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam)
    (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (r : FusedS × R)
    (h : TauTo (VRun ctx (Vis (intrE (Intrinsic t f args va)) k) s) (Ret r)) :
    ∃ σ' x, Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f args va)) s.1 = .raise_ret (σ', x) ∧
      TauTo (VRun ctx (k x) (σ', s.2)) (Ret r) := by
  cases hr : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f args va)) s.1 with
  | raise_ret p =>
    obtain ⟨σ', x⟩ := p
    exact ⟨σ', x, rfl, Equiv.Whole.RunHypF3.TauTo.ret_of (Equiv.Sim.VIntr.VRun_intr_runMemE ctx t f args va fam hf hfam k s σ' x hr) h⟩
  | raise_ub m =>
    exfalso
    have h2 := Equiv.Whole.RunHypF3.TauTo.ret_of (Equiv.Sim.VIntr.VRun_intr_runMemE_ub ctx t f args va fam hf hfam k s m hr) h
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h2
  | _ =>
    exfalso
    obtain ⟨m, rest⟩ := s
    have hm := Equiv.Ops.memM_interp_eq_runMemE (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) m
    simp only at hr
    rw [hr] at hm
    simp only [VRun, intrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      handle_intrinsics,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_intrinsic, on_mem, handle_intrinsic,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    rcases hfam with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.named_intrinsic_semantics, hf,
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_semantics] at h <;>
    simp only [interp_vis, interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, case_,
      interp_vellvm_h, fused_intrinsic, on_mem, handle_intrinsic, Vellvm.Semantics.Handlers.E_trigger,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h <;>
    rw [hm] at h <;>
    simp only [EOU_to_itree, raise, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    all_goals exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h

theorem metadata_range_posOnly : ∀ (md : List (metadata dtyp)), Equiv.Corr.mdPosOnly md = true →
    metadata_range md = none
  | [], _ => rfl
  | m :: md, h => by
    simp only [Equiv.Corr.mdPosOnly, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := metadata_range_posOnly md (by simpa [Equiv.Corr.mdPosOnly] using h2)
    cases m <;> simp at h1
    simpa [metadata_range, Vellvm.Utils.ListUtil.find_option] using ih

/-- The arguments of a call whose operands are F4 atoms with at most `immarg`: their run keeps the
state and returns each argument's type with its value. -/
theorem callArgs_run (ctx : CallE ~> CFGtop) (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    ∀ (s s1 : FusedS) (vs : List (dtyp × dvalue)),
    TauTo (VRun ctx (denote_call_args args msg) s) (Ret (s1, vs)) →
    s1 = s ∧ ∃ dvs, vs = callArgs args dvs ∧
      dvs.length = args.length ∧
      ∀ p v, (p, v) ∈ args.zip dvs → TauTo (VRun ctx (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, v))
  | [], _, s, s1, vs, h => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at h
    obtain ⟨rfl, rfl⟩ := vrun_ret_ret h
    exact ⟨rfl, [], rfl, rfl, fun _ _ h => by cases h⟩
  | ((t, e), at') :: args, hA, s, s1, vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l] at h
    obtain ⟨s2, v, h1, h2⟩ := vrun_bind_ret h
    have hs2 : s2 = s := KeepS.atom4 ctx gl t e (by simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hte; exact hte.2) s s2 v h1
    subst hs2
    obtain ⟨s3, vs', h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨hvs, hs1⟩ := vrun_ret_ret h4
    subst hvs hs1
    obtain ⟨hs3, dvs, hdv, hlen, hF⟩ := callArgs_run ctx gl msg args hA s2 _ vs' h3
    subst hs3 hdv
    refine ⟨rfl, v :: dvs, rfl, by simp [hlen], fun p w hm => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; exact h1
    · exact hF p w hm

/-- `handle_intrinsicM` returns a value, never an exception. -/
theorem intr_inr (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _) (σ σ' : state)
    (x : exc ⊕ dvalue)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f args va)) σ = .raise_ret (σ', x)) :
    ∃ v, x = .inr v := by
  have key : ∀ {X : Type} (c : memM X) (r : dvalue) (σ : state),
      Equiv.Ops.runMemE (c >>= fun _ => (pure (Sum.inr r : exc ⊕ dvalue) : memM _)) σ = .raise_ret (σ', x) →
      ∃ v, x = .inr v := by
    intro X c r σ h
    rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
    cases h1 : Equiv.Ops.runMemE c σ with
    | raise_ret p => rw [h1] at h; cases h; exact ⟨r, rfl⟩
    | _ => rw [h1] at h; cases h
  simp only [handle_intrinsicM] at h
  rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
  cases h1 : Equiv.Ops.runMemE (lift (Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base
      (List.map Prod.snd args)) : memM _) σ with
  | raise_ret p =>
    rw [h1] at h
    obtain ⟨σ1, bs⟩ := p
    change Equiv.Ops.runMemE _ σ1 = _ at h
    split at h
    all_goals first
      | exact key _ _ _ h
      | (rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
         cases h2 : Equiv.Ops.runMemE (handle_malloc bs 8 : memM _) σ1 with
         | raise_ret p => rw [h2] at h; cases h; exact ⟨_, rfl⟩
         | _ => rw [h2] at h; cases h)
      | cases h
  | _ => rw [h1] at h; cases h


open Vellvm.Semantics.InterpretationStack in
theorem libIntr_run_inv' {q : mcfg dtyp} (F : Equiv.Whole.RunHypF3.FTab)
    (i : Equiv.Whole.RunHypF3.VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (s s' : FusedS) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i va) s () s') :
    ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
      (σ' : state) (v : dvalue),
      i = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) ∧
      dvs.length = args.length ∧
      (∀ p w, (p, w) ∈ args.zip dvs →
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, w))) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (Equiv.Sim.Call.callArgs args dvs) va)) s.1 =
        .raise_ret (σ', Sum.inr v) ∧
      s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  obtain ⟨⟨id, ins⟩, md⟩ := i
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨dt, args, anns, obs, hins, hnone⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  subst hins
  obtain ⟨fam, hfam⟩ := Option.ne_none_iff_exists'.1 hnone
  have hq : Equiv.Corr.f4frD? fr q = true := hD
  have hok := Equiv.Corr.defOkD4_of_f4frD hq hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hb := hok.1.1.2 vb hvb
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨hins4, hmdp⟩ := hb.1.2 _ him
  have hc : Equiv.Corr.callOkD4 (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q) (Equiv.Corr.declNamesD q)
      (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) id
      (INSTR_Call (dt, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    cases id <;> exact hins4
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hc
  have hobs : obs = [] := List.isEmpty_iff.1 hc.1.1.1.1.1.1.2
  subst hobs
  have hargs := hc.1.1.1.1.1.2
  have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
    have h := hc.1.1.1.1.2
    rw [List.all_eq_true] at h ⊢
    intro a ha; have h1 := h a ha
    cases a <;> first | rfl | (simp at h1) | skip
    all_goals (rename_i t; cases t <;> first | rfl | exact h1)
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
  have hra : (ann_ret_attributes anns).isEmpty = true := by
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
  have hmd := metadata_range_posOnly md hmdp
  have hmemF : MemFam fam := by
    have hmem : Name n ∈ Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q := by
      exact List.contains_iff_mem.1 hc.1.1.1.1.1.1.1.1
    have hdecl := List.contains_iff_mem.1 (Equiv.Sim.HeapCallDecF4.intr_declared hq hmem hnone)
    obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
    have hok : Equiv.Corr.declOkD vd = true :=
      List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hq) vd hvd
    have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
      simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
    by_cases hm : n = string.ofString "malloc"
    · subst hm; rw [Equiv.Sim.MallocSim4.lookup_malloc] at hfam; cases hfam; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hf : n = string.ofString "free"
    · subst hf; rw [Equiv.Sim.FreeSim4.lookup_free] at hfam; cases hfam; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hs := Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hl hnone ⟨hm, hf⟩
    simp only [Equiv.Corr.memIntr?, hfam] at hs
    cases fam <;> simp at hs <;> simp [MemFam]
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  obtain ⟨msg, heq⟩ := denote_intrCall_eq id dt n args anns md va fam hfam hfa (fun _ => Ret ())
  rw [heq, VRun_bind] at h0
  obtain ⟨⟨s1, vs⟩, ha, hk⟩ := tauTo_bind_ret_inv4 h0
  obtain ⟨rfl, dvs, rfl, hlen, hz⟩ := callArgs_run (mcfg_ctx F) (Equiv.Corr.globNamesD q) msg args hargs s s1 vs ha
  obtain ⟨σ', x, hr, hk2⟩ := VRun_intr_inv (mcfg_ctx F) dt n _ va fam hfam hmemF _ _ _ hk
  obtain ⟨v, rfl⟩ := intr_inr _ _ _ _ _ _ _ hr
  have hp := Equiv.Sim.Call.VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd
    (fun _ => Ret ()) (σ', s1.2) v
  simp only [VRunner, VRun_ret] at hp
  have hs := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.ret_of hp hk2)
  refine ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hz, hr, ?_⟩
  exact (Prod.mk.inj hs).1.symm

end LibRun
section ByteFromS
/-! ### Bytes after `free`/`memset`

`ByteFrom M M' W`: every byte of `M'` is a byte of `M` or a byte satisfying `W`. `free` only removes
bytes (`W = False`); `memset` writes `FillB` bytes (an `i8` or poison), which carry no pointer
aids. -/
open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.MemoryBytes (memory_byte)

/-- Every byte of `M'` is a byte of `M` or one of the bytes `W`. -/
def ByteFrom (M M' : @memory ParamsV) (W : memory_byte → Prop) : Prop :=
  ∀ z mb o, read_byte_raw_mem M' z = some (mb, o) → read_byte_raw_mem M z = some (mb, o) ∨ W mb

theorem ByteFrom.refl (M) (W : memory_byte → Prop) : ByteFrom M M W := fun _ _ _ h => .inl h

theorem ByteFrom.mono {M M' W W'} (h : ByteFrom M M' W) (hW : ∀ b, W b → W' b) : ByteFrom M M' W' :=
  fun z mb o hz => (h z mb o hz).imp_right (hW _)

theorem ByteFrom.trans {M M' M'' W} (h1 : ByteFrom M M' W) (h2 : ByteFrom M' M'' W) : ByteFrom M M'' W := by
  intro z mb o h
  rcases h2 z mb o h with h | h
  · exact h1 z mb o h
  · exact .inr h

theorem write_byte_from (s : VState) (p : VPtr) (b : memory_byte) {s' : VState} {u : Unit}
    (h : runMemE (Write_byte p b) s = .raise_ret (s', u)) :
    ByteFrom (memV s) (memV s') (· = b) := by
  obtain ⟨a, pr⟩ := p
  cases hr : read_byte_raw_mem (memV s) a with
  | none =>
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
  | some q =>
    obtain ⟨mb, aid⟩ := q
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, set_byte_raw, read_byte_raw_mem, get_mem, upd_mem, app_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
    split at h
    · cases h
      intro z mb' o hz
      simp only [memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add'] at hz ⊢
      split at hz
      · cases hz; exact .inr rfl
      · exact .inl hz
    · cases h

theorem loop_write_from (W : memory_byte → Prop)
    (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (l : List (VPtr × memory_byte)) (s : VState) {s' : VState} {u : Unit}, (∀ p ∈ l, W p.2) →
    runMemE (Vellvm.Utils.ListUtil.loop_monad f l) s = .raise_ret (s', u) →
    ByteFrom (memV s) (memV s') W
  | [], s, s', u, _, h => by
    simp [Vellvm.Utils.ListUtil.loop_monad, runMemE] at h
    cases h; exact ByteFrom.refl _ _
  | x :: l, s, s', u, hl, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    change runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f x) _) s = _ at h
    rw [runMemE_bind, hf] at h
    cases hw : runMemE (Write_byte x.1 x.2) s with
    | raise_ret p =>
      rw [hw] at h
      obtain ⟨s1, u1⟩ := p
      have h1 := write_byte_from s x.1 x.2 hw
      have h1' : ByteFrom (memV s) (memV s1) W := fun z mb o hz => by
        rcases h1 z mb o hz with h | h
        · exact .inl h
        · exact .inr (h ▸ hl x List.mem_cons_self)
      exact h1'.trans (loop_write_from W f hf l s1 (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h)
    | _ => rw [hw] at h; cases h

theorem write_bytes_from (W : memory_byte → Prop) (s : VState) (p : VPtr) (bs : List memory_byte)
    {s' : VState} {u : Unit} (hW : ∀ b ∈ bs, W b)
    (h : runMemE (write_bytes p bs) s = .raise_ret (s', u)) :
    ByteFrom (memV s) (memV s') W := by
  obtain ⟨a, pr⟩ := p
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq] at h
  change runMemE _ s = _ at h
  rw [zip_acc_eq] at h
  exact loop_write_from W _ (fun x => by cases x; rfl) _ s (fun q hq => hW _ (List.of_mem_zip hq).2) h

/-- Bytes with no pointer aids: `memset`'s fill bytes. -/
def FillB (b : memory_byte) : Prop :=
  (∃ v, b = .BYTE_I v) ∨ b = Vellvm.Semantics.MemoryBytes.poison_memory_byte

theorem memset_ptr (s : VState) (d : VPtr) (byte : memory_byte) (n : N) (vb : Bool) (hfb : FillB byte)
    {s' : VState} {u : Unit} (h : runMemE (memset d byte n vb) s = .raise_ret (s', u)) :
    ByteFrom (memV s) (memV s') FillB :=
  write_bytes_from FillB _ d _ (fun b hb => by
    simp only [Equiv.Ops.repeatN_eq] at hb
    rw [List.eq_of_mem_replicate hb]; exact hfb) h

theorem memset_from (s : VState) (args : List Vellvm.Semantics.DynamicValues.dvalue_base) {s' : VState} {u : Unit}
    (h : runMemE (handle_memset args) s = .raise_ret (s', u)) :
    ByteFrom (memV s) (memV s') FillB := by
  unfold handle_memset at h
  split at h
  · rename_i dst val len vsz vol
    have hfb : ∀ v : Vellvm.Numeric.Integers.bit_int 8, FillB (.BYTE_I v) := fun _ => .inl ⟨_, rfl⟩
    have hfp : FillB Vellvm.Semantics.MemoryBytes.poison_memory_byte := .inr rfl
    cases val with
    | DVALUE_I sz v =>
      by_cases h8 : Pos.eqb sz 8 = true
      · simp only [h8, ↓reduceIte] at h
        cases len with
        | DVALUE_I _ l =>
          simp only [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.AllocaAux.runMemE_pure, Equiv.Ops.AllocaAux.EOU_bind_ret] at h
          cases dst with
          | DVALUE_Pointer d => exact memset_ptr _ d _ _ _ (hfb _) h
          | DVALUE_Poison =>
            simp only at h
            split at h
            · cases h; exact ByteFrom.refl _ _
            · cases h
          | _ => cases h
        | _ => cases h
      · simp only [h8] at h; cases h
    | DVALUE_Poison =>
      simp only at h
      cases len with
      | DVALUE_I _ l =>
        simp only [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.AllocaAux.runMemE_pure, Equiv.Ops.AllocaAux.EOU_bind_ret] at h
        cases dst with
        | DVALUE_Pointer d => exact memset_ptr _ d _ _ _ hfp h
        | DVALUE_Poison =>
          simp only at h
          split at h
          · cases h; exact ByteFrom.refl _ _
          · cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  · cases h

theorem free_from (s : VState) (args : List Vellvm.Semantics.DynamicValues.dvalue_base) {s' : VState} {u : Unit}
    (h : runMemE (handle_free args) s = .raise_ret (s', u)) :
    ByteFrom (memV s) (memV s') (fun _ => False) := by
  have hptr : ∀ (addr : Z) pr, runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ret (s', u) →
      ByteFrom (memV s) (memV s') (fun _ => False) := by
    intro addr pr h
    by_cases h0 : addr.toInt = 0
    · rw [Equiv.Ops.HeapSite.handle_free_zero s addr pr h0] at h
      cases h; exact ByteFrom.refl _ _
    · cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) with
      | none =>
        obtain ⟨e, he⟩ := Equiv.Ops.runMemE_free_none s addr pr h0 hl
        rw [he] at h; cases h
      | some blk =>
        rw [Equiv.Ops.runMemE_free_some s addr pr h0 blk hl] at h
        cases h
        intro z mb o hz
        left
        simp only [memV, Equiv.Ops.VState.freeHeap, Equiv.Ops.read_free_block_memory] at hz
        split at hz
        · cases hz
        · exact hz
  match args, h with
  | [.DVALUE_Pointer (addr, pr)], h => exact hptr addr pr h
  | [.DVALUE_Poison], h => cases h
  | args, h =>
    unfold handle_free at h
    split at h
    · rename_i p; exact hptr p.1 p.2 (by unfold handle_free; exact h)
    · cases h
    · cases h

/-- A unit memory computation followed by `pure (.inr r)`: the computation returned. -/
theorem runMemE_then_inr {c : memM Unit} {r v : dvalue} {σ σ' : VState}
    (h : runMemE (c >>= fun _ => (pure (Sum.inr r : exc ⊕ dvalue) : memM _)) σ = .raise_ret (σ', .inr v)) :
    runMemE c σ = .raise_ret (σ', ()) ∧ v = r := by
  rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
  cases h1 : runMemE c σ with
  | raise_ret p =>
    rw [h1] at h; obtain ⟨σ1, ⟨⟩⟩ := p; cases h; exact ⟨rfl, rfl⟩
  | _ => rw [h1] at h; cases h

open Vellvm.Semantics.IntrinsicsDefinitions in
/-- **`handle_intrinsicM` of a family other than `memcpy`/`memmove`/`malloc`** (so `memset` or
`free` in F4) writes only `FillB` bytes and returns `NONE`. -/
theorem intr_from (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _) (σ σ' : VState)
    (v : dvalue)
    (hcp : lookup_intrinsic f ≠ some .Intr_memcpy) (hmv : lookup_intrinsic f ≠ some .Intr_memmove)
    (hml : lookup_intrinsic f ≠ some .Intr_malloc)
    (h : runMemE (handle_intrinsicM (IntrinsicE.Intrinsic t f args va)) σ = .raise_ret (σ', .inr v)) :
    ByteFrom (memV σ) (memV σ') FillB ∧ v = Vellvm.Semantics.Implementations.Memory.NONE := by
  simp only [handle_intrinsicM] at h
  rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
  cases h1 : runMemE (lift (Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base
      (List.map Prod.snd args)) : memM _) σ with
  | raise_ret p =>
    rw [h1] at h
    obtain ⟨σ1, bs⟩ := p
    have hσ1 : σ1 = σ := by
      revert h1; cases Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (List.map Prod.snd args) <;>
        intro h1 <;> first | (cases h1; rfl) | cases h1
    subst hσ1
    change runMemE _ σ1 = _ at h
    split at h
    · exact absurd ‹_› hcp
    · exact absurd ‹_› hmv
    · obtain ⟨h2, rfl⟩ := runMemE_then_inr h
      exact ⟨memset_from _ _ h2, rfl⟩
    · exact absurd ‹_› hml
    · obtain ⟨h2, rfl⟩ := runMemE_then_inr h
      exact ⟨(free_from _ _ h2).mono (fun _ h => h.elim), rfl⟩
    · cases h
  | _ => rw [h1] at h; cases h
end ByteFromS
end LibInv

open Vellvm.Semantics.InterpretationStack in
/-- **Vellvm's run of a library intrinsic call, inverted**.
A terminating run (`RunsTo`) of an `InF4D` call `i` of the intrinsic `n` (`libIntr? i = some n`:
`malloc`, `free` or an `llvm.mem*`) evaluates each argument `p` to its `dvs` entry with the state
unchanged (`denote_exp'` at `p`'s type runs to `Ret (s, w)`), runs `handle_intrinsicM` on `s`'s
memory to a value `v` (`raise_ret`; UB, errors and OOM do not reach `Ret`), and writes `v` to the
call's local (`callWrite`; nothing for `IVoid`). Shared with `localsInLogG_lib4_transfer`.
The helpers are in `LibInv`. -/
theorem libIntr_run_inv {q : mcfg dtyp} (F : Equiv.Whole.RunHypF3.FTab)
    (i : Equiv.Whole.RunHypF3.VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (s s' : FusedS) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i va) s () s') :
    ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
      (σ' : state) (v : dvalue),
      i = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) ∧
      dvs.length = args.length ∧
      (∀ p w, (p, w) ∈ args.zip dvs →
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, w))) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (Equiv.Sim.Call.callArgs args dvs) va)) s.1 =
        .raise_ret (σ', Sum.inr v) ∧
      s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  exact LibInv.libIntr_run_inv' F i va s s' n hli hD hi hrun

open Equiv.Whole.RelF3 in
/-- **A library-call step keeps `LocalsInLogG` and `MemInLogG`, from its effect**:
`RelF4Walk.localsInLogG_step4`'s five-premise form, with one more alternative in `hbyte` for
`memcpy`/`memmove`: a new byte may be a copy of an old byte `(mb, some aid1)` of a `logG` block,
whose aids `hMLG` puts in `logG`. -/
theorem localsInLogG_libGen {q : mcfg dtyp} {ex : Option local_id}
    (x : VPos) (c : code dtyp) (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE)
    (hgl : globals st' = globals x.st) (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hfresh : ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠ some (mb, some aid))
    (hleaf : ∀ i v, Maps.lookup i (locals st') = some v → ex ≠ some i → ∀ aid ∈ RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true)
    (hbyte : ∀ a mb aid0, read_byte_raw_mem st'.1.state_memory_stack.Memory_stack_memory a =
        some (mb, some aid0) →
      read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) ∨
      (∃ a' aid1, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a' =
        some (mb, some aid1) ∧ (GlueF4.logG q x aid1).isSome = true) ∨
        ∀ aid ∈ GlueF4.mbAids mb,
          (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
          (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x) :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  have hgE : ∀ aid, GlueF4.globalLogE q (nextPos x c st' log') aid = GlueF4.globalLogE q x aid := by
    intro aid; simp only [GlueF4.globalLogE, nextPos, hgl]
  have hor : ∀ (u v : Option Equiv.Whole.RunHypF3.LogE), (u.or v).isSome = (u.isSome || v.isSome) := by
    intro u v; cases u <;> cases v <;> rfl
  have hG' : ∀ aid, (GlueF4.logG q (nextPos x c st' log') aid).isSome =
      ((log' aid).isSome || (GlueF4.globalLogE q x aid).isSome) := by
    intro aid; simp only [GlueF4.logG, hor, hgE]; rfl
  have hG : ∀ aid, (GlueF4.logG q x aid).isSome =
      ((x.log aid).isSome || (GlueF4.globalLogE q x aid).isSome) := by
    intro aid; simp only [GlueF4.logG, hor]
  have hextS : ∀ aid, (x.log aid).isSome = true → (log' aid).isSome = true := by
    intro aid h
    cases hx : x.log aid with
    | none => rw [hx] at h; cases h
    | some le => rw [hext aid le hx]; rfl
  have hmono : ∀ aid, (GlueF4.logG q x aid).isSome = true →
      (GlueF4.logG q (nextPos x c st' log') aid).isSome = true := by
    intro aid h
    rw [hG, Bool.or_eq_true] at h
    rw [hG', Bool.or_eq_true]
    exact h.imp_left (hextS aid)
  have hsrc : ∀ aid, ((∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧
      aid ∈ RelF3.dvAids u) ∨ (GlueF4.globalLogE q x aid).isSome = true ∨
      (log' aid).isSome = true) → (GlueF4.logG q (nextPos x c st' log') aid).isSome = true := by
    intro aid h
    rcases h with ⟨y, u, hy, hey, hu⟩ | h | h
    · exact hmono aid (hLG y u hy hey aid hu)
    · rw [hG', Bool.or_eq_true]; exact .inr h
    · rw [hG', Bool.or_eq_true]; exact .inl h
  refine ⟨fun i v hv hi aid ha => hsrc aid (hleaf i v hv hi aid ha),
    fun a mb aid0 hr h0 aid ha => ?_⟩
  rcases hbyte a mb aid0 hr with hr0 | ⟨a', aid1, hr1, h1⟩ | hnil
  · have h0' : (GlueF4.logG q x aid0).isSome = true := by
      rw [hG', Bool.or_eq_true] at h0
      rw [hG, Bool.or_eq_true]
      rcases h0 with h | h
      · rcases hfresh aid0 h with h' | h'
        · exact .inl h'
        · exact absurd hr0 (h' a mb)
      · exact .inr h
    exact hmono aid (hMLG a mb aid0 hr0 h0' aid ha)
  · exact hmono aid (hMLG a' mb aid1 hr1 h1 aid ha)
  · exact hsrc aid (hnil aid ha)

/-! ### `memcpy`/`memmove`'s copied bytes

A copied byte is an old byte that the source pointer's provenance may access
(`MemTransferKept.intrTransfer_kept`). The source operand is an F4 atom (`callOkD4`): a non-`argv`
local, whose pointers have provenance `some [aid]` with `aid` in `logG` (`hLv`, `LocalsInLogG`), or
`some []`; a global, whose pointer has provenance `some [aid]` (`hgp`, from `GlobalsLog`) with `aid` in
`logG`'s global clause; or a literal (`null`, `zeroinitializer`, `undef`/`poison`), of provenance
`some []`. A byte of owner `none` is excluded by `MemRel.bytesV`, so its owner is that `aid`. -/

open Equiv.Whole.RelF3 in
theorem atomVal4_ptr_origin (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (t : Option dtyp) (e : exp dtyp)
    (sp : Equiv.Bridge.VPtr)
    (h : Equiv.Sim.LocalsLive4.atomVal4 l genv t e = some (DVALUE_Base (DVALUE_Pointer sp))) :
    sp.2 = some [] ∨ (∃ y v', Equiv.Corr.mentionsD y e = true ∧ Maps.lookup y l = some v' ∧
      sp ∈ dvPtrs v') ∨
    (∃ g, e = EXP_Ident (ID_Global g) ∧ Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer sp))) := by
  have hsp : sp ∈ dvPtrs (DVALUE_Base (DVALUE_Pointer sp)) := by simp [dvPtrs]
  unfold Equiv.Sim.LocalsLive4.atomVal4 at h
  split at h
  · exact .inr (.inr ⟨_, rfl, h⟩)
  unfold Equiv.Sim.InstrF3.atomVal3 at h
  split at h
  · cases h; exact .inl rfl
  cases e with
  | EXP_Struct es =>
    simp only [Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, hc⟩ := h
    unfold canonicalize_agg at hc; split at hc
    · cases hc
    · split at hc <;> cases hc
  | EXP_Array es =>
    simp only [Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, hc⟩ := h
    unfold canonicalize_agg at hc; split at hc
    · cases hc
    · split at hc <;> cases hc
  | EXP_Vector es =>
    simp only [Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, hc⟩ := h
    unfold canonicalize_agg at hc; split at hc
    · cases hc
    · split at hc <;> cases hc
  | EXP_Cstring es =>
    simp only [Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, hc⟩ := h
    cases hc
  | _ =>
    rcases ptrOrigin_atomVal2 l t _ _ h (fun fs => ⟨nofun, nofun, nofun, nofun⟩) sp hsp with h | h
    · exact .inl h
    · exact .inr (.inl h)


open Equiv.Whole.RelF3 in
theorem logG_of_globalLogE {q : mcfg dtyp} {x : VPos} {aid : N}
    (h : (GlueF4.globalLogE q x aid).isSome = true) : (GlueF4.logG q x aid).isSome = true := by
  simp only [GlueF4.logG]; cases x.log aid <;> simp [h]

open Equiv.Whole.RelF3 in
theorem globalLogE_of_ptr {q : mcfg dtyp} {x : VPos} {g : global_id} {sp : Equiv.Bridge.VPtr} {aid : N}
    (hg : g ∈ Equiv.Corr.globNamesD q)
    (hl : Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer sp)))
    (ha : sp.2 = some [aid]) : (GlueF4.globalLogE q x aid).isSome = true := by
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hg
  obtain ⟨gl, hgl, rfl⟩ := hg
  simp only [GlueF4.globalLogE, List.findSome?_isSome_iff]
  refine ⟨gl, hgl, ?_⟩
  obtain ⟨a1, a2⟩ := sp; simp only at ha; subst ha
  simp [hl, Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]

open Equiv.Whole.RelF3 in
/-- The owner of a byte that a pointer of provenance `some []` or `some [aid]` (with `aid` in `logG`)
may access: it is not a wildcard (`MemRel.bytesV`), so it is `aid`. -/
theorem owner_logged {q : mcfg dtyp} {x : VPos} {μ : MemMap} {mem : Mem}
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem) {sp : Equiv.Bridge.VPtr} {z : Z} {mb o}
    (hsp : sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧ (GlueF4.logG q x aid).isSome = true)
    (hr : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory z = some (mb, o))
    (hac : Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true) :
    ∃ aid1, o = some aid1 ∧ (GlueF4.logG q x aid1).isSome = true := by
  cases o with
  | none =>
    exfalso
    rcases hMF.inv.rel.bytesV z mb none hr with ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
  | some aid1 =>
    refine ⟨aid1, rfl, ?_⟩
    rcases hsp with h | ⟨aid, h, hl⟩
    · rw [h] at hac
      simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    · rw [h] at hac
      simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
      have e : aid1 = aid := by
        rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac; exact Equiv.Bridge.Num.N_toNat_inj hac
      exact e ▸ hl


open Equiv.Whole.RelF3 Equiv.Sim.InstrF2 LibInv in
/-- `atomVal4_ptr_origin` from a run: an F4 atom (`atomD4`) whose run (`denote_exp'`) returns a
pointer `sp` is `null`-like (provenance `some []`), a local's value that `sp` occurs in, or `@g`'s
value. -/
theorem atomRun_ptr_origin {ctx : CallE ~> CFGtop} {gl : List global_id} {t : dtyp} {e : exp dtyp}
    {s s1 : FusedS} {sp : Equiv.Bridge.VPtr} (hat : Equiv.Corr.atomD4 gl e = true)
    (h : TauTo (VRun ctx (denote_exp' (some t) e) s) (Ret (s1, DVALUE_Base (DVALUE_Pointer sp)))) :
    sp.2 = some [] ∨ (∃ y v', Equiv.Corr.mentionsD y e = true ∧ Maps.lookup y (locals s) = some v' ∧
      sp ∈ dvPtrs v') ∨
    (∃ g, e = EXP_Ident (ID_Global g) ∧
      Maps.lookup g (globals s) = some (DVALUE_Base (DVALUE_Pointer sp))) := by
  have hs : s1 = s := KeepS.atom4 ctx gl t e hat s s1 _ h
  subst hs
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at h; exact .inr (.inr ⟨g, rfl, vrun_gread_ret h⟩)
    | ID_Local y =>
      rw [denote_exp'_local] at h
      exact atomVal4_ptr_origin _ _ (some t) _ sp (by
        exact vrun_lread_ret h)
  | EXP_Integer n =>
    rw [denote_exp'_int] at h
    obtain ⟨hr, -⟩ := vrun_eou_ret h
    exact atomVal4_ptr_origin _ _ (some t) _ sp (by
      simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, atomVal2,
        Equiv.Sim.VInstr.atomVal, hr])
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at h; cases (vrun_ret_ret h).1
    · rw [denote_exp'_true] at h; cases (vrun_ret_ret h).1
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at h
    obtain ⟨heq, -⟩ := vrun_ret_ret h
    exact atomVal4_ptr_origin _ _ (some t) _ sp (by rw [← heq]; rfl)
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at h
    obtain ⟨hr, -⟩ := vrun_eou_ret h
    exact atomVal4_ptr_origin _ _ (some t) _ sp (by
      simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, atomVal2, hr])
  | EXP_Undef =>
    rw [denote_exp'_undef] at h
    obtain ⟨heq, -⟩ := vrun_ret_ret h
    exact atomVal4_ptr_origin _ _ (some t) _ sp (by rw [← heq]; rfl)
  | EXP_Poison =>
    rw [denote_exp'_poison] at h
    obtain ⟨heq, -⟩ := vrun_ret_ret h
    exact atomVal4_ptr_origin _ _ (some t) _ sp (by rw [← heq]; rfl)
  | EXP_Struct es =>
    rw [denote_exp'_struct] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    obtain ⟨heq, -⟩ := vrun_ret_ret h2
    unfold canonicalize_agg at heq; split at heq
    · cases heq
    · split at heq <;> cases heq
  | EXP_Array es =>
    rw [denote_exp'_array] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    obtain ⟨heq, -⟩ := vrun_ret_ret h2
    unfold canonicalize_agg at heq; split at heq
    · cases heq
    · split at heq <;> cases heq
  | EXP_Vector es =>
    rw [denote_exp'_vector] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    obtain ⟨heq, -⟩ := vrun_ret_ret h2
    unfold canonicalize_agg at heq; split at heq
    · cases heq
    · split at heq <;> cases heq
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    cases (vrun_ret_ret h2).1
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD] at hat

open Equiv.Whole.RelF3 in
/-- The source operand of a `memcpy`/`memmove` call: a pointer it evaluates to has provenance
`some []`, or `some [aid]` with `aid` in `logG` (a non-`argv` local by `hLv`/`hLG`, a global by
`hgp`). -/
theorem srcPtr_logged {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {t : dtyp} {e : exp dtyp} {sp : Equiv.Bridge.VPtr}
    {ctx : CallE ~> CFGtop} {s1 : FusedS}
    (hval : TauTo (VRun ctx (denote_exp' (some t) e) x.st) (Ret (s1, DVALUE_Base (DVALUE_Pointer sp))))
    (hat : Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) (t, e) = true)
    (hme : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hLG : LocalsInLogG q x ex)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid]) :
    sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧ (GlueF4.logG q x aid).isSome = true := by
  have hat4 : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) e = true := by
    simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hat; exact hat.2
  rcases atomRun_ptr_origin hat4 hval with h | ⟨y, v', hm, hl, hp⟩ | ⟨g, rfl, hl⟩
  · exact .inl h
  · have hey : ex ≠ some y := fun h => by rw [hme y h] at hm; cases hm
    rcases hLv y v' hl sp hp with ⟨aid, ha⟩ | h
    · exact .inr ⟨aid, ha, hLG y v' hl hey aid (LiveBridgeF3.mem_dvAids_of_mem_dvPtrs ha hp)⟩
    · exact .inl h
  · have hg : g ∈ Equiv.Corr.globNamesD q := by
      simp [Equiv.Corr.tatomD4, Equiv.Corr.atomD4] at hat; exact hat.2
    obtain ⟨p, aid, hl', ha⟩ := hgp g hg
    rw [hl] at hl'; cases hl'
    exact .inr ⟨aid, ha, logG_of_globalLogE (globalLogE_of_ptr hg hl ha)⟩


/-- `@g`'s pointer has provenance `some [aid]` (`GlobalsInv`, `GlobalsLog`): `localsInLogG_lib4`'s
`hgp` in `walk_lib_ok4`. -/
theorem globalsProv_of_log {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {s0 : St} {mem : Mem}
    {st : FusedS} (hG : GlobalsInv μ q genv s0) (hGLog : GlueF4.GlobalsLogInv μ q genv mem)
    (hgl : globals st = genv) :
    ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid] := by
  intro g hg
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hg
  obtain ⟨vg, hvg, rfl⟩ := hg
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hvg
  obtain ⟨pv, -, hpv, -, -⟩ := hG k vg hk
  obtain ⟨aid, -, -, ha, -⟩ := hGLog.1 vg hvg pv hpv
  refine ⟨pv, aid, by rw [hgl]; exact hpv, ?_⟩
  obtain ⟨a1, a2⟩ := pv
  simp only [Equiv.Bridge.VPtr.aid?] at ha
  split at ha <;> simp_all

open Equiv.Whole.RelF3 in
/-- **The `memcpy`/`memmove` case of `localsInLogG_lib4`**. By `libIntr_run_inv` the call is `IVoid`
(`memIntrCallOk`), so the locals and globals are kept and `logAfterLib` keeps the log. A byte after the
call is an old byte, or a copy of an old byte that the source pointer may access (`intrTransfer_kept`),
whose owner is in `logG` by `srcPtr_logged` and `owner_logged`. Same premises as `localsInLogG_lib4`,
plus the family and `hgp` (an `@g` pointer has provenance `some [aid]`: `GlobalsLog`). -/
theorem localsInLogG_lib4_transfer {q : mcfg dtyp} {ex : Option local_id} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove) :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hzr, hrM, rfl⟩ :=
    libIntr_run_inv (q := q) F i x.top.va x.st st' n hli hD hi hrun
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  have hnm : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free" := by
    have hm : (string% "malloc") = string.ofString "malloc" := by decide +kernel
    have hf : (string% "free") = string.ofString "free" := by decide +kernel
    constructor <;> rintro rfl
    · rw [← hm, Equiv.Ops.heap_names_intrinsic.1] at hn; rcases hn with h | h <;> cases h
    · rw [← hf, Equiv.Ops.heap_names_intrinsic.2.1] at hn; rcases hn with h | h <;> cases h
  have hmc := memIntrCallOk_walk4 q d hD hd hvb him n hli hnm
  have hvoid : ∃ k, id = IVoid k := by
    cases id with
    | IVoid k => exact ⟨k, rfl⟩
    | IId k => simp [Equiv.Corr.memIntrCallOk] at hmc
  obtain ⟨k, rfl⟩ := hvoid
  have hco := Equiv.Corr.callOkD4_of_f4frD hD hd hvb him ⟨_, _, _, _, rfl⟩
  have hargs : ∀ a ∈ args, Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) a.1 = true := by
    intro a ha
    simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at hco
    exact (hco.1.1.1.1.1.2 a ha).1
  have hlog' : log' = x.log := by
    unfold GlueF4.logAfterLib at hlog
    simp only at hlog
    exact hlog
  subst hlog'
  have hkept := Equiv.Sim.MemTransferKept.intrTransfer_kept dt n _ x.top.va hn x.st.1 hrM
  refine localsInLogG_libGen x c _ x.log rfl (Equiv.Whole.RunHypF3.LogExt.refl _)
    (fun aid h => .inl h) ?_ ?_ hLG hMLG
  · intro j u hu hj aid ha
    exact .inl ⟨j, u, hu, hj, ha⟩
  · intro a mb aid0 hr
    rcases hkept a (mb, some aid0) hr with h | ⟨sp, hsp, z', o, hz, hac⟩
    · exact .inl h
    · right; left
      rw [Equiv.Sim.Call.callArgs, List.map_snd_zip (by simp [hlen])] at hsp
      have h1 : 1 < args.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hsp).1
      have ha1 : args[1]? = some args[1] := List.getElem?_eq_getElem h1
      have hv1 := hzr args[1] _ (List.mem_iff_getElem?.2 ⟨1, by
        rw [List.getElem?_zip_eq_some]; exact ⟨ha1, hsp⟩⟩)
      have hsrc := srcPtr_logged (x := x) (ex := ex) hv1 (hargs args[1] (List.mem_of_getElem? ha1))
        (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
          have := this.2 args[1] (List.mem_of_getElem? ha1)
          simpa using this) hLG hLv hgp
      obtain ⟨aid1, rfl, h1⟩ := owner_logged hMF hsrc hz hac
      exact ⟨z', aid1, hz, h1⟩

/-- An `EOU` bind that returns: both halves return. -/
theorem eou_bind_retL {A B : Type} {c : Vellvm.Semantics.EOU.EOU A} {k : A → Vellvm.Semantics.EOU.EOU B}
    {v : B} (h : bind c k = .raise_ret v) : ∃ a, c = .raise_ret a ∧ k a = .raise_ret v := by
  cases c <;> first | exact ⟨_, rfl, h⟩ | cases h

/-- `handle_malloc`'s pointer carries the fresh provenance `next_provenance` (both size arms). -/
theorem handle_malloc_prov (as : List dvalue_base) (al : N) (σ σ' : Equiv.Bridge.VState) (p : ptr)
    (h : Equiv.Ops.runMemE (handle_malloc as al) σ = .raise_ret (σ', p)) :
    p.2 = some [Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance] := by
  unfold handle_malloc at h
  split at h
  · rw [Equiv.Ops.runMemE_malloc_bytes] at h; cases h; rfl
  · rw [Equiv.Ops.runMemE_malloc_bytes] at h; cases h; rfl
  · cases h

/-- **`malloc` as an intrinsic returns a pointer of the fresh id**: `handle_intrinsicM`'s
`Intr_malloc` arm, run from `σ`, returns `DVALUE_Pointer (addr, some [next_provenance σ])`. -/
theorem malloc_intr_aid (dt : dtyp) (n : string) (args : List (dtyp × dvalue)) (va : Option ptr)
    (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (IntrinsicE.Intrinsic dt n args va)) σ =
      .raise_ret (σ', Sum.inr v)) :
    ∃ addr, v = DVALUE_Base (DVALUE_Pointer
      (addr, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance])) := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift, hn] at h
  obtain ⟨⟨σ1, as⟩, h1, h2⟩ := eou_bind_retL h
  have hσ : σ1 = σ := by
    cases hm : Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (List.map Prod.snd args) <;>
      rw [hm] at h1 <;> cases h1; rfl
  subst hσ
  obtain ⟨⟨σ2, p⟩, h3, h4⟩ := eou_bind_retL h2
  have hp := handle_malloc_prov _ _ _ _ _ h3
  cases h4
  exact ⟨p.1, by simp only at hp ⊢; rw [← hp]; rfl⟩

open Equiv.Whole.RelF3 in
/-- **A library call's newly logged id had no byte** (`localsInLogG_libGen`'s `hfresh`). Only
`malloc` logs (`logAfterLib`), at its result's id; by `libIntr_run_inv` and `malloc_intr_aid` that is
`next_provenance` of Vellvm's counter, which `ProvBound` makes neither mapped nor Vellvm-only, while
every byte's id is one or the other (`MemRel.bytesV`). As `RelF4Walk.localsInLogG_fresh` for
`alloca`. -/
theorem localsInLogG_libFresh {q : mcfg dtyp} {μ : MemMap} {mem : Mem} (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem) :
    ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠
        some (mb, some aid) := by
  intro aid
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
    libIntr_run_inv F i x.top.va x.st st' n hli hD hi hrun
  unfold GlueF4.logAfterLib at hlog
  split at hlog
  · rename_i y dt' f t e pa anns' obs heq
    simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
    obtain ⟨rfl, ⟨-, rfl⟩, rfl, -, -⟩ := heq
    split at hlog
    · rename_i hm
      obtain ⟨-, -, w, base, aidN, -, -, hw, hp, rfl⟩ := hlog
      intro haid
      by_cases he : aid = aidN
      · subst he
        have hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc := by
          have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
              (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := by
            simpa [GlueF4.libIntr?] using hli
          simp only [GlueF4.isMallocExp, hf] at hm
          rw [string_eqb_true' hm]; exact Equiv.Sim.MallocSim4.lookup_malloc
        obtain ⟨addr, rfl⟩ := malloc_intr_aid _ _ _ _ _ _ _ hn hσ
        simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw
        cases hw
        simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        refine .inr fun a mb hr => ?_
        rcases hMF.inv.rel.bytesV a mb _ hr with ⟨aid', h1, hvo⟩ | ⟨aid', b, base', k, h1, hb, -⟩
        · cases h1; exact hMF.inv.prov.fresh_not_vonly hvo
        · cases h1; rw [hMF.inv.prov.fresh] at hb; cases hb
      · exact .inl (by simpa [he] using haid)
    · subst hlog; exact .inl
  · subst hlog; exact .inl

/-- `handle_malloc`'s run, inverted: one size argument, a fresh heap block of poison bytes at the next
provenance, and a pointer carrying that provenance. -/
theorem handle_malloc_shape (as : List dvalue_base) (al : N) (σ σ' : Equiv.Bridge.VState) (p : ptr)
    (h : Equiv.Ops.runMemE (handle_malloc as al) σ = .raise_ret (σ', p)) :
    as.length = 1 ∧ ∃ bytes, (∀ b ∈ bytes, b = Vellvm.Semantics.MemoryBytes.poison_memory_byte) ∧
      σ' = Equiv.Bridge.VState.allocHeap
        { σ with state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance }
        (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) p.1 bytes ∧
      p.2 = some [Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance] := by
  unfold handle_malloc at h
  split at h
  · rw [Equiv.Ops.runMemE_malloc_bytes, Equiv.Ops.generate_num_poison_bytes_eq] at h; cases h
    exact ⟨rfl, _, fun b hb => List.eq_of_mem_replicate hb, rfl, rfl⟩
  · rw [Equiv.Ops.runMemE_malloc_bytes, Equiv.Ops.generate_num_poison_bytes_eq] at h; cases h
    exact ⟨rfl, _, fun b hb => List.eq_of_mem_replicate hb, rfl, rfl⟩
  · cases h

/-- A returning `map_monad` keeps the length. -/
theorem map_monad_length {A B : Type} (f : A → Vellvm.Semantics.EOU.EOU B) :
    ∀ (l : List A) (bs : List B), Vellvm.Utils.ListUtil.map_monad f l = .raise_ret bs → bs.length = l.length
  | [], bs, h => by cases h; rfl
  | a :: l, bs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad] at h
    obtain ⟨b, -, h1⟩ := eou_bind_retL h
    obtain ⟨bs', h2, h3⟩ := eou_bind_retL h1
    cases h3
    simp [map_monad_length f l bs' h2]

/-- `handle_intrinsicM` at `malloc`, inverted (`handle_malloc_shape` under the argument conversion). -/
theorem malloc_intr_shape (dt : dtyp) (n : string) (args : List (dtyp × dvalue)) (va : Option ptr)
    (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (IntrinsicE.Intrinsic dt n args va)) σ =
      .raise_ret (σ', Sum.inr v)) :
    args.length = 1 ∧ ∃ addr bytes, (∀ b ∈ bytes, b = Vellvm.Semantics.MemoryBytes.poison_memory_byte) ∧
      σ' = Equiv.Bridge.VState.allocHeap
        { σ with state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance }
        (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) addr bytes ∧
      v = DVALUE_Base (DVALUE_Pointer
        (addr, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance])) := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift, hn] at h
  obtain ⟨⟨σ1, as⟩, h1, h2⟩ := eou_bind_retL h
  obtain ⟨as', hm, hσ⟩ : ∃ as', Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (List.map Prod.snd args) =
      .raise_ret as' ∧ σ1 = σ ∧ as' = as := by
    cases hm : Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (List.map Prod.snd args) <;>
      rw [hm] at h1 <;> cases h1; exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hσ
  obtain ⟨⟨σ2, p⟩, h3, h4⟩ := eou_bind_retL h2
  obtain ⟨hl, bytes, hb, hs, hp⟩ := handle_malloc_shape _ _ _ _ _ h3
  cases h4
  have := map_monad_length _ _ _ hm
  simp only [List.length_map] at this
  refine ⟨by simp only at hl; omega, p.1, bytes, hb, hs, ?_⟩
  obtain ⟨a, pr⟩ := p
  simp only at hp ⊢
  rw [hp]

/-- `callWrite` keeps Vellvm's memory state. -/
theorem callWrite_fst (id : instr_id) (v : dvalue) (st : FusedS) :
    (Equiv.Sim.Call.callWrite id v st).1 = st.1 := by cases id <;> rfl

/-- `callWrite` keeps the globals. -/
theorem callWrite_globals (id : instr_id) (v : dvalue) (st : FusedS) :
    globals (Equiv.Sim.Call.callWrite id v st) = globals st := by cases id <;> rfl

/-- A poison byte carries no allocation id. -/
theorem mbitAids_psn : GlueF4.mbitAids (List.replicate 8 Bit_psn) = [] := rfl


/-- No `llvm.*` intrinsic is `malloc`. -/
theorem intrinsic_table_no_malloc : ∀ e ∈ Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_table,
    e.2 ≠ .Intr_malloc := by
  intro e he
  simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_table, List.mem_cons,
    List.not_mem_nil, or_false] at he
  repeat (rcases he with rfl | he; · nofun)
  all_goals nofun

/-- The only name `lookup_intrinsic` maps to `Intr_malloc` is `malloc`. -/
theorem eqb_malloc_of_lookup (n : string)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc) :
    string.eqb n (string.ofString "malloc") = true := by
  unfold Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic at hn
  split at hn
  · rename_i name' _
    cases hf : List.find? _ Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_table with
    | none => rw [hf] at hn; cases hn
    | some e =>
      rw [hf] at hn
      exact absurd (Option.some.inj hn) (intrinsic_table_no_malloc e (List.mem_of_find?_eq_some hf))
  · rw [← Equiv.Sim.MallocSim4.string_malloc]
    split at hn
    · assumption
    · split at hn <;> cases hn

open Equiv.Whole.RelF3 in
/-- **The `malloc` case of `localsInLogG_lib4`**. Through
`localsInLogG_libGen`: the globals are kept (`callWrite`); the
log grows by `hext` (`libLive4`'s, in `walk_lib_ok4`'s scope); `hfresh` is `localsInLogG_libFresh`;
the result local is a pointer whose one aid is the one `logAfterLib` logs, and the other locals are
old; a byte of the new heap block is poison (`mbAids = []`), and every other byte is old. Uses only
`libIntr_run_inv` (proved, `LibInv.libIntr_run_inv'`). -/
theorem localsInLogG_lib4_malloc {q : mcfg dtyp} {ex : Option local_id} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc) :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  have hfresh := localsInLogG_libFresh F x i st' log' n hli hrun hlog hD hi hMF
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hdvs, -, hσ, rfl⟩ :=
    libIntr_run_inv F i x.top.va x.st st' n hli hD hi hrun
  obtain ⟨hlen, addr, bytes, hpb, rfl, rfl⟩ := malloc_intr_shape _ _ _ _ _ _ _ hn hσ
  refine localsInLogG_libGen x c _ log' (callWrite_globals _ _ _) hext hfresh ?_ ?_ hLG hMLG
  · intro j w hj hexj aid haid
    cases id with
    | IVoid _ => exact .inl ⟨j, w, hj, hexj, haid⟩
    | IId y =>
      simp only [Equiv.Sim.Call.callWrite, locals_withLocals] at hj
      by_cases hjy : j = y
      · subst hjy
        rw [Equiv.Sim.RMLaw.lookup_add_eq] at hj
        cases hj
        refine .inr (.inr ?_)
        have hlen1 : args.length = 1 := by
          simp only [Equiv.Sim.Call.callArgs, List.length_zip, List.length_map, hdvs] at hlen
          omega
        obtain ⟨⟨⟨t, e⟩, pa⟩, rfl⟩ : ∃ a, args = [a] := by
          match args, hlen1 with
          | [a], _ => exact ⟨a, rfl⟩
        unfold GlueF4.logAfterLib at hlog
        have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
            (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := by
          simpa [GlueF4.libIntr?] using hli
        have hm : GlueF4.isMallocExp (EXP_Ident (ID_Global (Name n)) : exp dtyp) = true := by
          simp only [GlueF4.isMallocExp, hf]; exact eqb_malloc_of_lookup n hn
        simp only [hm, ite_true] at hlog
        obtain ⟨-, -, w, base, aidN, -, -, hw, hp, rfl⟩ := hlog
        simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw
        cases hw
        simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at haid
        subst haid
        simp
      · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hjy)] at hj
        exact .inl ⟨j, w, hj, hexj, haid⟩
  · intro a mb aid0 ha
    rw [callWrite_fst] at ha
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [Equiv.Bridge.read_allocHeap_in _ _ _ _ _ hj] at ha
      simp only [Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨hmb, -⟩ := ha
      have := hpb _ (List.getElem_mem hj)
      rw [this] at hmb; subst hmb
      exact .inr (.inr fun aid h => by
        rw [Vellvm.Semantics.MemoryBytes.poison_memory_byte, GlueF4.mbAids, mbitAids_psn] at h
        cases h)
    · simp only [not_exists, not_and] at hin
      rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ _ (fun j hj => hin j hj)] at ha
      exact .inl ha

open Equiv.Whole.RelF3 in
/-- **Proved**:
`free` and `memset` are proved here (the log is kept, `logAfterLib_not_malloc_eq`; the call's local is
`NONE`, with no aid; every new byte is an old byte or a `FillB` fill byte without aids,
`LibInv.intr_from`); `memcpy`/`memmove` are `localsInLogG_lib4_transfer` and `malloc` is
`localsInLogG_lib4_malloc`. A library-call step
(`malloc`/`free`/`llvm.mem*`) keeps `LocalsInLogG` and `MemInLogG`: `localsInLogG_step4`'s
statement for `walk_lib_ok4`. `malloc`'s result is logged by `logAfterLib`; `free` and the memory
intrinsics bind no pointer local; `memcpy`/`memmove` copy bytes between blocks
(`localsInLogG_lib4_transfer`).

Internal premises, all in `walk_lib_ok4`'s scope: `hxa` (the call does
not mention `argv`: `WalkSideF4.argvFree_walk4`), `hD`/`hi` (the call is an `InF4D` instruction),
`hMF` (Vellvm's memory is `MemF3`-related) and `hLv` (`LocalsLiveF4`'s first clause). Without `hxa`
the statement is false: `memcpy(%a, argv, 8)` into a logged `alloca` `%a` copies bytes whose owner is
`argv`'s block, which `logG` does not log, so `MemInLogG` fails at the next position. -/
theorem localsInLogG_lib4 {q : mcfg dtyp} {ex : Option local_id} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log') :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  by_cases hmal : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
  · exact localsInLogG_lib4_malloc F x i c st' log' n hli hrun hlog hext hLG hMLG hD hi hMF hmal
  by_cases htr : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove
  · exact localsInLogG_lib4_transfer F x i c st' log' n hli hrun hlog hLG hMLG hxa hD hi hMF hLv hgp htr
  -- `free`, `memset`: no new aid in a local or a byte
  have hnm : n ≠ string.ofString "malloc" := fun h => hmal (h ▸ Equiv.Sim.MallocSim4.lookup_malloc)
  have hlog' := logAfterLib_not_malloc_eq F i x.st st' x.log log' n hli hnm hlog
  subst hlog'
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, -, -, -, hr, rfl⟩ :=
    libIntr_run_inv F i x.top.va x.st st' n hli hD hi hrun
  have hcp : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memcpy :=
    fun h => htr (.inl h)
  have hmv : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memmove :=
    fun h => htr (.inr h)
  obtain ⟨hbf, rfl⟩ := LibInv.intr_from _ _ _ _ _ _ _ hcp hmv hmal hr
  refine localsInLogG_libGen x c _ x.log ?_ (Equiv.Whole.RunHypF3.LogExt.refl _) (fun _ h => .inl h)
    ?_ ?_ hLG hMLG
  · cases id <;> rfl
  · intro j u hu hj aid ha
    left
    cases id with
    | IId y =>
      simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hu
      split at hu
      · cases hu; simp [RelF3.dvAids, Vellvm.Semantics.Implementations.Memory.NONE] at ha
      · exact ⟨j, u, hu, hj, ha⟩
    | IVoid _ => exact ⟨j, u, hu, hj, ha⟩
  · intro a mb aid0 hb
    have hb' : read_byte_raw_mem (Equiv.Ops.memV σ') a = some (mb, some aid0) := by
      cases id <;> exact hb
    rcases hbf a mb (some aid0) hb' with h | h
    · exact .inl h
    · right; right
      intro aid ha
      rcases h with ⟨v, rfl⟩ | rfl
      · simp [GlueF4.mbAids] at ha
      · simp [GlueF4.mbAids, Vellvm.Semantics.MemoryBytes.poison_memory_byte, GlueF4.mbitAids] at ha

/-- **`walk_lib_ok4_a` at the pinned post-state**: the proof of
`walk_lib_ok4_a` with the successor `MidBlockF4` witnesses kept, i.e.
`MidBlockF4At … lb b (isp ++ [iL]) isr ρ' s'` at the `ρ' s'` of the given `CodeOk4`.
`walk_step4_lib_a'` reads the OS fact at that `s'`. -/
theorem walk_lib_ok4_a_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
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
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64) :
    ∃ x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s' := by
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
  -- (W7a) the call keeps `argv` (a parameter, so not `id`: SSA), as in `walk_ok4_a`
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
  obtain ⟨hVS, hSeg, hPos⟩ := lib_pos4 q F x i c st' log' n hcode hli hrun hlog
    (by simp only [st', hst]; rfl)
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := hsite.2.1
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Sim.LocalsLive4.GlobalsLive4.mono hGL hle (Equiv.Sim.CodeSim4.RecKeep4.metaKeep4 hK.2.1)
      (congrArg (·.globals) hAs')
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hInv hAd; rwa [hst] at this
  refine ⟨RelF3.nextPos x c st' log', hle, hVS, rfl, hext, rfl, hSeg cv hS, ?_⟩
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

/-- `walk_lib_ok4` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `walk_lib_ok4` is the case `sigL4a?_of_sigL4?`. -/
theorem walk_lib_ok4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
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
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64) :
    ∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') :=
  let ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_lib_ok4_a_at q ws m F genv o hC hD hL hH hS hG hGLog hLib
    hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hLG hCG
    hcode n hli hok hsite hmal hshape
  ⟨μ', x', h1, h2, h3, h4, h5, h6,
    (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨lb, b, isp ++ [iL], isr, ρ', s', h7⟩⟩

/-- **The ok alternative of a library call**: `walk_ok4` for
`LibCallStep.intr`. From `CodeOk4` at the call and the site's facts `hsite` (`SiteFrag`) and `hmal`
(`MallocNewAt` for `malloc`, `μ' = μ` otherwise), the run machine steps by `LibCallStep.intr`
(`lib_pos4`) and the block invariant holds at the next instruction:
* the log and `LiveF4` by `libLive4` (named gap);
* `StackKept`/`FixedKept` through `RecKeep4` (`stackKept_recKeep4`, `fixedKept_recKeep4`);
* `NoFrag4` by `SiteFrag`'s `NoFrag4` clause at the walk state (`noFrag4_walk4`), moved to
  `cl.s0.setMem` by the address equality (`noFrag4_setMem`);
* `CalleeKeep4` by `RelF4Walk.calleeKeep4_lib'` with `SiteFrag`'s `NoNewFrag`;
* the address table by `SiteFrag`'s `s'.addrs = s.addrs`; the frames by `LFrameStep` and W7c
  (`CodeKeep4`'s last clause: no `alloca` in a call, so the top frame stays empty). -/
theorem walk_lib_ok4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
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
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64) :
    ∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') :=
  walk_lib_ok4_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC) (fr := fr)
    (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x) (w := w) (d := d)
    (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib)
    (lb := lb) (b := b) (vb := vb) (sc0 := sc0) (pre := pre) (c := c) (isp := isp) (isr := isr)
    (st := st) (ρ := ρ) (s := s) (id := id) (ins := ins) (md := md) (iL := iL) (hb := hb)
    (hvb := hvb) (hcur := hcur) (hsc := hsc) (hcodeV := hcodeV) (hins := hins) (hI := hI)
    (hCR' := hCR') (hrunV := hrunV) (hFV := hFV) (hFL := hFL) (hMF := hMF) (hGL := hGL) (hAd := hAd)
    (hPd := hPd) (hinv := hinv) (hrunL := hrunL) (hfuel := hfuel) (hpos := hpos) (hRt := hRt)
    (hAc := hAc) (hLG := hLG) (hCG := hCG) (hcode := hcode) (n := n) (hli := hli) (μ' := μ')
    (l' := l') (ρ' := ρ') (σ' := σ') (s' := s') (hok := hok) (hsite := hsite) (hmal := hmal)
    (hshape := hshape)

/-- **The memory intrinsics' `SiteFrag`**: `MemIntrSim4.memIntr_sim4X`, the
`SiteFrag` companion of `MemIntrSim4.memIntr_sim4`, as `NoFrag4Sites.mallocCall_sim4X`'s. It has no
`sorry`: `MemIntrSim4.memIntr_sim4_restX` is proved under `hBK`. -/
theorem memIntr_sim4X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} [Who] (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hM : Equiv.Ops.MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s.mem) :
    Equiv.Sim.CodeSim4.CodeSim4X (fun μ' l' s' => Equiv.Sim.CodeSim4.SiteFrag μ s ex l μ' l' s' ∧ μ' = μ)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  Equiv.Sim.MemIntrSim4.memIntr_sim4X cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM
    hA hVf hfr gs hpad hG hgo hNF hBK

/-- **`memIntr_sim4X` with the block meta kept**: `MemIntrSim4.memIntr_sim4E`, for
`walk_step4_lib_exact`'s `llvm.mem*` arm. -/
theorem memIntr_sim4E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} [Who] (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hM : Equiv.Ops.MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s.mem) :
    Equiv.Sim.CodeSim4.CodeSim4X (fun μ' l' s' =>
      (Equiv.Sim.CodeSim4.SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  Equiv.Sim.MemIntrSim4.memIntr_sim4E cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM
    hA hVf hfr gs hpad hG hgo hNF hBK

/-- A slot of a scope whose locals are distinct is the first slot of its local. -/
theorem idxOf?_of_getElem? : ∀ {sc : Equiv.Corr.Scope} {lvl : Nat} {y : local_id},
    (sc.filterMap _root_.id).Nodup → sc[lvl]? = some (some y) → sc.idxOf? (some y) = some lvl
  | [], _, _, _, h => by simp at h
  | a :: sc, 0, y, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    rw [List.idxOf?_cons]; simp
  | a :: sc, k + 1, y, hN, h => by
    simp only [List.getElem?_cons_succ] at h
    have hy : y ∈ sc.filterMap _root_.id :=
      List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h, rfl⟩
    have hne : a ≠ some y := by
      rintro rfl; simp only [List.filterMap_cons, _root_.id, List.nodup_cons] at hN; exact hN.1 hy
    have hN' : (sc.filterMap _root_.id).Nodup := by
      cases a <;> simp_all
    rw [List.idxOf?_cons]
    simp [hne, idxOf?_of_getElem? hN' h]

/-- **`free`'s argument is a live heap root**: at a
`free` call of an F4 definition (`hli`, `hok`) at the head of `x`, with the roots invariant over
`mallocRootsD d` (`hR`) and no `GlueF4.BadFree` at `x` (`hbf`), the freed local holds a
`FreeRoot`. The argument is a root (`FreeRootF4.freeArg_root_of_inF4D`); its value is a pointer
with a block (`freeArgPtr_walk4`), so `RootsInv` makes it a `RootVal` (non-null, offset 0), and
`¬ BadFree` gives the live heap start; `FreeRootF4.freeRoot_walk4_of` concludes. -/
theorem freeRoot_walk4 {F : Equiv.Whole.RunHypF3.FTab} {q : mcfg dtyp} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {d : VDef}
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
    (hM : MemInv μ x.st.1 s.mem)
    (hR : Equiv.Ops.HeapSite.RootsInv μ s (Equiv.Corr.mallocRootsD d) (lvF4 (locals x.st))
      (llF4 sc ρ))
    (hbf : ¬ GlueF4.BadFree F x)
    (hnp : ∀ y, Equiv.Sim.FreeSim4.freeArg? ins = some y →
      Maps.lookup y (locals x.st) ≠ some (DVALUE_Base DVALUE_Poison)) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧
      Equiv.Sim.FreeSim4.FreeRoot μ x.st.1 s (locals x.st) y := by
  obtain ⟨y0, hy0, hroot⟩ := Equiv.Sim.FreeRootF4.freeArg_root_of_inF4D hD hd hvb him hli
  obtain ⟨n0, fname, y, anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hok
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy0
  subst hy0
  refine Equiv.Sim.FreeRootF4.freeRoot_walk4_of hD hd hvb him hli hR hM
    (fun z v hz => by simp [lvF4, hz]) ?_
  intro y' hy'
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy'
  subst hy'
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
  -- `free`'s operand is checked at `ptr` (`Inst.wf`), so its slot's type is `ptr`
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
  obtain ⟨p, q0, rfl, rfl⟩ := freeArgPtr_walk4 hv hdt hnn (fun h => hnp y rfl (h ▸ hl))
  have hidx : sc.idxOf? (some y) = some lvl :=
    idxOf?_of_getElem? hN (RelF4.maskSc_getElem? hsc).1
  have hll : llF4 sc ρ y = some q0 := by simp [llF4, hidx, hρ]
  have hlv : lvF4 (locals x.st) y = some p := by simp [lvF4, hl]
  obtain ⟨aid, hpv, -, -, hpos, -⟩ := hR y hroot p q0 hlv hll
  obtain ⟨addr, pr⟩ := p
  simp only [Prod.mk.injEq, true_and] at hpv
  subst hpv
  -- the head is this `free`, and the argument's value is `EvalTo`
  have hfe : GlueF4.isFreeExp (EXP_Ident (ID_Global (Name fname))) = true := by
    simp only [GlueF4.libIntr?] at hli
    simp only [GlueF4.isFreeExp, hli, string_eqb_refl']
  have hhf : GlueF4.headFree x =
      some (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y)) := by
    simp only [GlueF4.headFree, hcode, hfe, ite_true]
  have hev : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer))
      (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    evalTo_atom2 (by simpa [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hl)
  have hlh : ∃ aid', Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) =
      some (addr, aid') ∧ GlueF4.LiveHeapStart x.st.1 addr aid' := by
    refine Classical.byContradiction fun hn => ?_
    exact hbf ⟨_, _, _, addr, hhf, hev, ⟨_, rfl, rfl⟩, Int.ne_of_gt hpos, hn⟩
  obtain ⟨aid', hpo, hlh⟩ := hlh
  simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, true_and] at hpo
  subst hpo
  exact ⟨addr, aid, q0, hl, hll, hlh⟩

/-! ## `walk_step4_lib` -/

/-- `walk_step4_lib'` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `walk_step4_lib'` is the case `sigL4a?_of_sigL4?`. -/
theorem walk_step4_lib_a' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
      exact (Equiv.Sim.NoFrag4Sites.mallocCall_sim4X {} cl.f cl.fn lb o genv (gsF4 m) hE hIm hli hN hw
        hL4 hMF hfr hpad hplain hdc hrepM hthr hLO (hokM hli) hdeclM).mono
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
    -- the OS state stays unstarted across the call (condition C2): `CodeOk4`'s run equation at the
    -- callee `declFix m (ub "")` (a declaration runs `Module.call`, which keeps it), the terminator
    -- `unreachable` and `rest = []`, whose right side returns at `s'`
    have hos' : s'.os.started = false := by
      have hm := noOsCalls_of_setting hC hD hL.1
      have hcall : ∀ ct, Fixes StG.os (GlueF4.declFix m (fun _ => ub "") ct) := by
        intro ct; unfold GlueF4.declFix; split
        · exact Module.call_keepsOs {} m hm _
        · exact keepsOs_ub _
      have h := hok.2.2.2.2.2.2.2.2.2.2 (GlueF4.declFix m (fun _ => ub "")) (Equiv.Sim.CodeSim4.declCallOk_declFix m o (fun _ => ub "")) .unreachable []
      obtain ⟨l0, r0, hr0⟩ : ∃ l0 r0, (blockStep (instsB {} m (GlueF4.declFix m (fun _ => ub ""))
          cl.f cl.fn lb .unreachable ρ' [])).run o s' = .ret l0 (r0, s') := ⟨_, _, rfl⟩
      rw [hr0] at h
      have hx := OsKeep4.keepsOs_blockStep (OsKeep4.FixB.instsB {} m _ hcall cl.f cl.fn lb .unreachable
        (fun _ _ _ h => by cases h) ([.call cc] ++ []) ρ
        (fun c hc => OsKeep4.Module.noOsCalls_mem hm hH.1 hb (by
          rw [hins]; simp at hc ⊢; exact .inr (.inl hc))))
      rw [hx.run h]; exact hos
    exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6, lb, b, isp ++ [.call cc], isr', ρ', s', h7, hos'⟩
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

/-- **(b) One code step, F4: a call of `malloc`, `free` or `llvm.mem*`**: `RelF4.walk_step4_lib`'s
statement (module docstring). `heapCallOk_walk4` discharges `heapShapesD q = true` by
`HeapCallDecF4.heapShapes_of_inF4D hD`, so it is not a premise here. `memIntrCallsOkD` is not a
premise: `InF4D` gives it (`memIntrCallOk_walk4`). -/
theorem walk_step4_lib' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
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
    GlueF4.ExcusedV4 q F x cv :=
  walk_step4_lib_a' (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (i := i) (c := c) (hcode := hcode) (hnc := hnc) (n := n) (hli := hli)
    (hLO := hLO)

end Equiv.Whole.RelF4
