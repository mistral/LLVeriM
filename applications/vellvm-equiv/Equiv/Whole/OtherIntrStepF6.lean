import Equiv.Whole.WalkLibF6
import Equiv.Whole.HeapF6Step
import Equiv.Ops.MemInvVOnlyExamples
import Equiv.Whole.HeapF6Sites
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts
import Equiv.Whole.LiveBridgeF3
import Equiv.Sim.FreePoisonSite
import Equiv.Whole.ProvGe2Defs
import Equiv.Whole.FreeSiteF6
import Equiv.Whole.FreeLocalF6

/-!
# F6's `malloc`/`free` code step (`WalkStepF6.OtherIntrStep6`)

`OtherIntrStep6` is `WalkStep6` at a head that calls a Vellvm intrinsic other than the memory
intrinsics (`memIntrName6 n = false`); at F6 these are `malloc` and `free` (`callOkD5`'s
`libArgsOkD`/`heapShapeD`, the declarations of `FragX.libDecls`). `otherIntrStep6` proves it under the
class-lemma convention of `TermStepF6.termStep6`/`MemIntrF6.memIntrStep6`:
`CorrP`, `CorrWith`, `InF6` and `RunHypF6` outside the `Prop`, plus one named hypothesis on Vellvm's
provenance counter.

## Route (the proof, step 2)

Through the shared lift: `WalkLibF6.otherIntrStep6_of_lib hC hc hp hrun`
applied to `LibStep6 … (fun i => ∃ n, libIntr? i = some n ∧ memIntrName6 n = false)`. The walk
(`VSteps6` over `LibCallStep.intr`, `LogExt`, `SegAt`, `Mid6` at the next position, the oracle
invariant) is `WalkLibF6.walkStep6On_of_lib`'s, not this file's. The per-head obligation is
`CodeSim6L (Rq6 x).length (LibSide6 …)` at a `malloc` or `free` head:

* `Mid6`'s `CodeRel` relates the head by `InstRel.call`; `CallStepF6.callOkD5_of_inF6` gives the
  call shape: `malloc` with one literal `i64` argument `> 0` and a named result (`libArgsOkD`,
  `heapShapeD`), `free` with one `ptr` argument and a `void` result.
* `malloc`: `HeapF6Step.malloc_step6`, count `2`, `LibSide6`'s `MallocNewAt` from its extended map.
  - `hok`/`hans`: `Rq6` at a `malloc` head is `[.base .free, .place (nextAddr σ mallocAlign).toNat]`
    (`F6.Rq6`), and `OracleFrom6` at `x` answers them at LLVM2Lean's counter
    (`F6Oracle.oracleFrom6_step`/`oracleFrom6_handoff`, `Req6.ans_ne_one`).
  - `hplace`: `PlaceOk` from `RunHypF6`'s `AddrAdmissible` (`¬ F6.BadPlace` at `x`, its `malloc`
    disjunct); `hmax` from `PlaceOk`'s bound below `argvLow`.
  - `hna`: `HeapF6.not_argvAid_next` from `hprov` (the named hypothesis below).
* `free`: count `0` (`Rq6` is `[]` at a non-`malloc` call). The call is `FreeSiteF6.freeCallOk6`
  (`callOkD5` + `freeShapeD`: one `ptr` operand `e`, any form), and the case splits on `e`
  (`FreeSiteF6.freeArm6_cases`):
  - null (`null`, `zeroinitializer`, a null-valued local): `FreeSiteF6.freeNull_sim6`, a no-op on
    both sides;
  - poison (`undef`/`poison` or a poison-valued local): `FreeSiteF6.freeUndef_sim6`, UB on both sides;
  - `@g` (not a local): `FreeSiteF6.freeGlob_sim6`;
  - a local holding an allocation's pointer at address `0` (`(0, some [aid])`):
    `FreeSiteF6.freeZeroProv_sim6`, a no-op on both sides (D-0043's agreement; uses `hAS`);
  - a local root: proved in `libStep6_heap` itself (`FreeLocalF6.freeLocal_root6` +
    `HeapF6Sites.freeCall_sim6`).
  `FreeSite6` is false at `free(null)`.

## Premises (each one's discharger)

| premise | statement | discharged by |
|---------|-----------|---------------|
| `hc`, `hC`, `hp`, `hrun` | `CorrP p m`, `CorrWith ws (lower p) m`, `InF6 p`, `RunHypF6 p` | `GlueF6.equiv_F6_of_parts` (`StepParts6`'s context) |
| `hprov` | `ProvGe2 p F`: Vellvm's provenance counter is at least `2` at every `Reach6` position | `ProvGe2F6.provGe2_reach6` (premise-free), stated over `ProvGe2Defs.ProvGe2` (this file's `ProvGe2`): `build_main_args` leaves the counter at `2` (`MemInvInitMain`'s `hp0`) and no `VStep6` decreases it |
| `hAS` | `PtrOpStepF6.ArgvSealedOpd p F`: no operand at a `Reach6` position evaluates to a pointer into an argv block (used only by `free`'s zero-address arm `FreeSiteF6.freeZeroProv_sim6`) | `ArgvSealedF6.argvSealed_opd`, as for `storeStep6`/`ptrOpStep6`: on integ, `StepPartsF6.stepParts6_of_classes` takes `hAS : ∀ F, ArgvSealedOpd p F` and passes `hAS F` to the `otherIntr` field; `stepParts6_of_F6a` discharges it by `GlueF6Argv.argvSealedOpd_of_F6` (a wrapper of `argvSealed_opd`) |

`ProvGe2` is a fact about Vellvm's run alone, not about agreement: it constrains no LLVM2Lean state
and no oracle, and it is a premise of this class lemma only, never of an `_stmt`.

Rule 6: `WalkStepF6.memIntr_not_malloc` puts `malloc` in this class; `provGe2_a4` is `ProvGe2`'s
bound at Vellvm's state right after `build_main_args` (the entry's first state), and
`not_provGe2_initial` is the mutation: at Vellvm's `initial_state` (counter `0`, before `argv`'s two
allocations) the bound fails, and the next id there is `argv`'s (`next_argv_initial`), which is what
`hna` excludes. `HeapF6StepExamples` has the per-instruction instances and mutations.

Status: no `sorry` in this file. `libStep6_heap`'s `malloc` case is `HeapF6Sites.mallocCall_sim6` (with the
helpers below: `vstep6_lib` for Vellvm's step; `LocalsLive6` is `GepFactsF6.localsLive6_of_liveF6W`), its
`free` case dispatches on `FreeSiteF6`'s five operand arms: four arm lemmas (all proved; the
zero-address arm takes `hAS`) and the root arm, proved here, and a head calling an intrinsic other
than `malloc`/`free` is refuted (`MemIntrCallWalk.memIntr_of_lib`).

## At a non-default request map

The class splits into two named arms, each `WalkLibF6.LibStep6` restricted to one head, with
`wild`, `Rq`, `Ad`, `Bx` defaulted and passed by name: `MallocArm6` (`libIntr? i = some "malloc"`)
and `FreeHeadArm6` (`"free"`). At the defaults each is `LibStep6` at that class (`rfl`,
`RqStdExamples`).

* `libStep6_other_of_arms` assembles `LibStep6` at the other-intrinsic class from the two arms at any
  `wild`/`Rq`/`Ad`/`Bx`, with no run hypothesis (the third case, an intrinsic other than
  `malloc`/`free`, is refuted from `InF6`); `otherIntrStep6_of_arms` lifts it to
  `OtherIntrStep6 … wild (Rq := Rq) (Ad := Ad) (Bx := Bx)` through `WalkLibF6.otherIntrStep6_of_lib`.
* `mallocHead6_decode` is the `malloc` arm's prelude, generic in `Rq`/`Ad`/`Bx` (call shape, Vellvm's
  step `vstep6_lib`, the oracle hand-off); `mallocArm6` is the arm at the defaults.
* `freeHeadArm6Rq` is the `free` arm at any standard `Rq` (`hRqS : F6.RqStd Rq`: a `free` head is not
  a `malloc` head, so `Rq x = Rq6 x = []`), at the default `Ad`/`Bx`, with `hrun : RunHypF6X Adm p`
  for any `Adm` (the free arms read only clauses common to every `Adm`). The free arm at a
  non-default `Ad` uses the `AdCarry` interface.
* `libStep6_heapRq`/`otherIntrStep6Rq` are the assemblies at a standard `Rq` from `mallocArm6`-shaped
  and `freeHeadArm6Rq`; `libStep6_heap`/`otherIntrStep6` keep their statements as the `Rq6` instances.
* `otherIntrStep6_of_arms`/`otherIntrStep6Rq` take `hrun : RunHypF6X Adm p` for any `Adm`, as
  `WalkLibF6.otherIntrStep6_of_lib`; `RunHypF6 p` is the instance at
  `AddrAdmissible p` (`F6.runHypF6_iff_X`, `Iff.rfl`).

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Whole.ProvGe2Defs (ProvGe2)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6)
open Equiv.Whole.WalkStepF6 (OtherIntrStep6 memIntrName6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OtherIntrF6

/-! ## The named hypothesis -/

/-! `ProvGe2` (the named hypothesis `hprov`: Vellvm's provenance counter is at least `2` at every
`Reach6` position) is `ProvGe2Defs.ProvGe2`, the single shared definition. -/

/-- **`ProvGe2` gives `malloc_step6`'s `hna`** at every `Reach6` position. -/
theorem not_argvAid_of_provGe2 {p : Equiv.Fragment.Prog} {F : FTab} (h : ProvGe2 p F) {x : VPos}
    (hR : Reach6 p F x) :
    ¬ Equiv.Whole.RelF6.ArgvAid
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) :=
  Equiv.Whole.RelF6.not_argvAid_next (h x hR)

/-! ## Helpers for the per-head obligation -/

/-- **Every declaration of an `InF6` program is `declOkD`** (`InF6`'s top-level conjunct through
`LowerF4.decl_ok4`). -/
theorem declOkD_of_inF6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ vd ∈ (Equiv.Corr.lower p).m_declarations, Equiv.Corr.declOkD vd = true := by
  have h := hp
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  intro vd hdm
  rw [Equiv.Corr.LowerF4.lower_decls', List.mem_map] at hdm
  obtain ⟨d, hd', rfl⟩ := hdm
  have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
  exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p)
    (Equiv.Corr.LowerF4.groups_noNofree p) d (by simpa [Equiv.FragX.tleX, Equiv.Fragment.tleOk] using this)

/-- **An intrinsic called by an `InF6` program is declared** (`callOkD5`'s callee name is a
definition or a declaration; an intrinsic is not a definition). -/
theorem intr_declared6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {s : string}
    (hs : Name s ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p))
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s ≠ none) :
    (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Name s) = true := by
  have h := hp
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hni⟩, -⟩ := h
  rcases List.mem_append.1 hs with hs | hs
  · rw [Equiv.Corr.Lower.defNamesD_lower] at hs
    have := hni _ hs
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at this
    cases hl : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s
    · exact absurd hl hi
    · rw [hl] at this; simp at this
  · exact List.contains_iff_mem.2 hs

/-- `InF5Facts.heapDecl_walk5` from `declOkD` of the declarations. -/
theorem heapDecl_of_declOk {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hC : CorrWith ws q m)
    (hdo : ∀ vd ∈ q.m_declarations, Equiv.Corr.declOkD vd = true) :
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      Equiv.Corr.heapDeclOk dc = true) ∧
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) := by
  have declRel : ∀ {d : LLVM2Lean.IR.DeclId} {dc : LLVM2Lean.IR.Decl}, m.decls[d]? = some dc →
      ∃ vd ∈ q.m_declarations, Equiv.Corr.DeclRel vd dc ∧ Equiv.Corr.declOkD vd = true := by
    intro d dc hd
    have hm : dc ∈ m.decls.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
    obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
    have hvd' : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
    exact ⟨vd, hvd', hr, hdo vd hvd'⟩
  have inert : ∀ vd, Equiv.Corr.declOkD vd = true → vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
    intro vd h; simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at h; exact h.1.1.2
  refine ⟨?_, ?_⟩
  · intro d dc hd
    obtain ⟨vd, -, hr, -⟩ := declRel hd
    exact hr.2.2.2.2.2.2
  · intro d dc hd _
    obtain ⟨vd, -, hr, hok⟩ := declRel hd
    exact ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr (inert vd hok),
      Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩

/-- `InF5Facts.heapDecl_walk5`'s `free` conjunct from `declOkD` of the declarations: a declaration
that LLVM2Lean binds to `free` is plain, not `nofree` (`declOkD`'s `free` clause) and has no
parameter attributes. -/
theorem heapDeclFree_of_declOk {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module}
    (hC : CorrWith ws q m) (hdo : ∀ vd ∈ q.m_declarations, Equiv.Corr.declOkD vd = true) :
    ∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {} := by
  intro d dc hd hb
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := hdo vd (List.mem_filter.1 hvd).1
  have hin : vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
    have h := hok; simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at h; exact h.1.1.2
  refine ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr hin, ?_, Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩
  apply Equiv.Sim.HeapDeclF4.declRel_not_nofree hr hin
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok
  have hn : vd.dc_name = Equiv.FragX.nm "free" := by
    rw [hr.1, Equiv.Sim.HeapDeclF4.name_free hb]; rfl
  simpa [hn] using hok.2

/-- `InF5Facts.heapEnv_of_corr5`'s `malloc` and thread conjuncts from `declOkD` of the
declarations. -/
theorem heapEnv_of_declOk {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hC : CorrWith ws q m)
    (hdo : ∀ vd ∈ q.m_declarations, Equiv.Corr.declOkD vd = true) :
    m.replaces? .malloc = none ∧ m.mayRunThreads = false := by
  refine ⟨Equiv.Sim.HeapEnvF4.replaces_malloc m, ?_⟩
  unfold LLVM2Lean.IR.Module.mayRunThreads
  rw [hC.target]
  have h1 : (LLVM2Lean.IR.Target.x86 == .nvptx) = false := by decide
  rw [h1, Bool.false_or, List.any_eq_false]
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hk : Equiv.Sim.HeapEnvF4.keptName vd.dc_name = true := (List.mem_filter.1 hvd).2
  have hq : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hok : Equiv.Corr.declOkD vd = true := hdo vd hq
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [hr.1] at hk hl
  obtain ⟨f, hf⟩ := Equiv.Sim.HeapEnvF4.keptLib_pinned hl hk
  have hh := hr.2.2.2.2.2.2
  simp only [Equiv.Corr.heapDeclOk, hf, decide_eq_true_eq] at hh
  have hname : LLVM2Lean.IR.Libc.Fn.ofName? dc.name = some f := by
    unfold LLVM2Lean.IR.Decl.builtin? at hh
    exact (Option.filter_eq_some_iff.1 hh).1
  have hpt : LLVM2Lean.IR.Libc.Fn.ofName? "pthread_create" = none := by decide +kernel
  have hne : (dc.name == "pthread_create") = false := by
    cases h : (dc.name == "pthread_create")
    · rfl
    · rw [beq_iff_eq] at h; rw [h, hpt] at hname; cases hname
  have hef : dc.isEnvFrame = false := by simp [LLVM2Lean.IR.Decl.isEnvFrame, hh]
  rw [hne, hef]; decide

/-- **One `VStep6` at an intrinsic-call head** (`RelF4.lib_pos4`'s step, at F6): the head `i` runs
to `st'` with the log `log'`, by `LibCallStep.intr`. -/
theorem vstep6_lib (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hc : x.top.code = i :: c) (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log') (hg : st'.2.2 = x.st.2.2) :
    VStep6 q F x (Equiv.Whole.RelF3.nextPos x c st' log') := by
  obtain ⟨fr, cs, s, log⟩ := x
  exact ⟨.inr ⟨GlueF4.LibCallStep.intr fr i c cs s st' log log' n hc hli hrun hlog,
    GlueF4.LibHeadOK.of_intr hc hli⟩, hg⟩

/-! ## The class step -/

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The `malloc` arm of the other-intrinsic class** (`WalkLibF6.LibStep6` restricted to a head
calling Vellvm's `malloc`): the per-head obligation that `libStep6_heapRq` takes as a named
hypothesis. It is generic in `wild`, `Rq`, `Ad` and `Bx` (defaults `false`, `Rq6`,
`AddrAgreeNoArgv`, `Bad6`, all passed by name). `mallocArm6` proves it at the defaults (any `wild`);
the relocation route proves it at its own request map and address agreement. -/
def MallocArm6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
    (fun i => GlueF4.libIntr? i = some (string.ofString "malloc")) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **A `malloc` head, decoded** (the prelude of `mallocArm6`). From
`LibStep6`'s context at a head calling `malloc` (only the premises that the decoding reads, at any
request map `Rq`; no `wild`, `Ad` or `Bx` premise): the call's shape (`id = IId y`, one literal `i64` argument `nn`
with `0 < nn mod 2^64`, `iL = .call cc`), `InstRel` at the masked scope, well-formedness,
`mallocCallOk`, the scope's `Nodup` with `y`'s slot, the declarations' facts, Vellvm's step from `x`
(`vstep6_lib`) and the oracle's answers at `x` (`F6.oracleFrom6_handoff`: `OracleAt o s` of
`Rq x`'s answers). Nothing here depends on `Rq` beyond `hT`/`hOA`. -/
theorem mallocHead6_decode {Rq : VPos → List Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : Vellvm.Semantics.InterpretationStack.FusedS} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : Equiv.Corr.InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hT : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int))
    (hst : x.st = st) (hcode : x.top.code = ((id, ins), md) :: c)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc")) :
    haveI : Who := Who.main
    ∃ (y : local_id) (t : dtyp) (sz : positive) (nn : int_syntax) (anns : List (annotation dtyp))
      (pa : List param_attr) (cc : LLVM2Lean.IR.Call),
      id = IId y ∧
      ins = INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)] anns [] ∧
      iL = .call cc ∧ sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 ∧
      Equiv.Corr.InstRel m (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)) id ins md iL ∧
      LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        iL = .ok () ∧
      Equiv.Sim.MallocSim4.mallocCallOk (id, ins) = true ∧
      ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (IId y)]).filterMap _root_.id).Nodup ∧
      (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
        Equiv.Corr.heapDeclOk dc = true) ∧
      (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
        dc.builtin? = some .malloc →
        Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) ∧
      m.replaces? .malloc = none ∧ m.mayRunThreads = false ∧
      (∃ x', VStep6 (Equiv.Corr.lower p) F x x') ∧
      Equiv.Ops.FOracle.OracleAt o s (Equiv.Whole.F6.ansList6 (Rq x)) := by
  letI : Who := Who.main
  have hci := hli
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hci
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hci
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD y (INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
        args anns obs) = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call => exact ⟨_, rfl⟩
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hbm him ⟨_, _, _, _, rfl⟩
  have hmem : Name (string.ofString "malloc") ∈
      Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.callOkD5_parts hF).name
  have hdecl := intr_declared6 hp hmem hlk
  have hdo := declOkD_of_inF6 hp
  obtain ⟨hdc, hdeclM⟩ := heapDecl_of_declOk hC hdo
  obtain ⟨hrep, hthr⟩ := heapEnv_of_declOk hC hdo
  have hsh := Equiv.Whole.InF5Facts.heapShapeOk_of_callOkD5 hF (fun s' hs' => by
    rw [hci] at hs'; cases hs'; exact hdecl)
  have hms : Equiv.Sim.HeapCallDecF4.mallocShapeD
      (id, INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc")))) args anns obs) = true := by
    unfold Equiv.Sim.HeapCallDecF4.heapShapeOk at hsh
    rw [hci] at hsh
    simp at hsh; exact hsh.1
  have hcall := Equiv.Whole.InF5Facts.mallocCallOk_of_callOkD5 hF hdecl hci hms
  obtain ⟨y, dt, sz, nn, anns', pa, hid, hins', h64, hpos⟩ :=
    Equiv.Whole.RelF4.mallocArg_i64 hIm hli hw hdc hcall
  subst hid
  simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at hins'
  obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hins'
  obtain ⟨_, _, _, _, _, _, _, _, hins2, _, han, hpaI⟩ := Equiv.Sim.MallocSim4.mallocCallOk_parts hcall
  simp only [instr.INSTR_Call.injEq, Prod.mk.injEq, List.cons.injEq] at hins2
  obtain ⟨-, ⟨⟨-, rfl⟩, -⟩, rfl, -⟩ := hins2
  have hmdv : Vellvm.Syntax.LLVMAst.metadata_range md = none := by
    cases hI with
    | call hCR =>
      obtain ⟨_, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := hCR
      exact hm
  -- Vellvm's step: the call runs to `st'`, the log grows by `logAfterLib`
  obtain ⟨xv, hxv⟩ : ∃ v, v = Vellvm.Numeric.Integers.repr sz
      (Vellvm.Semantics.Attributes.denote_int_syntax nn) := ⟨_, rfl⟩
  obtain ⟨σ', aid, addr, hv⟩ : ∃ σ' aid addr, Equiv.Ops.runMemE (handle_malloc [.DVALUE_I sz xv] 8) st.1 =
      .raise_ret (σ', (addr, some [aid])) :=
    ⟨_, _, _, by rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]⟩
  have hdvs : [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)].mapM
      (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some [.DVALUE_Base (.DVALUE_I sz xv)] := by
    simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int, hxv]; rfl
  obtain ⟨st', hst'⟩ : ∃ s', s' = Equiv.Sim.Call.callWrite (.IId y)
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (σ', st.2) := ⟨_, rfl⟩
  have hrunV : Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((.IId y, INSTR_Call (t, EXP_Ident (ID_Global
      (Name (string.ofString "malloc")))) [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)] anns []), md)
      x.top.va) x.st () st' := by
    intro T O r _ k
    rw [hst, hst']
    exact Equiv.Sim.HeapCallVRun.VRun_malloc r (.IId y) t _ _ anns md x.top.va
      Equiv.Sim.MallocSim4.lookup_malloc (by simpa using hpaI) (Equiv.Corr.memIntrAnnOk_fun han)
      (Equiv.Corr.memIntrAnnOk_ret han) hmdv k st [.DVALUE_I sz xv] rfl hdvs σ' _ hv
  have hx' : Maps.lookup y (locals st') = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
    simp only [hst', Equiv.Sim.Call.callWrite, Equiv.Sim.VInstr.locals_withLocals]
    exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  obtain ⟨L, -, hlog⟩ := Equiv.Whole.RelF4.logAfterLib_malloc' F y t sz nn anns pa md x.st st' x.log
    addr aid h64 hx'
  have hstep : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' _) :=
    vstep6_lib _ F x _ c st' _ _ hcode hli hrunV hlog (by rw [hst', ← hst]; rfl)
  have hOA := Equiv.Whole.F6.oracleFrom6_handoff hT hstep (s := s) rfl
  have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (IId y)]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  exact ⟨y, t, sz, nn, anns, pa, cc, rfl, rfl, rfl, h64, hpos, hIm, hw, hcall, hN, hdc, hdeclM, hrep,
    hthr, ⟨_, hstep⟩, hOA⟩

/-- **The `malloc` arm at the defaults** (`MallocArm6` at `Rq6`, `AddrAgreeNoArgv`, `Bad6`, any
`wild`): the module docstring's `malloc` bullet, through `mallocHead6_decode` and
`HeapF6Sites.mallocCall_sim6`. This is the former `malloc` branch of `libStep6_heap` and
`libStep6_heapW` (they differed only in the `LocalsLive6` lemma, now `localsLive6_of_liveF6W`). -/
theorem mallocArm6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hprov : ProvGe2 p F) {wild : Bool} :
    MallocArm6 p ws m F genv o wild := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL n
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hnc
    hli hPi
  letI : Who := Who.main
  rw [hPi, Option.some.injEq] at hli
  subst hli
  obtain ⟨y, t, sz, nn, anns, pa, cc, rfl, rfl, rfl, h64, -, hIm, hw, hcall, hN, hdc, hdeclM, hrep,
    hthr, -, hOA⟩ := mallocHead6_decode p ws m F genv o hC hp hH hb hvb hsc hcodeV hins hI hT hst hcode hPi
  obtain ⟨xv, hxv⟩ : ∃ v, v = Vellvm.Numeric.Integers.repr sz
      (Vellvm.Semantics.Attributes.denote_int_syntax nn) := ⟨_, rfl⟩
  -- the requests at the head and their answers
  have hhm : (GlueF4.headMalloc x).isSome = true := by
    unfold GlueF4.headMalloc; rw [hcode]
    simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
  have hRq : Rq6 x = [.base .free, .place (Equiv.Whole.RunHypF3.nextAddr x.st.1
      GlueF4.mallocAlign.toNat).toNat] := by
    unfold Rq6; rw [hcode]; simp only [hhm, ite_true]
  rw [hRq] at hOA
  have hok : o.int (FVM.HasTicks.tick s .int) ≠ 1 := by
    have := hOA 0 (by simp [Equiv.Whole.F6.ansList6])
    simp only [Nat.add_zero] at this
    rw [this]; simp [Equiv.Whole.F6.ansList6, Equiv.Whole.F6.Req6.ans, Equiv.Ops.FOracle.Req.ans]
  have hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
      (Equiv.Whole.RunHypF3.nextAddr st.1 8).toNat := by
    have := hOA 1 (by simp [Equiv.Whole.F6.ansList6])
    rw [FVM.HasTicks.tick_bump_self, this, hst]
    simp [Equiv.Whole.F6.ansList6, Equiv.Whole.F6.Req6.ans]; rfl
  have hL0 := FreeSiteF6.localsLive6_of_liveF6W hinv.1
  rw [hst] at hL0
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hplace : ∀ x' dt' fname t' n' anns'' pa', IId y = .IId x' →
      INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)] anns [] =
        INSTR_Call (dt', .EXP_Ident (.ID_Global (.Name fname))) [((t', .EXP_Integer n'), pa')] anns'' [] →
      F6.PlaceOk st.1 (Equiv.Corr.litInt n' % 2 ^ 64).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr st.1 8) := by
    intro x' dt' fname t' n' anns'' pa' _ heq
    simp only [instr.INSTR_Call.injEq, Prod.mk.injEq, List.cons.injEq] at heq
    obtain ⟨-, ⟨⟨⟨-, heq⟩, -⟩, -⟩, -⟩ := heq
    injection heq with heq
    subst heq
    refine Classical.byContradiction fun hno => hB ?_
    refine .inr (.inl (.inr ⟨DTYPE_Base (DTYPE_I sz), EXP_Integer nn,
      DVALUE_Base (.DVALUE_I sz xv), .DVALUE_I sz xv, ?_, ?_, rfl, ?_⟩))
    · unfold GlueF4.headMalloc; rw [hcode]
      simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
    · apply Equiv.Whole.RelF3Excused.evalTo_atom3
      rw [hst]
      simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
        denote_int_syntax_as_int, coerce_integer_to_int, hxv]
      rfl
    · rw [hst]
      have hun : (Vellvm.Numeric.Integers.unsigned sz xv).toInt = Equiv.Corr.litInt nn % 2 ^ 64 := by
        rw [hxv, Equiv.Bridge.Int.unsigned_repr_toInt]
        simp only [Equiv.Corr.litInt]
        simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
      rw [dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
      exact fun h => hno (by rw [← hun]; exact h)
  have hna := not_argvAid_of_provGe2 hprov hR
  rw [hst] at hna
  rw [hRq]
  exact HeapF6Sites.mallocCall_sim6 {} cl.f cl.fn lb o genv (RelF4.gsF4 m) hE hIm hPi hN hw hL0 hMF
    hfr (RelF4.padOf_padF4 hPd) hAc.1.1 hdc hrep hthr hcall hdeclM hok hplace hna hans


/-- **The `free` arm of the other-intrinsic class** (`WalkLibF6.LibStep6` restricted to a head
calling Vellvm's `free`), the companion of `MallocArm6`: generic in `wild`, `Rq`, `Ad` and `Bx`
(defaults `false`, `Rq6`, `AddrAgreeNoArgv`, `Bad6`, all passed by name). `freeHeadArm6Rq` (here)
and `OtherIntrWildF6.freeHeadArm6WRq` prove it at a standard `Rq` and the default `Ad`/`Bx`; at a
non-default `Ad`/`Bx` it is the free side's own obligation. -/
def FreeHeadArm6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
    (fun i => GlueF4.libIntr? i = some (string.ofString "free")) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **The other-intrinsic class from its two arms** (`WalkLibF6.LibStep6` at the class of
`OtherIntrStep6`), at every `wild`, `Rq`, `Ad` and `Bx`: a head of the class calls `malloc`
(`hMal`) or `free` (`hFree`); any other intrinsic is a memory intrinsic or not one of
`FragX.libDecls` (`MemIntrCallWalk.memIntr_of_lib`), refuted. No `RunHypF6` and no `RqStd`. -/
theorem libStep6_other_of_arms {wild : Bool} {Rq : VPos → List Req6}
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {Bx : VPos → Prop}
    (hp : Equiv.Fragment.InF6 p)
    (hMal : MallocArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hFree : FreeHeadArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) wild (Rq := Rq) (Ad := Ad)
      (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL n
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hnc
    hli hPi
  by_cases hmal : n = string.ofString "malloc"
  · subst hmal
    exact hMal hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt
      hAc hLG hMLG hCG hT hst hcode hnc hli hli
  by_cases hff : n = string.ofString "free"
  · subst hff
    exact hFree hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt
      hAc hLG hMLG hCG hT hst hcode hnc hli hli
  letI : Who := Who.main
  obtain ⟨n', hli', hmn⟩ := hPi
  simp only [hli, Option.some.injEq] at hli'
  subst hli'
  have hci := hli
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hci
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hci
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hbm him ⟨_, _, _, _, rfl⟩
  have hmem : Name n ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.callOkD5_parts hF).name
  have hdecl := intr_declared6 hp hmem hlk
  have hdo := declOkD_of_inF6 hp
  have hlibn : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
    obtain ⟨vd, hvd, hnm'⟩ := List.mem_map.1 (List.contains_iff_mem.1 hdecl)
    have hok := hdo vd hvd
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; rw [← hnm']; exact hok.1.1.1.1.1
  exfalso
  have := Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hlibn hlk ⟨hmal, hff⟩
  revert this hmn
  unfold Equiv.Corr.memIntr? memIntrName6
  cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n with
  | none => simp
  | some k => cases k <;> simp

/-- **The `free` arm at any `wild`, a standard request map and any address relation with a carry**
(`FreeHeadArm6 … wild (Rq := Rq) (Ad := Ad) (Bx := Bx)`): the one copy of the `free` arm. With `Ad`
carried through `RelF6.AdCarry Ad E New` (`HeapF6Sites.freeCall_sim6` by
`memF6_free`; the zero-address read by `FreeZeroAddrF6.addr?_zeroAd`). `hBx`: off a `malloc` head the
excuse `Bx` implies `Bad6` (a `free` head is not one, `FreeSiteF6.headMalloc_of_free`), which the glob
and root arms read (`BadFree`). `hZ`: the zero-address arm's freed allocation is outside `E`
(`FreeSiteF6.FreeZeroOk`; at the default, `freeZeroOk_of_sealed` from `hAS`). `wild` enters at three
places: locals liveness (`FreeSiteF6.localsLive6_of_liveF6W`), `EnvRel` from `EnvRel6`
(`WildPairsF6.EnvRel6.toEnvRel`), and the root arm's `ArgNoNoprov` (`NoNoprov` at `false`,
`FreeLocalF6.argNoNoprov_wild` at `true`). `freeHeadArm6RqAd` (`false`) and
`OtherIntrWildF6.freeHeadArm6WRqAd` (`true`) are its instances. -/
theorem freeHeadArm6RqAdW {wild : Bool} {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : VPos → Prop}
    (hRqS : F6.RqStd Rq)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x → ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : FreeSiteF6.FreeZeroOk p F E Bx) :
    FreeHeadArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hBx0 lb b vb sc0 pre c isp isr st ρ s id ins md iL n
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hnc
    hli hPf
  have hnf : n = string.ofString "free" := Option.some.inj (hli.symm.trans hPf)
  subst hnf
  have hB := hBx x (FreeSiteF6.headMalloc_of_free hcode hli) hBx0
  letI : Who := Who.main
  have hci := hli
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hci
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hci
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD y (INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs) = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call => exact ⟨_, rfl⟩
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hbm him ⟨_, _, _, _, rfl⟩
  have hmem : Name (string.ofString "free") ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.callOkD5_parts hF).name
  have hdecl := intr_declared6 hp hmem hlk
  have hdo := declOkD_of_inF6 hp
  obtain ⟨hdc, -⟩ := heapDecl_of_declOk hC hdo
  have hdeclF := heapDeclFree_of_declOk hC hdo
  have hthr := (heapEnv_of_declOk hC hdo).2
  have hsh := Equiv.Whole.InF5Facts.heapShapeOk_of_callOkD5 hF (fun s' hs' => by
    rw [hci] at hs'; cases hs'; exact hdecl)
  have hfs : Equiv.Sim.HeapCallDecF4.freeShapeD
      (id, INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs) = true := by
    unfold Equiv.Sim.HeapCallDecF4.heapShapeOk at hsh
    rw [hci] at hsh
    simp at hsh; exact hsh.2
  have hokF := FreeSiteF6.freeCallOk6_of_callOkD5 hF hci hfs
  have hmf : GlueF4.isMallocExp
      (.EXP_Ident (.ID_Global (.Name (string.ofString "free")))) = false := by decide +kernel
  obtain ⟨n0, fname, e, anns0, pa0, hid0, hins0, han0, hpa0⟩ := FreeSiteF6.freeCallOk6_parts hokF
  have hRq : Rq x = [] := by
    simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at hins0
    obtain ⟨⟨-, -⟩, rfl, -, -⟩ := hins0
    have hm : GlueF4.headMalloc x = none := by simp [GlueF4.headMalloc, hcode, hmf]
    rw [hRqS x hm]
    unfold Rq6; rw [hcode]
    simp [GlueF4.headMalloc, hcode, hmf]
  rw [hRq]
  have hopd : FreeSiteF6.freeOpd6?
      (INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs) = some e := by
    rw [hins0]; rfl
  rcases FreeSiteF6.freeArm6_cases (locals st) e with hnull | hpois | hglob | hzero | hroot
  · -- `free(null)`, `free(zeroinitializer)`, a null-valued local: a no-op on both sides
    have hL0 := FreeSiteF6.localsLive6_of_liveF6W hinv.1
    rw [hst] at hL0
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    exact FreeSiteF6.freeNull_sim6 {} cl.f cl.fn lb o genv hE hIm hli hw hL0 hMF hfr hAc.1.1 hdc
      (Equiv.Sim.HeapEnvF4.replaces_free m) hthr hdeclF
      ⟨n0, fname, e, anns0, pa0, hid0, hins0, han0, hpa0, hnull⟩
  · -- a poison operand: UB on both sides
    exact FreeSiteF6.freeUndef_sim6 (ex := Equiv.Corr.argvOf d) {} cl.f cl.fn lb o genv
      (WildPairsF6.EnvRel6.toEnvRel hE) hIm hli hw hdc hokF hdeclF ⟨e, hopd, hpois⟩
  · -- `free(@g)`
    exact FreeSiteF6.freeGlob_sim6Bx p ws m F genv o hc hC hp hrun hBx hH hS hG hGLog hLib hR hBx0 hb hvb
      hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hli hokF
      ⟨e, hopd, hglob⟩
  · -- a local holding `(0, some [aid])`
    exact FreeSiteF6.freeZeroProv_sim6E p ws m F genv o hc hC hp hrun hZ hH hS hG hGLog hLib hR hBx0 hb
      hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hli
      hokF ⟨e, hopd, hzero⟩
  · -- a local: a live `malloc` root (`FreeLocalF6.freeLocal_root6`), `free` on both sides
    obtain ⟨⟨y, rfl⟩, hnn, hnp, hnz⟩ := hroot
    subst hst
    have hok : Equiv.Sim.FreeSim4.freeCallOk
        (id, INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs) =
          true := by
      rw [hid0, hins0]; simp [Equiv.Sim.FreeSim4.freeCallOk, han0, hpa0]
    have hy : Equiv.Sim.FreeSim4.freeArg?
        (INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs) =
          some y := by
      rw [hins0]; rfl
    have hnp' : Maps.lookup y (locals x.st) ≠ some (DVALUE_Base DVALUE_Poison) := hnp
    have hnz' : ∀ a, Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a)) →
        a.1.toInt ≠ 0 := by
      rintro ⟨addr, pr⟩ hl h0
      by_cases hpr : ∃ aid, pr = some [aid]
      · obtain ⟨aid, rfl⟩ := hpr
        exact hnz ⟨y, addr, aid, rfl, hl, h0⟩
      · exact hnn (.inr (.inr ⟨y, addr, pr, rfl, hl, h0, fun aid h => hpr ⟨aid, h⟩⟩))
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id).Nodup :=
      hN0.sublist (by simp only [List.filterMap_append]; exact List.sublist_append_left _ _)
    have hbf : ¬ GlueF4.BadFree F x := fun h => hB (.inl (.inr (.inr (.inr (.inr (.inr h))))))
    have hL0 := FreeSiteF6.localsLive6_of_liveF6W hinv.1
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hNN : FreeRootF6.ArgNoNoprov (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)) ρ
        (INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs) := by
      cases wild with
      | false => exact FreeRootF6.ArgNoNoprov.of_noNoprov hL0.2
      | true => exact FreeLocalF6.argNoNoprov_wild hli hok hcode hE hIm hw hbf hy hnp' hnz'
    have hroot := FreeLocalF6.freeLocal_root6 hC hp hdecl hdm hbm him hli hok hcode hN
      (WildPairsF6.EnvRel6.toEnvRel hE) hIm hw hNN hMF hAc hRt hbf hy hnp' hnz'
    exact HeapF6Sites.freeCall_sim6 {} cl.f cl.fn lb o genv (RelF4.gsF4 m) hE hIm hli hw hL0 hMF
      hfr (RelF4.padOf_padF4 hPd) hAc.1.1 hdc (Equiv.Sim.HeapEnvF4.replaces_free m) hthr hok
      hdeclF ⟨y, hy, hroot⟩


/-- **The `free` arm at a standard request map and any address relation with a carry**
(`FreeHeadArm6 … (Rq := Rq) (Ad := Ad) (Bx := Bx)`): `freeHeadArm6RqAdW` at `wild := false`, with
`Ad` carried through `RelF6.AdCarry Ad E New` (`HeapF6Sites.freeCall_sim6` by `memF6_free`; the
zero-address read by `FreeZeroAddrF6.addr?_zeroAd`). `hBx`: off a `malloc` head the excuse `Bx` implies `Bad6` (a `free`
head is not one, `FreeSiteF6.headMalloc_of_free`), which the glob and root arms read (`BadFree`).
`hZ`: the zero-address arm's freed allocation is outside `E` (`FreeSiteF6.FreeZeroOk`; at the
default, `freeZeroOk_of_sealed` from `hAS`). `freeHeadArm6Rq` is the instance at the defaults. -/
theorem freeHeadArm6RqAd {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : VPos → Prop}
    (hRqS : F6.RqStd Rq)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x → ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : FreeSiteF6.FreeZeroOk p F E Bx) :
    FreeHeadArm6 p ws m F genv o (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  freeHeadArm6RqAdW p ws m F genv o hc hC hp hrun hRqS hBx hZ

/-- **The `free` arm at a standard request map** (`FreeHeadArm6 … (Rq := Rq)` with `F6.RqStd Rq`, at
`wild := false` and the default `Ad`/`Bx`): the module docstring's `free` bullet. `RqStd` gives
`Rq x = Rq6 x = []` (a `free` head is not a `malloc` head). `hrun` is `RunHypF6X Adm p` at any `Adm`:
only the arm lemmas take it, and they do not read clause 1. -/
theorem freeHeadArm6Rq {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (hRqS : F6.RqStd Rq) :
    FreeHeadArm6 p ws m F genv o (Rq := Rq) :=
  freeHeadArm6RqAd p ws m F genv o hc hC hp hrun hRqS (fun _ _ h => h)
    (FreeSiteF6.freeZeroOk_of_sealed p F hAS _)

/-- **The per-head obligation at `malloc`/`free`, at a standard request map** (`WalkLibF6.LibStep6`
at the class of `OtherIntrStep6`, `(Rq := Rq)` with `F6.RqStd Rq`): `libStep6_other_of_arms` with
`freeHeadArm6Rq` and the `malloc` arm as the named hypothesis `hMal : MallocArm6 … (Rq := Rq)`.
`libStep6_heap` is the instance at `Rq6` (`F6.rqStd_rq6`, `mallocArm6`). -/
theorem libStep6_heapRq {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (hRqS : F6.RqStd Rq)
    (hMal : MallocArm6 p ws m F genv o (Rq := Rq)) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) (Rq := Rq) :=
  libStep6_other_of_arms p ws m F genv o hp hMal (freeHeadArm6Rq p ws m F genv o hc hC hp hrun hAS hRqS)

/-- **The per-head obligation at `malloc`/`free`** (`WalkLibF6.LibStep6` at the class of
`OtherIntrStep6`): the module docstring's `malloc` and `free` bullets. The instance of
`libStep6_heapRq` at `Rq6` (`F6.rqStd_rq6`) with the `malloc` arm `mallocArm6`. -/
theorem libStep6_heap (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (hprov : ProvGe2 p F)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) :=
  libStep6_heapRq p ws m F genv o hc hC hp hrun hAS F6.rqStd_rq6 (mallocArm6 p ws m F genv o hC hp hprov)

/-- **`OtherIntrStep6` from its two arms** (G4's `otherIntr` class wrapper at every `wild`, `Rq`, `Ad`
and `Bx`, all by name): `libStep6_other_of_arms` through `WalkLibF6.otherIntrStep6_of_lib`. The
relocation route supplies `hMal` (`OtherIntrMallocAA`) and `hFree` at its own `Rq`/`Ad`/`Bx`. `hrun` is the walk
bridge's, at `RunHypF6X Adm` for any `Adm` (clause 1 is not read). -/
theorem otherIntrStep6_of_arms {wild : Bool} {Rq : VPos → List Req6}
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {Bx : VPos → Prop} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hMal : MallocArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hFree : FreeHeadArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    OtherIntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.WalkLibF6.otherIntrStep6_of_lib p ws m F genv o hC hc hp hrun hMPS
    (libStep6_other_of_arms p ws m F genv o hp hMal hFree)

/-- **`OtherIntrStep6` at a standard request map** (`(Rq := Rq)` with `F6.RqStd Rq`), given the
`malloc` arm at `Rq`: `otherIntrStep6_of_arms` with `freeHeadArm6Rq`. -/
theorem otherIntrStep6Rq {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (hRqS : F6.RqStd Rq)
    (hMal : MallocArm6 p ws m F genv o (Rq := Rq)) :
    OtherIntrStep6 p ws m F genv o (Rq := Rq) :=
  otherIntrStep6_of_arms p ws m F genv o hc hC hp hrun hMPS hMal
    (freeHeadArm6Rq p ws m F genv o hc hC hp hrun hAS hRqS)

/-- **`OtherIntrStep6`** (module docstring: route and premises): at a `Reach6` head that calls
`malloc` or `free`, F6's code step goes to the next instruction with `Mid6` (so `MemF6`: `LockF6`,
`AddrAgreeNoArgv`, `LiveAgree`, `StackOwned`, `VFrameCover`, `PlaceInv`, `GlueInvF6`, `HeapMalloc`
kept, the map extended by `malloc`'s block), or is UB on both sides, or is `ExcusedV6`. -/
theorem otherIntrStep6 (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F) (hprov : ProvGe2 p F)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    OtherIntrStep6 p ws m F genv o :=
  Equiv.Whole.WalkLibF6.otherIntrStep6_of_lib p ws m F genv o hC hc hp hrun hMPS
    (libStep6_heap p ws m F genv o hc hC hp hrun hprov hAS)

end

/-! ## Rule 6 -/

/-- **Instance**: Vellvm's state right after `build_main_args` (`MemInvVOnlyExamples.a4`, the first
state of every entry) has counter `2`, so `ProvGe2`'s bound holds there. -/
theorem provGe2_a4 : 2 ≤ Equiv.Ops.MemInvVOnlyExamples.a4.state_provenance.toNat := by
  decide +kernel

/-- **Mutation**: at Vellvm's `initial_state` (before `argv`'s two allocations) the counter is `0`,
so `ProvGe2`'s bound fails there ... -/
theorem not_provGe2_initial :
    ¬ 2 ≤ Vellvm.Semantics.Interfaces.Memory.initial_state.state_provenance.toNat := by
  decide +kernel

/-- ... and the next id there is `argv`'s first, which `hna` excludes. -/
theorem next_argv_initial :
    Equiv.Whole.RelF6.ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      Vellvm.Semantics.Interfaces.Memory.initial_state.state_provenance) :=
  .inl (by decide +kernel)

end Equiv.Whole.OtherIntrF6
