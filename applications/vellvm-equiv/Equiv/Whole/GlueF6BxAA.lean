import Equiv.Whole.GlueF6Bx
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.F6FullAAExamples

/-!
# `GlueF6Bx` at `Bx := Bad6AA`

`GlueF6Bx` is generic in the excuse predicate `Bx`. Its lemmas take refutations of the excuse along
`Reach6 p F` (`hPxB`, `hPxG`) and, for the walk producers, `hBB : … → ¬ Bx x → ¬ Bad6 (lower p) F x`.
This file discharges them at the relocation route's `Bx := AAStmtProvisional.Bad6AA (lower p) F`,
from `F6FullAA.RunHypF6AA p` (`RunHypF6X (AddrAdmissibleAA p) p ∧ NoRelocObs p`), with
`P := Reach6 p F` as in `GlueF6`:

* `not_bad6AA_reach`: `RunHypF6AA` rules out `Bad6AA` at every reached position
  (`AAStmtProvisional.runHypF6AA_not_bad6AA`).
* `not_excusedV6AA` (the `hPxB` of `noEndF6_step_bx`) and `not_excusedVG_AA` (the `hPxG`, from
  `RunHypF6X`'s clause 0 through `GlueF6Bx.not_excusedVG_of_runHypF6X`).
* `G3.noEndF6_step_AA` / `G3.noEndF6_div_AA`: `noEndF6_step_bx` / `noEndF6_div_bx` at `Bad6AA`, with
  both refutations discharged.
* `hBB_simW` / `hBB_lib`: `¬ Bad6AA` gives `¬ Bad6` at a head that is not a `malloc` call
  (`AAStmtProvisional.not_bad6_of_not_bad6AA`). For `walkStep6On_of_simW` the classes have no
  intrinsic (`libIntr? i = none`), so this is automatic. For `walkStep6On_of_lib` the premise
  `hNM` (the class's intrinsic is not `malloc`) is explicit: at a `malloc` head `Bad6` can hold
  while `Bad6AA` does not (rule 6 below), so `hBB` fails there.
* `walkStep6On_of_simW_AA` / `walkStep6On_of_lib_AA`: the walk producers at `Bad6AA`, with
  `RunHypF6X (AddrAdmissibleAA p) p` for `hrun`.

**Rule 6** (section Examples):
* Instance: every lemma above applies on `ret1.ll` (`F6FullAAExamples.runHypF6AA_ret1`);
  `not_excusedV6AA_ret1` is the instance of the refutation.
* Mutation: on `heap_gap.ll` `RunHypF6AA` fails (`F6FullAAExamples.not_noRelocObs_heap_gap`), so
  the refutation premise is not available there (`not_runHypF6AA_heap_gap`).
* `hBB`'s no-`malloc` premise: at `heap_gap.ll`'s reached relocated `malloc` head, `BadPlace` (so
  `Bad6`) holds and `BadPlaceAA` does not (`heap_gap_bad6_not_badPlaceAA`): the placement
  disjunct differs there. The full `¬ Bad6AA` at that head is open, so this does not yet show
  that `hBB` fails without `headMalloc x = none`.
* The `malloc` class at `Bad6AA` is not produced here: `walkStep6On_of_lib_AA`'s `hNM` excludes
  it, and it comes from `otherIntrStep6AA`/`otherIntrStep6AA_ofZ`, which conclude
  `OtherIntrStep6` at `Bx := Bad6AA` directly.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt RunsTo)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 VStep6 VSteps6 OracleFrom6 Rq6 Req6)
open Equiv.Whole.RelF6 (MemF6 CalleeKeep6 AddrAgreeNoArgv)
open Equiv.Whole.GlueF6Step (RetK6 RetValOk6 RetValOk6V ExcusedV6 StepF6 StepF6G StepF6Lib Bad6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6 CallStep6 TermStep6)
open Equiv.Whole.WalkStepF6 (WalkStep6On)
open Equiv.Whole.WalkOkF6 (CodeStep6 walk_ok6W)
open Equiv.Whole.WalkLibF6 (LibStep6 walk_lib_ok6)
open Equiv.Whole.EndsF6 (EndsF6 NoEndF6 excusedVG_excusedV6)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.F6FullAA (RunHypF6AA)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF6BxAA

/-! ## The refutations at `Bad6AA` -/

section Refute
variable {p : Equiv.Fragment.Prog}

/-- **`RunHypF6AA` rules out `Bad6AA` along `Reach6`** (the `hB` of `GlueF6Bx.not_excusedV6_of_reach`). -/
theorem not_bad6AA_reach (h : RunHypF6AA p) (F : FTab) :
    ∀ y, Reach6 p F y → ¬ Bad6AA (Equiv.Corr.lower p) F y :=
  fun _ hy => AAStmtProvisional.runHypF6AA_not_bad6AA h hy

/-- **No `Bad6AA` excuse at a reached position** (`hPxB` at `Bx := Bad6AA`). -/
theorem not_excusedV6AA (h : RunHypF6AA p) {F : FTab} {x : VPos} (hx : Reach6 p F x) (cv : SegV) :
    ¬ ExcusedV6 (Equiv.Corr.lower p) F x cv (Bad6AA (Equiv.Corr.lower p) F) :=
  GlueF6Bx.not_excusedV6_of_reach (not_bad6AA_reach h F) hx cv

/-- **No F3 excuse at a reached position** (`hPxG`), from `RunHypF6AA`'s `RunHypF6X` clause 0. -/
theorem not_excusedVG_AA (h : RunHypF6AA p) {F : FTab} {x : VPos} (hx : Reach6 p F x) (cv : SegV) :
    ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F x cv :=
  GlueF6Bx.not_excusedVG_of_runHypF6X h.1 hx cv

/-- **`hBB` for the non-intrinsic classes** (`walkStep6On_of_simW_bx`): such a head is not a `malloc`
call, so `¬ Bad6AA` gives `¬ Bad6` there. -/
theorem hBB_simW (F : FTab) {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → GlueF4.libIntr? i = none) :
    ∀ x i c, Reach6 p F x → x.top.code = i :: c → P i → ¬ Bad6AA (Equiv.Corr.lower p) F x →
      ¬ Bad6 (Equiv.Corr.lower p) F x :=
  fun _ i _ _ hc hPi hBx =>
    AAStmtProvisional.not_bad6_of_not_bad6AA hBx
      (AAStmtProvisional.headMalloc_none_of_libIntr_none hc (hPc i hPi))

/-- **`hBB` for an intrinsic class whose intrinsic is not `malloc`** (`walkStep6On_of_lib_bx`).
`hNM` is needed: at a `malloc` head `Bad6` can hold without `Bad6AA` (`heap_gap_bad6_not_badPlaceAA`). -/
theorem hBB_lib (F : FTab) {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hNM : ∀ i, P i → ∀ n, GlueF4.libIntr? i = some n →
      string.eqb n (string.ofString "malloc") = false) :
    ∀ x i c, Reach6 p F x → x.top.code = i :: c → P i → ¬ Bad6AA (Equiv.Corr.lower p) F x →
      ¬ Bad6 (Equiv.Corr.lower p) F x :=
  fun _ i _ _ hc hPi hBx =>
    AAStmtProvisional.not_bad6_of_not_bad6AA hBx
      (AAStmtProvisional.headMalloc_none_of_libIntr hc (hNM i hPi))

end Refute

/-! ## `noEndF6_step`/`noEndF6_div` at `Bad6AA` -/

namespace G3
open Equiv.Whole.GlueF1 (tv restL)
open Equiv.Whole.GlueF4.G3 (OutToP OutLW)

/-- **`GlueF6Bx.G3.noEndF6_step_bx` at `Bx := Bad6AA`, `P := Reach6 p F`**, both refutations
discharged from `RunHypF6AA p`. -/
theorem noEndF6_step_AA {p : Equiv.Fragment.Prog} (hA : RunHypF6AA p) {F : FTab} {m : Module} {o : Orc}
    {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o (Equiv.Corr.lower p) R μ x cv cl wild (Rq := Rq) (Ad := Ad)
      (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : NoEndF6 (Equiv.Corr.lower p) F m o wild Ad R (Reach6 p F) μ x cv cl (Rq := Rq)) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF6 (Equiv.Corr.lower p) F m o wild Ad R (Reach6 p F) μ' x' cv' cl' (Rq := Rq) ∧
      OutLW m o wild cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') :=
  GlueF6Bx.G3.noEndF6_step_bx hR (fun ha hab => F6Mutations.Reach6.steps ha hab)
    (fun cv ha => not_excusedV6AA hA ha cv) (fun cv ha => not_excusedVG_AA hA ha cv) hLo h

/-- **`GlueF6Bx.G3.noEndF6_div_bx` at `Bx := Bad6AA`, `P := Reach6 p F`** (as `noEndF6_step_AA`). -/
theorem noEndF6_div_AA {p : Equiv.Fragment.Prog} (hA : RunHypF6AA p) {F : FTab} {m : Module} {o : Orc}
    {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o (Equiv.Corr.lower p) R μ x cv cl wild (Rq := Rq) (Ad := Ad)
      (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : NoEndF6 (Equiv.Corr.lower p) F m o wild Ad R (Reach6 p F) μ x cv cl (Rq := Rq)) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) :=
  GlueF6Bx.G3.noEndF6_div_bx hR (fun ha hab => F6Mutations.Reach6.steps ha hab)
    (fun cv ha => not_excusedV6AA hA ha cv) (fun cv ha => not_excusedVG_AA hA ha cv) hLo h

end G3

/-! ## The walk producers at `Bad6AA` -/

section Walk
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`GlueF6Bx.walkStep6On_of_simW_bx` at `Bx := Bad6AA`**: `hBB` is `hBB_simW`, and `hrun` is
`RunHypF6AA`'s `RunHypF6X (AddrAdmissibleAA p) p`. -/
theorem walkStep6On_of_simW_AA {wild : Bool} {Rq : VPos → List Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hA : RunHypF6AA p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq))
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → GlueF4.libIntr? i = none) (h : CodeStep6 p ws m F genv o P wild (Rq := Rq)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Bx := Bad6AA (Equiv.Corr.lower p) F) :=
  GlueF6Bx.walkStep6On_of_simW_bx p ws m F genv o hC hP hF6 hA.1 hMPS hSBR hPc h (hBB_simW F hPc)

/-- **`GlueF6Bx.walkStep6On_of_lib_bx` at `Bx := Bad6AA`**: `hBB` is `hBB_lib`, which needs the
class's intrinsic not to be `malloc` (`hNM`). -/
theorem walkStep6On_of_lib_AA {wild : Bool} {Rq : VPos → List Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hA : RunHypF6AA p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → ∃ n, GlueF4.libIntr? i = some n)
    (hNM : ∀ i, P i → ∀ n, GlueF4.libIntr? i = some n →
      string.eqb n (string.ofString "malloc") = false)
    (h : LibStep6 p ws m F genv o P wild (Rq := Rq)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Bx := Bad6AA (Equiv.Corr.lower p) F) :=
  GlueF6Bx.walkStep6On_of_lib_bx p ws m F genv o hC hP hF6 hA.1 hMPS hPc h (hBB_lib F hNM)

end Walk

/-! ## Examples (rule 6) -/

namespace Examples
open Equiv.Whole.F6Corpus (heap_gapP)

/-- **Instance**: on `ret1.ll` no reached position is excused at `Bad6AA` or by F3's `ExcusedVG`. -/
theorem not_excusedV6AA_ret1 {F : FTab} {x : VPos} (hx : Reach6 Equiv.Whole.ExamplesRunF1.ret1P F x)
    (cv : SegV) :
    ¬ ExcusedV6 (Equiv.Corr.lower Equiv.Whole.ExamplesRunF1.ret1P) F x cv
        (Bad6AA (Equiv.Corr.lower Equiv.Whole.ExamplesRunF1.ret1P) F) ∧
      ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower Equiv.Whole.ExamplesRunF1.ret1P) F) F x cv :=
  ⟨not_excusedV6AA F6FullAAExamples.runHypF6AA_ret1 hx cv,
    not_excusedVG_AA F6FullAAExamples.runHypF6AA_ret1 hx cv⟩

/-- **Mutation**: on `heap_gap.ll` `RunHypF6AA` fails (its `NoRelocObs`), so the refutation premise
of this file's lemmas is not available there. -/
theorem not_runHypF6AA_heap_gap : ¬ RunHypF6AA heap_gapP :=
  fun h => F6FullAAExamples.not_noRelocObs_heap_gap h.2

/-- **`hBB` needs its no-`malloc` premise**: at `heap_gap.ll`'s reached relocated `malloc` head,
`Bad6` holds (its `BadPlace` disjunct) while `BadPlaceAA` does not. -/
theorem heap_gap_bad6_not_badPlaceAA : ∃ F x, Reach6 heap_gapP F x ∧
    Bad6 (Equiv.Corr.lower heap_gapP) F x ∧ ¬ Equiv.Whole.F6OracleAA.BadPlaceAA F x ∧
    (GlueF4.headMalloc x).isSome := by
  obtain ⟨F, x, hR, hBA, hB, hm⟩ := AAStmtProvisional.heap_gap_badPlace_not_AA
  exact ⟨F, x, hR, .inr (.inl hB), hBA, hm⟩

end Examples

end Equiv.Whole.GlueF6BxAA
