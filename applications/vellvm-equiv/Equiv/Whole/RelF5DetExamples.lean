import Equiv.Whole.RelF5Det
import Equiv.Whole.VStep4CallExamples
import Equiv.Whole.RunHypF3CallPinExamples

/-!
# Rule 6 for `RelF5.S5` and `readsDet_S5`

**Instance** (`call_spin.ll`, a user call from `@main`, `VStep4CallExamples`): the program is
`InF5D` (`inF5D_cs`), so `readsDet_S5` applies to it (`readsDet_cs`). At `@main`'s
call head `call void @spin()`, a reachable position, the real call step into `@spin`'s entry is an
`S5` step, and every `S5` step from there is that step (`s5_cs`).

**Mutations** (`ptr_arg.ll`, `RunHypF3CallPinExamples`): at the user call head `call void @inc(ptr %p)`,
no library head, an `S5` step is pinned (`s5_pa_pin`). So the ghost steps that `VStep4` does not
exclude there are not `S5` steps: a step into the other definition `@main` (`not_s5_wrong_def`), a
step into `@inc` with another argument (`not_s5_wrong_args`), and a `LibCallStep` (the collapse of
the whole call into one `io` step; `not_s5_lib`). The first two are the steps that make `VStep4`'s
runs request-nondeterministic (a ghost `VStep.call` into the wrong callee or with the wrong
arguments). `not_s5_lib` is a mutation of `S5` only: main's `VStep4` already excludes that step
(`LibHeadOK`, `VStep4.not_lib_of_noIO`). A concrete ghost `VStep.call` is not built: its `TauTo` premise ranges over every runner
with `mcfg_ctx F` (as `VStep4CallExamples` explains for its own deferred mutation). The generic
mutation of `ReadsDet`, a branching machine whose two runs answer differently, is
`RelF5Reads.Examples.not_readsDet_Sb2`/`not_oracleFrom_Sb2`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (VStep4 Reach4 NoLibHead LibCallStep)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelF5.DetExamples

open Equiv.Whole.VStep4CallExamples (csP csV lower_cs csfacts csdefs spinDf mainDf spinB0 mainB0)
open Equiv.Whole.RunHypF3CallPinExamples (paInc paMain paIncB0 paMainB0 callInc argsP pI ptrT)
open Equiv.Examples.P3dF3 (F3_ptr_argV)

/-! ## Instance: `call_spin.ll` -/

/-- `call_spin.ll` is an F5 program. -/
theorem inF5D_cs : Equiv.Corr.InF5D (Equiv.Corr.lower csP) := by
  rw [lower_cs]; decide +kernel

/-- `readsDet_S5` at `call_spin.ll`: its `S5` runs make prefix-comparable requests. -/
theorem readsDet_cs (F : FTab) (Rq : VPos → List Equiv.Ops.FOracle.Req) (x0 : VPos) :
    ReadsDet (S5 (Equiv.Corr.lower csP) F) Rq x0 := by
  exact readsDet_S5 inF5D_cs Rq x0

/-- **The real call step is the only `S5` step** at `@main`'s call head on `call_spin.ll`: a
reachable position with an `S5` successor that enters `@spin` (one caller on the stack), and every
`S5` successor is that one. -/
theorem s5_cs : ∃ F x0 y, Reach4 csP F x0 ∧ S5 (Equiv.Corr.lower csP) F x0 y ∧ y.callers.length = 1 ∧
    ∀ y', S5 (Equiv.Corr.lower csP) F x0 y' → y' = y := by
  open Equiv.Whole.RunHypF3Reach in (
    have hrv : runV csP = interpreter [string.ofString "todo"] (link_all [csP] []) :=
      congrArg (fun a => interpreter [a] (link_all [csP] [])) (by decide +kernel)
    obtain ⟨hfindM, hfindS, hlen, hnS, hnM, md, hcode⟩ := csfacts
    have hnd0 : ((csV.m_declarations ++ csV.m_definitions.map df_prototype).map dc_name ++
        csV.m_globals.map (·.g_ident)).Nodup := by decide +kernel
    obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, hds, hlib, -⟩ :=
      Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [csP] []) csV mainDf lower_cs
        (by decide +kernel) hnd0
        (by rw [csdefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
        (by intro g hg; cases hg) (by intro g hg; cases hg)
        (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
        (by rw [csdefs]; simp) hnM
    let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
    have hpin4 : Equiv.Whole.GlueF4.EntryPin4 csV s0 :=
      Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
    obtain ⟨fvS, hfvS, hlkS⟩ := hds spinDf (by rw [csdefs]; simp)
    let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
    let va := allocaPtr σp
    let bs := List.zip (df_args mainDf) (mainArgs pa)
    let s := callStV s0 (allocaSt σp) bs
    have hx0 : VMainEntry csV F fv (mainArgs pa) s0 ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
      ⟨mainDf, mainB0, bs, [], allocaSt σp, allocaSt σp, va, by rw [csdefs]; simp, hnM, hfv, hfindM,
        combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
    have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "spin") = none := by decide +kernel
    have hfv' : Maps.lookup (Name (string% "spin")) (globals s) = some fvS := by
      rw [← hnS]; exact hfvS
    have st1 := VStep.call (q := csV) (F := F) (entryFrm mainDf mainB0 (some va)) _ [] [] s s (fun _ => none)
      _ _ _ _ _ spinDf spinB0 (by show mainB0.blk_code = _; rw [hcode]) rfl
      (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r (IVoid 0) (DTYPE_Base DTYPE_Void) (string% "spin") [] [] md
        (some va) hint rfl rfl k s [] fvS rfl hfv') hlkS (by rw [csdefs]; simp) hfvS hfindS
    have hn0 : NoLibHead csV ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ := by
      intro i c' h
      have h' : mainB0.blk_code = i :: c' := h
      rw [hcode] at h'
      injection h' with h1; subst h1; exact ⟨rfl, by with_unfolding_all rfl⟩
    have hR0 : Reach4 csP F ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
      ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_cs ▸ hx0, .refl _, lower_cs ▸ .inr ⟨hpin4, hV⟩,
        Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_cs ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩
    have hP : CallPin csV F ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩
        ⟨entryFrm spinDf spinB0 (some (callVa s)),
          [⟨{ entryFrm mainDf mainB0 (some va) with code := [] },
            Equiv.Sim.Call.callPost (IVoid 0) (DTYPE_Base DTYPE_Void) [] md, s⟩],
          callSt s spinDf (Equiv.Sim.Call.callArgs [] []), fun _ => none⟩ := by
      intro i c' h _
      have h' : mainB0.blk_code = i :: c' := h
      rw [hcode] at h'
      injection h' with h1 h2; subst h1; subst h2
      exact ⟨IVoid 0, DTYPE_Base DTYPE_Void, [], [], [], md, [], spinDf, spinB0, by rw [hnS],
        by rw [csdefs]; simp, hfindS, .nil, rfl⟩
    have s5 := S5.of_call st1 hn0 hP rfl
    have hnd : (csV.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup :=
      lower_cs ▸ nodup_of_inF5D inF5D_cs
    rw [lower_cs]
    exact ⟨F, _, _, hR0, s5, rfl, fun y' h => S5_det hnd h s5⟩)

/-! ## Mutations: `ptr_arg.ll` -/

/-- **An `S5` step at `call @inc(ptr %p)` is pinned**: the head is not a library head, so the step is
a `VStep` with `CallPin`. -/
theorem s5_pa_pin {F : FTab} {x y : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) (h : S5 F3_ptr_argV F x y) :
    VStep F3_ptr_argV F x y ∧ CallPin F3_ptr_argV F x y := by
  rcases h.1 with ⟨v, -, hP⟩ | ⟨-, hN⟩
  · exact ⟨v, hP⟩
  · exact absurd (fun i c' hc' => by
      rw [hc] at hc'; cases hc'
      exact ⟨rfl, Equiv.Whole.GlueF4.libIO?_nil rfl _⟩) hN

/-- **Ghost into another definition**: a step at `call @inc(ptr %p)` that enters `@main` is not an
`S5` step. -/
theorem not_s5_wrong_def {F : FTab} {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) (post : exc ⊕ dvalue → CFGtop Unit) (args : List (dtyp × dvalue)) :
    ¬ S5 F3_ptr_argV F x ⟨entryFrm paMain paMainB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, post, x.st⟩ :: x.callers, callSt x.st paMain args, x.log⟩ := by
  intro h
  exact Equiv.Whole.RunHypF3CallPinExamples.callPin_rejects_wrong_def hc post args (s5_pa_pin hc h).2

/-- **Ghost with another argument**: when `%p` holds `pv`, a step into `@inc` binding `%p` to
`w ≠ pv` is not an `S5` step. -/
theorem not_s5_wrong_args {F : FTab} {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) {pv w : dvalue}
    (hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local pI)) x.st pv) (hw : w ≠ pv)
    (post : exc ⊕ dvalue → CFGtop Unit) :
    ¬ S5 F3_ptr_argV F x ⟨entryFrm paInc paIncB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, post, x.st⟩ :: x.callers, callSt x.st paInc [(ptrT, w)], x.log⟩ := by
  intro h
  exact Equiv.Whole.RunHypF3CallPinExamples.callPin_rejects_wrong_args hc hev hw post (s5_pa_pin hc h).2

/-- **Ghost library step**: at `call @inc(ptr %p)`, a `LibCallStep` is not an `S5` step (nor a
`VStep4` step, by `LibHeadOK`): the head is not a library head, and the pinned call step adds a caller, which a
`LibCallStep` does not. -/
theorem not_s5_lib {F : FTab} {x y : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) (h : LibCallStep F x y) :
    ¬ S5 F3_ptr_argV F x y := by
  intro h5
  obtain ⟨-, hP⟩ := s5_pa_pin hc h5
  obtain ⟨dvs, -, hy⟩ := Equiv.Whole.RunHypF3CallPinExamples.callPin_callee hc hP
  have hlen := congrArg (fun y : VPos => y.callers.length) hy
  simp only [List.length_cons] at hlen
  cases h with
  | intr _ _ _ _ _ _ _ _ _ _ _ _ _ => simp at hlen
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp at hlen

end Equiv.Whole.RelF5.DetExamples
