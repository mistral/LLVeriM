import Equiv.Whole.PrefixLockLibIoLeg
import Equiv.Whole.PrefixLockLkExamples
import Equiv.Whole.ExamplesRunF4
import Equiv.Whole.UBFreeF4ConverseStmt
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.RelF4Walk
import Equiv.Whole.PutsDefF4

/-!
# Rule 6 for the io half of leg L

Rule-6 instances for `PrefixLockLibIoLeg.lk_lib_io` / `leg_lib_io` at a real
corpus program, `data/p3d-programs/F4/putchar.ll`, whose `@main` starts with
`%a = call i32 @putchar(i32 79)` (a declared `@putchar`).

* **`putchar_lk_lib_io_main0`** (the instance). At every `LibOk` oracle, at `putchar.ll`'s real `@main`
  entry `mainPos0` (Vellvm's `entry_main0_F4`, LLVM2Lean's `initModule`, through
  `PrefixLockLkExamples.lockAt_main0_real`), `Lk` holds, the head is a `libIO?` head that is not an
  intrinsic, `LibHeadOK` holds there (`LibHeadOK.of_io`), and `lk_lib_io` gives `DoneL` or a
  `LibCallStep` to a position where `Lk` holds again. Every premise of `lk_lib_io` is discharged on the
  real program: `CorrWith`, `InF4D`, `InF4L`, `LibOk`'s two halves (`hLO`, `hLE`), the head facts, and
  layer 1 (`hK`) through `not_bad4_putchar` (no position with this head is `Bad4`). `converse4_stmt` is
  passed as the proved `UBFreeF4Converse4.converse4`, so the instance has no premise beyond `LibOk`.
* **`not_bad4_putchar`**: a head `call i32 @putchar(i32 79)` is never `Bad4`. It has no memory access
  (`RunHypF3NoMem.not_bad_of_noMem`); it is not a store, `malloc`, memory intrinsic or `free`; and it is
  not `BadPutsByte`, whose one argument would evaluate to a pointer, while `i32 79` evaluates to an
  integer (`EvalTo.det`).
* **Mutations** (one-point), on the same putchar instance:
  - `putchar_hLE_mutation` (the `hLE` premise, `LibOk`'s environment half): at `orcEnv1` (every
    environment answer `1`, every `int` answer `0`), the same real `mainPos0` satisfies every other
    premise of `lk_lib_io` (`Lk`, `hLO`, the head, `LibHeadOK`, `¬ Bad4`), but `hLE` is false, and
    `call_step4_libX`'s `ExcusedL4` alternative, the one `lk_lib_io` refutes with `hLE`, holds there.
  - `putchar_hLO_mutation` (the `hLO` premise, `LibOk`'s `int` half): the symmetric case at `orcInt1`.
* **Guard witness** (not a premise removal of `lk_lib_io`, which takes `hio` directly):
  - `pd_not_libHeadOK` (the `LibHeadOK` guard that `leg_lib_io` reads through `ioHead_of_guard`): at
    `puts_defined.ll`'s real `Reach4` call head `call i32 @puts(i32 1)` (a *defined* `@puts`, no
    declaration; `PutsDefF4.reach4_pd`), the head is not an intrinsic and `LibHeadOK` is false, so the
    guard is not vacuous on reachable positions. The step there is an ordinary `VStep` into the
    definition, not a `LibCallStep`: this shows the guard has content, not that a `LibCallStep` could
    reach a non-`libIO?` head without it.

The definitions `putcharW`, `mainDef`, `b0`, `mainFn` and their facts repeat those in
`PrefixLockLibLegExamples`; this file does not import it.

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockLibIoExamples

open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.GlueF4 (Bad4 LibCallStep LibHeadOK libIntr? libIO? withLogG headStore headMalloc headMemIntr
  headFree isMallocExp isFreeExp)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.PrefixLockL4 (Lk)
open Equiv.Whole.UBFreePrefixLockProofF4 (DoneL)
open Equiv.Whole.ExamplesRunF4 (F4_putcharP F4_putcharV F4_putcharM inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)
open LLVM2Lean.IR (Module Func)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The head `call i32 @putchar(i32 79)` -/

/-- The callee `@putchar`. -/
abbrev putcharE : exp dtyp := EXP_Ident (ID_Global (Name (string% "putchar")))

/-- The argument of the call, `i32 79`. -/
def arg79 : (dtyp × exp dtyp) × List param_attr :=
  ((DTYPE_Base (DTYPE_I 32), EXP_Integer (.IntDecimal (.Pos (.D7 (.D9 .Nil))))), [])

/-- `%a = call i32 @putchar(i32 79)`. -/
abbrev callI (md : Equiv.Corr.VMd) : Equiv.Whole.RunHypF3.VInstrT :=
  (((IId (Name (string% "a"))), INSTR_Call (DTYPE_Base (DTYPE_I 32), putcharE) [arg79] [] []), md)

theorem callI_intr (md : Equiv.Corr.VMd) : libIntr? (callI md) = none := by
  simp only [libIntr?]; decide +kernel

theorem putcharE_malloc : isMallocExp putcharE = false := by decide +kernel
theorem putcharE_free : isFreeExp putcharE = false := by decide +kernel
theorem putchar_memIntr : Equiv.Corr.memIntr? (string% "putchar") = none := by decide +kernel

/-- **No position whose head is `call i32 @putchar(i32 79)` is `Bad4`**, in any module and table. -/
theorem not_bad4_putchar (q : mcfg dtyp) (F : FTab) (x : VPos) (md : Equiv.Corr.VMd) (rest : code dtyp)
    (hc : x.top.code = callI md :: rest) : ¬ Bad4 q F x := by
  rintro (hB | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, sp, _, _, hc', -, -, he, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
  · refine Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (x := withLogG q x) ?_ hB
    intro i c h; have h' : x.top.code = i :: c := h; rw [hc] at h'; cases h'; rfl
  · unfold headStore at h; rw [hc] at h; cases h
  · unfold headMalloc at h; rw [hc] at h; simp only [putcharE_malloc] at h; cases h
  · -- `BadPutsByte`: its one argument evaluates to a pointer, but `i32 79` is an integer
    rw [hc] at hc'; injection hc' with h1
    simp only [callI, arg79, Prod.mk.injEq, instr.INSTR_Call.injEq, List.cons.injEq] at h1
    obtain ⟨⟨-, ⟨-, -⟩, ⟨⟨⟨rfl, rfl⟩, -⟩, -⟩, -⟩, -⟩ := h1
    have h79 : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base (DTYPE_I 32))) arg79.1.2 x.st
        (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 79))) :=
      Equiv.Whole.RelF4.evalTo_atom4 rfl
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det he h79
  · unfold headMemIntr at h; rw [hc] at h; simp only [putchar_memIntr] at h; cases h
  · unfold headFree at h; rw [hc] at h; simp only [putcharE_free] at h; cases h

/-! ## `putchar.ll` -/

/-- The correspondence witnesses of `putchar.ll` (`inferWits`, as `putcharW`). -/
def putcharW : List FnWit :=
  match Equiv.Corr.inferWits F4_putcharV F4_putcharM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_putchar : CorrWith putcharW F4_putcharV F4_putcharM :=
  Equiv.Corr.corrWith?_sound (by
    have h : (Equiv.Corr.corrWith? putcharW F4_putcharV F4_putcharM).toBool = true := by decide +kernel
    revert h; cases Equiv.Corr.corrWith? putcharW F4_putcharV F4_putcharM <;> simp [Except.toBool])

/-- Vellvm's `@main` (definition `0`). -/
def mainDef : VDef := F4_putcharV.m_definitions[0]!
/-- Its entry block. -/
def b0 : block dtyp := (blks (df_instrs mainDef))[0]!
/-- LLVM2Lean's `@main` (function `0`). -/
def mainFn : Func := F4_putcharM.funcs[0]!

set_option maxRecDepth 10000 in
theorem mainDef_get : F4_putcharV.m_definitions[0]? = some mainDef := rfl

set_option maxRecDepth 10000 in
theorem hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 := rfl

set_option maxRecDepth 10000 in
/-- `@main`'s entry block starts with `%a = call i32 @putchar(i32 79)`. -/
theorem b0_code : ∃ md rest, b0.blk_code = callI md :: rest := ⟨_, _, rfl⟩

theorem inF4D_putchar : InF4D F4_putcharV :=
  lower_F4_putchar ▸ Equiv.Corr.lower_F4 F4_putcharP inF4_F4_putchar

theorem inF4L_putchar : InF4L F4_putcharM :=
  Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 F4_putcharP inF4_F4_putchar) inF4_F4_putchar
    scalarParams_F4_putchar corrP_F4_putchar

/-- `putchar.ll` declares `@putchar`, so the head is a `libIO?` head. -/
theorem callI_io (md : Equiv.Corr.VMd) : libIO? F4_putcharV (callI md) = true := by
  have hnm : Name (string% "putchar") = Equiv.FragX.nm "putchar" := by decide +kernel
  have h := Equiv.Whole.GlueF4.libIO?_putchar (q := F4_putcharV) (id := IId (Name (string% "a")))
    (dt := DTYPE_Base (DTYPE_I 32)) (args := [arg79]) (anns := []) (obs := []) (md := md)
    (by rw [← hnm]; decide +kernel)
  rw [← hnm] at h
  exact h

/-- **`Lk` at `putchar.ll`'s real `@main` entry**, at every oracle (`lockAt_main0_real`; no caller,
so `ResumeOK` is `True`). -/
theorem putchar_lk_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr),
      Lk F4_putcharV putcharW F4_putcharM F s0.2.2 o 0 (pure []) (mainPos0 mainDef b0 s0 σ2 va) := by
  have h := Equiv.Whole.PrefixLockLkExamples.lockAt_main0_real F4_putcharP F4_putcharM inF4_F4_putchar
    scalarParams_F4_putchar corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0 mainFn
    (by rw [lower_F4_putchar]; exact mainDef_get) (by rw [lower_F4_putchar]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rw [lower_F4_putchar]; decide +kernel)
    (by decide +kernel) (by rfl) (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_F4_putchar] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, -, -, -, -, μ, cv, cl, hR, evs, K, hK, hrunL⟩ := h
  exact ⟨F, s0, σ2, va, μ, cv, cl, evs, K, hR, hK, hrunL, trivial⟩

/-! ## The instance -/

/-- **Rule-6 instance of the io half of leg L** (`lk_lib_io`) at `putchar.ll`'s real `@main`
entry: at every `LibOk` oracle, `Lk` holds at `mainPos0`, its head `call i32 @putchar(i32 79)` is a
non-intrinsic `libIO?` head with `LibHeadOK`, it is not `Bad4`, and `lk_lib_io` (with the proved
`converse4`) gives `DoneL` or one `LibCallStep` to a position where `Lk` holds. -/
theorem putchar_lk_lib_io_main0 (o : Orc) (hok : Equiv.Whole.LibOk F4_putcharM "putchar.ll" o) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (md : Equiv.Corr.VMd) (rest : code dtyp),
      Lk F4_putcharV putcharW F4_putcharM F s0.2.2 o 0 (pure []) (mainPos0 mainDef b0 s0 σ2 va) ∧
      (mainPos0 mainDef b0 s0 σ2 va).top.code = callI md :: rest ∧
      libIO? F4_putcharV (callI md) = true ∧ libIntr? (callI md) = none ∧
      LibHeadOK F4_putcharV (mainPos0 mainDef b0 s0 σ2 va) ∧
      ¬ Bad4 F4_putcharV F (mainPos0 mainDef b0 s0 σ2 va) ∧
      (DoneL F4_putcharM 0 (pure []) o ∨
        ∃ z', LibCallStep F (mainPos0 mainDef b0 s0 σ2 va) z' ∧
          Lk F4_putcharV putcharW F4_putcharM F s0.2.2 o 0 (pure []) z') := by
  obtain ⟨F, s0, σ2, va, hz⟩ := putchar_lk_main0 o
  obtain ⟨md, rest, hc⟩ := b0_code
  have hc' : (mainPos0 mainDef b0 s0 σ2 va).top.code = callI md :: rest := hc
  have hnb := not_bad4_putchar F4_putcharV F _ md rest hc'
  exact ⟨F, s0, σ2, va, md, rest, hz, hc', callI_io md, callI_intr md,
    LibHeadOK.of_io hc' (callI_io md), hnb,
    Equiv.Whole.PrefixLockLibIoLeg.lk_lib_io Equiv.Whole.UBFreeF4Converse4.converse4 F4_putcharV putcharW
      F4_putcharM F _ o 0 _ corrWith_putchar inF4D_putchar inF4L_putchar hok.1 hok.2 hz hc' (callI_io md)
      (callI_intr md) (fun hb => absurd hb hnb)⟩

/-- The same instance at the zero oracle (`libOk_zero`). -/
theorem putchar_lk_lib_io_main0_zero :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr),
      Lk F4_putcharV putcharW F4_putcharM F s0.2.2 Orc.zero 0 (pure []) (mainPos0 mainDef b0 s0 σ2 va) ∧
      (DoneL F4_putcharM 0 (pure []) Orc.zero ∨
        ∃ z', LibCallStep F (mainPos0 mainDef b0 s0 σ2 va) z' ∧
          Lk F4_putcharV putcharW F4_putcharM F s0.2.2 Orc.zero 0 (pure []) z') := by
  obtain ⟨F, s0, σ2, va, -, -, hz, -, -, -, -, -, h⟩ :=
    putchar_lk_lib_io_main0 Orc.zero (Equiv.Whole.libOk_zero _ _)
  exact ⟨F, s0, σ2, va, hz, h⟩

/-! ## Mutation 1: the `hLE` premise -/

/-- An oracle whose environment answers are all `1` and whose `int` answers are all `0`. -/
def orcEnv1 : Orc := ⟨fun _ => 0, fun _ => 1⟩

/-- **Mutation (rule 6, `hLE`).** At `orcEnv1`, the same real `mainPos0` satisfies every premise of
`lk_lib_io` except `hLE`: `Lk`, `hLO`, the `libIO?` non-intrinsic head, `LibHeadOK`, and `¬ Bad4`
(so `hK`). `hLE` (`∀ n, o.env n = 0`) is false, and `ExcusedL4 orcEnv1 cl` holds at every LLVM2Lean
segment `cl`: `call_step4_libX`'s `ExcusedL4` alternative, which `lk_lib_io` refutes only through
`hLE` (`libOk_not_excusedL4`), is available there with no step taken. -/
theorem putchar_hLE_mutation :
    (∀ n, orcEnv1.int n ≠ 1) ∧ ¬ (∀ n, orcEnv1.env n = 0) ∧
    (∀ cl, Equiv.Whole.GlueF4.ExcusedL4 orcEnv1 cl) ∧
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (md : Equiv.Corr.VMd) (rest : code dtyp),
      Lk F4_putcharV putcharW F4_putcharM F s0.2.2 orcEnv1 0 (pure []) (mainPos0 mainDef b0 s0 σ2 va) ∧
      (mainPos0 mainDef b0 s0 σ2 va).top.code = callI md :: rest ∧
      libIO? F4_putcharV (callI md) = true ∧ libIntr? (callI md) = none ∧
      LibHeadOK F4_putcharV (mainPos0 mainDef b0 s0 σ2 va) ∧
      ¬ Bad4 F4_putcharV F (mainPos0 mainDef b0 s0 σ2 va) := by
  obtain ⟨F, s0, σ2, va, hz⟩ := putchar_lk_main0 orcEnv1
  obtain ⟨md, rest, hc⟩ := b0_code
  have hc' : (mainPos0 mainDef b0 s0 σ2 va).top.code = callI md :: rest := hc
  refine ⟨fun n => by simp [orcEnv1], fun h => absurd (h 0) (by simp [orcEnv1]),
    fun _ => .inr ⟨0, by simp [orcEnv1]⟩, F, s0, σ2, va, md, rest, hz, hc', callI_io md, callI_intr md,
    LibHeadOK.of_io hc' (callI_io md), not_bad4_putchar F4_putcharV F _ md rest hc'⟩

/-- An oracle whose `int` answers are all `1` and whose environment answers are all `0`. -/
def orcInt1 : Orc := ⟨fun _ => 1, fun _ => 0⟩

/-- **Mutation (rule 6, `hLO`)**, symmetric to `putchar_hLE_mutation`. At `orcInt1`, the same real
`mainPos0` satisfies every premise of `lk_lib_io` except `hLO`: `Lk`, `hLE`, the `libIO?`
non-intrinsic head, `LibHeadOK` and `¬ Bad4`. `hLO` (`∀ n, o.int n ≠ 1`) is false, and
`ExcusedL4 orcInt1 cl` holds at every segment, through its left disjunct. -/
theorem putchar_hLO_mutation :
    ¬ (∀ n, orcInt1.int n ≠ 1) ∧ (∀ n, orcInt1.env n = 0) ∧
    (∀ cl, Equiv.Whole.GlueF4.ExcusedL4 orcInt1 cl) ∧
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (md : Equiv.Corr.VMd) (rest : code dtyp),
      Lk F4_putcharV putcharW F4_putcharM F s0.2.2 orcInt1 0 (pure []) (mainPos0 mainDef b0 s0 σ2 va) ∧
      (mainPos0 mainDef b0 s0 σ2 va).top.code = callI md :: rest ∧
      libIO? F4_putcharV (callI md) = true ∧ libIntr? (callI md) = none ∧
      LibHeadOK F4_putcharV (mainPos0 mainDef b0 s0 σ2 va) ∧
      ¬ Bad4 F4_putcharV F (mainPos0 mainDef b0 s0 σ2 va) := by
  obtain ⟨F, s0, σ2, va, hz⟩ := putchar_lk_main0 orcInt1
  obtain ⟨md, rest, hc⟩ := b0_code
  have hc' : (mainPos0 mainDef b0 s0 σ2 va).top.code = callI md :: rest := hc
  refine ⟨fun h => absurd rfl (h 0), fun n => by simp [orcInt1],
    fun _ => .inl ⟨0, by simp [orcInt1]⟩, F, s0, σ2, va, md, rest, hz, hc', callI_io md, callI_intr md,
    LibHeadOK.of_io hc' (callI_io md), not_bad4_putchar F4_putcharV F _ md rest hc'⟩

/-! ## Guard witness: `LibHeadOK` (for `leg_lib_io`) -/

/-- **Mutation (rule 6, `LibHeadOK`).** On `puts_defined.ll` (a *defined* `@puts`, no declaration),
main's real call head `call i32 @puts(i32 1)` is a `Reach4` position that takes a real `VStep4`, its
head is not an intrinsic, and `LibHeadOK` is false there (`pd_not_io`). So the guard that
`ioHead_of_guard` reads (`leg_lib_io`) is not vacuous on reachable positions. The step there is an
ordinary `VStep` into the definition, not a `LibCallStep`, so this shows the guard has content; it does
not exhibit a `LibCallStep` to a non-`libIO?` head. -/
theorem pd_not_libHeadOK :
    ∃ (F : FTab) (x0 y : VPos), Equiv.Whole.GlueF4.Reach4 Equiv.Whole.PutsDefF4.pdP F x0 ∧
      Equiv.Whole.GlueF4.VStep4 (Equiv.Corr.lower Equiv.Whole.PutsDefF4.pdP) F x0 y ∧
      Equiv.Whole.GlueF4.NoIntrHead x0 ∧
      ¬ LibHeadOK (Equiv.Corr.lower Equiv.Whole.PutsDefF4.pdP) x0 := by
  obtain ⟨F, x0, y, md, hc, -, hn, h4, hR, -, -⟩ := Equiv.Whole.PutsDefF4.reach4_pd
  refine ⟨F, x0, y, hR, h4, fun i c h => (hn i c h).1, fun hH => ?_⟩
  obtain ⟨hi, hio⟩ := hn _ _ hc
  rw [hH _ _ hc hi] at hio
  cases hio

end Equiv.Whole.PrefixLockLibIoExamples
