import Equiv.Whole.RelF4Lock
import Equiv.Whole.ExamplesRunF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.GlueF1 (SegV SegL)
open LLVM2Lean.IR (Module)
open FVM (Orc)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# The `putchar` steps of `putchar.ll` at `LibOk`

`putchar.ll`'s `@main` is three `putchar` calls with constant arguments, then `ret i32 3`. At a
`LibOk` oracle each call is a library step with known bytes and a known next position:

* **`putchar_libStep_at`** (generic in the program): at a position in `R_F4` whose head is
  `call @putchar(i32 n)` with an integer literal `n` evaluating to the `i32` `x32`, the step is
  `RelF4.LibStepBs` (`GlueF4.LibStep` with the bytes named) with bytes `[repr 8 (unsigned 32 x32)]`,
  to a position in `R_F4` whose frame is `x.top` with the call removed. From
  `RelF4.call_step4_putchar_bs` (the proof of `call_step4_putchar`, which keeps the argument's value
  and the next frame): `ExcusedL4` is refuted by `libOk_not_excusedL4`, `CallUb4` (a `poison`
  argument) because the literal evaluates to an integer. `call_step4_putchar` never produces
  `ExcusedV4`, so nothing about `Bad4` is needed. A block entry (`AtBlockF4`, as at `mainPos0`) is
  first moved to `MidBlockF4` (`RelF4Lock.atBlock_mid4`).
* **`putchar_ll_libStep`**: the same for `putchar.ll` (`F4_putcharV`/`F4_putcharM`, any `ws` with
  `CorrWith`) at the three literals `79`, `75`, `10`, with bytes `[repr 8 k]`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LibEndsF4Putchar

open Equiv.Whole.RelF4 (R_F4 LibStepBs)

/-- The callee `@putchar`. -/
abbrev putcharE : exp dtyp := EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))

/-- `call i32 @putchar(i32 n)`, with result `id`, annotations `anns` and bundles `obs`. -/
abbrev callK (id : instr_id) (n : int_syntax) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) : Equiv.Whole.RunHypF3.VInstrT :=
  ((id, INSTR_Call (DTYPE_Base (DTYPE_I 32), putcharE)
    [((DTYPE_Base (DTYPE_I 32), EXP_Integer n), [])] anns obs), md)

/-- **A `putchar` call with a literal argument at `LibOk`** is a library step writing its byte, to
the position after the call (generic in the program).

Coverage: `RelF4.call_step4_putchar_bs` has exactly three alternatives, `ExcusedL4`, `CallUb4` and the
library step; `ExcusedV4` does not arise from `call_step4_putchar` (no `Bad4` case), so no
`not_bad4_putchar` is needed. `ExcusedL4` is refuted by `GlueF4.libOk_not_excusedL4`, and `CallUb4`
(a `poison` argument) by the literal argument, which evaluates to `DVALUE_I 32 x32`. -/
theorem putchar_libStep_at {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {file : String} (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q)
    (hok : Equiv.Whole.LibOk m file o) {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F4 q ws m F genv o μ x cv cl)
    {id : instr_id} {n : int_syntax} {x32 : Vellvm.Numeric.Integers.bit_int 32}
    (hn : denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 32)) n =
      Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 x32)))
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    {rest : code dtyp} (hc : x.top.code = callK id n anns obs md :: rest) :
    LibStepBs q F m o (fun μ' x' cv' cl' => R_F4 q ws m F genv o μ' x' cv' cl' ∧
        x'.top = { x.top with code := rest }) μ x cv cl
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] := by
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  have hM : RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (RelF4.InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) := by
    rcases hA with ⟨lb, b, ρ, s, hA, hos⟩ | hM
    · exact ⟨lb, b, [], b.insts, ρ, s, RelF4.atBlock_mid4_at q ws m F genv o hH hA, hos⟩
    · exact hM
  have hv : ∀ (l : Vellvm.Semantics.Handlers.Local.local_env) (g : Vellvm.Semantics.Handlers.Global.global_env),
      ([((DTYPE_Base (DTYPE_I 32), EXP_Integer n), ([] : List param_attr))] : List ((dtyp × exp dtyp) × List param_attr)).mapM
        (fun p => Equiv.Sim.LocalsLive4.atomVal4 l g (some p.1.1) p.1.2) =
        some [DVALUE_Base (DVALUE_I 32 x32)] := by
    intro l g
    simp only [List.mapM_cons, List.mapM_nil, Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
      Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, hn]
    rfl
  rcases RelF4.call_step4_putchar_bs q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id _ _ anns obs md
      rest hc hf with hx | ⟨hp, -⟩ | ⟨y32, hy, h⟩
  · exact absurd hx (GlueF4.libOk_not_excusedL4 hok cl)
  · rw [hv] at hp; cases hp
  · rw [hv] at hy
    cases hy
    exact h

/-! ## `putchar.ll` -/

open Equiv.Whole.ExamplesRunF4 (F4_putcharV F4_putcharM F4_putcharP inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)

/-- The decimal literal `k` (as Vellvm's parser writes `79`, `75`, `10`). -/
def lit79 : int_syntax := .IntDecimal (.Pos (.D7 (.D9 .Nil)))
def lit75 : int_syntax := .IntDecimal (.Pos (.D7 (.D5 .Nil)))
def lit10 : int_syntax := .IntDecimal (.Pos (.D1 (.D0 .Nil)))

theorem inF4D_putchar : InF4D F4_putcharV :=
  lower_F4_putchar ▸ Equiv.Corr.lower_F4 F4_putcharP inF4_F4_putchar

theorem inF4L_putchar : InF4L F4_putcharM :=
  Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 F4_putcharP inF4_F4_putchar) inF4_F4_putchar
    scalarParams_F4_putchar corrP_F4_putchar

theorem putchar_decl : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD F4_putcharV := by
  decide +kernel

theorem hn79 : denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 32)) lit79 =
    Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 79))) := by
  rfl
theorem hn75 : denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 32)) lit75 =
    Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 75))) := by
  rfl
theorem hn10 : denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 32)) lit10 =
    Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 10))) := by
  rfl

theorem byte79 : Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32
    (Vellvm.Numeric.Integers.repr 32 79)) = Vellvm.Numeric.Integers.repr 8 79 := by decide +kernel
theorem byte75 : Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32
    (Vellvm.Numeric.Integers.repr 32 75)) = Vellvm.Numeric.Integers.repr 8 75 := by decide +kernel
theorem byte10 : Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32
    (Vellvm.Numeric.Integers.repr 32 10)) = Vellvm.Numeric.Integers.repr 8 10 := by decide +kernel

/-- **`putchar.ll`'s three calls at `LibOk`**: at a position of `putchar.ll` in `R_F4` whose head is
`call i32 @putchar(i32 k)` for `(lit, k)` one of `(79, 79)`, `(75, 75)`, `(10, 10)`, the step is a
library step writing the byte `k`, to the position after the call. -/
theorem putchar_ll_libStep {ws : List FnWit} (hC : CorrWith ws F4_putcharV F4_putcharM)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    (hok : Equiv.Whole.LibOk F4_putcharM "putchar.ll" o) {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F4 F4_putcharV ws F4_putcharM F genv o μ x cv cl)
    {lit : int_syntax} {k : Z} (hk : (lit, k) = (lit79, 79) ∨ (lit, k) = (lit75, 75) ∨ (lit, k) = (lit10, 10))
    {id : instr_id} {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    {md : Equiv.Corr.VMd} {rest : code dtyp} (hc : x.top.code = callK id lit anns obs md :: rest) :
    LibStepBs F4_putcharV F F4_putcharM o (fun μ' x' cv' cl' =>
        R_F4 F4_putcharV ws F4_putcharM F genv o μ' x' cv' cl' ∧ x'.top = { x.top with code := rest })
      μ x cv cl [Vellvm.Numeric.Integers.repr 8 k] := by
  rcases hk with hk | hk | hk <;> cases hk
  · exact byte79 ▸ putchar_libStep_at hC inF4D_putchar inF4L_putchar putchar_decl hok hR hn79 hc
  · exact byte75 ▸ putchar_libStep_at hC inF4D_putchar inF4L_putchar putchar_decl hok hR hn75 hc
  · exact byte10 ▸ putchar_libStep_at hC inF4D_putchar inF4L_putchar putchar_decl hok hR hn10 hc

/-! ## Non-vacuity: `putchar.ll`'s entry block is exactly the three calls -/

/-- Vellvm's `@main` of `putchar.ll` (definition `0`). -/
def mainDef : VDef := F4_putcharV.m_definitions[0]!
/-- Its entry block. -/
def b0 : block dtyp := (blks (df_instrs mainDef))[0]!

set_option maxRecDepth 10000 in
theorem hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 := rfl

set_option maxRecDepth 10000 in
/-- **`@main`'s entry block is the three `putchar` calls** at the literals `79`, `75`, `10`, so the
hypothesis `hc` of `putchar_ll_libStep` holds at each of its three positions (`rest` is the
remaining calls). -/
theorem b0_code : ∃ (i1 i2 i3 : instr_id) (md1 md2 md3 : Equiv.Corr.VMd),
    b0.blk_code = [callK i1 lit79 [] [] md1, callK i2 lit75 [] [] md2, callK i3 lit10 [] [] md3] :=
  by
  have hnm : Equiv.FragX.nm "putchar" = Name (string% "putchar") := by decide +kernel
  simp only [callK, putcharE, hnm]
  exact ⟨_, _, _, _, _, _, rfl⟩

end Equiv.Whole.LibEndsF4Putchar
