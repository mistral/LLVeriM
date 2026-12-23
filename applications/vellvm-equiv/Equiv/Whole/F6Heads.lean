import Equiv.Whole.F6Oracle
import Equiv.Whole.F6OracleGenv
import Equiv.Whole.CallPremState
import Equiv.Whole.WalkLibF4
import Equiv.Corr.FragmentF5
import Equiv.Corr.FactsF6Heads

/-!
# `HeadsEval6` on `InF6` programs

`headsEval6_of_InF6`: on every `Reach6` position of an `InF6` program, the allocation heads
evaluate, which is the `HeadsEval6` premise of `F6Oracle.oracleOf6_run_ne_one` / `libOk_oracleOf6'`.

Both arms take the per-instruction facts from `FactsF6.allocaMalloc_ok`, at
the head's block of `lower p` (`Reach4.head_mem`):
* an `alloca` head has an LLVM2Lean type (`memTyOk 6`, `FactsF6.toTy_isSome6`), so an alignment
  (`allocaAlignL` is a `map` over `toTy?`), and no element count, so count `1`;
* a `malloc` head's one argument is an `i64` literal (`malloc`'s `declOk` prototype and
  `libArgsOk`), which evaluates to a constant.

The rule-6 instance and mutation are in `F6HeadsRun.lean`.
-/

namespace Equiv.Whole.F6Heads

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.CFG Vellvm.Syntax.ModuleRefs Vellvm.Syntax.Traversal
open Equiv.Fragment Equiv.FragX

open Equiv.Whole.RunHypF3 (AllocaCount EvalTo VPos FTab)
open Equiv.Whole.GlueF4 (headMalloc isMallocExp)
open Equiv.Whole.F6 (Reach6 HeadsEval6 allocaAlignL reach4_of_reach6)
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The `alloca` heads of an `InF6` program evaluate**: count `1` (only `align`), and a type with
an LLVM2Lean counterpart (`memTyOk 6`, `FactsF6.toTy_isSome6`), hence an alignment. -/
theorem allocaHead_of_InF6 {p : Prog} (hp : InF6 p) {F : FTab} {x : VPos} (hR : Reach6 p F x)
    {id : raw_id} {t : dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c) :
    ∃ n tl al, AllocaCount F anns x.st n ∧ Equiv.Bridge.toTy? t = some tl ∧
      allocaAlignL t anns = some al := by
  obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hR) hc
  obtain ⟨hty, hcnt⟩ := (Equiv.Corr.FactsF6.allocaMalloc_ok hp hd hb hi).1 t anns rfl
  obtain ⟨tl, htl⟩ := Option.isSome_iff_exists.1 hty
  refine ⟨1, tl, ?_⟩
  unfold allocaAlignL
  rw [htl]
  exact ⟨_, by unfold AllocaCount; rw [hcnt], rfl, rfl⟩

/-- **The `malloc` heads of an `InF6` program evaluate**: `libArgsOk` makes the argument an
integer literal, and `malloc`'s `declOk` prototype an integer type, so it is a constant. -/
theorem mallocHead_of_InF6 {p : Prog} (hp : InF6 p) {F : FTab} {x : VPos} (hR : Reach6 p F x)
    {t : dtyp} {e : exp dtyp} (hh : headMalloc x = some (t, e)) :
    ∃ v vb, EvalTo F (some t) e x.st v ∧ dvalue_to_dvalue_base v = raise_ret vb := by
  unfold headMalloc at hh
  split at hh
  case h_2 => cases hh
  rename_i iid dt f t' e' pa anns obs md c hc
  cases hm : isMallocExp f
  · simp [hm] at hh
  simp only [hm, ite_true, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hR) hc
  obtain ⟨-, rfl, n, rfl⟩ := (Equiv.Corr.FactsF6.allocaMalloc_ok hp hd hb hi).2 _ _ _ _ _ [] _ _ rfl hm
  refine ⟨_, _, Equiv.Whole.RelF3Excused.evalTo_atom3 (v := DVALUE_Base (DVALUE_I 64
    (Vellvm.Numeric.Integers.repr 64 (Vellvm.Semantics.Attributes.denote_int_syntax n)))) ?_, rfl⟩
  simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
    Vellvm.Semantics.Denotation.denote_int_syntax_as_int, coerce_integer_to_int]
  rfl

/-- **`HeadsEval6` holds along the run of an `InF6` program**: the last open
hypothesis of `libOk_oracleOf6'`, with no premise beyond `InF6`. -/
theorem headsEval6_of_InF6 {p : Prog} (hp : InF6 p) : ∀ F x, Reach6 p F x → HeadsEval6 F x :=
  fun _ _ hR => ⟨fun _ _ _ _ _ hc => allocaHead_of_InF6 hp hR hc,
    fun _ _ hh => mallocHead_of_InF6 hp hR hh⟩

/-- **The oracle witness is `LibOk` on every F6 program, from `AddrAdmissible` alone**:
`libOk_oracleOf6'` with its last open premise, `HeadsEval6` on every reached
position, discharged by `headsEval6_of_InF6`. -/
theorem libOk_oracleOf6_inF6 {p : Prog} (hp : InF6 p) (m : LLVM2Lean.IR.Module) (file : String)
    (hA : Equiv.Whole.F6.AddrAdmissible p) :
    Equiv.Whole.LibOk m file (Equiv.Whole.F6.oracleOf6 p m file) :=
  Equiv.Whole.F6OracleGenv.libOk_oracleOf6' hp m file hA (headsEval6_of_InF6 hp)

end Equiv.Whole.F6Heads
