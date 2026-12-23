import Equiv.Whole.F6OracleAA
import Equiv.Whole.RelF3Excused

/-!
# The oracle half of the relocated `malloc`

At a `malloc` head, the relocating witness `oracleOf6AA` answers LLVM2Lean's placement read with
`mallocAnsAA c`, where `c` is Vellvm's address (`nextAddr _ mallocAlign`). `¬ BadPlaceAA` gives the
placement premise in its `if` form: `RelocOk` when `c ≡ 8 mod 16`, `PlaceOk` at `mallocAlignL`
otherwise. These are the `hans` / `hok` inputs of `mallocCall_sim6AA` (HeapF6Reloc),
so the `malloc` split in `OtherIntrStepF6`/`OtherIntrWildF6` is the two calls below, the existing
size bridge (`hun`: `(unsigned sz xv).toInt = litInt nn % 2 ^ 64`, `OtherIntrStepF6`/`OtherIntrWildF6`),
and that lemma.

* `rq6AA_malloc`: the requests at a `malloc` head;
* `mallocAns_AA` / `mallocAns_AA_if`: the oracle's two answers there (`≠ 1`, then `mallocAnsAA c`),
  from `OracleFrom6 … Rq6AA` (the analogue of `OtherIntrWildF6`'s `hok`/`hans`);
* `mallocOk_AA` / `mallocOk_AA_call`: the `if`-form placement premise from `¬ BadPlaceAA` (the
  analogue of `OtherIntrWildF6`'s `hplace`), generically and at the literal-size call shape.
-/

namespace Equiv.Whole.F6OracleAAMalloc

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.InterpretationStack
open Vellvm.Numeric
open Equiv.Whole.F6
open Equiv.Whole.F6OracleAA
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo nextAddr)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)
open Equiv.Sim.VInstr (locals)
open Equiv.Whole.RelF6.Reloc (relocK RelocOk)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The answers (`hans`) -/

/-- **The requests at a `malloc` head** under `Rq6AA`: `allocSucceeds`, then the placement
`mallocAnsAA` of Vellvm's address. -/
theorem rq6AA_malloc {x : VPos} (hm : (headMalloc x).isSome = true) :
    Rq6AA x = [.base .free, .place (mallocAnsAA (nextAddr x.st.1 mallocAlign.toNat))] := by
  unfold Rq6AA
  split
  · rename_i hc
    unfold headMalloc at hm; rw [hc] at hm; simp at hm
  · rename_i hc
    unfold headMalloc at hm; rw [hc] at hm; simp at hm
  · simp only [hm, ↓reduceIte]

/-- **The oracle's answers at a `malloc` head** (`hok`/`hans` of `mallocCall_sim6AA`): under
`OracleFrom6 … Rq6AA`, with LLVM2Lean's counter at `k`, the first read (`allocSucceeds`) is not `1`
and the second (the placement) is `mallocAnsAA` of Vellvm's address. -/
theorem mallocAns_AA {H : Type} {q : mcfg dtyp} {F : FTab} {o : FVM.Orc} {x y : VPos} {k : Nat}
    {s : LLVM2Lean.IR.StG H} (hT : OracleFrom6 (VStep6 q F) Rq6AA o x k) (hstep : VStep6 q F x y)
    (ht : FVM.HasTicks.tick s .int = k) (hm : (headMalloc x).isSome = true) :
    o.int (FVM.HasTicks.tick s .int) ≠ 1 ∧
      o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
        mallocAnsAA (nextAddr x.st.1 mallocAlign.toNat) := by
  have hOA := oracleFrom6_handoff hT hstep ht
  rw [rq6AA_malloc hm] at hOA
  refine ⟨?_, ?_⟩
  · have := hOA 0 (by simp [ansList6])
    simp only [Nat.add_zero] at this
    rw [this]; simp [ansList6, Req6.ans, Equiv.Ops.FOracle.Req.ans]
  · have := hOA 1 (by simp [ansList6])
    rw [FVM.HasTicks.tick_bump_self, this]
    simp [ansList6, Req6.ans]

/-- `mallocAns_AA` with `mallocAnsAA` spelled out, the form `mallocCall_sim6AA` states. -/
theorem mallocAns_AA_if {H : Type} {q : mcfg dtyp} {F : FTab} {o : FVM.Orc} {x y : VPos} {k : Nat}
    {s : LLVM2Lean.IR.StG H} (hT : OracleFrom6 (VStep6 q F) Rq6AA o x k) (hstep : VStep6 q F x y)
    (ht : FVM.HasTicks.tick s .int = k) (hm : (headMalloc x).isSome = true) :
    o.int (FVM.HasTicks.tick s .int) ≠ 1 ∧
      o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
        (if nextAddr x.st.1 mallocAlign.toNat % 16 = 8 then
          (nextAddr x.st.1 mallocAlign.toNat).toNat + relocK
        else (nextAddr x.st.1 mallocAlign.toNat).toNat) :=
  mallocAns_AA hT hstep ht hm

/-! ## 2. The placement premise (`hok`) -/

/-- **The placement premise at a `malloc` head** from `¬ BadPlaceAA`: `RelocOk` at a relocated
address (`8 mod 16`), `PlaceOk` at `mallocAlignL` otherwise, for the size Vellvm evaluates. -/
theorem mallocOk_AA {F : FTab} {x : VPos} {t : dtyp} {e : exp dtyp} {v : dvalue} {vb : dvalue_base}
    (hB : ¬ BadPlaceAA F x) (hm : headMalloc x = some (t, e)) (hv : EvalTo F (some t) e x.st v)
    (hvb : dvalue_to_dvalue_base v = raise_ret vb) :
    if nextAddr x.st.1 mallocAlign.toNat % 16 = 8 then
      RelocOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat (nextAddr x.st.1 mallocAlign.toNat)
    else
      PlaceOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat mallocAlignL
        (nextAddr x.st.1 mallocAlign.toNat) := by
  by_cases hr : nextAddr x.st.1 mallocAlign.toNat % 16 = 8
  · rw [if_pos hr]
    exact Classical.byContradiction fun hno => hB (.inr ⟨t, e, v, vb, hm, hv, hvb, by rw [if_pos hr]; exact hno⟩)
  · rw [if_neg hr]
    exact Classical.byContradiction fun hno => hB (.inr ⟨t, e, v, vb, hm, hv, hvb, by rw [if_neg hr]; exact hno⟩)

/-- **`mallocOk_AA` at the call shape** `mallocCall_sim6AA` takes: `y = malloc(iN nn)` with a
literal size, which Vellvm evaluates to `unsigned (repr nn)`. -/
theorem mallocOk_AA_call {F : FTab} {x : VPos} (hB : ¬ BadPlaceAA F x) {y : raw_id} {dt : dtyp}
    {sz : positive} {nn : Vellvm.Syntax.LLVMAst.int_syntax} {pa : List (param_attr)}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((IId y, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
      [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)] anns []), md) :: c) :
    if nextAddr x.st.1 mallocAlign.toNat % 16 = 8 then
      RelocOk x.st.1 (Integers.unsigned sz (Integers.repr sz
        (Vellvm.Semantics.Attributes.denote_int_syntax nn))).toInt.toNat
        (nextAddr x.st.1 mallocAlign.toNat)
    else
      PlaceOk x.st.1 (Integers.unsigned sz (Integers.repr sz
        (Vellvm.Semantics.Attributes.denote_int_syntax nn))).toInt.toNat mallocAlignL
        (nextAddr x.st.1 mallocAlign.toNat) := by
  have hm : headMalloc x = some (DTYPE_Base (DTYPE_I sz), EXP_Integer nn) := by
    unfold headMalloc; rw [hcode]
    simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
  have hv : EvalTo F (some (DTYPE_Base (DTYPE_I sz))) (EXP_Integer nn) x.st
      (DVALUE_Base (.DVALUE_I sz (Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax nn)))) := by
    apply Equiv.Whole.RelF3Excused.evalTo_atom3
    simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
      denote_int_syntax_as_int, coerce_integer_to_int]
    rfl
  have h := mallocOk_AA hB hm hv rfl
  simp only [dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat] at h
  exact h

end Equiv.Whole.F6OracleAAMalloc
