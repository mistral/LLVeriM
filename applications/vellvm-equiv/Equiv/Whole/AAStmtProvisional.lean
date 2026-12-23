import Equiv.Whole.F6OracleAA
import Equiv.Whole.F6FullAA
import Equiv.Whole.GlueF6Step

/-!
# `Bad6AA` and the AA excuse lemmas

`Bad6AA` is provisional: `F6FullAA` fixes `AddrAdmissibleAA`, `NoRelocObs` and `RunHypF6AA`, which
this file uses, and has no counterpart of `Bad6AA` (the glue's excuse predicate, an internal
definition of the proof).

* `Bad6AA`: `GlueF6Step.Bad6` with `BadPlace` replaced by `F6OracleAA.BadPlaceAA` (only the
  `malloc` arm differs).

Lemmas:
* `not_bad6_of_not_bad6AA`: away from a `malloc` head, `¬ Bad6AA` gives `¬ Bad6` (the glue's
  non-`malloc` classes reuse today's producers through it).
* `runHypF6X_not_bad6AA`: `RunHypF6X (AddrAdmissibleAA p) p` refutes `Bad6AA` along the run, and
  `runHypF6AA_not_bad6AA` is it at `F6FullAA.RunHypF6AA`'s first half (at the AA instance).
* `headMalloc_none_of_libIntr`: a head that is not the `malloc` intrinsic has no `malloc` head.
* Rule 6 on `heap_gap.ll`: `heap_gap_badPlace_not_AA` (instance) and
  `not_badPlace_of_not_badPlaceAA_needs_noMalloc` (mutation: the no-`malloc`-head premise is needed).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AAStmtProvisional

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Whole.F6
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT VMainEntry)
open Equiv.Whole.GlueF4 (headMalloc PinF4)
open Equiv.Whole.GlueF6Step (Bad6)
open Equiv.Whole.F6OracleAA (BadPlaceAA badPlaceAA_imp)
open Equiv.Whole.F6FullAA (RunHypF6AA)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`Bad6` with relocation** (provisional): `Bad6`'s text with `BadPlace` replaced by
`BadPlaceAA`. -/
def Bad6AA (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  Equiv.Whole.GlueF4.Bad4 q F x ∨ BadPlaceAA F x ∨ BadStoreRange F x ∨ BadWild F x ∨
    BadUnnamedObs q F x ∨ BadDangling F x ∨ BadPtrMix F x

/-- `Bad6AA` is weaker than `Bad6`. -/
theorem bad6_of_bad6AA {q : mcfg dtyp} {F : FTab} {x : VPos} (h : Bad6AA q F x) : Bad6 q F x := by
  rcases h with b | b | b
  · exact .inl b
  · exact .inr (.inl (badPlaceAA_imp b))
  · exact .inr (.inr b)

/-- **Away from a `malloc` head, `BadPlaceAA` is `BadPlace`**: they share the `alloca` arm, and
their `malloc` arms need `headMalloc x = some _`. -/
theorem not_badPlace_of_not_badPlaceAA {F : FTab} {x : VPos} (h : ¬ BadPlaceAA F x)
    (hm : headMalloc x = none) : ¬ BadPlace F x := by
  rintro (b | ⟨t, e, v, vb, hh, -⟩)
  · exact h (.inl b)
  · rw [hm] at hh; cases hh

/-- **Away from a `malloc` head, `Bad6AA` is `Bad6`** (`not_badPlace_of_not_badPlaceAA`). -/
theorem not_bad6_of_not_bad6AA {q : mcfg dtyp} {F : FTab} {x : VPos} (h : ¬ Bad6AA q F x)
    (hm : headMalloc x = none) : ¬ Bad6 q F x := by
  rintro (b | b | b)
  · exact h (.inl b)
  · exact not_badPlace_of_not_badPlaceAA (fun b' => h (.inr (.inl b'))) hm b
  · exact h (.inr (.inr b))

/-- **`RunHypF6X (AddrAdmissibleAA p) p` rules out `Bad6AA` along `p`'s run** (`runHypF6_not_bad6`'s
proof). It reads only this half of `RunHypF6AA`, so the mallocs-only route (`RunHypF6AAM`, whose first
conjunct is the same `RunHypF6X`) uses it too. -/
theorem runHypF6X_not_bad6AA {p : Equiv.Fragment.Prog}
    (h : RunHypF6X (Equiv.Whole.F6FullAA.AddrAdmissibleAA p) p)
    {F : FTab} {x : VPos} (hx : Reach6 p F x) : ¬ Bad6AA (Equiv.Corr.lower p) F x := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨-, hP⟩, hS, hW, hU, hD, hM, -⟩ := h
  rintro ((b | b | b | b | b | b) | b | b | b | b | b | b)
  · exact h1 F x hx b
  · exact h2 F x hx b
  · exact h3 F x hx b
  · exact h4 F x hx b
  · exact h5 F x hx b
  · exact h6 F x hx b
  · exact hP F x hx b
  · exact (hS F x hx).1 b
  · exact hW F x hx b
  · exact hU F x hx b
  · exact hD F x hx b
  · exact hM F x hx b

/-- **`RunHypF6AA` rules out `Bad6AA` along `p`'s run**: `runHypF6X_not_bad6AA` at its first half. -/
theorem runHypF6AA_not_bad6AA {p : Equiv.Fragment.Prog} (h : RunHypF6AA p)
    {F : FTab} {x : VPos} (hx : Reach6 p F x) : ¬ Bad6AA (Equiv.Corr.lower p) F x :=
  runHypF6X_not_bad6AA h.1 hx

/-- **No `malloc` head without the `malloc` intrinsic**: if the head instruction's intrinsic is
not named `malloc` (in particular, if it is not an intrinsic call), `headMalloc` is `none`. -/
theorem headMalloc_none_of_libIntr {x : VPos} {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c)
    (hi : ∀ n, Equiv.Whole.GlueF4.libIntr? i = some n →
      string.eqb n (string.ofString "malloc") = false) :
    headMalloc x = none := by
  unfold headMalloc
  rw [hc]
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn args anns obs =>
    obtain ⟨t, f⟩ := fn
    simp only [Equiv.Whole.GlueF4.libIntr?] at hi
    split
    · rename_i heq
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
      obtain ⟨⟨⟨-, heq⟩, -⟩, -⟩ := heq
      obtain ⟨⟨-, rfl⟩, -⟩ := heq
      unfold Equiv.Whole.GlueF4.isMallocExp
      split
      · rename_i n hn
        simp only [hi n hn, Bool.false_eq_true, ↓reduceIte]
      · rfl
    · rfl
  | _ => rfl

/-- `libIntr? i = none` gives no `malloc` head (non-call classes, `WalkOkF6.libIntr_none_of_cls`). -/
theorem headMalloc_none_of_libIntr_none {x : VPos} {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) (hi : Equiv.Whole.GlueF4.libIntr? i = none) :
    headMalloc x = none :=
  headMalloc_none_of_libIntr hc (fun n hn => by rw [hi] at hn; cases hn)

/-! ## Rule 6

Instance and mutation, on `heap_gap.ll` (`F6OracleAA.heap_gap_reloc_reach`): its reached relocated
`malloc` head is `BadPlace` but not `BadPlaceAA`. So `AddrAdmissibleAA`'s run clause holds there
while `AddrAdmissible`'s fails, and the `headMalloc x = none` premise of
`not_badPlace_of_not_badPlaceAA` (hence of `not_bad6_of_not_bad6AA`) cannot be dropped. -/

/-- **Instance**: a reached position of `heap_gap.ll` where `BadPlaceAA` fails and `BadPlace`
holds, at a `malloc` head. -/
theorem heap_gap_badPlace_not_AA :
    ∃ F x, Reach6 Equiv.Whole.F6Corpus.heap_gapP F x ∧ ¬ BadPlaceAA F x ∧ BadPlace F x ∧
      (headMalloc x).isSome := by
  obtain ⟨F, x, hR, -, hB, hBA, -⟩ := Equiv.Whole.F6OracleAA.heap_gap_reloc_reach
  refine ⟨F, x, hR, hBA, hB, ?_⟩
  rcases hB with hA | ⟨t, e, -, -, hm, -⟩
  · exact absurd (.inl hA) hBA
  · rw [hm]; rfl

/-- **Mutation**: without `headMalloc x = none`, `¬ BadPlaceAA` does not give `¬ BadPlace`. -/
theorem not_badPlace_of_not_badPlaceAA_needs_noMalloc :
    ¬ ∀ (F : FTab) (x : VPos), ¬ BadPlaceAA F x → ¬ BadPlace F x := by
  intro h
  obtain ⟨F, x, -, hBA, hB, -⟩ := heap_gap_badPlace_not_AA
  exact h F x hBA hB

end Equiv.Whole.AAStmtProvisional

