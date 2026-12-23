import Equiv.Whole.F6OracleAA
import Equiv.Whole.F6Mutations
import Equiv.Whole.CallLibF6

/-!
# `Rq6AA` agrees with `Rq6` off `malloc`

`Rq6AA` (F6OracleAA.lean) is `Rq6` (F6.lean) with only the `malloc` placement answer changed
(`mallocAnsAA`). `F6OracleAA.rq6AA_eq_rq6_of_noMalloc` states the agreement at every head with
`headMalloc x = none`. This file gives the per-head-class forms that the Rq6 sites of the glue
use, so the parameter thread (`Rq6` ↦ `Rq6AA`) is a one-line rewrite at each site:

| head class | sites | lemma |
|---|---|---|
| any head, count only | OpSimF6 :1091, FopSimF6 :473, MemIntrLib6 :224 | `rq6AA_length` |
| `INSTR_Op` | OpSimF6 :1165/1272/1358, PtrOpStepF6 :733/827, PtrOpI2PSimF6 :364, GepSimF6 :71, GepSimWildF6 :109, FopSimF6 :225 | `rq6AA_op`, `rq6AA_op_nil` |
| `INSTR_Alloca` | (alloca sites) | `rq6AA_alloca` |
| non-`malloc` call | MemIntrLib6 :224, CallLibF6 :163/184/407 | `rq6AA_nil_of_noMalloc`, `rq6AA_putchar`, `rq6AA_puts` |
| terminator (empty code) | TermStepF6 :978 | `rq6AA_nil_of_code_nil` |

Each lemma is the `Rq6` fact the site already proves, moved to `Rq6AA` through
`rq6AA_eq_rq6_of_noMalloc` or by the same unfolding.

**Rule 6.**
- **Instance** (`sir_store_ok_entry_agree`): on `sir_store_ok.ll`, the reached entry of `@main`
  (an `alloca`) is not a `malloc` head, and `Rq6AA` and `Rq6` agree there.
- **Mutation** (`heap_gap_reloc_disagree`): on `heap_gap.ll`, at the reached relocated `malloc`
  head of `F6OracleAA.heap_gap_reloc_reach`, they differ. So the `headMalloc x = none` premise is
  needed.
-/

namespace Equiv.Whole.F6OracleAAAgree

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.InterpretationStack
open Equiv.Whole.F6
open Equiv.Whole.RunHypF3 (VPos nextAddr declAlign)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)
open Equiv.Sim.VInstr (locals)
open Equiv.Whole.F6OracleAA (Rq6AA mallocAnsAA rq6AA_eq_rq6_of_noMalloc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## 1. Agreement by head class -/

/-- **The count agrees at every head**: `Rq6AA` changes only the value of `malloc`'s placement
answer, never the number of requests. -/
theorem rq6AA_length (x : VPos) : (Rq6AA x).length = (Rq6 x).length := by
  unfold Rq6AA Rq6
  split <;> rename_i h <;> simp only [h]
  split <;> rfl

/-- A head that is not a call is not a `malloc` head. -/
theorem headMalloc_none_of_op {x : VPos} {i : instr_id} {op : exp dtyp} {md : Equiv.Corr.VMd}
    {c : code dtyp} (hc : x.top.code = ((i, INSTR_Op op), md) :: c) : headMalloc x = none := by
  unfold headMalloc; rw [hc]

/-- A head that is not a call is not a `malloc` head. -/
theorem headMalloc_none_of_alloca {x : VPos} {i : instr_id} {t : dtyp} {anns : List (annotation dtyp)}
    {md : Equiv.Corr.VMd} {c : code dtyp} (hc : x.top.code = ((i, INSTR_Alloca t anns), md) :: c) :
    headMalloc x = none := by
  unfold headMalloc; rw [hc]

/-- An empty code (a terminator position) is not a `malloc` head. -/
theorem headMalloc_none_of_code_nil {x : VPos} (hc : x.top.code = []) : headMalloc x = none := by
  unfold headMalloc; rw [hc]

/-- **`INSTR_Op` head**: `Rq6AA` is `opReqs`, as `Rq6` is. -/
theorem rq6AA_op {x : VPos} {y : raw_id} {op : exp dtyp} {md : Equiv.Corr.VMd} {c : code dtyp}
    (hc : x.top.code = ((IId y, INSTR_Op op), md) :: c) :
    Rq6AA x = opReqs (locals x.st) (Equiv.Sim.VInstr.globals x.st) op := by
  unfold Rq6AA; rw [hc]

/-- **`INSTR_Op` head that reads nothing** (every non-floating-point op): `Rq6AA x = []`,
from `Rq6 x = []`. -/
theorem rq6AA_op_nil {x : VPos} {i : instr_id} {op : exp dtyp} {md : Equiv.Corr.VMd}
    {c : code dtyp} (hc : x.top.code = ((i, INSTR_Op op), md) :: c) (h : Rq6 x = []) :
    Rq6AA x = [] := by
  rw [rq6AA_eq_rq6_of_noMalloc (headMalloc_none_of_op hc), h]

/-- **`INSTR_Alloca` head**: `Rq6AA` is the `alloca`'s placement, as `Rq6` is. -/
theorem rq6AA_alloca {x : VPos} {y : raw_id} {t : dtyp} {anns : List (annotation dtyp)}
    {md : Equiv.Corr.VMd} {c : code dtyp} (hc : x.top.code = ((IId y, INSTR_Alloca t anns), md) :: c) :
    Rq6AA x = [.place (nextAddr x.st.1 (declAlign t anns).toNat).toNat] := by
  unfold Rq6AA; rw [hc]

/-- **Any non-`malloc` head where `Rq6` asks nothing**: `Rq6AA` asks nothing. This covers the
memory-intrinsic and `putchar`/`puts` call heads and the terminator. -/
theorem rq6AA_nil_of_noMalloc {x : VPos} (hm : headMalloc x = none) (h : Rq6 x = []) :
    Rq6AA x = [] := by
  rw [rq6AA_eq_rq6_of_noMalloc hm, h]

/-- **Terminator position** (empty code): `Rq6AA x = []`. -/
theorem rq6AA_nil_of_code_nil {x : VPos} (hc : x.top.code = []) : Rq6AA x = [] := by
  have hm := headMalloc_none_of_code_nil hc
  unfold Rq6AA; rw [hc]; simp [hm]

open Equiv.FragX (nm) in
/-- **`putchar` head**: `Rq6AA x = []` (`CallLibF6.rq6_putchar`). -/
theorem rq6AA_putchar {x : VPos} {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (nm "putchar"))) args anns obs), md) :: rest') :
    Rq6AA x = [] := by
  have h := Equiv.Whole.CallLibF6.rq6_putchar hcode
  have hl := rq6AA_length x
  rw [h] at hl
  exact List.eq_nil_of_length_eq_zero hl

open Equiv.FragX (nm) in
/-- **`puts` head**: `Rq6AA x = []` (`CallLibF6.rq6_puts`). -/
theorem rq6AA_puts {x : VPos} {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (nm "puts"))) args anns obs), md) :: rest') :
    Rq6AA x = [] := by
  have hl := rq6AA_length x
  rw [Equiv.Whole.CallLibF6.rq6_puts hcode] at hl
  exact List.eq_nil_of_length_eq_zero hl

/-- **An empty `Rq6` gives an empty `Rq6AA`** at every head (a `malloc` head always asks two
reads, so `Rq6 x = []` already excludes it). -/
theorem rq6AA_nil_of_rq6_nil {x : VPos} (h : Rq6 x = []) : Rq6AA x = [] := by
  have hl := rq6AA_length x
  rw [h] at hl
  exact List.eq_nil_of_length_eq_zero hl

/-! ## 2. Examples (rule 6) -/

section Examples

open Equiv.Whole.F6Mutations (so_facts modF4_so soDf soB0 reach6_main0_entry)
open Equiv.Whole.F6Corpus (sir_store_okP sir_store_okM sir_store_okV lower_sir_store_ok heap_gapP)
open Equiv.Whole.RunHypF3Reach (xId i32 al4)
open Equiv.Whole.F6OracleAA (RelocAt heap_gap_reloc_reach mallocAnsAA_reloc_mod)

set_option maxRecDepth 100000 in
/-- **Instance (rule 6)**: on `sir_store_ok.ll`, the reached entry of `@main` is an `alloca`, so
it is not a `malloc` head. There `Rq6AA` and `Rq6` agree, on a non-empty request list (the
`alloca`'s placement read). -/
theorem sir_store_ok_entry_agree : ∃ F x, Reach6 sir_store_okP F x ∧ headMalloc x = none ∧
    Rq6AA x = Rq6 x ∧ Rq6AA x = [.place (nextAddr x.st.1 (declAlign i32 [al4]).toNat).toNat] := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdA2, mdS2, c, hcode⟩ := so_facts
  obtain ⟨F, x, hR, hx, -, -, -, -⟩ := reach6_main0_entry sir_store_okP sir_store_okM soDf soB0
    modF4_so (by rw [lower_sir_store_ok]; decide +kernel) (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok, hgl]; decide) (by rw [lower_sir_store_ok, hgl]; decide)
    (by rw [lower_sir_store_ok, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold soDf sir_store_okV; rfl) hargs hfind
  rw [hcode] at hx
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: _ := hx
  have hm := headMalloc_none_of_alloca hxc
  exact ⟨F, x, hR, hm, rq6AA_eq_rq6_of_noMalloc hm, rq6AA_alloca hxc⟩

/-- **Mutation (rule 6)**: on `heap_gap.ll`, at the reached `malloc` head whose Vellvm address is
`8 mod 16` (`F6OracleAA.heap_gap_reloc_reach`), `Rq6AA` and `Rq6` differ: the placement answers
are `16`-aligned and `8 mod 16`. So `rq6AA_eq_rq6_of_noMalloc` needs its `headMalloc x = none`
premise, and that head is a `malloc` head. -/
theorem heap_gap_reloc_disagree : ∃ F x, Reach6 heap_gapP F x ∧ (headMalloc x).isSome ∧
    Rq6AA x ≠ Rq6 x := by
  obtain ⟨F, x, hR, hrel, -, -, -, hAA, hmod, -, h6, h8⟩ := heap_gap_reloc_reach
  refine ⟨F, x, hR, ?_, ?_⟩
  · cases hm : headMalloc x with
    | some _ => rfl
    | none => exact absurd (rq6AA_eq_rq6_of_noMalloc hm) (by
        rw [hAA, h6]; intro h
        simp only [List.cons.injEq, Req6.place.injEq, and_true, true_and] at h
        omega)
  · rw [hAA, h6]; intro h
    simp only [List.cons.injEq, Req6.place.injEq, and_true, true_and] at h
    omega

end Examples

end Equiv.Whole.F6OracleAAAgree
