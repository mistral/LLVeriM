import Equiv.Whole.F6Mutations
import Equiv.Whole.UBFreeF4AlignLExamples
import Equiv.Whole.RunHypF3frExamples

/-!
# D-0050 is a `BadPlace` (rule 6)

`F6.allocaAlignL` gives an `alloca` without `align` LLVM2Lean's alignment as the front end records
it: the type's preferred alignment (`Ty.prefAlign`, at least 8 for a struct), not its ABI
alignment. On `D-0050.ll` (`%p = alloca {i8}`, no `align`), Vellvm aligns the block to
`declAlign {i8} [] = 1` and puts it at address 44, which LLVM2Lean's placement (`Layout.Static`
at alignment 8) does not admit. So F6's `BadPlace` excludes the position: D-0050 is outside F6,
as `UBFreeF4AlignLExamples.not_alignedRunL_d50` already makes it outside F4's `AlignedRunL`.

* `allocaAlignL_s8`: `allocaAlignL {i8} [] = some 8` (`Ty.prefAlign`).
* `allocaAlignL_s8_ne_abi`: the ABI alignment is `1`, and `allocaAlignL` does not return it. At
  alignment 1 any address passes `Static`'s alignment conjunct, so that conjunct does not exclude
  D-0050.
* `badPlace_alloca_s8`: at any position whose head is `D-0050.ll`'s `alloca {i8}`, if Vellvm's
  next address at alignment `declAlign {i8} [] = 1` is not 8-aligned, the position is `BadPlace`.
* `d50_reach_badPlace` (instance on the corpus run): `@main`'s entry of `D-0050.ll` is a `Reach6`
  position at that `alloca`, and it is `BadPlace` as soon as Vellvm's address is not 8-aligned
  (44 in the recorded run, `Differences/Vellvm/D0050`).
* Control: with `align 8` (`explicit_align8_ctl.ll`), `allocaAlignL {i8} [align 8] = some 8` and
  `declAlign {i8} [align 8] = 8`, so Vellvm's address is 8-aligned at every state
  (`ctl_aligned`) and `Static`'s alignment conjunct cannot fail; likewise `i64`, whose preferred
  and ABI alignments are both 8 (`allocaAlignL_i64`).

Standard axioms only.
-/

namespace Equiv.Whole.F6BadPlaceD50

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.UBFreeF4AlignLExamples (s8 pId allocaP al8 i64 d50Df d50b0 d50defs d50_code d50_toTy
  d50_da modF4_d50)
open Equiv.Differences.Vellvm.D0050 (d50P d50V lower_d50)

set_option autoImplicit false

/-- `alloca {i8}` without `align`: LLVM2Lean's alignment is `Ty.prefAlign {i8} = 8`. -/
theorem allocaAlignL_s8 : allocaAlignL s8 [] = some 8 := by decide +kernel

/-- **Mutation** (the definition): `{i8}`'s ABI alignment, which the `none` arm used to return,
is `1`, and `allocaAlignL` does not return it. -/
theorem allocaAlignL_s8_ne_abi :
    (LLVM2Lean.IR.Ty.struct false [.int 8]).abiAlign = 1 ∧
      allocaAlignL s8 [] ≠ some (LLVM2Lean.IR.Ty.struct false [.int 8]).abiAlign := by
  decide +kernel

/-- **Mutation** (`BadPlace`'s alignment conjunct): at alignment 1, Vellvm's address 44 passes
`Layout.Static`; at `allocaAlignL`'s 8 it does not. -/
theorem static_44 :
    LLVM2Lean.IR.Layout.Static LLVM2Lean.IR.Mem.layout 1 1 44 ∧
      ¬ LLVM2Lean.IR.Layout.Static LLVM2Lean.IR.Mem.layout 1 8 44 := by
  decide +kernel

/-- **An `alloca {i8}` (no `align`) whose Vellvm address is not 8-aligned is a `BadPlace`.** -/
theorem badPlace_alloca_s8 (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = (allocaP, md) :: c)
    (hal : ¬ (8 : Int) ∣ nextAddr x.st.1 (declAlign s8 []).toNat) : BadPlace F x := by
  refine .inl ⟨pId, s8, [], md, c, 1, _, 8, hc, rfl, d50_toTy, allocaAlignL_s8, .inr ?_⟩
  intro ⟨h0, hS, _⟩
  have ha := hS.aligned
  exact hal (by omega)

set_option maxRecDepth 100000 in
/-- **Instance** (D-0050, `D-0050.ll`): `@main`'s entry is a `Reach6` position whose head is the
`alloca {i8}`, at Vellvm's next address with alignment `declAlign {i8} [] = 1`, and it is a
`BadPlace` whenever that address is not 8-aligned (Vellvm's recorded run puts it at 44). -/
theorem d50_reach_badPlace : ∃ F x, Reach6 d50P F x ∧
    (∃ md c, x.top.code = (allocaP, md) :: c) ∧ (declAlign s8 []).toNat = 1 ∧
    (¬ (8 : Int) ∣ nextAddr x.st.1 1 → BadPlace F x) := by
  obtain ⟨mdA, mdS, mdL, c, hcode⟩ := d50_code
  obtain ⟨F, x, hR, hx, -⟩ := F6Mutations.reach6_main0_entry d50P
    Equiv.Differences.D0050.d50M d50Df d50b0 modF4_d50
    (by rw [lower_d50]; decide +kernel) (by rw [lower_d50]; decide +kernel)
    (by rw [lower_d50]; decide +kernel) (by rw [lower_d50]; decide +kernel)
    (by rw [lower_d50, d50defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold d50Df d50V; rfl) (by unfold d50Df d50V; rfl)
    (by unfold d50b0 d50Df d50V; rfl)
  have hxc : x.top.code = (allocaP, mdA) :: _ := hx.trans hcode
  have hda : (declAlign s8 []).toNat = 1 := by rw [d50_da]; rfl
  refine ⟨F, x, hR, ⟨mdA, _, hxc⟩, hda, fun h => badPlace_alloca_s8 F x mdA _ hxc ?_⟩
  rw [hda]; exact h

/-! ## Controls -/

/-- **Control** (`explicit_align8_ctl.ll`): `alloca {i8}, align 8` gives 8 on both sides. -/
theorem ctl_align8 : allocaAlignL s8 [al8] = some 8 ∧ declAlign s8 [al8] = 8 := by
  decide +kernel

/-- **Control**: with `align 8`, Vellvm's next address is 8-aligned at every position, so
`BadPlace`'s `Static` alignment conjunct cannot fail at `allocaAlignL`'s 8. -/
theorem ctl_aligned (x : VPos) :
    (8 : Int) ∣ nextAddr x.st.1 (declAlign s8 [al8]).toNat := by
  rw [ctl_align8.2]
  exact Equiv.Whole.RunHypF3frExamples.nk_dvd8 _

/-- **Control**: an `i64` `alloca` without `align` has the same preferred and ABI alignment (8),
so the change to `allocaAlignL` does not affect it. -/
theorem allocaAlignL_i64 : allocaAlignL i64 [] = some 8 ∧ declAlign i64 [] = 8 ∧
    (LLVM2Lean.IR.Ty.int 64).abiAlign = 8 := by
  decide +kernel

end Equiv.Whole.F6BadPlaceD50
