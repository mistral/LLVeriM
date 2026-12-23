import Equiv.Whole.FnF4Mu0Uniq
import Equiv.Whole.FnF4Examples

/-!
# Rule 6 (`FnF4Mu0Uniq`)

On `data/fn-call/fn_call.ll` (globals `@g = global i32 0` and `@a = global [2 x i32]`, F4), at
`Orc.zero`:

* **Instance** (`mu0_uniq_fnCall`): entry maps exist (`entryMap_F4`). Any two of them, `μ1` and `μ2`,
  send `@g`'s allocation id to block 1 and `@a`'s to block 2, at the same bases. They agree on the
  sizes (4 and 8 bytes), and their padding is equal. The run is `initModule` at a real init with
  globals.
* **Mutation** (`not_entryMap_moved`): move `@g`'s allocation in an entry map to block 2, keeping
  everything else. The result is not an entry map. So the agreement is about where the globals
  are, not only about having some block: `GlobalsBlk` pins block `i + 1`, and an entry map cannot
  put `@g` elsewhere.
-/

namespace Equiv.Whole.FnF4Mu0UniqExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4 Equiv.Whole.FnF4Examples Equiv.Whole.FnF4Examples.Get5
open Equiv.Bridge (MemMap PtrMap)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

theorem mu0_lower_globals : (Equiv.Corr.lower fnCallP).m_globals = [gG, gA] := by
  rw [lower_fnCall, fglobs]

/-- **Instance**: at `fn_call.ll`'s init (`Orc.zero`), entry maps exist. Any two of them put `@g`
at block 1 and `@a` at block 2, at the same bases and sizes (4 and 8 bytes), and have the same
padding. -/
theorem mu0_uniq_fnCall :
    (∃ μ0, EntryMap fnCallP fnCallM FVM.Orc.zero μ0) ∧
    ∀ μ1 μ2, EntryMap fnCallP fnCallM FVM.Orc.zero μ1 → EntryMap fnCallP fnCallM FVM.Orc.zero μ2 →
      (∃ aG bG aA bA, aG ≠ aA ∧
        μ1.ι.blockOf aG = some (1, bG) ∧ μ2.ι.blockOf aG = some (1, bG) ∧
        μ1.ι.blockOf aA = some (2, bA) ∧ μ2.ι.blockOf aA = some (2, bA) ∧
        μ1.size aG = 4 ∧ μ2.size aG = 4 ∧ μ1.size aA = 8 ∧ μ2.size aA = 8) ∧
      μ1.pad = μ2.pad := by
  refine ⟨entryMap_F4 fnCallP fnCallM inF4_fnCall corrP_fnCall FVM.Orc.zero, fun μ1 μ2 h1 h2 => ?_⟩
  obtain ⟨hG, hP, -⟩ := entryMap_mu0_uniq h1 h2
  obtain ⟨-, aG, bG, -, -, g1, g2, gs1, gs2⟩ := hG 0 gG (by rw [mu0_lower_globals]; rfl)
  obtain ⟨-, aA, bA, -, -, a1, a2, as1, as2⟩ := hG 1 gA (by rw [mu0_lower_globals]; rfl)
  have hne : aG ≠ aA := by rintro rfl; rw [g1] at a1; cases a1
  refine ⟨⟨aG, bG, aA, bA, hne, g1, g2, a1, a2, ?_, ?_, ?_, ?_⟩, hP⟩
  · rw [gs1]; decide +kernel
  · rw [gs2]; decide +kernel
  · rw [as1]; decide +kernel
  · rw [as2]; decide +kernel

/-- `μ` with allocation `aid` moved to block `b` (same base). -/
def moveTo (μ : MemMap) (aid : N) (b : LLVM2Lean.IR.BlockId) : MemMap :=
  { μ with ι := ⟨fun a => if a = aid then (μ.ι.blockOf a).map (fun e => (b, e.2)) else μ.ι.blockOf a⟩ }

/-- **Mutation**: an entry map with `@g`'s allocation moved from block 1 to block 2 is not an entry
map. Two maps that differ on a global's block cannot both be entry maps. -/
theorem not_entryMap_moved :
    ∃ μ0 aG, EntryMap fnCallP fnCallM FVM.Orc.zero μ0 ∧ (∃ bG, μ0.ι.blockOf aG = some (1, bG)) ∧
      ¬ EntryMap fnCallP fnCallM FVM.Orc.zero (moveTo μ0 aG 2) := by
  obtain ⟨μ0, h0⟩ := entryMap_F4 fnCallP fnCallM inF4_fnCall corrP_fnCall FVM.Orc.zero
  obtain ⟨-, aG, bG, -, -, g1, -⟩ := entryMap_globals_agree h0 h0 0 gG (by rw [mu0_lower_globals]; rfl)
  refine ⟨μ0, aG, h0, ⟨bG, g1⟩, fun hm => ?_⟩
  obtain ⟨-, aG', bG', -, -, g1', g2', -⟩ :=
    entryMap_globals_agree h0 hm 0 gG (by rw [mu0_lower_globals]; rfl)
  -- both maps send `aG'` to block 1; `aG' = aG` since `μ0` is injective on blocks
  obtain ⟨_s0, _sL, -, -, hI0, -⟩ := h0
  have hinj := hI0.rel.inj.2 aG aG' 1 bG bG' g1 g1'
  subst hinj
  simp only [moveTo, g1, Option.map_some] at g2'
  cases g2'

end Equiv.Whole.FnF4Mu0UniqExamples
