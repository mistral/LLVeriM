import Equiv.Whole.RelF4Walk

/-!
# Rule 6 for `RelF4.ConstBlocksGlobal.mono`

The positive instances at F4's entry are `MemF3InitF4ConstExamples.memF3_P_const`/`memF3_A_const`.
Here: the mutations.

1. **`not_constBlocksGlobal`**: a `μ`-mapped `.const` block with no constant global in `q` falsifies
   `ConstBlocksGlobal`, so the property is not trivially true.
2. **`hno`/`hnew` are needed**: `mono_needs_hno` — from a state with no `.const` block (where
   `ConstBlocksGlobal` holds vacuously, `constBlocksGlobal_of_noConst`) a step that maps an aid to a
   new `.const` block breaks it, for any `q` without a constant global. `FixedKept` and `μ.Le μ'`
   alone do not exclude that step, so the extra premises of `ConstBlocksGlobal.mono` carry content.
-/

namespace Equiv.Whole.RelF4WalkConstExamples

open Equiv.Bridge (MemMap)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open LLVM2Lean.IR
open Equiv.Whole.RelF4

/-- **Mutation**: a `μ`-mapped `.const` block with no constant global in `q`. -/
theorem not_constBlocksGlobal {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {genv}
    (hq : ∀ g ∈ q.m_globals, g.g_constant = false)
    {aid : N} {b : BlockId} {r : Z} {k : BlockMeta}
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hc : k.kind = .const) :
    ¬ ConstBlocksGlobal q μ mem genv := by
  intro h
  obtain ⟨g, -, -, hg, hcon, -⟩ := h aid b r k hb hk hc
  rw [hq g hg] at hcon; cases hcon

/-- With no `.const` block, `ConstBlocksGlobal` holds for every `q`, `μ` and `genv`. -/
theorem constBlocksGlobal_of_noConst {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {genv}
    (h : ∀ b k, mem.meta? b = some k → k.kind ≠ .const) : ConstBlocksGlobal q μ mem genv :=
  fun _ b _ k _ hk hc => absurd hc (h b k hk)

/-- **`hno`/`hnew` carry content**: a step from a state with no `.const` block to one where `μ'` maps
an aid to a `.const` block takes `ConstBlocksGlobal` from true to false (any `q` without a constant
global), whatever `FixedKept`/`μ.Le μ'` say about the old blocks. -/
theorem mono_needs_hno {q : mcfg dtyp} {μ μ' : MemMap} {mem mem' : Mem} {genv}
    (hq : ∀ g ∈ q.m_globals, g.g_constant = false)
    (h0 : ∀ b k, mem.meta? b = some k → k.kind ≠ .const)
    {aid : N} {b : BlockId} {r : Z} {k : BlockMeta}
    (hb : μ'.ι.blockOf aid = some (b, r)) (hk : mem'.meta? b = some k) (hc : k.kind = .const) :
    ConstBlocksGlobal q μ mem genv ∧ ¬ ConstBlocksGlobal q μ' mem' genv :=
  ⟨constBlocksGlobal_of_noConst h0, not_constBlocksGlobal hq hb hk hc⟩

end Equiv.Whole.RelF4WalkConstExamples
