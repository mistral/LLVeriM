import Equiv.Whole.UBFreeF4ConverseExact

/-!
# The `alloca` leaf for `LogExact ∧ ConstExact ∧ HeapAlivePos`

The step core is `UBFreeF4ConverseExact.exact_alloca`. This leaf discharges its memory premises
(`FixedFwd`, `HeapAliveBack`, and the new block's record) from LLVM2Lean's own `Mem.alloca`, in the
same form as `UBFreeF4ConversePres.exact_step_malloc`:

* `alloca_fixedFwd`/`alloca_heapAliveBack`: `alloca` adds one fresh `.stack` block and changes no
  other block's record (`Mem.alloca_fresh`, `Mem.meta?_alloca`), so no fixed field changes and no
  alive heap block appears.
* `exact_step_alloca`: `Exact3` across an `alloca` of `size` bytes at alignment `al`.

The walk supplies the Vellvm side as for `malloc`: the map entry of the new allocation at `p`'s
block (`hι`), `μ.Le μ'`, the log update and the unchanged globals, plus the instruction's
membership. Two step facts are premises:
* `hsz : size = (n * Store_size_dtyp t).toNat`. LLVM2Lean allocates `t.allocSize`; this equality
  fails only for a `vecPad` type (D-0026), and is discharged at composition from `Kept`'s
  `AllocEndVec` conjunct (UBFreeF4.lean:324), which `prefixLock_stmt` already takes.
* `hal`: the alignment trace of `AlignLCand`'s alloca disjunct (D-0050), exactly `exact_alloca`'s
  `hal` with `al` for the block's alignment.

This file keeps only `Exact3`: `MidBlockF4`'s `InvF4` conjunct is kept by the walk lemmas
themselves (`RelF4.walk_ok4`), and `IntrUnbound` reads only `genv`, which no step changes.

**Composition obligation**: `AllocEndVec p` is a check on the surface types of `p`; `hsz` needs,
under it (with `InF4 p`, `CorrP p m`), that LLVM2Lean's size `t.allocSize` of every alloca is
`(n * Store_size_dtyp (typ_to_dtyp t)).toNat`, for every type `memTyD` admits (tail-padded structs
included). Discharged by `UBFreeF4ConverseAllocSize.hsz_lower` (via `allocEqD_of_noVecPad`,
`allocEqD_lower`; negative witness `not_allocEqD_v3i8`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4ConverseAlloca

open Equiv.Bridge (MemMap)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.UBFreeF4Converse4 (Exact3 FixedFwd HeapAliveBack exact_alloca)
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

/-- `alloca` keeps every old block's record. -/
theorem alloca_fixedFwd {mem mem' : Mem} {size al c : Nat} {sd : Bool} {p : LLVM2Lean.IR.Ptr}
    (hm : mem.alloca size al sd c = .ok (p, mem')) : FixedFwd mem mem' := by
  obtain ⟨-, hnone, -, -⟩ := Mem.alloca_fresh hm
  intro b k hk
  have hb : b ≠ p.blk := by rintro rfl; rw [hnone] at hk; cases hk
  exact ⟨k, by rw [Mem.meta?_alloca hm hb]; exact hk, rfl⟩

/-- `alloca`'s new block is a stack block, so every alive heap block was already there. -/
theorem alloca_heapAliveBack {mem mem' : Mem} {size al c : Nat} {sd : Bool} {p : LLVM2Lean.IR.Ptr}
    (hm : mem.alloca size al sd c = .ok (p, mem')) : HeapAliveBack mem mem' := by
  obtain ⟨-, -, ⟨a, hnew⟩, -⟩ := Mem.alloca_fresh hm
  intro b k' fam hk hkind hl
  by_cases hb : b = p.blk
  · subst hb
    rw [hnew] at hk; cases hk; cases hkind
  · rw [Mem.meta?_alloca hm hb] at hk
    exact ⟨k', hk, rfl, hl⟩

/-- **`alloca`**: `Exact3` across LLVM2Lean's `Mem.alloca size al sd c`, Vellvm logging
`⟨base, n * store size, declAlign t anns⟩` at `aid`, mapped to the new block. -/
theorem exact_step_alloca (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {size al c : Nat} {sd : Bool} {p : LLVM2Lean.IR.Ptr} {aid : N} {base : Z}
    {d : definition dtyp (cfg dtyp)} {blk : block dtyp} {iid : instr_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {n : N}
    (hm : mem.alloca size al sd c = .ok (p, mem'))
    (hle : μ.Le μ') (hι : μ'.ι.blockOf aid = some (p.blk, base))
    (hd : d ∈ q.m_definitions) (hb : blk ∈ (df_instrs d).blks)
    (hi : ((iid, INSTR_Alloca t anns), md) ∈ blk.blk_code)
    (hsz : size = (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hal : (∀ a ∈ [1, 2, 4, 8], a ∣ al → a ∣ (Equiv.Whole.RunHypF3.declAlign t anns).toNat) ∨
      (Vellvm.Semantics.Attributes.explicit_alignment anns = none ∧
        ∃ u, Equiv.Bridge.toTy? t = some u ∧ al = u.prefAlign))
    (hlog : x'.log = fun a => if a = aid then
      some ⟨base, n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
        Equiv.Whole.RunHypF3.declAlign t anns⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  obtain ⟨-, -, ⟨a, hnew⟩, -⟩ := Mem.alloca_fresh hm
  exact exact_alloca q hle (alloca_fixedFwd hm) (alloca_heapAliveBack hm) hι hnew hd hb hi hsz hal
    hlog hg

end Equiv.Whole.UBFreeF4ConverseAlloca
