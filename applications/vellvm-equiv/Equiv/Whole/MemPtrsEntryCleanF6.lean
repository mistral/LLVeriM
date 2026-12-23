import Equiv.Whole.MemPtrsEntryF6

/-!
# `@main`'s entry: a byte with a mapped owner is clean (entry case)

`entry0_clean`: under `MemPtrsF6Defs.memPtrsLive6_entry0_stmt`'s premises, every Vellvm byte at the
entry of `i32 @main()` whose owner is not Vellvm-only has no pointer and no allocation id
(`MemPtrsEntryF6.Clean8`). It is `MemPtrsEntryF6.memPtrsLive6_entry0`'s case split stopped at
`Clean8`.

Its consumer is `PtrBytesFragEntry.ptrBytesFrag_entry0 : ptrBytesFrag_entry0_stmt`, in the three
lines that close once this branch and that one meet:

```
intro q m F fv a s0 x0 μ0 mem hM hba he h4 _ hv1 hv2 hva
intro x p i aid b base k hr hb _ _
exact absurd (entry0_clean hM hba he h4 hv1 hv2 hva x _ _ hr
  (fun k' hk' => by cases hk'; exact Equiv.Bridge.VOnly.not_mapped hb)).1 (by simp [mbPtrs])
```

A `BYTE_Pointer` with a mapped owner would be `Clean8`, which it is not.
-/

namespace Equiv.Whole.MemPtrsEntryF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (MemMap VOnly)
open Equiv.Ops (memV)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **At `@main`'s entry, a byte whose owner is not Vellvm-only is `Clean8`** (no pointer, no
allocation id), under `ptrBytesFrag_entry0_stmt`'s premises. This is `MemPtrsEntryF6.memPtrsLive6_entry0`'s
case split with the conclusion stopped at `Clean8`. The entry memory is `OwnClean8` (`ownClean8_s0`):
every byte not owned by `argv` (allocations 1 and 2) is clean. `@main`'s varargs `alloca` adds
poison bytes owned by its block, and the varargs store writes only into that block. All three owners
are Vellvm-only by the premises. -/
theorem entry0_clean {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} {F : Equiv.Whole.RunHypF3.FTab} {fv : dvalue}
    {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : Equiv.Whole.RunHypF3.VPos} {μ0 : MemMap}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hba : mcfg_block_addresses q = [])
    (he : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0) (h4 : Equiv.Whole.GlueF4.PinF4 q F s0 a)
    (hv1 : VOnly μ0.ι μ0.vo 1) (hv2 : VOnly μ0.ι μ0.vo 2)
    (hva : ∀ va aid, x0.top.va = some va → Equiv.Bridge.VPtr.aid? va = some aid → VOnly μ0.ι μ0.vo aid) :
    ∀ (z : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (o : Option N),
      read_byte_raw_mem (memV x0.st.1) z = some (mb, o) → (∀ k, o = some k → ¬ VOnly μ0.ι μ0.vo k) →
      Clean8 mb := by
  obtain ⟨hV, -, -, -⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := he
  have hO := ownClean8_s0 hM hba hV
  have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
    cases vs <;> rfl
  obtain ⟨a', w, hv, hrd⟩ := alloca_read _ 1 none hnv
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA)
  cases hv
  have hw : VOnly μ0.ι μ0.vo w := hva _ w rfl rfl
  have hp := Equiv.Ops.MemInvInitF4.store_pres _ _ a' w _ (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  intro z mb o hr hn
  have e := (hp z).1
  change read_byte_raw_mem (Equiv.Ops.memV σ2) z = _ at hr
  rw [hr] at e
  cases h1 : read_byte_raw_mem (Equiv.Ops.memV σ1) z with
  | none => rw [h1] at e; cases e
  | some b1 =>
    rw [h1] at e
    have eo : b1.2 = o := (Option.some.inj e).symm
    rcases hrd z b1 h1 with h0 | rfl
    · obtain ⟨w', hw', hcl⟩ := hO z b1 h0
      have hnw' := hn w' (eo ▸ hw')
      have hne : ¬ w' = w := fun h => hnw' (h ▸ hw)
      have e2 := (hp z).2 w' (by rw [h1]; exact congrArg some hw') hne
      rw [hr, h1] at e2
      cases e2
      exact hcl (by rintro (rfl | rfl) <;> first | exact hnw' hv1 | exact hnw' hv2)
    · exact (hn w eo.symm hw).elim

/-- `entry0_clean`'s use: a pointer byte at the entry has a Vellvm-only owner (or none). -/
theorem entry0_ptr_vonly {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} {F : Equiv.Whole.RunHypF3.FTab} {fv : dvalue}
    {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : Equiv.Whole.RunHypF3.VPos} {μ0 : MemMap}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hba : mcfg_block_addresses q = [])
    (he : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0) (h4 : Equiv.Whole.GlueF4.PinF4 q F s0 a)
    (hv1 : VOnly μ0.ι μ0.vo 1) (hv2 : VOnly μ0.ι μ0.vo 2)
    (hva : ∀ va aid, x0.top.va = some va → Equiv.Bridge.VPtr.aid? va = some aid → VOnly μ0.ι μ0.vo aid)
    {z : Z} {p : Vellvm.Semantics.Interfaces.Pointer.ptr} {i : N} {aid : N}
    (hr : read_byte_raw_mem (memV x0.st.1) z = some (BYTE_Pointer p i, some aid)) :
    VOnly μ0.ι μ0.vo aid := by
  refine Classical.byContradiction fun hn => ?_
  have hc := entry0_clean hM hba he h4 hv1 hv2 hva z _ _ hr (fun k hk => by cases hk; exact hn)
  exact absurd hc.1 (by simp [Equiv.Whole.MemPtrsF6Defs.mbPtrs])

end Equiv.Whole.MemPtrsEntryF6
