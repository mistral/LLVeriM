import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Ops.LayoutMemTyF5
import Equiv.Ops.GInitF5
import Equiv.Ops.MemInvInitF4Log

/-!
# `GlobalsSized`'s size half from `ModF4`

`NotBadPlaceInitGen.GlobalsSized` has two conjuncts per global: LLVM2Lean's alloc size is Vellvm's
store size, and LLVM2Lean's global alignment divides Vellvm's preferred alignment. This file derives
the **size** conjunct for a `ModF4` module:

* `allocSize_eq_SS_of_good`: at a layout type (`LayoutMemTy.Good`), LLVM2Lean's alloc size is
  Vellvm's alloc size (`LayoutMemTy.alloc_eq`); under `allocEqD` (no tail padding) that is Vellvm's
  store size.
* `globalsSizeOk_of_modF4`: `ModF4 q m` and `MemInvInitF4.GlobalsNoTail q` give the size conjunct for
  every global. Only `ModF4.ok`'s type clause is used (`globalsSizeOk_of_tyOk`): `byteTy` or
  `memTyD5`, hence `Good` (`LayoutMemTy.good`, `LayoutMemTyF5.good5`). `GlobalsNoTail` is already proved for every module the project uses:
  `GlueF4.globalsNoTail_of_inF4D`, `EntryF5.globalsNoTail_of_inF5D`, `EntryF6NoPad.globalsNoTail_of_F6'`.
* `globalsSized_of_modF4`: `GlobalsSized` from these two premises plus the alignment conjunct.

`ModF4` alone is **not** enough. A top-level vector whose byte size is not a power of two
(`<3 x i8>`) is a byte type, but LLVM2Lean's alloc size is 4 and Vellvm's store size is 3.
`GlobalsNoTail` (FragX's `padFree`) is what excludes it: see `NotBadPlaceInitGenSizeExamples`.

The alignment conjunct is not derived: an explicit `align` raises `globalAlignL` (it is the max
of `align` and the ABI alignment), while `declAlign g_typ []` stays at the preferred alignment.

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.NotBadPlaceInitGen
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Ops.MainEntryF4 (SS)
set_option autoImplicit false

/-- The size conjunct of `GlobalsSized`, alone. -/
def GlobalsSizeOk (q : mcfg dtyp) : Prop :=
  ∀ g ∈ q.m_globals, ∀ tl, Equiv.Bridge.toTy? g.g_typ = some tl → tl.allocSize = SS g.g_typ

/-- **At a layout type without tail padding, LLVM2Lean's alloc size is Vellvm's store size.** -/
theorem allocSize_eq_SS_of_good {dt : dtyp} {t tl : LLVM2Lean.IR.Ty}
    (hg : Equiv.Ops.LayoutMemTy.Good dt t) (ht : Equiv.Bridge.toTy? dt = some tl)
    (hA : @Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp
      Vellvm.Semantics.Implementations.Sizeof.SizeofV dt =
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt) :
    tl.allocSize = SS dt := by
  obtain ⟨ht', hl, -⟩ := hg
  rw [ht] at ht'
  cases ht'
  rw [← Equiv.Ops.LayoutMemTy.alloc_eq hl, SS, hA]

/-- `ModF4.ok`'s type clause, either branch, is a layout type. -/
theorem good_of_tyOk {dt : dtyp}
    (hb : Equiv.Ops.LayoutMemTy.byteTy dt = true ∨ Equiv.Corr.memTyD5 dt = true) :
    ∃ t, Equiv.Ops.LayoutMemTy.Good dt t := by
  rcases hb with hb | hb
  · exact Equiv.Ops.LayoutMemTy.good _ hb
  · exact Equiv.Ops.LayoutMemTyF5.good5 _ (Equiv.Ops.GInitF5.byteTy5_of_memTyD5' _ hb)

/-- `ModF4.ok`'s type clause, read off `ModF4`. -/
theorem tyOk_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) :
    ∀ g ∈ q.m_globals, Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true ∨ Equiv.Corr.memTyD5 g.g_typ = true :=
  fun g hg => (hM.ok g hg).imp (·.2) (·.2)

/-- **The size half from the global types alone** (`ModF4.ok`'s type clause) and `GlobalsNoTail`. -/
theorem globalsSizeOk_of_tyOk {q : mcfg dtyp}
    (hty : ∀ g ∈ q.m_globals,
      Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true ∨ Equiv.Corr.memTyD5 g.g_typ = true)
    (hnt : Equiv.Ops.MemInvInitF4.GlobalsNoTail q) : GlobalsSizeOk q := by
  intro g hg tl ht
  obtain ⟨t, hG⟩ := good_of_tyOk (hty g hg)
  exact allocSize_eq_SS_of_good hG ht (hnt g hg)

/-- **`GlobalsSized`'s size half from `ModF4` and `GlobalsNoTail`.** -/
theorem globalsSizeOk_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hnt : Equiv.Ops.MemInvInitF4.GlobalsNoTail q) :
    GlobalsSizeOk q :=
  globalsSizeOk_of_tyOk (tyOk_of_modF4 hM) hnt

/-- **`GlobalsSized` from `ModF4`, `GlobalsNoTail` and the alignment conjunct.** -/
theorem globalsSized_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hnt : Equiv.Ops.MemInvInitF4.GlobalsNoTail q)
    (hal : ∀ g ∈ q.m_globals, ∀ tl, Equiv.Bridge.toTy? g.g_typ = some tl →
      Equiv.Whole.F6.globalAlignL g tl ∣ (Equiv.Whole.RunHypF3.declAlign g.g_typ []).toNat) :
    GlobalsSized q :=
  fun g hg tl ht => ⟨globalsSizeOk_of_modF4 hM hnt g hg tl ht, hal g hg tl ht⟩

/-- `GlobalsSized` is its two halves. -/
theorem globalsSized_iff {q : mcfg dtyp} :
    GlobalsSized q ↔ GlobalsSizeOk q ∧ ∀ g ∈ q.m_globals, ∀ tl, Equiv.Bridge.toTy? g.g_typ = some tl →
      Equiv.Whole.F6.globalAlignL g tl ∣ (Equiv.Whole.RunHypF3.declAlign g.g_typ []).toNat :=
  ⟨fun h => ⟨fun g hg tl ht => (h g hg tl ht).1, fun g hg tl ht => (h g hg tl ht).2⟩,
   fun h g hg tl ht => ⟨h.1 g hg tl ht, h.2 g hg tl ht⟩⟩

end Equiv.Whole.NotBadPlaceInitGen
