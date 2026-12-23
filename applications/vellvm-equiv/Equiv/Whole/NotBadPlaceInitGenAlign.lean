import Equiv.Whole.NotBadPlaceInitGenSize

/-!
# `GlobalsSized`'s alignment half

`NotBadPlaceInitGen.GlobalsSized`'s second conjunct asks, for each global with an LLVM2Lean type
`tl`, that LLVM2Lean's alignment `globalAlignL g tl` divide Vellvm's `declAlign g_typ []` (the
preferred alignment `allocate_global` uses). This file reduces it to a fact about `tl` alone:

* `globalAlignL_of_noAlign`: without `align`, `globalAlignL g tl = tl.globalAlign`. InF5/InF6
  globals have no `align` (`EntryF5.noAlign_of_inF5`, `EntryF6.noAlign_of_F6`).
* `declAlign_of_good`: at a layout type (`LayoutMemTy.Good dt t`, through `LayEq`), Vellvm's
  `declAlign dt []` is LLVM2Lean's ABI alignment `t.abiAlign`.
* `globalsAlignOk_of_good`: with both, the alignment half is `tl.globalAlign ∣ tl.abiAlign` at
  every global (`GlobalsAlignTy`); `globalsAlignOk_iff_good` is the converse.
* `globalsAlignOk_of_modF4` / `globalsSized_of_modF4'`: from `ModF4` (type clause), no `align` and
  `GlobalsAlignTy`; with `NotBadPlaceInitGenSize.globalsSizeOk_of_modF4` this gives all of
  `GlobalsSized` from `ModF4`, `GlobalsNoTail`, no `align` and `GlobalsAlignTy`.

`GlobalsAlignTy` is **not** derivable at InF6: it is D-0053 (`DIFFERENCES.md`, both-allowed).
`Ty.globalAlign` (`DataLayout::getPreferredAlign`) raises a struct to at least 8 and a type over
128 bits to 16, while Vellvm allocates a global at its ABI-preferred alignment (1 for `{i8}` or
`[32 x i8]`). D-0053.ll is InF6 and `ModF4` and fails it (`NotBadPlaceInitGenAlignExamples`). So the
alignment half of `GlobalsSized` remains a per-program premise, a closed check on LLVM2Lean
types (`decide` on `tl`), and it holds on every scalar, pointer and small array or vector global.

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.NotBadPlaceInitGen
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
set_option autoImplicit false

/-- The alignment conjunct of `GlobalsSized`, alone. -/
def GlobalsAlignOk (q : mcfg dtyp) : Prop :=
  ∀ g ∈ q.m_globals, ∀ tl, Equiv.Bridge.toTy? g.g_typ = some tl →
    Equiv.Whole.F6.globalAlignL g tl ∣ (Equiv.Whole.RunHypF3.declAlign g.g_typ []).toNat

/-- **The LLVM2Lean-side alignment condition**: each global's `Ty.globalAlign` divides its ABI
alignment. Fails exactly where `getPreferredAlign` raises the alignment (D-0053). -/
def GlobalsAlignTy (q : mcfg dtyp) : Prop :=
  ∀ g ∈ q.m_globals, ∀ tl, Equiv.Bridge.toTy? g.g_typ = some tl → tl.globalAlign ∣ tl.abiAlign

/-- **No `align`**: LLVM2Lean's global alignment is `Ty.globalAlign`. -/
theorem globalAlignL_of_noAlign {g : global dtyp} (tl : LLVM2Lean.IR.Ty)
    (h : Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none) :
    Equiv.Whole.F6.globalAlignL g tl = tl.globalAlign := by
  unfold Equiv.Whole.F6.globalAlignL g_align; rw [h]

/-- **At a layout type, Vellvm's `declAlign dt []` is LLVM2Lean's ABI alignment.** -/
theorem declAlign_of_good {dt : dtyp} {t : LLVM2Lean.IR.Ty} (hg : Equiv.Ops.LayoutMemTy.Good dt t) :
    (Equiv.Whole.RunHypF3.declAlign dt []).toNat = t.abiAlign :=
  hg.2.1.2

/-- **The alignment half from layout types and no `align`**: it is `GlobalsAlignTy`. -/
theorem globalsAlignOk_of_good {q : mcfg dtyp}
    (hgood : ∀ g ∈ q.m_globals, ∃ t, Equiv.Ops.LayoutMemTy.Good g.g_typ t)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none)
    (hty : GlobalsAlignTy q) : GlobalsAlignOk q := by
  intro g hg tl ht
  obtain ⟨t, hG⟩ := hgood g hg
  have htt : t = tl := by have := hG.1; rw [ht] at this; exact (Option.some.inj this).symm
  subst htt
  rw [globalAlignL_of_noAlign _ (hna g hg), declAlign_of_good hG]
  exact hty g hg t ht

/-- … and conversely: under the same two premises, the alignment half is exactly `GlobalsAlignTy`. -/
theorem globalsAlignOk_iff_good {q : mcfg dtyp}
    (hgood : ∀ g ∈ q.m_globals, ∃ t, Equiv.Ops.LayoutMemTy.Good g.g_typ t)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none) :
    GlobalsAlignOk q ↔ GlobalsAlignTy q := by
  refine ⟨fun h g hg tl ht => ?_, globalsAlignOk_of_good hgood hna⟩
  obtain ⟨t, hG⟩ := hgood g hg
  have htt : t = tl := by have := hG.1; rw [ht] at this; exact (Option.some.inj this).symm
  subst htt
  have := h g hg t ht
  rwa [globalAlignL_of_noAlign _ (hna g hg), declAlign_of_good hG] at this

/-- **The alignment half from `ModF4`** (type clause), no `align` and `GlobalsAlignTy`. -/
theorem globalsAlignOk_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none)
    (hty : GlobalsAlignTy q) : GlobalsAlignOk q :=
  globalsAlignOk_of_good (fun g hg => good_of_tyOk (tyOk_of_modF4 hM g hg)) hna hty

/-- **`GlobalsSized` from `ModF4`, `GlobalsNoTail`, no `align` and `GlobalsAlignTy`.** At InF5/InF6
the no-`align` premise is `EntryF5.noAlign_of_inF5` / `EntryF6.noAlign_of_F6`. -/
theorem globalsSized_of_modF4' {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hnt : Equiv.Ops.MemInvInitF4.GlobalsNoTail q)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none)
    (hty : GlobalsAlignTy q) : GlobalsSized q :=
  globalsSized_iff.2 ⟨globalsSizeOk_of_modF4 hM hnt, globalsAlignOk_of_modF4 hM hna hty⟩

end Equiv.Whole.NotBadPlaceInitGen
