import Equiv.Corr.Lower
import Equiv.Corr.FragmentExamples

/-!
# Lemma (c) on attribute groups: an example and a mutation

`resolve_module_refs` replaces an attribute group `#n` of a definition by the attributes of the
**last** group `#n` of the program (`expand_fn_attrs`, `attribute_groups` is a `foldl` of
`IntMaps.add`). The examples below use `poison_br.ll` (F0, `Equiv.Corr.FragmentExamples`) with
`@main`'s attributes replaced by `#0`:
* `grpP`: one group `#0 = { noinline nounwind }`. It is in F0, so `lower_F0` puts its lowering in
  F0, and the lowered `@main` carries the expanded list `[noinline, nounwind]` (`attrs_lower_grp`).
* `grp2P`: the same plus a later `#0 = { mustprogress }`. The lowered `@main` carries
  `[mustprogress]` (`attrs_lower_grp2`), so its lowering is not in F0 (`not_inF0D_lower_grp2`,
  through `inertFnAttr`). The first group `#0` alone is inert (`grp2_first_inert`): only
  `inertGroup`'s "every group `#n` is inert" clause rejects `grp2P` (`not_inF0_grp2`). Without that
  clause, `InF0 grp2P` would hold and lemma (c) would be false.
-/

namespace Equiv.Corr.LowerExamples

open Equiv.Corr Equiv.Corr.Lower Equiv.Corr.FragmentExamples Equiv.Fragment
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-- `@main`'s function attributes replaced by `#0`. -/
def withGrp (p : Prog) : Prog := p.map fun
  | TLE_Definition d => TLE_Definition { d with df_prototype :=
      { d.df_prototype with dc_attrs := [FNATTR_Attr_grp 0] } }
  | t => t

/-- `poison_br.ll` with `attributes #0 = { noinline nounwind }` on `@main`. -/
def grpP : Prog := TLE_Attribute_group 0 [FNATTR_Noinline, FNATTR_Nounwind] :: withGrp poisonBrP

/-- … and a later `attributes #0 = { mustprogress }`. -/
def grp2P : Prog := grpP ++ [TLE_Attribute_group 0 [FNATTR_Mustprogress]]

theorem inF0_grp : InF0 grpP := by decide +kernel

theorem inF0D_lower_grp : InF0D (lower grpP) := lower_F0 _ inF0_grp

/-- The function attributes of the lowered definitions, through `lower_defs`. -/
theorem attrs_lower (p : Prog) :
    (lower p).m_definitions.map (·.df_prototype.dc_attrs) =
      (defs p).map fun d => expand_fn_attrs (attribute_groups p) d.df_prototype.dc_attrs := by
  rw [lower_defs, List.map_map]
  apply List.map_congr_left
  intro d _
  simp [lowerDef, tfmap, resolve_definition, expand_declaration, endo_fa]

theorem attrs_lower_grp :
    (lower grpP).m_definitions.map (·.df_prototype.dc_attrs) = [[FNATTR_Noinline, FNATTR_Nounwind]] := by
  rw [attrs_lower]; decide +kernel

theorem attrs_lower_grp2 :
    (lower grp2P).m_definitions.map (·.df_prototype.dc_attrs) = [[FNATTR_Mustprogress]] := by
  rw [attrs_lower]; decide +kernel

theorem not_inF0D_lower_grp2 : ¬ InF0D (lower grp2P) := by
  intro h
  simp only [InF0D, f0frD?, Bool.and_eq_true, List.all_eq_true] at h
  have hm : [FNATTR_Mustprogress] ∈ (lower grp2P).m_definitions.map (·.df_prototype.dc_attrs) := by
    rw [attrs_lower_grp2]; simp
  obtain ⟨d, hd, he⟩ := List.mem_map.1 hm
  have := h.1.2 d hd
  simp [defOkD, he, inertFnAttr] at this

/-- The first group `#0` of `grp2P` exists and is inert … -/
theorem grp2_first_inert :
    (grp2P.find? (fun | TLE_Attribute_group m _ => m == 0 | _ => false)).map
      (fun | TLE_Attribute_group _ attrs => attrs.all inertFnAttr | _ => false) = some true := by
  decide +kernel

/-- … so only the "every group `#0`" clause of `inertGroup` takes `grp2P` out of F0. -/
theorem not_inF0_grp2 : ¬ InF0 grp2P := by decide +kernel

end Equiv.Corr.LowerExamples
