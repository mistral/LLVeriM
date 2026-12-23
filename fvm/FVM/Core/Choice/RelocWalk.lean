import FVM.Core.Choice.Refine
import FVM.Core.Effects.Walk

/-!
# Relocation in the walker's kit (docs: choice layer, "FVM.Core.Choice.RelocWalk")

`Reloc` (`FVM.Core.Choice.Refine`) is a closed property (`reloc_closed`), and its rules are
registered for `semwalk` (docs: choice layer, "The side condition on the source"): `pure`, `throw`,
`emit`, the choices (`decode`, `choose`), `bind`, `map`, a `get` whose continuation ignores the
internal counter (`reloc_get_bind`), a `modify` commuting with it (`reloc_modify`), `liftExcept` and
the list loops. A language registers its per-definition `Reloc` lemmas on top. Kept apart from
`FVM.Core.Choice.Refine`, so that the modules that import refinement do not load the walker's meta
code.
-/

namespace FVM.SemM

variable {ε σ E : Type} [HasTicks σ]

/-- `Reloc` is a closed property: the walker's structural rules hold of it. -/
instance reloc_closed : Closed (ε := ε) (σ := σ) (E := E) (fun _ x => Reloc x) where
  pure a := reloc_pure a
  bind hx hf := reloc_bind hx hf

attribute [semwalk] reloc_pure reloc_throw reloc_emit reloc_decode reloc_choose reloc_bind
  reloc_map reloc_get_bind reloc_modify reloc_liftExcept reloc_mapM reloc_forIn reloc_foldlM

end FVM.SemM
