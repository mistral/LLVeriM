/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
/-!
# First-class maps (Rocq: `ExtLib.Structures.Maps`)

The class `Map` of finite maps, the one definition of this file that the closure needs (Vellvm's
`Map_rmap` is an instance; the handlers of locals and globals use its methods), ported literally
at Lean's root. Rocq code writes the methods `Maps.empty`, `Maps.add`, `Maps.remove`,
`Maps.lookup`, `Maps.union`: they are exported to the namespace `Maps` under these names.

The key and value types are `outParam`s: Lean resolves `Map K V map` from the type of the map
alone (`Maps.empty : rmap V`), as Rocq's resolution, which allows undetermined arguments, does.
-/

universe u v w

/-- Finite maps from `K` to `V`, represented by `map` (Rocq: `Map`). -/
class Map (K : outParam (Type u)) (V : outParam (Type v)) (map : Type w) where
  empty : map
  add : K → V → map → map
  remove : K → map → map
  lookup : K → map → Option V
  union : map → map → map

namespace Maps

export Map (empty add remove lookup union)

end Maps
