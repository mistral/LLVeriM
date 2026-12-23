import FVM.Libraries.Memory.Product.Pair
import FVM.Libraries.Memory.Product.Model
import FVM.Libraries.Memory.Product.Lift

/-!
# Products of memories

Two memories side by side, as one (docs: memory products): a language state may hold a second state
beside its memory, such as an operating system's state, and reason about both with one program
logic. The library imports the core up to the memory layer and no other library; the core never
imports it. Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

* `Pair`: `Lens.pair`, one lens onto two disjoint components of a language state whose writes
  commute, and `Lens.pair_disjoint`, a lens beside both is beside the pair.
* `Model`: `MemModel.prod`, the product of two memory models (blocks, cells, contents, records and
  errors the sums, the global part the pair, a request of either model running on its own
  component), and its laws `Product.lawful`, `Product.readDet` and `Product.coherent`, instances
  under `open scoped FVM.Memory.Product`.
* `Lift`: resources and assertions of one memory placed in the product (`Res.prod`, `Res.inl`,
  `MProp.inl`, `SAssn.inl`, and the second memory's `inr`), the view of a pair (`view_prod`), and
  the lifts `LTriple.inl` and `LTriple.inr`: a local triple about one memory, for a program that
  keeps the other, is a local triple about the pair.

Everything is in the namespaces of the core types it extends (`FVM.Memory.Lens.pair`,
`FVM.Memory.MemModel.prod`, `FVM.Memory.LTriple.inl`, `FVM.Memory.Res.prod`, …), except the
requests of the product `Product.Op`, the helper `Product.respond` and the laws' instances, which
are in `FVM.Memory.Product`.
-/
