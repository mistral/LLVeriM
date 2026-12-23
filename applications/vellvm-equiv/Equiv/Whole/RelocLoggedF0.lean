import Equiv.Whole.RelocMappedRunLib
import Equiv.Whole.RelocRNotAlloc

/-!
# `RelocLogged` at the glue's `relocR p (F0 p)`

Leaf 2b of the AA assembly (`AALeaves`), at the seam: the run-threaded relocation link
`AARelocSink.RelocLogged R x` at every reached `x` of the chosen entry's table `F0 p`, with
`R := relocR p (F0 p)` (`RelocTestAA`).

* `relocLogged_relocR hp`: at any table `F`, `relocLogged_reach6_of_inF6` (which
  discharges `LibLogStep p F` from `InF6 p` by `libLogStep_of_inF6`) at `R := relocR p F`, with
  * `hRc := RelocTestAA.relocTest_relocR hp`,
  * `hnR := RelocTestAA.relocR_not_alloca hp`.
* `relocLogged_F0 hp`: the same at `F := F0 p`, AALeaves' field 2b. Its only premise is `InF6 p`.

Rule 6: `RelocLoggedF0Examples` (heap_gap.ll at `F0 heap_gapP`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.RelocTestAA (relocR F0 relocTest_relocR relocR_not_alloca)

set_option autoImplicit false

namespace Equiv.Whole.RelocMappedRun

/-- **`RelocLogged` at the relocated set of any table**: on an `InF6` program, every reached `x` of
table `F` has every `relocR p F` id it logs logged as a relocated `malloc` (`mallocAlign`, base
`8 mod 16`). -/
theorem relocLogged_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} :
    ∀ x, Reach6 p F x → AARelocSink.RelocLogged (relocR p F) x :=
  relocLogged_reach6_of_inF6 hp (relocTest_relocR hp) (relocR_not_alloca hp)

/-- **Leaf 2b** (`AALeaves`): `RelocLogged (relocR p (F0 p))` at every reached position of the
chosen entry's table `F0 p`. -/
theorem relocLogged_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ x, Reach6 p (F0 p) x → AARelocSink.RelocLogged (relocR p (F0 p)) x :=
  relocLogged_relocR hp

end Equiv.Whole.RelocMappedRun
