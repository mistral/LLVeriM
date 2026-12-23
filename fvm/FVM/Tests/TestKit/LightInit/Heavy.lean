import FVM.Libraries.TestKit.LightInit

/-! A fixture of `FVM.Tests.TestKit.LightInit`: definitions without arguments, heavy and light, as a
module that a runner imports would hold them. No runner imports it, and it holds no case. -/

namespace FVM.Tests.TestKit.LightInit.Heavy

/-- A loop, as a run of a machine for `n` steps would be. -/
def loop (n : Nat) : Nat :=
  (List.range n).foldl (· + ·) 0

/-- Heavy: an executable runs the loop when it starts. -/
def heavyRun : Nat := loop 1000

/-- Light: the compiler lifts the closed body out of the `fun _ =>`, a closed term, which is
computed at its first read, not when the executable starts. -/
def liftedCheck : Unit → Bool := fun _ => loop 2000 == 1999000

/-- Heavy: it reads `liftedCheck`'s closed term when the executable starts, which computes it. -/
def startsLifted : Bool := liftedCheck ()

/-- Heavy: forcing a thunk applies its closure (`FVM.TestKit.closureRunners`). -/
def viaThunk : Nat := (Thunk.mk fun _ => loop 3000).get

/-- Light: built from constructors and literals. -/
def table : List (Nat × String) := [(1, "one"), (2, "two")]

/-- Light: an array literal, built by primitives (`Array.mkEmpty`, `Array.push`). -/
def array : Array Nat := #[1, 2, 3]

/-- A call, checked cheap and marked so. -/
@[light_init] def marked : Nat := loop 3

/-- A function of its fuel, computed only when called. -/
def run (fuel : Nat) : Nat := loop fuel

end FVM.Tests.TestKit.LightInit.Heavy
