import Vellvm.Semantics.MemoryBytes

/-!
# The induction principle of Vellvm's serialiser, made once

`acc_dvalue_to_memory_bytes_h` (Vellvm/Semantics/MemoryBytes.lean) is a mutual structural
recursion. Lean makes its functional induction principle, `acc_dvalue_to_memory_bytes_h.induct`
and the five constants that come with it (`accumulate_struct_bytes._mutual.induct`, and the
`.induct`/`.mutual_induct` of the loops), on first use, in the module that uses it, and stores them
in that module's `.olean`. Eight modules use it. Three of them (`Sim.InstrF6Store`,
`Whole.F6MemTypingSer`, `Whole.PtrBytesInitF6`) do not import one another, so each stored its own
copy, and FVM's axiom gate (`fvm/scripts/axioms.sh`) refuses a name defined by two modules
whose proofs differ.

This module makes them once: `accBytesInduct` mentions the principle, so this module's `.olean`
holds the six constants (its statement is `True`: only the mention matters), and every user imports this module, so none makes them again. The users
still cite `acc_dvalue_to_memory_bytes_h.induct` itself.

Axioms: std-3 (propext, Classical.choice, Quot.sound), from the induction principle.
-/

namespace Equiv.Ops.AccBytesInduct
set_option autoImplicit false

open Vellvm.Semantics.MemoryBytes

/-- Makes the functional induction principle of `acc_dvalue_to_memory_bytes_h` here, once, for
every module that uses it. -/
theorem accBytesInduct : True := (fun _ => trivial) @acc_dvalue_to_memory_bytes_h.induct

end Equiv.Ops.AccBytesInduct
