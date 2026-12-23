import Equiv.Whole.StartLinkOptnone

/-! # startlink (c4), the invariant: no `inttoptr` stamp at a reached F4 configuration

`allOptnone_step4_stmt` (`StartLinkOptnone.lean`) holds because `Addrs.allOptnone` is read only by
`StG.exposedRes` (Resolve.lean:222), and only for a `PPtr.noprov` whose `inttoptr` stamp `st` is
`some`. This file states the invariant behind that: **at every configuration that `runL`'s machine
reaches for an F4 program, no held value carries a stamp** (`NoStamp`, `StartLinkOptnone.lean`).
It is a separate statement so that its proof (the induction on `ReachL`) and the commutation
proof can proceed in parallel. The commutation proof only consumes it, and the statement does not
depend on the commutation walk.

Why it holds:
* A stamp is made only by `PPtr.stampR`/`stampIn`, i.e. by `inttoptr` (Operand.lean:693-694),
  or by `syscall()`'s `rawPointer` (Sys/Raw.lean:69). F4 has neither. `instL4` admits only the
  casts `trunc`/`zext`/`sext`. An F4 call has a non-variadic type, and `syscall` is variadic, so
  `Callee.resolve` (Step.lean:230) never enters it (`StartLinkOptnone` module docstring).
* A `.noprov` built from integer bytes (`load ptr`, Operand.lean:588, and `Bytes.castR`'s pointer
  arm) has the default `st = none`. Every other `.noprov` builder (gep, ptrmask,
  Operand.lean:758-762 and :791) copies the `st` of an operand it is given.
* Memory needs no clause. It holds `Byte`s, and a pointer byte is a `Ptr` fragment
  (`Byte.frag`), which has provenance and no stamp.
* The setup (`mainSetupG`: `initModule`, the argument block) makes no `.noprov` value.

The proof may strengthen the invariant internally, e.g. to frames' pending callee results or to
other state components it needs. The statement is what the commutation proof consumes.
-/

open LLVM2Lean.IR
open Equiv.Whole.StartLinkOptnone (NoStamp)

namespace Equiv.Whole.StartLinkNoStamp
set_option autoImplicit false

/-- **No stamp along `ReachL` (F4)**: for an F4 program `p` and its counterpart `m`, every
configuration `x` that `runL m f args`'s machine reaches (`ReachL`, from `startL m file`) at any
oracle `o` holds no stamped `noprov` pointer (`NoStamp`: the configuration's values and the exit
handlers). This is the invariant behind `allOptnone_step4_stmt`. -/
def noStamp_reach4_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val)),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Equiv.Whole.startL m file = some (f, args) →
    ∀ (o : FVM.Orc) (x : MCfg), ReachL m f args o x → NoStamp x

end Equiv.Whole.StartLinkNoStamp
