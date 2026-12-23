import Equiv.Corr.Fragment
import Equiv.FragmentXMono
import LLVM2Lean.IR.Sem.Libc.Start

/-!
# The start link's linked module is well formed (link success)

`Start.link` (../../llvm2lean/LLVM2Lean/IR/Sem/Libc/Start.lean:399-411) returns the
linked module only when `(linkWith m main start sc).wf` succeeds. FVM proves only the other direction
(`link_wf`, Start.lean:446). `linkWith_check_stmt` states it for a counterpart of an `InF6fr` program
(F4 … F6, with or without `freeze`): the conclusion is `ThreadWalk/Linked.lean:44`'s `link_ok_of`'s
last two premises, in the `linkWith` form. Statement only; proved as
`Equiv.Whole.StartLinkWf.linkWith_check`.
-/

namespace Equiv.Whole.StartLinkWf

open LLVM2Lean.IR in
/-- **The linked module passes the checker** (and `mainOf?`/`startFunc` succeed). -/
def linkWith_check_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (sc : Bool),
    Equiv.Fragment.InF6fr p → Equiv.Corr.CorrP p m →
    ∃ f main start, Start.mainOf? m = some (f, main) ∧
      Start.startFunc m.decls.size f main (Start.startOps m main) (Start.envGlobals m sc) = some start ∧
      (Start.linkWith m main start sc).check = true

end Equiv.Whole.StartLinkWf
