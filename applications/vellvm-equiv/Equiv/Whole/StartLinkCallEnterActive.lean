import Equiv.Whole.StartLinkRelCtlArms

/-!
# A2 of `stepSim_stmt .call`: `enterActive` under the renaming (statement only)

`initFn` (Frame.lean:1463) runs
`enterActive m g` (Frame.lean:1398) after its parameter checks: the `norecurse` walk over the cycle
of `g` in `St.active`, then `setActive (g :: active)`. `EnterActive_stmt` relates the unlinked walk
in `m` with the linked one in `lm` at `StRen`-related states.

The linked active list is the unlinked one with the start function at the bottom
(`StRen.active`). Reversed, `startFn` comes first; it is not `g`, so `dropWhile (· != g)` drops it
and meets the unlinked list's walk. Every function on that walk is a function of `m`
(`activeOK m sU`), which `lm` has at the same index (`Ext.f`), and none is `norecurse`.

The premises are lemma premises that `initFnArm` derives at a reached `.call`: `Ext m lm`
(`ext_of_F4`), no `norecurse` function in `m` (`RelF4.inF4L_norec`), `g ≠ startFn` (`g` is a
function of `m`, `startFn = m.funcs.size`, `linkExt_of_F4`) and `activeOK m sU` (`St.Ok.active`
from `machOk_of_reach`). They are not hypotheses of any statement.

Statement: this file; proof: `StartLinkCallEnterActiveProof.lean`,
`theorem rr_enterActive : EnterActive_stmt`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkCallEnterActive
set_option autoImplicit false

/-- **`enterActive` under the renaming**: from `StRen`-related states, the unlinked
`enterActive m g` and the linked `enterActive lm g` both run quietly to the state with `g` pushed on
the active list, and those two states are `StRen`-related with the same `Z`. The runs are stated
exactly (not as an `RRAt`) so that the caller keeps the memory: `pushAct`'s `mark_ge` reads the
unlinked block count after `enterActive`. -/
def EnterActive_stmt : Prop :=
  ∀ (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc) (Z : List (BlockId × Nat))
    (m lm : Module) (g : FnId) (sU sL : St),
    StartLinkWf.Ext m lm → m.funcs.toList.all (fun fn => !fn.attrs.norecurse) = true →
    g ≠ startFn → activeOK m sU → StRen c k δ Z startFn sU sL →
    (letI : Who := Who.main
     (enterActive m g : M Unit).run oU sU = .ret [] (.ok (), sU.setActive (g :: sU.active)) ∧
     (enterActive lm g : M Unit).run oL sL = .ret [] (.ok (), sL.setActive (g :: sL.active))) ∧
    StRen c k δ Z startFn (sU.setActive (g :: sU.active)) (sL.setActive (g :: sL.active))

end Equiv.Whole.StartLinkCallEnterActive
