import Equiv.Whole.ArgvStrLowNew

/-!
# F5 (c), rest arm: the seam of its `call` class

`NewLowRestStmt` (`ArgvStrLowNew`) is proved by cases on the machine state (`ArgvStrLowNewRest`).
Its function-frame `call` class is split off behind this seam:

* `SizeCallArmStmt`: a `fnStep` from a function frame whose head instruction is a `call`
  (`beginCall`, a `tail` call's `hideFrame`, the callee's `retAttrs`; an intrinsic's
  `Intrinsic.exec` and its result), in a module of the setting (`InF6`, `CorrP`), from a
  well-formed memory (`Mem.Wf`, which `wf_reach6` gives at every reached configuration), adds no
  block: the count does not grow.
* `SizeTermArmStmt`: the same at a frame past its block's last instruction (`b.insts[fr.pc]? =
  none`, the terminator: `br`/`condBr`/`switch` keep the memory, `ret` pops the frame
  (`size_popFrame`), `unreachable` is UB; `CorrP`'s `TermRel` excludes the others,
  `termRel_of_strCtx`).

The other classes (`init`, the other instructions, the resumptions) are in
`ArgvStrLowNewRest`; the environment frames are in `size_machineT_env_rest`
(`ArgvStrLowNewEnv`).

Nothing is assumed: no `axiom`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **The `call` class of the rest arm**: `fnStep` at a `call` head of a module of the setting,
from a well-formed memory, ends with no more blocks than it started with. -/
def SizeCallArmStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
    ∀ (fr : FnFrame) (fn : Func) (b : Block) (c : Call),
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some (.call c) →
      ∀ (o : Orc) (s s' : St) (l : List Event) (y : StepRes), s.mem.Wf →
        (letI : Who := Who.main; (fnStep {} m fr : M StepRes).run o s) = .ret l (.ok y, s') →
        s'.mem.blocks.size ≤ s.mem.blocks.size

/-- **The terminator class of the rest arm**: `fnStep` past the last instruction of a block of a
module of the setting, from a well-formed memory, ends with no more blocks than it started with. -/
def SizeTermArmStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
    ∀ (fr : FnFrame) (fn : Func) (b : Block),
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = none →
      ∀ (o : Orc) (s s' : St) (l : List Event) (y : StepRes), s.mem.Wf →
        (letI : Who := Who.main; (fnStep {} m fr : M StepRes).run o s) = .ret l (.ok y, s') →
        s'.mem.blocks.size ≤ s.mem.blocks.size

end Equiv.Whole.ArgvStrEq
