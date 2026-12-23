import LLVM2Lean.IR.CallKept.Tail
import LLVM2Lean.Tests.IR.CallKept.Defs

/-!
# Tests for `LLVM2Lean.IR.CallKept.Tail`

* **On runs** of `hideFrame` from the callee's running frame of `LLVM2Lean.Tests.IR.CallKept.Defs`'
  `callStates` (its `alloca`, block 3; the copy it received, block 2, at level 0 of its scope):
  the hide (`hideFrame fn ρ true`) hides exactly the innermost frame's blocks and `byvalBlks fn ρ`
  (`hideFrame_mem`), and turns `FnKept` into the link `SuspKept` of the frame suspended in the
  `tail` call (`suspKept_hideFrame`); the reveal (`hideFrame fn ρ false`) gives `FnKept` back
  (`fnKept_hideFrame_reveal`), also with a `memset` of the caller's block between the two
  (`fnKept_hidden_bind`). The reveal clears the flags whatever they were before the hide: a copy
  hidden before it comes out visible, which `CallKept` allows (it keeps only visible blocks
  visible) and its converse does not.
* **The lemmas on a concrete frame** (function `0` of `Tests.IR.CallKept.Defs.mBV`, whose `byval`
  parameters are at levels 0 and 2): the hide, the hide then the reveal, and a `memset` between
  them.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Tail

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept
open LLVM2Lean.Tests.IR.CallKept (keptB fnKeptB)
open LLVM2Lean.Tests.IR.CallKept.Defs (suspKeptB fnBV mBV pv frAt callStates)

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## On runs -/

/-- Run `x` from memory `mm`: the memory it ends with. -/
def memAfter {α : Type} (x : M α) (mm : Mem) : Option Mem :=
  match (x.run Orc.zero { mem := mm } : T Event (Except Outcome α × St)) with
  | .ret _ (.ok _, s) => some s.mem
  | _ => none

/-- The blocks of `g` hidden by a `tail` call. -/
def hiddenBlks (g : Glob) : List BlockId :=
  (List.range g.blocks.size).filter fun b => g.blocks[b]?.any (·.hidden)

/-- The callee's scope: the copy at level 0 (a `byval` level of `fnBV`), the caller's `alloca`
at level 1 (not `byval`). -/
def envOf (c : BlockId) : Env := #[pv c, pv 1, .int 32 (.val 0)]

/-- `memset` of the caller's `alloca` (block 1). -/
def setCaller : M Unit := memWrite (·.memset (.val ⟨1, 0, []⟩) (.val 7) 8)

-- The hide hides the callee's `alloca` (its frame's) and its copy (`byvalBlks`), and nothing
-- else: `SuspKept` of the suspended frame, not `FnKept`. The reveal gives `FnKept` back, also
-- with the `memset` of the caller's block between them; nothing stays hidden.
#guard match callStates with
  | some (mC, mF, c) =>
    let g := globOf mC
    let fr := frAt 0 (envOf c) true
    match memAfter (hideFrame fnBV fr.env true) mF with
    | some mT =>
      topBlks mF == [3] && byvalBlks fnBV fr.env == [2] && hiddenBlks (globOf mT) == [2, 3] &&
        fnKeptB g (globOf mF) && suspKeptB mBV g fr (globOf mT) && !fnKeptB g (globOf mT) &&
        (match memAfter (hideFrame fnBV fr.env false) mT with
          | some mR => fnKeptB g (globOf mR) && hiddenBlks (globOf mR) == []
          | none => false) &&
        (match memAfter (do hideFrame fnBV fr.env true; setCaller; hideFrame fnBV fr.env false)
            mF with
          | some mR => fnKeptB g (globOf mR) && hiddenBlks (globOf mR) == []
          | none => false)
    | none => false
  | none => false

-- The reveal clears the flags whatever they were: the copy, hidden before the hide, comes out
-- visible. `CallKept` allows it (a hidden block may become visible); the converse does not hold.
#guard match callStates with
  | some (_, mF, c) =>
    let m₀ := mF.setHidden c true
    match memAfter (do hideFrame fnBV (envOf c) true; hideFrame fnBV (envOf c) false) m₀ with
    | some mR =>
      hiddenBlks (globOf m₀) == [2] && hiddenBlks (globOf mR) == [] &&
        keptB (globOf m₀) (globOf mR) && !keptB (globOf mR) (globOf m₀)
    | none => false
  | none => false

/-! ## The lemmas on a concrete frame -/

/-- The hide, for function `0` of `mBV` suspended in a `tail` call. -/
example (g : Glob) (env : Env) :
    KT (fun s => FnKept g (globOf s.mem)) (hideFrame fnBV env true)
      (fun _ s => SuspKept mBV g (frAt 0 env true) (globOf s.mem)) :=
  suspKept_hideFrame rfl rfl rfl

/-- The hide then the reveal: the running frame's assertion is kept. -/
example (g : Glob) (env : Env) :
    KT (fun s => FnKept g (globOf s.mem))
      (hideFrame fnBV env true >>= fun _ => hideFrame fnBV env false)
      (fun _ s => FnKept g (globOf s.mem)) :=
  (suspKept_hideFrame (m := mBV) (fr := frAt 0 env true) rfl rfl rfl).bind fun _ =>
    fnKept_hideFrame_reveal (fr := frAt 0 env true) rfl

/-- A `memset` of the caller's block between the hide and the reveal (`fnKept_hidden_bind`, with
`callKept_memset`). -/
example (g : Glob) (env : Env) :
    KT (fun s => FnKept g (globOf s.mem))
      (hideFrame fnBV env true >>= fun _ => setCaller >>= fun v =>
        hideFrame fnBV env false >>= fun _ => pure v)
      (fun _ s => FnKept g (globOf s.mem)) :=
  fnKept_hidden_bind (Keeps.memWrite fun _ _ h => callKept_memset h) fun v =>
    KT.pure v fun _ h => h

end LLVM2Lean.Tests.IR.CallKept.Tail
