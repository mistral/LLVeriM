import LLVM2Lean.IR.CallKept.Defs
import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.Defs`

* **The blocks a `tail` call hides**, on a literal function whose parameters at levels 0 and 2
  are `byval` (`fnBV`): `byvalBlks` gives the blocks of the pointers at those levels only, and
  skips a level the scope does not have or that holds no pointer; `tailHidden` reads the frame's
  function in the module (whatever the frame's `tail` flag), and gives nothing for a function the
  module does not have.
* **The frame assertions** as `Bool`s on concrete global parts (`oneUpB` and `fnKeptB` of
  `LLVM2Lean.Tests.IR.CallKept.Main`, `suspKeptB` here), on the states of a call (`callStates`): the
  caller's global part `g` at the call's start (a frame owning an `alloca`, and the call's `byval`
  copy, owned by no frame); the callee's frame pushed on top with an `alloca` of its own is
  `OneUp` and `FnKept`; once a `tail` call has hidden the callee's frame and its copy, it is
  `SuspKept` of the callee's frame suspended in the call, but not `FnKept`, and not `SuspKept` of
  the same frame without the `tail` flag. Hiding the caller's `alloca` breaks `SuspKept`; a frame
  pushed at another `used`, or owning a block of `g`, is not `OneUp`.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Defs

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept
open LLVM2Lean.Tests.IR.CallKept (keptB keptExceptB oneUpB fnKeptB)

/-- `SuspKept m g fr g'` as a `Bool` on concrete global parts: `oneUpB`, and `keptB` on the blocks
except that, when `fr` is suspended in a `tail` call, a block of `tailHidden m fr` may be hidden. -/
def suspKeptB (m : Module) (g : Glob) (fr : FnFrame) (g' : Glob) : Bool :=
  oneUpB g g' &&
    keptExceptB (if fr.tail then tailHidden m fr else []) g
      { g' with frames := g.frames, used := g.used }

/-! ## The blocks a `tail` call hides -/

/-- A function whose parameters at levels 0 and 2 are `byval`. -/
def fnBV : Func :=
  { name := "bv", ty := { params := [.ptr, .ptr, .ptr], ret := .void },
    paramAttrs := [{ byval := some (.int 32) }, {}, { byval := some (.int 32) }], blocks := #[] }

/-- A pointer to the start of block `b`. -/
def pv (b : BlockId) : Val := .ptr (.val ⟨b, 0, []⟩)

-- The `byval` levels' blocks only; a level the scope lacks, or holding no pointer, gives none.
#guard byvalBlks fnBV #[pv 5, pv 6, pv 7] == [5, 7]
#guard byvalBlks fnBV #[pv 5] == [5]
#guard byvalBlks fnBV #[.int 32 (.val 0), pv 6, pv 7] == [7]
#guard byvalBlks { fnBV with paramAttrs := [] } #[pv 5, pv 6, pv 7] == []

/-- The module whose function `0` is `fnBV`. -/
def mBV : Module := { funcs := #[fnBV] }

/-- A frame of function `fn` with scope `env`, suspended in a call (`tail` or not). -/
def frAt (fn : FnId) (env : Env) (tail : Bool) : FnFrame := { fn, blk := 0, pc := 0, env, tail }

-- `tailHidden` is `byvalBlks` of the frame's function, whatever the `tail` flag; nothing for a
-- function the module does not have.
#guard tailHidden mBV (frAt 0 #[pv 5, pv 6, pv 7] true) == [5, 7]
#guard tailHidden mBV (frAt 0 #[pv 5, pv 6, pv 7] false) == [5, 7]
#guard tailHidden mBV (frAt 1 #[pv 5, pv 6, pv 7] true) == []

/-! ## The frame assertions on the states of a call -/

/-- The states of a call: the caller's memory at the call's start (a frame owning an `alloca`,
block 1, and the call's `byval` copy, block 2, owned by no frame); the callee's after it pushed
its frame and made an `alloca`, block 3; and the copy's block. -/
def callStates : Option (Mem × Mem × BlockId) :=
  match Mem.empty.pushFrame.alloca 8 8 false 0 with
  | .error _ => none
  | .ok (_, m) =>
    match m.allocCopy 8 8 [] 0 with
    | .error _ => none
    | .ok (c, mC) =>
      match mC.pushFrame.alloca 4 4 false 0 with
      | .error _ => none
      | .ok (_, mF) => some (mC, mF, c.blk)

-- The blocks are as described.
#guard match callStates with
  | some (mC, mF, c) =>
    c == 2 && (globOf mC).owned == [1] && (globOf mF).owned == [3, 1] &&
      (globOf mF).blocks.size == 4
  | none => false

-- The callee's running frame is `OneUp` and `FnKept` from the caller's global part; the caller's
-- global part is not (no frame on top), nor a frame pushed at another `used`, nor one owning a
-- block of `g`.
#guard match callStates with
  | some (mC, mF, _) =>
    let g := globOf mC
    let gF := globOf mF
    oneUpB g gF && fnKeptB g gF && !oneUpB g g && !fnKeptB g g &&
      !oneUpB g (globOf { mC with used := 1 }.pushFrame) &&
      !oneUpB g { gF with frames := { usedAt := g.used, blks := [1] } :: g.frames }
  | none => false

-- A `tail` call of the callee hides its frame (block 3) and its copy (block 2): the callee's
-- frame suspended in the call (function `0` of `mBV`, the copy at level 0) is `SuspKept`, the
-- state is not `FnKept`, and the frame without the `tail` flag is not `SuspKept`. The callee's
-- own block is not `g`'s, so hiding it alone keeps `FnKept`. Hiding the caller's `alloca`
-- (block 1) breaks `SuspKept`.
#guard match callStates with
  | some (mC, mF, c) =>
    let g := globOf mC
    let env : Env := #[pv c, pv 1, .int 32 (.val 0)]
    let mT := (mF.setFrameHidden true).setHidden c true
    suspKeptB mBV g (frAt 0 env true) (globOf mT) && !fnKeptB g (globOf mT) &&
      !suspKeptB mBV g (frAt 0 env false) (globOf mT) &&
      fnKeptB g (globOf (mF.setFrameHidden true)) &&
      !suspKeptB mBV g (frAt 0 env true) (globOf (mT.setHidden 1 true))
  | none => false

-- Without a `tail` call `SuspKept` is `FnKept`.
#guard match callStates with
  | some (mC, mF, c) =>
    let g := globOf mC
    suspKeptB mBV g (frAt 0 #[pv c] false) (globOf mF) == fnKeptB g (globOf mF)
  | none => false

end LLVM2Lean.Tests.IR.CallKept.Defs
