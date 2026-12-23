import LLVM2Lean.IR.CallKept.Intrinsic
import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.Intrinsic`

* **On a run.** A running frame's assertion `FnKept`, spelled as a `Bool` on concrete global
  parts (`fnKeptB`), holds after a sequence of intrinsics in a function's frame: `stacksave`, an
  `alloca` after the token, `memset`, `lifetime.end`, `stackrestore`. `stacksave` alone breaks
  `CallKept` (it registers a block in the frame), which is why it is not `Keeps`; `memset` and
  `lifetime.end` keep it.
* **The exported lemmas** `intrinsic_fnKept` and `intrinsic_keeps_of_mem`, and the composition
  with `fnKept_hidden_run` that a `tail` memory intrinsic needs (`beginCall`).
-/

namespace LLVM2Lean.Tests.IR.CallKept.Intrinsic

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept
open LLVM2Lean.Tests.IR.CallKept (keptB fnKeptB)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## On a run -/

def ftyVoid : FnTy := { params := [], ret := .ptr }
def ftyRestore : FnTy := { params := [.ptr], ret := .void }
def ftyLifetime : FnTy := { params := [.ptr], ret := .void }
def ftyMemset : FnTy := { params := [.ptr, .int 8, .int 64, .int 1], ret := .void }

/-- In a function's frame pushed on top of a caller's: `stacksave`, an `alloca` after the token,
`memset` of the first `alloca`, `lifetime.end` of the second, `stackrestore`. Returns
`fnKeptB` from the frame's start to the end, `keptB` across `stacksave` (expected `false`),
across `memset` and `lifetime.end` (expected `true`), and the blocks the frame owns at the end. -/
def runIntr : M (Bool × Bool × Bool × List BlockId) := do
  memWrite fun mm => .ok mm.pushFrame
  let g := globOf (← getMem)
  memWrite fun mm => .ok mm.pushFrame
  let p ← liftMem (·.alloca 8 8 false 0)
  let g₁ := globOf (← getMem)
  let tok ← Intrinsic.exec .stacksave [] ftyVoid
  let g₂ := globOf (← getMem)
  let q ← liftMem (·.alloca 16 8 false 0)
  let g₃ := globOf (← getMem)
  discard <| Intrinsic.exec .memset
    [.ptr (.val p), .int 8 (.val 42), .int 64 (.val 8), .int 1 (.val 0)] ftyMemset
  discard <| Intrinsic.exec .lifetimeEnd [.ptr (.val q)] ftyLifetime
  let g₄ := globOf (← getMem)
  discard <| Intrinsic.exec .stackrestore [tok] ftyRestore
  let g₅ := globOf (← getMem)
  let blks := match g₅.frames with
    | top :: _ => top.blks
    | [] => []
  return (fnKeptB g g₅, keptB g₁ g₂, keptB g₃ g₄, blks)

def runIntrResult : Option (Bool × Bool × Bool × List BlockId) :=
  match (runIntr.run Orc.zero { mem := Mem.empty } :
      T Event (Except Outcome (Bool × Bool × Bool × List BlockId) × St)) with
  | .ret _ (.ok r, _) => some r
  | _ => none

-- `FnKept` holds at the end; `stacksave` breaks `CallKept`, `memset` and `lifetime.end` keep it;
-- `stackrestore` freed the `alloca` made after the token (block 3) and dropped it from the frame,
-- which keeps the token (block 2) and the first `alloca` (block 1).
#guard runIntrResult == some (true, false, true, [2, 1])

-- The checker is not vacuous: the caller's global part is not a running frame's assertion of
-- itself (no frame on top), and a frame pushed at another `used` is not either.
#guard
  let mm := Mem.empty.pushFrame
  !fnKeptB (globOf mm) (globOf mm) &&
    fnKeptB (globOf mm) (globOf mm.pushFrame) &&
    !fnKeptB (globOf mm) (globOf { mm.pushFrame with used := 1 }.pushFrame)

/-! ## The exported lemmas -/

example (g : Glob) (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    KT (fun s => FnKept g (globOf s.mem)) (Intrinsic.exec i args fty cfg)
      (fun _ s => FnKept g (globOf s.mem)) :=
  intrinsic_fnKept g i args fty cfg

example (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    Keeps (Intrinsic.exec .memcpy args fty cfg) :=
  intrinsic_keeps_of_mem .memcpy args fty cfg rfl

/-- A `tail` memory intrinsic (`beginCall`): hidden, run, revealed, the running frame's assertion
is kept. -/
example (g : Glob) (fn : Func) (ρ : Env) (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) (h : i.accessesMemory = true) :
    KT (fun s => FnKept g (globOf s.mem))
      (do
        hideFrame fn ρ true
        let v ← Intrinsic.exec i args fty cfg
        hideFrame fn ρ false
        pure v)
      (fun _ s => FnKept g (globOf s.mem)) :=
  fnKept_hidden_run (intrinsic_keeps_of_mem i args fty cfg h)

end LLVM2Lean.Tests.IR.CallKept.Intrinsic
