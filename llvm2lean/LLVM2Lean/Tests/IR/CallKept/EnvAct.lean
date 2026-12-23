import LLVM2Lean.IR.CallKept.EnvAct
import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.EnvAct`

* **On runs.** `CallKept` (`keptB`) holds from the start to the end of calls that go through an
  environment frame at chosen environment answers: the environment writes a block it was given,
  frees a heap block it was given, and calls back a defined function with a fresh environment
  block as its argument (the havoc and the fresh block are the wholesale memory updates of
  `envEffects` and `freshEnvBlock`).
* **The lemmas.** The memory effect of one environment step keeps `CallKept` for every answer
  (`callKept_envCall`), and the action keeps it and returns an environment frame's result
  (`keepsR_envFrameStep`), which gives `StepA` (`stepA_of_envRes`).
-/

namespace LLVM2Lean.Tests.IR.CallKept.EnvAct

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept
  LLVM2Lean.Frontend LLVM2Lean.Tests.IR.CallKept

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- The oracle whose environment answers are `l`, then `0`; internal choices are `0`. -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- The answer that makes the environment write the data byte `v`. -/
def wr (v : Nat) : Nat := 2 * v + 1

/-- The value an `i32` return. -/
def retI32 : Option (Except Outcome Ret × Bool) → Option (Nat × Bool)
  | some (.ok (.ret (.int 32 (.val x))), b) => some (x.toNat, b)
  | _ => none

/-! ## On runs -/

/-- `%a` is given to the environment, which may write it. -/
def havocSrc : String := "
declare void @ext(ptr)
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @ext(ptr %a)
  %x = load i32, ptr %a
  ret i32 %x
}"

-- The environment writes `7` into `%a`'s first byte; `CallKept` holds across the call.
#guard retI32 (callCheckedAt (envOrc [wr 7, 0, 0, 0, 0]) havocSrc "main") == some (7, true)
-- At the zero oracle it writes nothing.
#guard retI32 (callCheckedAt Orc.zero havocSrc "main") == some (1, true)

/-- A heap block is given to the environment, which may free it. -/
def freeSrc : String := "
declare ptr @malloc(i64)
declare void @ext(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @ext(ptr %p)
  ret i32 3
}"

-- Four byte answers for `%p`'s block, then its free answer (nonzero: freed), then `ret`.
#guard retI32 (callCheckedAt (envOrc [0, 0, 0, 0, 1, 0]) freeSrc "main") == some (3, true)

/-- The environment calls back `@cb` with a pointer of its own choosing. -/
def callbackSrc : String := "
declare void @ext()
define void @cb(ptr %p) {
  store i8 9, ptr %p
  ret void
}
define i32 @main() {
  call void @ext()
  ret i32 5
}"

-- Action `5` (callback) to exported function `0` (`@cb`), whose pointer argument is a fresh
-- 8-byte environment block (`envPtr`: `2`, size `8`, offset `0`, address answer `0`, poison
-- answer `0`); after the callback the environment returns.
#guard retI32 (callCheckedAt (envOrc [5, 0, 2, 8, 0, 0, 0]) callbackSrc "main") == some (5, true)

/-! ## The lemmas -/

example {a : FnAttrs} {args held frags roots scan : List BlockId} {live : Nat → Bool}
    {lim : Option Nat} {mm mm' : Mem}
    {ans : List (List Nat)} {fs : List Nat}
    (h : mm.envCall a args held frags roots scan live lim ans fs = .ok mm') :
    CallKept (globOf mm) (globOf mm') :=
  callKept_envCall h

/-- The action's obligation, at any snapshot `g`. -/
example (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) (g : Glob) :
    KT (FrameA g (.env e)) (EnvFrame.step cfg m dc e) (StepA m g) :=
  (keepsR_envFrameStep cfg m dc e).kt fun _ _ _ h0 hr hk =>
    stepA_of_envRes hr (CallKept.trans h0 hk)

/-- The memory effect's monadic form keeps `CallKept` (its wholesale `setMem`). -/
example {a : FnAttrs} {args held frags roots scan : List BlockId} {live : Nat → Bool}
    {lim : Option Nat} (g : Glob) :
    KT (Post g) (envEffects a args held frags roots scan live lim) (fun _ => Post g) :=
  keeps_envEffects.post g

end LLVM2Lean.Tests.IR.CallKept.EnvAct
