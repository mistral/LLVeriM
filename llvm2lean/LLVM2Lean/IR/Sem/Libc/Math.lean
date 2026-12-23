import LLVM2Lean.IR.Sem.Libc.Base

/-!
# `<math.h>`'s built-ins (C17 7.12, `LibmFn`)

`Libc.execMath` runs `floor`, `ceil`, `trunc`, `round`, `roundeven`, `rint`, `nearbyint`, `fabs`,
`copysign`, `sqrt` and their `float` forms with the operations of the intrinsics `llvm.floor` …
`llvm.sqrt`. `Libc.exec` (`IR/Sem/Libc.lean`) dispatches to it; the rules are listed in that file's
module documentation.

`roundeven` and `roundevenf` are not C17's: C23 has them (7.12.9.8), and glibc's
manual: "These functions, from TS 18661-1:2014 and TS 18661-3:2015, are similar to `round`, but
they round halfway cases to even instead of away from zero". LLVM recognises them by name
(TargetLibraryInfo, `StdLib.tliProto?`), so LangRef's library rule makes the IR's behaviour theirs
(`LangRef c46feed:14373-14377`), and the semantics computes `llvm.roundeven`'s result, which the
named target fact `roundeven-c23` states (`--assumptions`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

namespace Libc

/-- Run the `<math.h>` built-in `op` at the floating-point type `f` on the arguments `prelude`
checked: the operations of the intrinsics `llvm.floor` … `llvm.sqrt` (`FP.roundInt`, `FP.sqrt`,
`FP.fabs`, `FP.copysign`), a NaN result being one of LangRef's NaNs (`pick`). -/
def execMath (cfg : SemCfg) (op : LibmFn) (f : FTy) (args : List Val) : MG H Res := do
  match op, args with
  | .toIntegral d, [a] => do
    let x := BitVec.ofNat f.width (← natArg f.width a)
    return .ret (.int f.width (← pick cfg.fp (FP.roundInt d cfg.fp.nan f x).cands))
  | .rint, [a] | .nearbyint, [a] => do
    -- The current rounding direction is the default environment's, to nearest with ties to even
    -- (C17 F.8.3; `LangRef c46feed:4340-4343`).
    let x := BitVec.ofNat f.width (← natArg f.width a)
    return .ret (.int f.width (← pick cfg.fp (FP.roundInt .roundeven cfg.fp.nan f x).cands))
  | .fabs, [a] => do
    return .ret (.int f.width (.val (FP.fabs (BitVec.ofNat f.width (← natArg f.width a)))))
  | .copysign, [a, b] => do
    let x := BitVec.ofNat f.width (← natArg f.width a)
    let y := BitVec.ofNat f.width (← natArg f.width b)
    return .ret (.int f.width (.val (FP.copysign x y)))
  | .sqrt, [a] => do
    -- Rounded to nearest with ties to even, the default environment's direction (C17 F.10.4.5
    -- gives `sqrt` the current one), as `rint` above.
    let x := BitVec.ofNat f.width (← natArg f.width a)
    -- A domain error below zero, `-∞` included, but not at `-0` or a NaN (C17 7.12.7.5p2, F.10.4.5):
    -- the result is implementation-defined (7.12.1p2), and whether `errno` becomes `EDOM` depends on
    -- `math_errhandling`, the target's.
    if x.msb && !FP.isZero f x && !FP.isNaN f x then
      unsupported "sqrt of a negative number: a domain error (an implementation-defined result)"
    return .ret (.int f.width (← pick cfg.fp (FP.sqrt cfg.fp.nan f x).cands))
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
