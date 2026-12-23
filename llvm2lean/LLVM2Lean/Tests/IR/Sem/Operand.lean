import LLVM2Lean.IR.Sem.Harness

/-!
# Tests for `LLVM2Lean.IR.Sem.Operand`
-/

namespace LLVM2Lean.Tests.IR.Sem.Operand
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

-- Locals are read by level; out of scope is ill-formed.
#guard value? ((Opd.loc 1).eval #[.int 8 (.val 1), .int 8 (.val 2)]) == some (.int 8 (.val 2))
#guard (match res ((Opd.loc 2).eval #[.int 8 (.val 1)]) with
  | some (.error (.illFormed _)) => true | _ => false)
-- `undef` is poison; `zeroinitializer` of a struct.
#guard value? (Const.undef (.int 32)).eval == some (.int 32 .poison)
#guard value? (Const.zero (.struct false [.int 8, .ptr])).eval ==
  some (.agg [.int 8 (.val 0), .ptr (.val Ptr.null)])
/-- A value with its pointer's `inttoptr` stamp dropped (`PPtr.noprov`'s `st`): the tests below
check the address. -/
private def noStamp : Val → Val
  | .ptr (.noprov a r s _) => .ptr (.noprov a r s)
  | v => v

-- Constant expressions: `add nsw i8 127, 1` is poison; `udiv i8 1, 0` is UB.
#guard value? (Const.bin .add { nsw := true } 8 (.int 8 127) (.int 8 1)).eval == some (.int 8 .poison)
#guard isUB (Const.bin .udiv {} 8 (.int 8 1) (.int 8 0)).eval
-- `inttoptr i64 16` has no provenance; `ptrtoint` gives the address back.
#guard (value? (Const.cast .inttoptr {} (.int 64) .ptr (.int 64 16)).eval).map noStamp ==
  some (.ptr (.noprov 16))
#guard value? (Const.cast .ptrtoint {} .ptr (.int 64)
  (.cast .inttoptr {} (.int 64) .ptr (.int 64 16))).eval == some (.int 64 (.val 16))
-- The null block is at address 0: `ptrtoint (gep i32, null, 3)` is 12 (Clang's `sizeof` idiom).
#guard value? (Const.cast .ptrtoint {} .ptr (.int 64) (.gep {} (.int 32) .null [.int 64 3])).eval ==
  some (.int 64 (.val 12))
-- `ptrtoint` of a global is its address (docs: conversion and other operations, "Pointers and
-- integers"): here the oracle placed it at 16.
def stG : St :=
  match st0.mem.allocGlobal 4 4 false 16 with
  | .ok (g, m) => { mem := m, addrs := { globals := #[g] } }
  | .error _ => st0
#guard value? (Const.cast .ptrtoint {} .ptr (.int 64) (.global 0)).eval Orc.zero stG ==
  some (.int 64 (.val 16))
#guard value? (Const.cast .ptrtoint {} .ptr (.int 64)
  (.gep {} (.int 8) (.global 0) [.int 64 3])).eval Orc.zero stG == some (.int 64 (.val 19))
-- `bitcast <2 x i8> <poison, 2> to <2 x i8>`-shaped reinterpretations keep per-lane poison:
-- `<4 x i8> <1, poison, 3, 4>` to `<2 x i16>` is `<poison, 0x0403>`.
#guard value? (Const.cast .bitcast {} (.vec 4 (.int 8)) (.vec 2 (.int 16))
  (.vec (.int 8) [.int 8 1, .poison (.int 8), .int 8 3, .int 8 4])).eval ==
  some (.vec [.int 16 .poison, .int 16 (.val 0x0403)])
-- `bitcast <2 x i8> <1, 2> to i16` is `0x0201` (little endian).
#guard value? (Const.cast .bitcast {} (.vec 2 (.int 8)) (.int 16) (.vec (.int 8) [.int 8 1, .int 8 2])).eval
  == some (.int 16 (.val 0x0201))
#guard value? (Const.cast .bitcast {} (.int 16) (.vec 2 (.int 8)) (.int 16 0x0201)).eval
  == some (.vec [.int 8 (.val 1), .int 8 (.val 2)])
-- Constant `gep i32, ptr null, i64 3` without flags: offset 12, block kept.
#guard value? (Const.gep {} (.int 32) .null [.int 64 3]).eval == some (.ptr (.val ⟨0, 12, []⟩))
-- `gep inbounds` off the null block (size 0) is poison.
#guard value? (Const.gep { inbounds := true } (.int 32) .null [.int 64 3]).eval == some (.ptr .poison)
-- A global's address comes from `Addrs`.
#guard value? (Const.global 0).eval { int := fun _ => 0, env := fun _ => 0 }
  { st0 with addrs := { globals := #[⟨5, 0, []⟩] } } == some (.ptr (.val ⟨5, 0, []⟩))

end LLVM2Lean.Tests.IR.Sem.Operand
