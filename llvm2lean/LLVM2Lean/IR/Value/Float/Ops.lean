import LLVM2Lean.IR.Basic

/-!
# Floating-point operation vocabularies shared by syntax and values

(docs: floating point, "Floating-point instructions")

Only names: the FP binary operations, `fcmp`'s predicates, the rounding directions of the
round-to-integral intrinsics, the minimum and maximum intrinsics, the `<math.h>` built-ins, and
which candidate of a NaN result comes first. Their meaning is in
`LLVM2Lean.IR.Value.Float.Basic`; syntax and values both import this file so that they agree.
-/

namespace LLVM2Lean.IR

/-- Floating-point binary operations (LangRef "Binary Operations": `fadd`, `fsub`, `fmul`,
`fdiv`, `frem`: `LangRef c46feed:11211`, `:11293`, `:11376`, `:11494`, `:11620`). -/
inductive FBinOp where
  | fadd | fsub | fmul | fdiv | frem
  deriving DecidableEq, Repr, Inhabited

/-- `fcmp` predicates, in LLVM's encoding order (`false` = 0 … `true` = 15). An `o…` predicate is
false when an operand is a NaN, a `u…` predicate is true then; `ord` and `uno` test for NaNs only;
`false` and `true` ignore the operands. The constructors keep LLVM's spelling, so inside
`namespace FCmpPred` (or under `open FCmpPred`) `true` and `false` name them, not `Bool`'s. -/
inductive FCmpPred where
  | false | oeq | ogt | oge | olt | ole | one | ord
  | uno | ueq | ugt | uge | ult | ule | une | true
  deriving DecidableEq, Repr, Inhabited

/-- Rounding directions of the round-to-integral intrinsics: `llvm.floor` (toward −∞), `llvm.ceil`
(toward +∞), `llvm.trunc` (toward zero), `llvm.round` (to nearest, ties away from zero) and
`llvm.roundeven` (to nearest, ties to even). `llvm.rint` and `llvm.nearbyint` round in the
current rounding mode, which is to nearest, ties to even, in the default environment
(`LangRef c46feed:4340-4343`), so they are `roundeven`. -/
inductive FRound where
  | floor | ceil | trunc | round | roundeven
  deriving DecidableEq, Repr, Inhabited

/-- The minimum and maximum intrinsics (`LangRef c46feed:17970-18270`): `llvm.minnum` and
`llvm.maxnum` ignore a quiet NaN operand, `llvm.minimum` and `llvm.maximum` propagate NaNs,
`llvm.minimumnum` and `llvm.maximumnum` ignore every NaN operand. -/
inductive FMinMax where
  | minnum | maxnum | minimum | maximum | minimumnum | maximumnum
  deriving DecidableEq, Repr, Inhabited

/-- The `<math.h>` functions with built-in semantics (C17 7.12, `IR/Sem/Libc.lean`): those whose
result is exact and that set no `errno`, and `sqrt`, whose domain error sets it. -/
inductive LibmFn where
  /-- `floor`, `ceil`, `trunc`, `round` and `roundeven`: the integral value in the direction `d`
  (C17 7.12.9.2, 7.12.9.1, 7.12.9.8, 7.12.9.6; C23 7.12.9.8). -/
  | toIntegral (d : FRound)
  /-- `rint` and `nearbyint`: the integral value in the current rounding direction (C17 7.12.9.4,
  7.12.9.3). -/
  | rint | nearbyint
  /-- `fabs` (C17 7.12.7.2) and `copysign` (7.12.11.1). -/
  | fabs | copysign
  /-- `sqrt` (C17 7.12.7.5). -/
  | sqrt
  deriving DecidableEq, Repr, Inhabited

/-- The names of the `double` functions; the `float` function's adds `f` (`floorf`). -/
def LibmFn.names : List (String × LibmFn) :=
  [("floor", .toIntegral .floor), ("ceil", .toIntegral .ceil), ("trunc", .toIntegral .trunc),
   ("round", .toIntegral .round), ("roundeven", .toIntegral .roundeven), ("rint", .rint),
   ("nearbyint", .nearbyint), ("fabs", .fabs), ("copysign", .copysign), ("sqrt", .sqrt)]

/-- The function a name designates, with its format: `floor` at `double`, `floorf` at `float`. -/
def LibmFn.ofName? (n : String) : Option (LibmFn × FTy) :=
  LibmFn.names.findSome? fun (b, op) =>
    if n == b then some (op, .double) else if n == b ++ "f" then some (op, .float) else none

/-- The number of arguments. -/
def LibmFn.arity : LibmFn → Nat
  | .copysign => 2
  | _ => 1

/-- Which candidate of a NaN result is the first one, the one the zero oracle picks (LangRef
leaves the NaN of a floating-point math operation non-deterministic, `LangRef c46feed:4373-4388`):
- `preferred`: the positive quiet NaN with an all-zero payload, as Lean core's `packedNaN` and
  WebAssembly's deterministic profile;
- `propagate`: the NaN LLVM's `APFloat` computes, the one LLVM's constant folder returns. llubi
  at `llvmorg-23.1.3` returns neither by rule: by default it picks a random sign and a random
  candidate (`llvm/tools/llubi/lib/Interpreter.cpp:291-328`), and its `--deterministic` mode
  returns the positive preferred NaN (`lib/Context.cpp:1186-1197`).

The candidate set is the same under both; only its order differs. -/
inductive NanDefault where
  | preferred | propagate
  deriving DecidableEq, Repr, Inhabited

end LLVM2Lean.IR
