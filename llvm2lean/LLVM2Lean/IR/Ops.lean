/-!
# Operation vocabularies shared by syntax and values

(docs: reading a module, "The core syntax"; terminators and value operations, "Poison and UB of
integer operations")

Only the names of operations and their flags. Their meaning is in `LLVM2Lean.IR.Value.Int`
(values) and their syntax in `LLVM2Lean.IR.Syntax`; both import this file so that they agree. The
floating-point binary operations and `fcmp`'s predicates are in `LLVM2Lean.IR.Value.Float.Ops`,
with their meaning; the FP conversions and the value flags of FP instructions are here.
-/

namespace LLVM2Lean.IR

/-- Integer binary operations (`LangRef` "Binary Operations" and "Bitwise Binary Operations"). -/
inductive IBinOp where
  | add | sub | mul | udiv | sdiv | urem | srem | shl | lshr | ashr | and | or | xor
  deriving DecidableEq, Repr, Inhabited

/-- Poison-generating flags of integer binary operations. Which flag is legal on which operation
is checked by the well-formedness checker, not by the type. -/
structure IFlags where
  nsw : Bool := false
  nuw : Bool := false
  exact : Bool := false
  disjoint : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `icmp` predicates. -/
inductive ICmpPred where
  | eq | ne | ugt | uge | ult | ule | sgt | sge | slt | sle
  deriving DecidableEq, Repr, Inhabited

/-- Conversion operations of the supported fragment. `addrspacecast` converts a pointer between two
address spaces (docs: modules and global values, "addrspacecast and accesses through a space"). -/
inductive CastOp where
  | trunc | zext | sext | ptrtoint | ptrtoaddr | inttoptr | bitcast | addrspacecast
  deriving DecidableEq, Repr, Inhabited

/-- Poison-generating flags of conversions: `trunc nuw/nsw`, `zext nneg`, `addrspacecast nonnull`
(the source is not its space's null pointer, else poison, `LangRef c46feed:13769-13771`). -/
structure CastFlags where
  /-- `trunc nuw`: a nonzero truncated bit gives poison. -/
  nuw : Bool := false
  /-- `trunc nsw`: a truncated bit unequal to the result's sign gives poison. -/
  nsw : Bool := false
  /-- `zext nneg`: a negative operand gives poison. -/
  nneg : Bool := false
  /-- `addrspacecast nonnull`: a null source gives poison. -/
  nonnull : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Floating-point conversions (LangRef `fptrunc`, `fpext`, `fptoui`, `fptosi`, `uitofp`, `sitofp`,
`LangRef c46feed:13240-13453`). Kept apart from `CastOp`: `fptrunc` and `fpext` are floating-point
math operations, whose NaN results are an internal choice (`LangRef c46feed:4373-4388`). -/
inductive FCastOp where
  | fptrunc | fpext | fptoui | fptosi | uitofp | sitofp
  deriving DecidableEq, Repr, Inhabited

/-- The value flags of a floating-point instruction (LangRef "Fast-Math Flags",
`LangRef c46feed:4469-4482`): `nnan` and `ninf` make the result poison when an operand or the
result is a NaN, resp. an infinity; `nsz` lets the sign of each zero operand flip, and on
`uitofp`/`sitofp` the sign of the zero an input `0` gives (`LangRef c46feed:13432-13433`,
`:13476-13477`). The rewrite flags (`reassoc`, `contract`, `arcp`, `afn`) and `fast` have no
per-instruction set of results, so they are not represented. The front end accepts `contract`
(except on `fptrunc`) and records the contractions it allows on `fadd`, `fsub` and `fmul`
(`Contraction`); it rejects the others, except `arcp` and `afn` on `fcmp`, which have no effect
on its semantics (`LangRef c46feed:13971-13974`) and are dropped. -/
structure FFlags where
  nnan : Bool := false
  ninf : Bool := false
  nsz : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Flags of `getelementptr`. -/
structure GepFlags where
  inbounds : Bool := false
  nusw : Bool := false
  nuw : Bool := false
  deriving DecidableEq, Repr, Inhabited

end LLVM2Lean.IR
