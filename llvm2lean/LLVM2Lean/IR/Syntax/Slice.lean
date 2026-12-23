import LLVM2Lean.IR.Syntax.Ast

/-!
# The static slice of an `inttoptr`

(provenance through integers; docs: readings of LangRef, "The pointers an inttoptr result is based
on")

LangRef bases a pointer made by `inttoptr` on "all pointer values that contribute (directly or
indirectly) to the computation of the pointer's value" (`LangRef c46feed:3869-3871`). The reading
the semantics records (docs: readings of LangRef, "The pointers an inttoptr result is based on")
counts as contributors the operands of executed integer arithmetic, bitwise, shift, conversion and
`freeze` instructions, and the chosen operand of a `select` or `phi`; not a `select`'s condition or
a control dependence, not a `getelementptr` index, not `ptrtoaddr` (which does not capture the
provenance, `:13541-13545`), not a pointer's bytes read as an integer (their provenance is stripped,
`:13698`).

Stage 1 reads an under-approximation of it off the code, with no change to the integer values: the
backward slice of the `inttoptr`'s operand through scalar integer `bin` instructions, `trunc`,
`zext`, `sext`, an integer `bitcast` and `freeze`, within the block's dominator scope. It stops at
anything else: a `phi` (a block parameter), `select`, `load`, `call`, `icmp`, `extractvalue`,
`extractelement`, an intrinsic, a function parameter. Its leaves that are `ptrtoint`s give their
pointer operands (`I2PSlice.ctr`); `whole` says every leaf is one of those or an integer constant,
so that the slice is every contribution there is. The environment is dominator-scoped and a jump
truncates it (docs: reading a module, "Dominator-scoped environments"), so at the `inttoptr` every
operand of the slice still holds the value the slice's instructions used: the pointers read there
are those the `ptrtoint`s converted.

Constant expressions (`inttoptr (add (ptrtoint @g), 8)`) give theirs from the constant tree
(`Const.i2pSlice`). The semantics reads the slice at the cast (`provRes`, `IR/Sem/Operand.lean`).
-/

namespace LLVM2Lean.IR

/-- **What the slice of an `inttoptr` finds**: the pointer operands of its `ptrtoint`s (`ctr`), and
whether its leaves are all those `ptrtoint`s or integer constants (`whole`). -/
structure I2PSlice where
  ctr : List Opd := []
  whole : Bool := true
  deriving Repr, Inhabited

/-- Two slices together. -/
def I2PSlice.join (a b : I2PSlice) : I2PSlice := ⟨a.ctr ++ b.ctr, a.whole && b.whole⟩

/-- A slice that stopped: nothing found, not whole. -/
def I2PSlice.stop : I2PSlice := ⟨[], false⟩

/-- **The slice of a constant integer expression**: through `bin`, the integer conversions and an
integer `bitcast`, to the `ptrtoint`s, whose pointer operands it gives; an integer is a leaf that
contributes nothing; anything else stops it. -/
def Const.i2pSlice : Const → I2PSlice
  | .int .. => {}
  | .bin _ _ _ a b => a.i2pSlice.join b.i2pSlice
  | .cast .ptrtoint _ (.ptr _) (.int _) c => ⟨[.const c], true⟩
  | .cast .trunc _ (.int _) (.int _) c | .cast .zext _ (.int _) (.int _) c
  | .cast .sext _ (.int _) (.int _) c | .cast .bitcast _ (.int _) (.int _) c => c.i2pSlice
  | _ => .stop

/-- **The slice of a constant conversion `op` of `c`**: an `inttoptr`'s (`Const.i2pSlice`), nothing
for any other conversion (`Const.eval` reads it, `provRes`). Every operation is listed, so each
equation is unconditional; reducible, as `i2pSliceCast`. -/
@[reducible] def Const.i2pSliceCast (c : Const) : CastOp → I2PSlice
  | .inttoptr => c.i2pSlice
  | .trunc | .zext | .sext | .ptrtoint | .ptrtoaddr | .bitcast | .addrspacecast => {}

/-- **The instruction that defines level `lvl` in the scope of block `l`** of `fn`: a level below the
block's `inherit` is its immediate dominator's (docs: reading a module, "Dominator-scoped
environments"), one among its parameters is a `phi` or a landing-pad payload (`none`), one after
them is the result of its instruction at that position. `fuel` bounds the walk up the dominator
tree. -/
def Func.defAt (fn : Func) : (fuel : Nat) → (l : Label) → (lvl : Nat) → Option Inst
  | 0, _, _ => none
  | fuel + 1, l, lvl =>
    match fn.blocks[l]? with
    | none => none
    | some b =>
      if lvl < b.inherit then
        match b.idom with
        | some d => fn.defAt fuel d lvl
        | none => none
      else if lvl < b.inherit + b.params.length then none
      else b.insts[lvl - (b.inherit + b.params.length)]?

/-- **The slice of the operands `os`** in the scope of block `l` of `fn` (module docstring), with
`fuel` bounding its steps; a slice out of fuel is not whole. -/
def Func.i2pSliceOf (fn : Func) (l : Label) : (fuel : Nat) → List Opd → I2PSlice
  | _, [] => {}
  | 0, _ :: _ => .stop
  | fuel + 1, .const c :: os => c.i2pSlice.join (fn.i2pSliceOf l fuel os)
  | fuel + 1, .loc v :: os =>
    match fn.defAt fn.blocks.size l v with
    | some (.bin _ _ _ a b none) => fn.i2pSliceOf l fuel (a :: b :: os)
    | some (.cast .ptrtoint _ (.ptr _) (.int _) p) =>
      I2PSlice.join ⟨[p], true⟩ (fn.i2pSliceOf l fuel os)
    | some (.cast .trunc _ (.int _) (.int _) a) | some (.cast .zext _ (.int _) (.int _) a)
    | some (.cast .sext _ (.int _) (.int _) a) | some (.cast .bitcast _ (.int _) (.int _) a)
    | some (.freeze (.int _) a) => fn.i2pSliceOf l fuel (a :: os)
    | _ => I2PSlice.stop.join (fn.i2pSliceOf l fuel os)

/-- The steps a slice may take: enough for the integer arithmetic of any address computation the
corpus holds; a longer one is not whole and may miss contributors. -/
def i2pFuel : Nat := 64

/-- **The slice of a conversion `op` of operand `a`** at block `l` of `fn`: an `inttoptr`'s
(`Func.i2pSliceOf`); nothing for any other conversion. Every operation is listed, so each equation
is unconditional (`vcgen` unfolds it on a literal instruction). -/
@[reducible] def i2pSliceCast (fn : Func) (l : Label) (a : Opd) : CastOp → I2PSlice
  | .inttoptr => fn.i2pSliceOf l i2pFuel [a]
  | .trunc | .zext | .sext | .ptrtoint | .ptrtoaddr | .bitcast | .addrspacecast => {}

/-- **The slice of instruction `i` at block `l` of `fn`** (`Inst.exec`'s `sl`): a conversion's
(`i2pSliceCast`), nothing for every other instruction, which then runs as before. Every constructor
is listed, so each equation is unconditional. Reducible, as `i2pSliceCast`: a walk that meets a
conversion other than `inttoptr` finds its slice `{}`, as its specifications state it. -/
@[reducible] def Inst.i2pSlice (fn : Func) (l : Label) : Inst → I2PSlice
  | .cast op _ _ _ a => i2pSliceCast fn l a op
  | .bin .. | .icmp .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select .. | .freeze ..
  | .extractValue .. | .insertValue .. | .extractElement .. | .insertElement .. | .shuffleVector ..
  | .bitextract .. | .bitinsert .. | .alloca .. | .load .. | .store .. | .cmpxchg .. | .atomicrmw ..
  | .fence .. | .gep .. | .call .. => {}

end LLVM2Lean.IR
