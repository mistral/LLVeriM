import Std.Data.HashMap
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.Frontend.Elab.Types
import LLVM2Lean.Frontend.Elab.Float
import LLVM2Lean.Frontend.Elab.Intrinsics

/-!
# Elaboration of constants

(LangRef "Constants", "Constant Expressions"; docs: reading a module, "Constants folded as LLParser
folds them"; reading a module, "Floating-point literals")

A raw constant is elaborated against the type the surrounding syntax gives it (LLVM writes a
literal's type before it, `i32 7`, or derives it from the instruction). The result is an
`IR.Const` whose `Const.ty` is that type:

* integer literals of any width, `true`/`false`: `Const.int`, truncated to the width as
  `LLParser` does (`APSInt::extOrTrunc`);
* floating-point literals: their bits (docs: reading a module, "Floating-point literals"), as
  `bitcast (iN bits to fpTy)`, the only constant of an FP type the syntax has; the bits are those
  `LLParser` computes (`FpLit.bits`);
* `null`, `zeroinitializer`, `undef`, `poison`; `c"…"` as `[N x i8]`; struct, array and vector
  literals; `splat (t c)` as the vector of `n` copies;
* `@g`: a global variable, a defined function or a declaration, by index (`Const.global`,
  `Const.func`, `Const.extern`); `blockaddress(@f, %l)` by the label the CFG ordering gives `%l`;
* the constant expressions of LLVM 23: casts, `addrspacecast` between two spaces of the target
  included (`elabCastOp`; the semantics evaluates a constant cast as the instruction, `castVal`,
  so `addrspacecast` is `Mem.castAS` there too), `add`/`sub`/`xor` with flags, `getelementptr`
  with flags, each folded as `LLParser` folds it (`foldCast`, `foldBin`, `foldGep`: LLVM builds
  the module from the folded constants, so a fold can drop flags or turn a poison operand into a
  defined value).

`getelementptr … inrange(S, E)` keeps its range in `IR.ConstGepFlags.inrange`; the semantics
checks it with a "based on" root (`IR.Root.inr`).

Rejected, never dropped: FP casts (LLVM 23 has no such constant expression), vector binary
expressions and vector `getelementptr`, constant `extractelement`/`insertelement`/`shufflevector`,
`dso_local_equivalent`, `no_cfi`, inline assembly, `none` (a token) and metadata operands.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean FVM

/-- What a global name denotes. -/
inductive Sym where
  | global (g : IR.GlobalId)
  | func (f : IR.FnId)
  | decl (d : IR.DeclId)
  | intrinsic (i : IR.Intrinsic)
  /-- An intrinsic without behaviour whose calls are dropped (`llvm.dbg.*`, `llvm.donothing`). -/
  | noop
  /-- An `llvm.*` name outside the fragment: an error when used. -/
  | unsupported (msg : String)
  deriving Inhabited

/-- The module-level context of elaboration: named types, global symbols, and the block
numbering of every defined function (for `blockaddress`). -/
structure ModCtx where
  types : TypeDefs := {}
  syms : Std.HashMap Raw.Name Sym := {}
  labels : Std.HashMap Raw.Name (Std.HashMap Raw.Name IR.Label) := {}
  /-- The calling convention of functions that do not use the C one. -/
  ccs : Std.HashMap Raw.Name IR.CallConv := {}
  /-- The function types of the definitions and of the declarations, by index. -/
  fnTys : Array IR.FnTy := #[]
  declTys : Array IR.FnTy := #[]
  /-- The function type of each intrinsic the module declares, or the error elaborating it: a
  call of the intrinsic is checked against it (`checkIntrinsicCall`). -/
  intrinsicDecls : Std.HashMap Raw.Name (Except String IR.FnTy) := {}
  opts : Options := {}

def ModCtx.ty (c : ModCtx) (t : Raw.Ty) : M IR.Ty := elabTy c.types t

/-- The module is elaborated with its GPU constructs (`IR/Syntax/Gpu.lean`): its target is
`nvptx64`, which only the GPU mode admits (`Options.gpu`, `targetOf`). -/
def ModCtx.gpu (c : ModCtx) : Bool := c.types.target == .nvptx

/-- Intrinsics without behaviour whose calls are dropped. LLVM 23 writes debug information as
`#dbg_*` records, but older or hand-written IR may still call these. -/
def noopIntrinsics : List String :=
  ["llvm.dbg.declare", "llvm.dbg.value", "llvm.dbg.assign", "llvm.dbg.label", "llvm.donothing"]

/-- What an `llvm.*` name denotes (`none` for any other name): a no-op, an intrinsic of the
fragment (with the GPU intrinsics under `gpu`, `intrinsicOf?`), or an unsupported name. -/
def intrinsicSym? (name : String) (gpu : Bool := false) : Option Sym :=
  if noopIntrinsics.contains name then some .noop else
  -- `llvm.prefetch` and `llvm.prefetch.p<N>`: "Prefetches have no effect on the behavior of the
  -- program" (`LangRef c46feed`, "`llvm.prefetch`"); the call's operands are checked where it is
  -- dropped (`Elab.checkPrefetchArgs`).
  if name == "llvm.prefetch" || (name.startsWith "llvm.prefetch.p" &&
      ((name.drop 15).toString.all Char.isDigit) && name.length > 15) then some .noop else
  match intrinsicOf? name gpu with
  | .ok (some i) => some (.intrinsic i)
  | .error e => some (.unsupported e)
  | .ok none => none

/-- **An undeclared intrinsic name that LLVM rejects**: a base name of `intrinsicBases` that is not
overloaded, followed by a suffix (`@llvm.trap.i32`). LLVM's `Intrinsic::lookupIntrinsicID` takes the
longest base name the name starts with and, for an intrinsic that is not overloaded, requires the
name to be the base itself; no name of LLVM 23.1.6's table extends one of these bases. So LLVM's
parser, which declares an undeclared intrinsic it knows, finds none, and rejects the call
("unknown intrinsic", `LLParser::validateEndOfModule`), in unreachable code too. Declared, the name
is an unknown `llvm.*` function, valid IR, which `intrinsicSym?` makes `unsupported`. -/
def unknownSuffixIntrinsic? (name : String) (gpu : Bool := false) : Option String :=
  if gpu && name.startsWith "llvm.nvvm." then none else
  match intrinsicBase? name with
  | some (base, i) =>
    if !i.overloaded && name != base then
      some s!"undeclared intrinsic @{name}: {base} is not overloaded, so LLVM reads no suffix \
        after it (LLVM: unknown intrinsic '{name}')"
    else none
  | none => none

/-- **An undeclared `llvm.*` name the front end cannot classify**: not one of the fragment's
intrinsics or no-ops, nor a suffix `unknownSuffixIntrinsic?` rejects, nor an overloaded base of
the fragment on types it does not support (a pointer of another address space, which LLVM's table
has). LLVM's parser declares an undeclared intrinsic only if its table has the name and rejects any
other ("unknown intrinsic"); whether the table has this one, the front end cannot tell. In reachable
code the call is refused anyway; in unreachable code, which skips unsupported constructs
(`orSkip`), the module is refused instead (`checkDeadBlocks`). -/
def undeclaredUnknown (name : String) (gpu : Bool := false) : Bool :=
  match intrinsicSym? name gpu with
  | some (.unsupported _) =>
    (unknownSuffixIntrinsic? name gpu).isNone &&
    match intrinsicBase? name with
    | some (base, _) => !((name.drop (base.length + 1)).toString.splitOn ".").all isTypeMangling
    | none => true
  | _ => false

/-- What a global name denotes. An `llvm.*` name with no `declare` is an intrinsic all the same:
`LLParser` declares an undeclared intrinsic implicitly, at the function type of each call
(`LLParser::validateEndOfModule`, `LLParser.cpp:358-380`: `Intrinsic::lookupIntrinsicID`, then
`Intrinsic::getOrInsertDeclaration`), and the syntax needs no declaration for an intrinsic callee
(the call's function type is checked by `Intrinsic.sigOk`). -/
def ModCtx.sym (c : ModCtx) (n : Raw.Name) : M Sym :=
  match c.syms.get? n with
  | some s => pure s
  | none => match n with
    | .named s => match unknownSuffixIntrinsic? s c.gpu, intrinsicSym? s c.gpu with
      | some e, _ => throw e
      | none, some sym => pure sym
      | none, none => throw s!"undefined global {showName "@" n}"
    | .num _ => throw s!"undefined global {showName "@" n}"

/-- The address of a global symbol at type `ptr addrspace(a)`: a global variable is in its own
space (`LLParser` types the reference so; `Const.wf` checks it against `IR.Global.space`);
functions and declarations are code, in space 0. The address of an `llvm.*` function is invalid
IR, declared or not, known or not, in unreachable code too: LLVM's verifier rejects any use of an
intrinsic (`Function::isIntrinsic`, a name starting with `llvm.`) other than a call's callee
("Invalid user of intrinsic instruction!", `Verifier::visitFunction`), and its parser any such
use of an undeclared one ("intrinsic can only be used as callee", `LLParser::validateEndOfModule`,
`llvmorg-23.1.6`). -/
def ModCtx.addr (c : ModCtx) (n : Raw.Name) (a : IR.AddrSpace := 0) : M IR.Const := do
  if let .named s := n then
    -- Global variables keep their own rules (`@llvm.used` and `@llvm.compiler.used`: linker-only).
    if s.startsWith "llvm." && !(c.syms.get? n matches some (.global _)) &&
        !["llvm.used", "llvm.compiler.used"].contains s then
      throw s!"the address of intrinsic {showName "@" n} cannot be taken (LLVM: Invalid user of \
        intrinsic instruction!)"
  if let some cc := c.ccs.get? n then
    throw s!"unsupported address of {showName "@" n}, which has calling convention cc {cc}: \
      the front end takes the address of C-convention functions only"
  let code : M Unit := do
    if a != 0 then
      throw s!"unsupported address of {showName "@" n} in address space {a}: code is in space 0"
  match ← c.sym n with
  | .global g => pure (.global g a)
  | .func f => do code; pure (.func f)
  | .decl d => do code; pure (.extern d)
  | .intrinsic _ | .noop =>
    throw s!"the address of intrinsic {showName "@" n} cannot be taken"
  | .unsupported msg => throw msg

/-- An address read (`ptrtoint`, `ptrtoaddr`) or a pointer comparison at type `t`: refused
outside space 0, whose numbering is the only one the layout models (`IR/Target.lean`; the checker
admits space 0 only, `IR.CastOp.scalarOk`, `IR.Ty.isIntOrPtrLike`). -/
def addrSpaceZero (what : String) (t : IR.Ty) : M Unit := do
  if t.ptrSpace != 0 then
    throw s!"unsupported {what} on {showIRTy t}: the addresses of address space {t.ptrSpace} are \
      not modelled (the layout numbers space 0 only)"

/-- The conversions of `IR.CastOp`, `addrspacecast` included (between two spaces of
the target, which the types ensure: `elabTy` admits only them; docs: modules and global values,
"addrspacecast and accesses through a space"). The FP conversions are instructions of their own
(`IR.Inst.fcast`, `elabFCast`): LLVM 23.1.3 has no FP constant expression
(`LangRef c46feed:5718-5783`), so as constants they are rejected. -/
def elabCastOp : Raw.CastOp → M IR.CastOp
  | .trunc => pure .trunc
  | .zext => pure .zext
  | .sext => pure .sext
  | .ptrtoint => pure .ptrtoint
  | .ptrtoaddr => pure .ptrtoaddr
  | .inttoptr => pure .inttoptr
  | .bitcast => pure .bitcast
  | .addrspacecast => pure .addrspacecast
  | .fptrunc => throw "unsupported floating-point conversion fptrunc"
  | .fpext => throw "unsupported floating-point conversion fpext"
  | .fptoui => throw "unsupported floating-point conversion fptoui"
  | .fptosi => throw "unsupported floating-point conversion fptosi"
  | .uitofp => throw "unsupported floating-point conversion uitofp"
  | .sitofp => throw "unsupported floating-point conversion sitofp"

/-- The constant of an FP literal: the bits, reinterpreted. -/
def fpConst (f : IR.FTy) (spelling : String) : M IR.Const := do
  let b ← FpLit.bits f spelling
  return .cast .bitcast {} (.int f.width) (.fp f) (.int f.width (BitVec.ofNat f.width b))

/-- A short description of a raw value, for messages. -/
def valueKind : Raw.Value → String
  | .local n => showName "%" n
  | .global n => showName "@" n
  | .int v => toString v
  | .float s => s
  | .bool b => toString b
  | .null => "null" | .none => "none" | .undef => "undef" | .poison => "poison"
  | .zeroinitializer => "zeroinitializer"
  | .struct .. => "struct constant" | .array _ => "array constant"
  | .vector _ => "vector constant" | .cstring _ => "string constant"
  | .blockAddress .. => "blockaddress" | .dsoLocalEquivalent _ => "dso_local_equivalent"
  | .noCfi _ => "no_cfi" | .inlineAsm .. => "inline assembly"
  | .splat _ => "splat" | .cast .. => "conversion constant expression"
  | .bin .. => "binary constant expression" | .gep .. => "getelementptr constant expression"
  | .extractelement .. => "extractelement constant expression"
  | .insertelement .. => "insertelement constant expression"
  | .shufflevector .. => "shufflevector constant expression"
  | .md _ => "metadata"

/-- The type mismatch message. -/
def badConst {α : Type} (v : Raw.Value) (t : IR.Ty) : M α :=
  throw s!"{valueKind v} is not a constant of type {repr t}"

/-! ## Parse-time folds

`LLParser` builds every constant expression through `ConstantExpr::getCast`, `ConstantExpr::get`
and `ConstantExpr::getGetElementPtr`, which first try `ConstantFoldCastInstruction`,
`ConstantFoldBinaryInstruction` and `ConstantFoldGetElementPtr` (`ConstantFold.cpp` at
`llvmorg-23.1.3`). The module LLVM checks and runs holds the folded constant, which may have lost
the flags or the poison operand of the spelled one; the folds below mirror those functions on the
constants LLVM 23 parses, so that the constant means what LLVM's module holds. -/

/-- `zeroinitializer` of an integer type as the literal `0` (LLVM's `getNullValue` of `iN` is the
`ConstantInt` 0). -/
def normInt : IR.Const → IR.Const
  | .zero (.int w) => .int w 0
  | c => c

/-- A floating-point constant in its elaborated form (`fpConst`): `bitcast (iN bits to fpTy)`. -/
def fpBits? : IR.Const → Option ((w : Nat) × BitVec w)
  | .cast .bitcast _ (.int _) (.fp _) (.int w k) => some ⟨w, k⟩
  | _ => none

/-- The floating-point constant of type `f` with bits `k`, in `fpConst`'s form. -/
def fpOfBits (f : IR.FTy) (k : BitVec f.width) : IR.Const :=
  .cast .bitcast {} (.int f.width) (.fp f) (.int f.width k)

/-- `Constant::isNullValue` of a scalar: the literal 0, `null`, `zeroinitializer`, `+0.0`. -/
def isNullValueScalar (c : IR.Const) : Bool :=
  match c with
  | .int _ k => k.toNat == 0
  | .null _ | .zero _ => true
  | _ => match fpBits? c with
    | some ⟨_, k⟩ => k.toNat == 0
    | none => false

/-- `Constant::isNullValue`: a scalar one, or a vector whose lanes all are, which `LLParser` makes a
`ConstantAggregateZero` (`ConstantVector::get`). -/
def isNullValue : IR.Const → Bool
  | .vec _ lanes => !lanes.isEmpty && lanes.all isNullValueScalar
  | c => isNullValueScalar c

/-- `Constant::isAllOnesValue` of a scalar: an integer or floating-point constant of all-ones bits. -/
def isAllOnesScalar (c : IR.Const) : Bool :=
  match c with
  | .int w k => k.toNat == 2 ^ w - 1
  | _ => match fpBits? c with
    | some ⟨w, k⟩ => k.toNat == 2 ^ w - 1
    | none => false

/-- `Constant::isAllOnesValue`: a scalar one, or a vector of all-ones lanes. -/
def isAllOnesValue : IR.Const → Bool
  | .vec _ lanes => !lanes.isEmpty && lanes.all isAllOnesScalar
  | c => isAllOnesScalar c

/-- `Constant::getNullValue t`, in the forms elaboration gives literals. -/
def nullOf : IR.Ty → IR.Const
  | .int w => .int w 0
  | .ptr a => .null a
  | .fp f => fpOfBits f 0
  | t => .zero t

/-- `Constant::getAllOnesValue t` of an integer, floating-point or vector type (`none` otherwise). -/
def allOnesOf? : IR.Ty → Option IR.Const
  | .int w => some (.int w (BitVec.allOnes w))
  | .fp f => some (fpOfBits f (BitVec.allOnes f.width))
  | .vec n (.int w) => some (.vec (.int w) (List.replicate n (.int w (BitVec.allOnes w))))
  | .vec n (.fp f) => some (.vec (.fp f) (List.replicate n (fpOfBits f (BitVec.allOnes f.width))))
  | _ => none

/-- The scalar part of `ConstantFoldCastInstruction` (`ConstantFold.cpp:163-319`), after its
`poison`, `undef` and null rules: `trunc` (and `zext`/`sext`, which LLVM 23 does not parse) of a
literal gives the literal; `bitcast` is `FoldBitCast` (`:63-153`): the same type gives the operand,
all-ones bits give the all-ones value, a floating-point constant gives its bits as an integer or as
another floating-point type of the same width. `ptrtoint`, `ptrtoaddr`, `inttoptr` do not fold;
neither does `bitcast` of an integer literal to a floating-point type, which is already
`fpConst`'s form. -/
def foldCastScalar (op : IR.CastOp) (fl : IR.CastFlags) (src dst : IR.Ty) (c : IR.Const) :
    IR.Const :=
  let keep := IR.Const.cast op fl src dst c
  match op, c, dst with
  | .trunc, .int _ k, .int b | .zext, .int _ k, .int b => .int b (BitVec.ofNat b k.toNat)
  | .sext, .int _ k, .int b => .int b (BitVec.ofInt b k.toInt)
  | .bitcast, _, _ =>
    if src == dst then c
    else if isAllOnesValue c then (allOnesOf? dst).getD keep
    else match fpBits? c, src, dst with
      | some ⟨w, k⟩, .fp _, .int w' => if w' == w then .int w' (BitVec.ofNat w' k.toNat) else keep
      | some ⟨_, k⟩, .fp _, .fp g => fpOfBits g (BitVec.ofNat g.width k.toNat)
      | _, _, _ => keep
  | _, _, _ => keep

/-- The scalar bit width of an integer type or of a vector of integers (`getScalarSizeInBits`). -/
def scalarIntBits? : IR.Ty → Option Nat
  | .int w | .vec _ (.int w) => some w
  | _ => none

/-- `CastInst::isEliminableCastPair` without a data layout (`Instructions.cpp:2882-3095` at
`llvmorg-23.1.3`; `foldConstantCastPair` passes none, `ConstantFold.cpp:40-61`), on the conversions
our constants have: the single conversion from `src` that `second` of (`first` from `src` to `mid`)
to `dst` equals, if any. The rows and columns of LLVM's table, restricted to them: `trunc`/`trunc`
and `ptrtoint`/`trunc` give the first; `bitcast`/`ptrtoint` the second; a `bitcast` second to an
integer keeps a non-`bitcast` first; a `bitcast` first from an integer gives the second;
`zext`/`sext` then `trunc` compare the sizes. `inttoptr`/`ptrtoint` and `ptrtoint`/`inttoptr` need
the data layout, so they never fold here. A byte value converted to another type and back to a byte
type does not merge: the conversion out of the byte type strips its pointers' provenance and makes
it poison wholesale for a poison bit (`LangRef c46feed:13675-13698`), which the merged `bitcast`
would not; LLVM 23.1.5 merges `bitcast (i64 bitcast (b64 bitcast (ptr @g to b64) to i64) to b64)`
into `bitcast (ptr @g to b64)`. -/
def castPair? (first second : IR.CastOp) (src mid dst : IR.Ty) : Option IR.CastOp :=
  if (src matches .byte _) && (dst matches .byte _) && !(mid matches .byte _) then none else
  let bothBitcast := first == .bitcast && second == .bitcast
  if !bothBitcast && ((first == .bitcast && src.isVec != mid.isVec) ||
      (second == .bitcast && mid.isVec != dst.isVec)) then none else
  -- `case 3`: a no-op `bitcast` second keeps the first when the destination is a scalar integer.
  let case3 : Option IR.CastOp := if !src.isVec && dst matches .int _ then some first else none
  -- `case 5`: a no-op `bitcast` first gives the second when the source is a scalar integer.
  let case5 : Option IR.CastOp := if src matches .int _ then some second else none
  match first, second with
  | .trunc, .trunc | .zext, .zext | .sext, .sext | .ptrtoint, .trunc => some first
  | .bitcast, .bitcast | .inttoptr, .bitcast => some first
  | .zext, .inttoptr => some second
  | .zext, .sext => some .zext
  | .zext, .trunc | .sext, .trunc =>
    match scalarIntBits? src, scalarIntBits? dst with
    | some a, some b =>
      if src == dst then some .bitcast else if a < b then some first else if b < a then some second
      else none
    | _, _ => none
  | .trunc, .bitcast | .zext, .bitcast | .sext, .bitcast | .ptrtoint, .bitcast
  | .ptrtoaddr, .bitcast => case3
  | .bitcast, .trunc | .bitcast, .zext | .bitcast, .sext | .bitcast, .inttoptr => case5
  | .bitcast, .ptrtoint | .bitcast, .ptrtoaddr => some second
  | _, _ => none

/-- **LLVM's parse-time fold of a conversion** (`ConstantExpr::getCast` calls
`ConstantFoldCastInstruction` first, `Constants.cpp:2351-2356`; `ConstantFold.cpp:163-319` at
`llvmorg-23.1.3`), on an operand already folded, when the conversion is legal (`CastOp.ok`;
`LLParser` checks `castIsValid` before it folds, `LLParser.cpp:4617-4620`); an illegal one is left
for `Module.wf` to reject:

* `poison` gives `poison`, `undef` gives `undef` (`zext`/`sext`, which LLVM 23 does not parse: 0);
* a null value (`0`, `null`, `zeroinitializer`, `+0.0`) gives the null value of the destination,
  so `inttoptr (i64 0 to ptr)` is `null` and `ptrtoint (ptr null to i64)` is `0`; not through
  `addrspacecast` (`ConstantFold.cpp`: `opc != Instruction::AddrSpaceCast`), since the null value
  of one space need not convert to the null value of another;
* a conversion of a conversion that `castPair?` merges, into a legal conversion (`CastOp.ok`), is
  that one conversion of the inner operand, folded again (`:182-189`):
  `trunc (ptrtoint (ptr @g to i64) to i32)` is `ptrtoint (ptr @g to i32)`; the value is the same,
  the spelling is LLVM's. Through a byte type the merge can be illegal (`bitcast (b64 5 to ptr)`,
  whose byte constant is `bitcast (i64 5 to b64)`, would be `bitcast (i64 5 to ptr)`); the pair is
  then kept, where LLVM 23.1.5 rejects `bitcast (b64 bitcast (ptr @g to b64) to i64)` as an invalid
  `bitcast`;
* a vector converts lane by lane (`:191-218`);
* otherwise `foldCastScalar`.

`fuel` bounds the recursion of the conversion-pair rule. -/
def foldCastAux : Nat → IR.CastOp → IR.CastFlags → IR.Ty → IR.Ty → IR.Const → IR.Const
  | 0, op, fl, src, dst, c => .cast op fl src dst c
  | fuel + 1, op, fl, src, dst, c =>
    let keep := IR.Const.cast op fl src dst c
    if !(op.ok fl src dst && c.ty == src) then keep else
    match c with
    | .poison _ => .poison dst
    | .undef _ => if op == .zext || op == .sext then nullOf dst else .undef dst
    | _ =>
      if isNullValue c && op != .addrspacecast then nullOf dst else
      let pair : Option IR.Const := match c with
        | .cast op1 _ src1 _ x =>
          if (fpBits? c).isSome then none
          else ((castPair? op1 op src1 src dst).filter (·.ok {} src1 dst)).map fun op' =>
            foldCastAux fuel op' {} src1 dst x
        | _ => none
      match pair with
      | some r => r
      | none =>
        match src, dst, c with
        | .vec n se, .vec k de, .vec _ lanes =>
          if n == k then .vec de (lanes.map (foldCastScalar op fl se de))
          else foldCastScalar op fl src dst c
        | _, .vec .., _ =>
          -- `FoldBitCast` (`:76-77`, `:128-129`): a scalar literal cast to a vector is first made
          -- a one-lane vector.
          if op == .bitcast && !src.isVec && !isAllOnesValue c &&
              (c matches .int .. || (fpBits? c).isSome) then
            foldCastAux fuel .bitcast {} (.vec 1 src) dst (.vec src [c])
          else foldCastScalar op fl src dst c
        | _, _, _ => foldCastScalar op fl src dst c

@[inherit_doc foldCastAux]
def foldCast (op : IR.CastOp) (fl : IR.CastFlags) (src dst : IR.Ty) (c : IR.Const) : IR.Const :=
  foldCastAux 64 op fl src dst c

/-- `ConstantFoldBinaryInstruction` on `add`/`sub`/`xor` of `iN` (`foldBin`): `some` constant when
LLVM folds, `none` when it builds the expression. `fuel` bounds the recursion. -/
def foldBinCore (w : Nat) : Nat → IR.IBinOp → IR.Const → IR.Const → Option IR.Const
  | 0, _, _, _ => none
  | fuel + 1, op, a, b =>
    -- `ConstantExpr::get` without flags: the fold, else the expression.
    let get (op : IR.IBinOp) (x y : IR.Const) : IR.Const :=
      (foldBinCore w fuel op x y).getD (.bin op {} w (normInt x) (normInt y))
    let a := normInt a
    let b := normInt b
    let isZero : IR.Const → Bool
      | .int _ k => k.toNat == 0
      | _ => false
    -- `:951-957`: `(X op C1) op C2` is `X op (C1 op C2)` for the associative `add` and `xor`,
    -- unless `C1 op C2` is itself an expression of the same opcode; `:965-971`: on `i1`, `add`
    -- and `sub` are `xor`. Both build without flags.
    let rest : Option IR.Const :=
      let assoc : Option IR.Const := match a with
        | .bin op' _ _ x c1 =>
          if op' == op && op != .sub then
            let t := get op c1 b
            let sameOp : Bool := match t with
              | .bin op'' .. => op'' == op
              | _ => false
            if sameOp then none else some (get op x t)
          else none
        | _ => none
      match assoc with
      | some r => some r
      | none => if w == 1 && op != .xor then some (get .xor a b) else none
    if a.ty != .int w || b.ty != .int w || !(op == .add || op == .sub || op == .xor) then none
    else if op != .sub && isZero a then some b
    else if isZero b then some a
    else if a matches .poison _ || b matches .poison _ then some (.poison (.int w))
    else if a matches .undef _ || b matches .undef _ then
      some (if op == .xor && a matches .undef _ && b matches .undef _ then .int w 0
        else .undef (.int w))
    else match a, b with
      | .int _ x, .int _ y =>
        some (.int w (match op with
          | .add => BitVec.ofNat w (x.toNat + y.toNat)
          | .sub => BitVec.ofNat w (x.toNat + (2 ^ w - y.toNat))
          | _ => BitVec.ofNat w (x.toNat ^^^ y.toNat)))
      -- `:822-827`: a literal on the left of `add`/`xor` swaps, and the swapped expression is
      -- folded again (`ConstantExpr::get(Opcode, C2, C1)`, without flags).
      | .int .., _ => if op == .sub then rest else some (get op b a)
      | _, _ => rest

/-- **LLVM's parse-time fold of a binary constant expression** (`ConstantExpr::get` calls
`ConstantFoldBinaryInstruction` before it builds an expression, `Constants.cpp:2532`,
`ConstantFold.cpp:637-994` at `llvmorg-23.1.3`; LLVM 23 parses only `add`, `sub`, `xor`), on
operands already folded, of type `iN`. The path these three opcodes take, in order:

* the identity `0` gives the other operand (`add`, `xor` on either side, `sub` on the right;
  `:642-653`);
* a `poison` operand gives `poison`; an `undef` operand gives `undef`, except `xor undef, undef`,
  which is `0` (`:656-675`);
* a literal on the left of `add`/`xor` and a non-literal on the right swap, and the swapped
  expression is folded again, **without flags** (`ConstantExpr::get(Opcode, C2, C1)`, `:822-827`);
* two literals give the literal of the wrapped result: **the `nsw`/`nuw` flags are dropped**, so
  `add nsw (i32 2147483647, i32 1)` is `i32 -2147483648`, not poison (`:830-836`);
* reassociation (`:951-957`): `(X op C1) op C2`, for `add` and `xor`, is `X op (C1 op C2)` unless
  `C1 op C2` folds to an expression of the same opcode; both are built **without flags**, so
  `add nsw (add nsw (X, 5), 3)` is `add (X, 8)`;
* on `i1`, an `add` or `sub` that did not fold is `xor (C1, C2)`, **without flags**, folded in turn
  (`:965-971`).

Otherwise LLVM builds the expression with its flags. The other branches of the function are for
opcodes LLVM 23 does not parse or for vectors, whose binary constant expressions we reject. Two
spellings LLVM folds alike elaborate alike (duplicate phi entries, `checkPhis`). The recursion is
bounded (`foldBinCore`'s fuel, far above any constant `LLParser` meets); out of fuel, the
expression is kept with its flags, which can only add poison. Operands of another type are left for
`Module.wf` to reject. -/
def foldBin (op : IR.IBinOp) (fl : IR.IFlags) (w : Nat) (a b : IR.Const) : IR.Const :=
  (foldBinCore w 64 op a b).getD (.bin op fl w (normInt a) (normInt b))

/-- **LLVM's parse-time fold of a constant `getelementptr`** (`ConstantExpr::getGetElementPtr` calls
`ConstantFoldGetElementPtr` first, `ConstantFold.cpp:1349-1380` at `llvmorg-23.1.3`), once the
checks `LLParser` makes before it are met (`LLParser.cpp:4818-4845`: integer indices, a sized source
type, a valid index path, as `Const.wf` checks them); otherwise the expression is left for
`Module.wf` to reject:

* no index gives the base;
* a `poison` base gives `poison`, an `undef` base `undef`;
* without `inrange`, indices that are all zero, `undef` or `poison` (`isa<UndefValue>` holds for
  `PoisonValue`) give the base: `getelementptr inbounds (i32, ptr @g, i64 poison)` is `@g`, its
  flags dropped.

A vector index (which would give a vector of pointers) is not folded: `Const.wf` rejects it. -/
def foldGep (fl : IR.ConstGepFlags) (srcTy : IR.Ty) (base : IR.Const) (idxs : List IR.Const) :
    IR.Const :=
  let keep := IR.Const.gep fl srcTy base idxs
  let checked := srcTy.sized && (base.ty matches .ptr _) &&
    idxs.all (fun i => i.ty matches .int (_ + 1)) &&
    srcTy.gepPathOk ((idxs.drop 1).map IR.Const.fieldIdx?) &&
    fl.inrange.all fun (lo, hi) => lo ≤ hi
  if !checked then keep
  else if idxs.isEmpty then base
  else match base with
    | .poison _ => .poison base.ty
    | .undef _ => .undef base.ty
    | _ =>
      if fl.inrange.isNone && idxs.all (fun i => isNullValue i || i matches .undef _ | .poison _)
      then base else keep

mutual
/-- Elaborate the constant `v` at type `t`. -/
def elabConst (c : ModCtx) (t : IR.Ty) : Raw.Value → M IR.Const
  | .int k => match t with
    | .int w => pure (.int w (BitVec.ofInt w k))
    -- A byte constant is "strictly equivalent" to the integer one (`LangRef c46feed:5207-5209`):
    -- the integer's bits as a byte value.
    | .byte w => pure (.cast .bitcast {} (.int w) (.byte w) (.int w (BitVec.ofInt w k)))
    | _ => badConst (.int k) t
  | .bool b => match t with
    | .int 1 => pure (.int 1 (if b then 1 else 0))
    | _ => badConst (.bool b) t
  | .float s => match t with
    | .fp f => fpConst f s
    | _ => badConst (.float s) t
  | .null => match t with
    | .ptr a => pure (.null a)
    | _ => badConst .null t
  | .undef => pure (.undef t)
  | .poison => pure (.poison t)
  | .zeroinitializer => pure (.zero t)
  | .global n => match t with
    | .ptr a => c.addr n a
    | _ => badConst (.global n) t
  | .blockAddress fn l => match t with
    | .ptr => do
      let .func f ← c.sym fn
        | throw s!"blockaddress of {showName "@" fn}, which is not a defined function"
      let some lbl := (c.labels.get? fn).bind (·.get? l)
        | throw s!"blockaddress of {showName "%" l}, which is not a block of {showName "@" fn}"
      pure (.blockaddr f lbl)
    | _ => badConst (.blockAddress fn l) t
  | .cstring bytes => match t with
    | .arr n (.int 8) =>
      if bytes.size = n then pure (.arr (.int 8) (bytes.toList.map fun b => .int 8 b.toBitVec))
      else throw s!"string constant has {bytes.size} bytes, its type {n}"
    | _ => badConst (.cstring bytes) t
  | .struct p elts => match t with
    | .struct p' fs => do
      if p != p' then throw "struct constant and its type differ in packedness"
      if elts.length != fs.length then
        throw s!"struct constant has {elts.length} fields, its type {fs.length}"
      return .struct p (← elabTConsts c elts)
    | _ => badConst (.struct p elts) t
  | .array elts => match t with
    | .arr n e => do
      if elts.length != n then throw s!"array constant has {elts.length} elements, its type {n}"
      -- `LLParser` reads the spelling `[]` as `poison` (`ValID::t_EmptyArray`,
      -- `LLParser.cpp:6917-6921` at `llvmorg-23.1.3`), a `Value` other than the
      -- `zeroinitializer` of `[0 x T]`: the two differ as duplicate phi entries (`checkPhis`).
      if elts.isEmpty then return .poison t
      return .arr e (← elabTConsts c elts)
    | _ => badConst (.array elts) t
  | .vector elts => match t with
    | .vec n e => do
      if elts.length != n then throw s!"vector constant has {elts.length} lanes, its type {n}"
      return .vec e (← elabTConsts c elts)
    | _ => badConst (.vector elts) t
  | .splat v => match t with
    | .vec n e => do return .vec e (List.replicate n (← elabTConst c v))
    | _ => badConst (.splat v) t
  | .cast op ⟨sty, v⟩ dst => do
    let op ← elabCastOp op
    let src ← c.ty sty
    if op == .ptrtoint || op == .ptrtoaddr then addrSpaceZero "ptrtoint/ptrtoaddr" src
    return foldCast op {} src (← c.ty dst) (← elabConst c src v)
  | .bin op fl a b => match t with
    | .int w => do return foldBin op fl w (← elabTConst c a) (← elabTConst c b)
    | _ => throw s!"unsupported binary constant expression of type {repr t} (vector)"
  | .gep fl inRange srcTy ⟨bty, base⟩ idxs => do
    if let some (lo, hi) := inRange then
      if hi < lo then throw s!"getelementptr inrange({lo}, {hi}): the end precedes the start"
    let bt ← c.ty bty
    unless bt matches .ptr _ do throw "unsupported vector getelementptr constant expression"
    -- `i32 zeroinitializer` is the structure index `i32 0` (`normInt`), which `foldGep` and
    -- `Const.wf` read from an integer literal only (`Const.fieldIdx?`).
    return foldGep { toGepFlags := fl, inrange := inRange } (← c.ty srcTy) (← elabConst c bt base)
      ((← elabTConsts c idxs).map normInt)
  | v@(.local _) => throw s!"{valueKind v} is not a constant"
  | v => throw s!"unsupported constant: {valueKind v}"
/-- Elaborate a typed constant at its written type. -/
def elabTConst (c : ModCtx) : Raw.TValue → M IR.Const
  | ⟨ty, v⟩ => do elabConst c (← c.ty ty) v
def elabTConsts (c : ModCtx) : List Raw.TValue → M (List IR.Const)
  | [] => pure []
  | v :: vs => return (← elabTConst c v) :: (← elabTConsts c vs)
end

end LLVM2Lean.Frontend.Elab
