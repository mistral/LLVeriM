import FVM.Libraries.FrontendKit.Check
import LLVM2Lean.IR.Memory.DataLayout
import LLVM2Lean.IR.Syntax.Env
import LLVM2Lean.IR.Value.Float.Basic

/-!
# The well-formedness checker

(docs: reading a module, "The checker"; reading a module, "The dominator tree as a certificate")

`Module.wf : Module → Except String Unit` is the decidable gate in front of the semantics: a module
it accepts is in scope, arity-correct and well-typed, so the semantics' dynamic checks
(`illFormed` outcomes) never fire on it, under the hypotheses of `Module.run_not_illFormed` (a
defined entry function, arguments of its parameter types, and the environment's `LibcExecOk` and
`EnvActOk`). The static half of that soundness argument is in `IR.Syntax.Sound`; this file is the
checker and the vocabulary it is stated in.

**Scoping (docs: reading a module, "The dominator tree as a certificate").** Blocks must be numbered
so that every block's claimed immediate dominator has a smaller label (`idom l < l`; any reverse
post-order numbering does this). The claimed dominator tree is then acyclic by construction and each
block's typing context is a well-founded function of its label (`Func.endCtx`). The certificate is
checked per edge: the target's `idom` must be an ancestor-or-self of the source in the claimed tree
(`Func.dominates`). Any tree passing these checks is a valid scoping, so the dominator algorithm of
the front end needs no proof (translation validation).

**Types (docs: reading a module, "The checker").** Each instruction declares the type of every
operand (`Inst.opdTys`); `Opd.check` compares it with the operand's type: the context entry of a
local, the claimed type of a well-formed constant. The instruction-specific rules (`Inst.shapeOk`)
relate the declared types to each other and to the flags.

The checker reports the first error with its position (function, block, instruction).
-/

namespace LLVM2Lean.IR
open FVM

/-! ## The checking monad

The checker is written in the front-end toolkit's checking monad (`FrontendKit/Check.lean`):
`Check`, `req`, `fail`, `allOk`, `Check.at`, `Check.ok?` and their `simp` lemmas, re-exported
here under the IR's namespace. -/

export FVM.FrontendKit (Check req fail allOk)

namespace Check
export FVM.FrontendKit.Check («at» ok? ok?_iff pure_eq_ok req_eq_ok fail_ne_ok bind_eq_ok at_eq_ok
  allOk_eq_ok)
end Check

/-! ## Types -/

/-- A positive power of two: legal alignments. -/
def isPow2 (n : Nat) : Bool := 0 < n && n &&& (n - 1) == 0

/-- Scalars: what vectors may contain. -/
def Ty.isScalar : Ty → Bool
  | .int w => 0 < w
  | .ptr _ | .fp _ => true
  | _ => false

mutual
/-- First-class types with a size: what a value, a parameter, a memory cell can have. A byte type
`bN` has one when `N` is a positive multiple of 8, the widths the semantics supports (the front end
refuses the others). -/
def Ty.sized : Ty → Bool
  | .void => false
  | .int w => 0 < w
  | .byte w => 0 < w && w % 8 == 0
  | .fp _ | .ptr _ => true
  | .vec n t => 0 < n && t.isScalar
  | .arr _ t => t.sized
  | .struct _ ts => Ty.allSized ts
def Ty.allSized : List Ty → Bool
  | [] => true
  | t :: ts => t.sized && Ty.allSized ts
end

/-- The scalar of a scalar or of a vector. -/
def Ty.scalarOf : Ty → Ty
  | .vec _ t => t
  | t => t

/-- `iN` or `<n x iN>`. -/
def Ty.isIntLike (t : Ty) : Bool := t.sized && t.scalarOf matches .int _

/-- `iN`, `ptr`, or a vector of them: the operands of `icmp`. A pointer of a space other than 0 is
not one: its address is in that space's numbering, which the layout does not model
(`IR/Target.lean`; the front end refuses it). -/
def Ty.isIntOrPtrLike (t : Ty) : Bool := t.sized && (t.scalarOf matches .int _ | .ptr)

/-- A floating-point type or a vector of them. -/
def Ty.isFpLike (t : Ty) : Bool := t.sized && t.scalarOf matches .fp _

def Ty.isVec : Ty → Bool
  | .vec n t => 0 < n && t.isScalar
  | _ => false

def Ty.isAgg : Ty → Bool
  | .arr .. | .struct .. => true
  | _ => false

/-- The bit width of a type `bitcast` may reinterpret (integers, FP, vectors of them). -/
def Ty.castBits? : Ty → Option Nat
  | .int w => some w
  | .fp f => some f.width
  | .vec n (.int w) => some (n * w)
  | .vec n (.fp f) => some (n * f.width)
  | _ => none

/-- `getelementptr` index walk after the first index (LangRef `getelementptr`): arrays and
vectors take any index, structures a constant field number (`none` = not a constant). A vector's
elements must be byte-addressable, their size a whole number of bytes (LLVM's verifier: "GEP into
vector with non-byte-addressable element type", `typeSizeEqualsStoreSize`, `Verifier.cpp:4446-4455`
at `llvmorg-23.1.3`): an `i1` lane has no address of its own. -/
def Ty.gepPathOk : Ty → List (Option Nat) → Bool
  | _, [] => true
  | .arr _ t, _ :: is => t.gepPathOk is
  | .vec _ t, _ :: is => t.bits == 8 * t.storeSize && t.gepPathOk is
  | .struct _ fs, some k :: is => match fs[k]? with
    | some t => t.gepPathOk is
    | none => false
  | _, _ => false

/-! ## Flags and conversions -/

/-- Which poison flags an integer binop admits (LangRef "Binary Operations"): `nsw`/`nuw` on
`add`/`sub`/`mul`/`shl`, `exact` on `udiv`/`sdiv`/`lshr`/`ashr`, `disjoint` on `or`. -/
def IFlags.legalFor (fl : IFlags) (op : IBinOp) : Bool :=
  let wraps := op matches .add | .sub | .mul | .shl
  let exacts := op matches .udiv | .sdiv | .lshr | .ashr
  (wraps || !fl.nsw && !fl.nuw) && (exacts || !fl.exact) && (op == .or || !fl.disjoint)

/-- Scalar `trunc`/`zext`/`sext`/`ptrtoint`/`ptrtoaddr`/`inttoptr`/`addrspacecast`, with their
flags: `nuw`/`nsw` only on `trunc`, `nneg` only on `zext`, `nonnull` only on `addrspacecast`
(LangRef "Conversion Operations").
`ptrtoaddr` yields the address width, `i64` on the supported targets. `ptrtoint` and `ptrtoaddr`
read the address of a pointer of space 0 only: in another space the address is in that space's
numbering, which the layout does not model (`IR/Target.lean`; the front end refuses them).
`inttoptr` makes a pointer without provenance in any space. `addrspacecast`
converts between two different spaces (`LangRef c46feed:13742-13744`). -/
def CastOp.scalarOk (op : CastOp) (fl : CastFlags) : Ty → Ty → Bool
  | .int a, .int b => 0 < a && 0 < b && match op with
    | .trunc => b < a && !fl.nneg && !fl.nonnull
    | .zext => a < b && !fl.nuw && !fl.nsw && !fl.nonnull
    | .sext => a < b && fl == {}
    | _ => false
  | .ptr 0, .int b => 0 < b && fl == {} && (op == .ptrtoint || op == .ptrtoaddr && b == 64)
  | .int a, .ptr _ => 0 < a && fl == {} && op == .inttoptr
  | .ptr a, .ptr b => { fl with nonnull := false } == {} && op == .addrspacecast && a != b
  | _, _ => false

/-- `bitcast` to or from a byte type: to a byte type of the same width, to or from a pointer of its
width (`LangRef c46feed:13653-13655`, `:13681-13690`), or to or from a non-pointer type of its
width. -/
def bitcastByteOk : Ty → Ty → Bool
  | .byte a, .byte b => a == b
  | .ptr _, .byte w | .byte w, .ptr _ => w == 64
  | .byte w, d | d, .byte w => d.castBits? == some w
  | _, _ => false

/-- `bitcast`: no flags; to or from a byte type, `bitcastByteOk`; pointers to pointers of the same
space (a change of space is `addrspacecast`, `LangRef c46feed:13751-13752`), otherwise
non-aggregate types of equal bit width. -/
def bitcastOk (fl : CastFlags) (src dst : Ty) : Bool :=
  fl == {} && src.sized && dst.sized && (bitcastByteOk src dst || match src, dst with
  | .ptr a, .ptr b => a == b
  | .vec n (.ptr a), .vec k (.ptr b) => n == k && a == b
  | s, d => match s.castBits?, d.castBits? with
    | some a, some b => a == b
    | _, _ => false)

/-- A legal conversion; the non-`bitcast` ones also apply lane-wise to vectors. -/
def CastOp.ok (op : CastOp) (fl : CastFlags) (src dst : Ty) : Bool :=
  match op, src, dst with
  | .bitcast, s, d => bitcastOk fl s d
  | op, .vec n a, .vec k b => n == k && 0 < n && op.scalarOk fl a b
  | op, a, b => op.scalarOk fl a b

/-! ## Constants -/

/-- The value of an integer literal, as needed for structure indices. -/
def Const.intVal? : Const → Option Nat
  | .int _ k => some k.toNat
  | _ => none

def Opd.intVal? : Opd → Option Nat
  | .const c => c.intVal?
  | .loc _ => none

/-- A structure index as `gepWalk` reads it (signed, `idx64`), when that is its unsigned value: an
index whose sign bit is set is a negative field index, which the walk rejects. The index must be an
`i32` literal (LLVM: "invalid getelementptr indices"; `StructType::indexValid` accepts only 32-bit
integer constants, `LLParser.cpp:9351`, `Verifier.cpp:4420` at `llvmorg-23.1.3`). `Const.intVal?`
stays unsigned for `immarg` (it must accept `i1 true`). -/
def Const.fieldIdx? : Const → Option Nat
  | .int w k => if w = 32 ∧ (k.signExtend 64).toInt = k.toNat then some k.toNat else none
  | _ => none

def Opd.fieldIdx? : Opd → Option Nat
  | .const c => c.fieldIdx?
  | .loc _ => none

mutual
/-- A well-formed constant: its references exist, its parts have the types it claims, its
flags are legal. `blockaddress` of the entry block is illegal (LangRef `blockaddress`). -/
def Const.wf (m : Module) : Const → Bool
  | .int w _ => 0 < w
  | .poison t | .undef t | .zero t => t.sized
  | .null _ => true
  | .global g as => g < m.globals.size && (m.globals[g]?.map (·.space)) == some as
  | .func f => f < m.funcs.size
  | .extern d => d < m.decls.size
  | .blockaddr f l => match m.funcs[f]? with
    | some fn => 0 < l && l < fn.addrCount
    | none => false
  | .vec elt lanes => elt.isScalar && 0 < lanes.length && Const.allOfTy m elt lanes
  | .arr elt elts => elt.sized && Const.allOfTy m elt elts
  | .struct _ fs => Const.allWf m fs
  | .bin op fl w a b =>
    0 < w && fl.legalFor op && Const.wf m a && a.ty == .int w && Const.wf m b && b.ty == .int w
  | .cast op fl src dst c => op.ok fl src dst && Const.wf m c && c.ty == src
  | .gep fl srcTy base idxs =>
    srcTy.sized && Const.wf m base && (base.ty matches .ptr _) && Const.allInt m idxs &&
      srcTy.gepPathOk ((idxs.drop 1).map Const.fieldIdx?) &&
      fl.inrange.all fun (lo, hi) => lo ≤ hi
/-- Every constant is well formed and of type `t`. -/
def Const.allOfTy (m : Module) (t : Ty) : List Const → Bool
  | [] => true
  | c :: cs => Const.wf m c && c.ty == t && Const.allOfTy m t cs
def Const.allWf (m : Module) : List Const → Bool
  | [] => true
  | c :: cs => Const.wf m c && Const.allWf m cs
/-- Every constant is a well-formed integer. -/
def Const.allInt (m : Module) : List Const → Bool
  | [] => true
  | c :: cs => Const.wf m c && c.ty matches .int _ && Const.allInt m cs
end

/-! ## Operands -/

/-- The operand `o` has the declared type `t` in context `Γ`: a local in scope whose context
entry is `t`, or a well-formed constant claiming `t`. Declared types are sized: a `void` slot
can never be read. -/
def Opd.check (m : Module) (Γ : Ctx) (o : Opd) (t : Ty) : Check :=
  match o with
  | .loc lvl => match Γ[lvl]? with
    | some t' => req (t' == t && t.sized) s!"%{lvl} has type {repr t'}, expected {repr t}"
    | none => fail s!"%{lvl} is out of scope (scope has {Γ.size} values)"
  | .const c => req (c.wf m && c.ty == t && t.sized) s!"constant {repr c} is not of type {repr t}"

/-- Check a list of operands against their declared types. -/
def Opd.checkAll (m : Module) (Γ : Ctx) (os : List (Opd × Ty)) : Check :=
  allOk os fun p => Opd.check m Γ p.1 p.2

/-! ## Calls -/

/-- The signatures of the GPU intrinsics (`IntrinsicsNVVM.td` at `llvmorg-23.1.3`): a special
register `() → i32` (`:2290-2372`), the barrier `(i32) → void` (`:1888-1904`), a space test
`(ptr) → i1` on a generic pointer (`:2156-2159`), of one of the spaces it tests
(`isspacepSpaces`). -/
def GpuIntrinsic.sigOk (g : GpuIntrinsic) (s : FnTy) : Bool :=
  match g with
  | .sreg .. => s.params == [] && s.ret == .int 32
  | .barrierSync => s.params == [.int 32] && s.ret == .void
  | .isspacep sp => (isspacepSpaces.any (·.2 == sp)) && s.params == [.ptr] && s.ret == .int 1

/-- The signatures of the supported intrinsics, at the overloaded instance the call names
(LangRef "Intrinsic Functions"). `lifetime.start/end` take only the pointer (LLVM ≥ 22).
`experimental.noalias.scope.decl` takes a metadata operand that the front end drops. -/
def Intrinsic.sigOk (i : Intrinsic) (s : FnTy) : Bool :=
  !s.varargs && match i with
  | .lifetimeStart | .lifetimeEnd => s.params == [.ptr] && s.ret == .void
  | .memcpy | .memcpyInline | .memmove => s.ret == .void && match s.params with
    | [.ptr, .ptr, .int w, .int 1] => 0 < w
    | _ => false
  | .memset => s.ret == .void && match s.params with
    | [.ptr, .int 8, .int w, .int 1] => 0 < w
    | _ => false
  | .assume => s.params == [.int 1] && s.ret == .void
  | .expect => s.ret.isIntLike && s.params == [s.ret, s.ret]
  | .umin | .umax | .smin | .smax | .saddSat | .uaddSat | .ssubSat | .usubSat | .ushlSat
  | .sshlSat =>
    s.ret.isIntLike && s.params == [s.ret, s.ret]
  | .abs | .ctlz | .cttz => s.ret.isIntLike && s.params == [s.ret, .int 1]
  | .ctpop | .bitreverse => s.ret.isIntLike && s.params == [s.ret]
  | .bswap => s.ret.isIntLike && s.params == [s.ret] && match s.ret.scalarOf with
    | .int w => w % 16 == 0
    | _ => false
  | .fshl | .fshr => s.ret.isIntLike && s.params == [s.ret, s.ret, s.ret]
  | .saddWithOverflow | .uaddWithOverflow | .ssubWithOverflow | .usubWithOverflow
  | .smulWithOverflow | .umulWithOverflow => match s.ret with
    | .struct false [t, o] => t.isIntLike && o == t.boolLike && s.params == [t, t]
    | _ => false
  | .trap | .sideeffect | .noaliasScopeDecl => s.params == [] && s.ret == .void
  | .stacksave => s.params == [] && s.ret == .ptr
  | .stackrestore => s.params == [.ptr] && s.ret == .void
  | .objectsize => s.params == [.ptr, .int 1, .int 1, .int 1] && match s.ret with
    | .int w => 0 < w
    | _ => false
  | .fabs => s.ret.isFpLike && s.params == [s.ret]
  | .copysign => s.ret.isFpLike && s.params == [s.ret, s.ret]
  | .fma | .fmuladd => (s.ret matches .fp _) && s.params == [s.ret, s.ret, s.ret]
  -- Any floating-point format, vectors too (`llvm_anyfloat_ty`); the semantics answers
  -- `unsupported` on vectors and `x86_fp80` (`Intrinsic.exec`).
  | .sqrt | .fround _ => s.ret.isFpLike && s.params == [s.ret]
  -- Two operands of the result's type, a format or a vector of one (`LangRef c46feed:17974-17975`,
  -- `:17994-17995`); the semantics answers `unsupported` on vectors, as for `sqrt`.
  | .fminmax _ => s.ret.isFpLike && s.params == [s.ret, s.ret]
  -- Two operands of one integer type, a result of the same lane count and at least two bits
  -- (`LangRef c46feed:16629-16631`, `:16654-16656`).
  | .ucmp | .scmp => match s.params, s.ret.scalarOf with
    | [a, b], .int rw => a == b && a.isIntLike && s.ret.isIntLike && s.ret.boolLike == a.boolLike &&
      2 ≤ rw
    | _, _ => false
  | .assumeAlign => s.ret == .void && match s.params with
    | [.ptr, .int a, .int o] => 0 < a && 0 < o
    | _ => false
  | .assumeNonnull => s.params == [.ptr] && s.ret == .void
  | .assumeKnown => s.ret == .void && match s.params with
    | [.ptr] => true
    | [.ptr, .int a, .int o] => 0 < a && 0 < o
    | _ => false
  | .ehTypeidFor => s.params == [.ptr] && s.ret == .int 32
  | .vaStart | .vaEnd => s.params == [.ptr] && s.ret == .void
  | .vaCopy => s.params == [.ptr, .ptr] && s.ret == .void
  -- The mask has the pointer's index width (`Verifier.cpp` at `llvmorg-23.1.3`: "second argument
  -- bitwidth must match pointer index type size"); vectors of pointers are not in the fragment.
  | .ptrmask => s.params == [.ptr, .int 64] && s.ret == .ptr
  | .loadRelative => s.ret == .ptr && match s.params with
    | [.ptr, .int w] => 0 < w
    | _ => false
  | .returnAddress => s.params == [.int 32] && s.ret == .ptr
  | .gpu g => g.sigOk s
  -- The number and at most six argument registers (`rdi`, `rsi`, `rdx`, `r10`, `r8`, `r9`), all
  -- `i64`, and the result register (x86-64 Linux's convention).
  | .syscall n _ => decide (n ≤ 6) && s.params == List.replicate (n + 1) (.int 64) &&
    s.ret == .int 64

/-- The `immarg` positions of an intrinsic: these arguments must be literals. -/
def Intrinsic.immArgs : Intrinsic → List Nat
  | .memcpy | .memcpyInline | .memmove | .memset => [3]
  | .abs | .ctlz | .cttz => [1]
  | .objectsize => [1, 2, 3]
  | .returnAddress => [0]
  | _ => []

/-- Value metadata fits the value's type: `!range` on integers, `!nonnull`/`!align` on pointers
(LangRef "`range` Metadata", `load`), `!nofpclass` on a format or a vector of it. The format must
be one whose classes the value layer decides (`FTy.arith`): `x86_fp80`'s placeholder format reads
its explicit integer bit as a fraction bit, so +∞ would count as a NaN (`IR.Val.noFPClass`); the
front end rejects `nofpclass` there. -/
def ValMd.okFor (md : ValMd) (t : Ty) : Bool :=
  (md.range.all fun rs => t.isIntLike && !rs.isEmpty && rs.all fun (lo, hi) => lo != hi) &&
  ((!md.nonnull && md.align.isNone) || t == .ptr) && md.align.all isPow2 &&
  md.nofpclass.all (fun (f, _) => t.scalarOf == .fp f && f.arith)

/-- The attributes LLVM's verifier allows only on some types (`AttributeFuncs::typeIncompatible`,
`Attributes.cpp:2483-2554` at `llvmorg-23.1.3`, checked by `Verifier::verifyParameterAttrs`:
"Attribute '…' applied to incompatible type!"): `noalias`, `nonnull`, `readnone`, `readonly` and
`captures(…)` only on a pointer (and `dereferenceable`, `writable`, `dead_on_*`, `initializes`,
`sret`, `byval`: `ParamAttrs.okFor`); `align` on a pointer or a vector of pointers; `noundef` on
anything but `void`. `writeonly` and `nofree` are not restricted. (`zeroext`, `signext` and `nest`,
which the syntax drops, and `range`'s width are checked by the front end.) -/
def ParamAttrs.typeOk (a : ParamAttrs) (t : Ty) : Bool :=
  (!(a.noalias || a.nonnull || a.readnone || a.readonly || a.captures != .all) || t == .ptr) &&
  (a.align.isNone || t.scalarOf == .ptr) &&
  (!a.noundef || t != .void)

/-- Parameter or return attributes fit the value's type `t`: the type rules (`ParamAttrs.typeOk`),
and the representation invariants of the newer fields: `range` has distinct bounds (the empty set
is `rangeEmpty`, never `range`), `rangeEmpty` excludes `range`, and both are on integers;
`initializes` is on a pointer, non-empty ranges in ascending order without overlap or adjacency
(LangRef `initializes`); `sret`, `byval`, `writable`, `dead_on_unwind` and `dead_on_return` are on
a pointer, `sret`/`byval` at a sized type (their allocation size is the bytes they cover), and not
both (LLVM's verifier: "Attributes 'byval', … and 'sret' are incompatible"); `nofpclass` is on a
format whose classes the value layer decides, or a vector of it (as `ValMd.okFor`). -/
def ParamAttrs.okFor (a : ParamAttrs) (t : Ty) : Bool :=
  ((a.deref == 0 && a.derefOrNull == 0 && a.sret.isNone && a.byval.isNone) || t == .ptr) &&
  a.range.all (fun (lo, hi) => lo != hi && t.isIntLike) &&
  (!a.rangeEmpty || (a.range.isNone && t.isIntLike)) &&
  (a.initializes.isEmpty || t == .ptr) &&
  a.initializes.all (fun (lo, hi) => lo < hi) &&
  (a.initializes.zip (a.initializes.drop 1)).all (fun (p, q) => p.2 < q.1) &&
  a.sret.all (fun s => t == .ptr && s.sized) && a.byval.all (fun s => t == .ptr && s.sized) &&
  (a.sret.isNone || a.byval.isNone) &&
  ((!a.writable && !a.deadOnUnwind && !a.deadOnReturn) || t == .ptr) &&
  a.nofpclass.all (fun (f, _) => t.scalarOf == .fp f && f.arith) &&
  a.typeOk t

/-- A `returned` parameter of type `t` fits the return type `r` (LLVM's verifier, "Incompatible
argument and return types for 'returned' attribute": `Type::canLosslesslyBitCastTo`): the same
type, or two vectors of the same bit width. -/
def returnedTyOk (t r : Ty) : Bool :=
  t == r || (t.isVec && r.isVec && t.castBits?.isSome && t.castBits? == r.castBits?)

/-- A call's callee agrees with the call's function type, and the arguments with its
parameters (their values are checked by `Opd.checkAll` through `Call.opdTys`). -/
def Call.shapeOk (m : Module) (c : Call) : Check := do
  match c.callee with
  | .defined f => match m.funcs[f]? with
    | some fn => do
      req (fn.ty == c.fty) s!"call type differs from the type of @{fn.name}"
      req (fn.cc == c.cc) s!"calling convention of the call differs from @{fn.name}'s"
    | none => fail s!"call to undefined function #{f}"
  | .external d => match m.decls[d]? with
    | some dc => do
      req (dc.ty == c.fty) s!"call type differs from the type of @{dc.name}"
      req (dc.cc == c.cc) s!"calling convention of the call differs from @{dc.name}'s"
    | none => fail s!"call to undeclared function #{d}"
  | .indirect _ => pure ()
  | .intrinsic i => do
    req (i.sigOk c.fty) s!"intrinsic {repr i} called at type {repr c.fty}"
    req (i.immArgs.all fun k => c.args[k]?.all fun a =>
        a.val.intVal?.isSome && a.attrs.range.isNone && !a.attrs.rangeEmpty &&
          a.attrs.nofpclass.isNone)
      s!"intrinsic {repr i}: immediate argument is not a literal"
    req c.cc.isNone "calling convention on an intrinsic call"
  req (c.fty.ret.sized || c.fty.ret == .void) "call returns an unsized type"
  req (if c.fty.varargs then c.fty.params.length ≤ c.args.length
       else c.fty.params.length == c.args.length)
    s!"call has {c.args.length} arguments, the callee takes {c.fty.params.length}"
  req ((c.args.take c.fty.params.length).map (·.ty) == c.fty.params)
    "argument types differ from the callee's parameter types"
  -- `!nofpclass` is only for loads (`Verifier.cpp:5801-5803` at `llvmorg-23.1.3`); the semantics
  -- applies a call's metadata through `ValMd.applyPoison`, which does not read it.
  req (c.md.okFor c.fty.ret && c.md.nofpclass.isNone)
    "metadata on the call result does not fit its type, or is !nofpclass (LLVM: nofpclass is \
      only for loads)"
  req (c.args.all fun a => a.attrs.okFor a.ty) "argument attributes do not fit the argument type"
  req (c.retAttrs.okFor c.fty.ret) "return attributes do not fit the return type"
  req (c.args.all fun a => !a.attrs.returned || returnedTyOk a.ty c.fty.ret)
    "returned argument whose type differs from the return type"

/-! ## Instructions -/

/-- The types an FP conversion converts between (LLVM's verifier, `Verifier::visitFPTruncInst` …
`visitSIToFPInst`): `fptrunc` to a narrower format, `fpext` to a wider one, `fptoui`/`fptosi` from
a format to an `iN`, `uitofp`/`sitofp` from an `iN` to a format; fast-math flags only on
`fptrunc`, `fpext`, `uitofp`, `sitofp` (`LangRef c46feed:4456-4461`), `nneg` only on `uitofp`. -/
def FCastOp.ok (op : FCastOp) (fl : FFlags) (nneg : Bool) (src dst : Ty) : Bool :=
  (!nneg || op == .uitofp) && match op, src, dst with
  | .fptrunc, .fp s, .fp d => d.width < s.width
  | .fpext, .fp s, .fp d => s.width < d.width
  | .fptoui, .fp _, .int w | .fptosi, .fp _, .int w => 0 < w && fl == {}
  | .uitofp, .int w, .fp _ | .sitofp, .int w, .fp _ => 0 < w
  | _, _, _ => false

/-! ### Atomics (docs: memory model and atomic orderings, "Which atomic accesses are modelled") -/

/-- A type an atomic access may have (LLVM's verifier, `Verifier::checkAtomicMemAccessSize` and the
`atomic load`/`store` operand rule; `LangRef c46feed:12386-12389`, `:12526-12528`, `:12778`): a scalar
integer, pointer or floating-point type whose width is a power of two of at least 8 bits. Vector
types, which LangRef allows, are out of the fragment (the front end refuses them). -/
def Ty.atomicOk : Ty → Bool
  | .int w => 8 ≤ w && isPow2 w
  | .ptr => true
  | .fp f => isPow2 f.width
  | _ => false

/-- The orderings an atomic `load` may have: not `release` nor `acq_rel` (`LangRef c46feed:12384-12385`). -/
def AtomicOrd.okLoad : AtomicOrd → Bool
  | .release | .acqRel => false
  | _ => true

/-- The orderings an atomic `store` may have: not `acquire` nor `acq_rel` (`LangRef c46feed:12524-12525`). -/
def AtomicOrd.okStore : AtomicOrd → Bool
  | .acquire | .acqRel => false
  | _ => true

/-- The orderings of a read-modify-write: at least `monotonic` (`atomicrmw`: "This ordering cannot be
specified for read-modify-write operations", `LangRef c46feed:4212-4214`; `cmpxchg`'s success
ordering, `LangRef c46feed:12677-12679`). -/
def AtomicOrd.okRmw : AtomicOrd → Bool
  | .unordered => false
  | _ => true

/-- A `cmpxchg`'s failure ordering: at least `monotonic`, and neither `release` nor `acq_rel`
(`LangRef c46feed:12677-12679`). -/
def AtomicOrd.okFailure : AtomicOrd → Bool
  | .unordered | .release | .acqRel => false
  | _ => true

/-- A `fence`'s ordering: `acquire`, `release`, `acq_rel` or `seq_cst` (`LangRef c46feed:12608-12610`). -/
def AtomicOrd.okFence : AtomicOrd → Bool
  | .unordered | .monotonic => false
  | _ => true

/-- The operand type an `atomicrmw` operation takes (`LangRef c46feed:12779-12781`, scalars only):
`xchg` an integer, floating-point or pointer type; `fadd` and `fsub` a floating-point type; the
others an integer type. -/
def RmwOp.tyOk : RmwOp → Ty → Bool
  | .xchg, t => (t matches .int _ | .fp _ | .ptr)
  | .fadd, t | .fsub, t => (t matches .fp _)
  | _, t => (t matches .int _)

/-- The types `bitextract` and `bitinsert` move a bit range of a byte value to or from: an integer,
floating-point, pointer or byte type (`LangRef c46feed:11959-11961`, `:12006-12008`); no vector. -/
def Ty.bitRangeOk (t : Ty) : Bool := t.sized && (t matches .int _ | .fp _ | .ptr _ | .byte _)

/-- Instruction-specific rules: the declared types fit together, flags are legal, alignments are
powers of two. Operand types are checked separately (`Opd.checkAll` on `Inst.opdTys`). -/
def Inst.shapeOk (m : Module) : Inst → Check
  | .bin op fl w _ _ n => do
    req (0 < w) "i0 is not a type"
    req (n.all (0 < ·)) "a vector has at least one lane"
    req (fl.legalFor op) s!"flags {repr fl} are not allowed on {repr op}"
  | .icmp _ samesign t _ _ => do
    req t.isIntOrPtrLike s!"icmp on {repr t}"
    -- `samesign` has no type restriction: on pointers it compares the signs of the addresses
    -- (`ptrtoaddr`), poison when they differ (`LangRef c46feed:13857-13860`, `:13866-13867`).
    -- Pointer vectors stay out of scope.
    req (!samesign || t.isIntLike || t matches .ptr) "samesign on a pointer-vector comparison"
  | .cast op fl src dst _ => req (op.ok fl src dst) s!"illegal {repr op} {repr fl} from {repr src} to {repr dst}"
  | .fbin .. | .fneg .. | .fcmp .. => pure ()
  | .fcast op fl nneg src dst _ =>
    req (op.ok fl nneg src dst) s!"illegal {repr op} from {repr src} to {repr dst}"
  | .select ct t _ _ _ => req (t.sized && (ct == .int 1 || ct == t.boolLike)) "ill-typed select"
  | .freeze t _ => req t.sized "freeze of an unsized type"
  | .extractValue t _ is =>
    req (t.sized && t.isAgg && !is.isEmpty && (t.path? is).isSome) "ill-formed extractvalue path"
  | .insertValue t _ et _ is =>
    req (t.sized && t.isAgg && !is.isEmpty && t.path? is == some et) "ill-formed insertvalue path"
  | .extractElement t _ iw _ | .insertElement t _ _ iw _ =>
    req (t.isVec && 0 < iw) "vector element access on a non-vector"
  | .shuffleVector t _ _ mask => match t with
    | .vec n e => req (0 < n && e.isScalar && !mask.isEmpty && mask.all (·.all (· < 2 * n)))
        "ill-formed shufflevector mask"
    | _ => fail "shufflevector on a non-vector"
  | .bitextract t bt _ _ =>
    req ((bt matches .byte _) && bt.sized && t.bitRangeOk) "ill-typed bitextract"
  | .bitinsert bt t _ _ _ =>
    req ((bt matches .byte _) && bt.sized && t.bitRangeOk) "ill-typed bitinsert"
  | .alloca t cw _ a _ => req (t.sized && 0 < cw && isPow2 a) "ill-formed alloca"
  | .load t _ a _ md ao _ => do
    req (t.sized && isPow2 a) "ill-formed load"
    req (md.okFor t) "load metadata does not fit the loaded type"
    req (ao.all fun ao => t.atomicOk && ao.ord.okLoad) "ill-formed atomic load"
  | .store t _ _ a _ ao _ => do
    req (t.sized && isPow2 a) "ill-formed store"
    req (ao.all fun ao => t.atomicOk && ao.ord.okStore) "ill-formed atomic store"
  | .cmpxchg t _ _ _ a _ _ s f _ _ =>
    req ((t matches .int _ | .ptr) && t.atomicOk && isPow2 a && s.okRmw && f.okFailure)
      "ill-formed cmpxchg"
  | .atomicrmw op t _ _ a _ ao _ =>
    req (op.tyOk t && t.atomicOk && isPow2 a && ao.ord.okRmw) "ill-formed atomicrmw"
  | .fence ao => req ao.ord.okFence "ill-formed fence"
  | .gep _ srcTy _ idxs _ =>
    req (srcTy.sized && idxs.all (0 < ·.1) &&
      srcTy.gepPathOk ((idxs.drop 1).map (·.2.fieldIdx?)))
      "ill-formed getelementptr indices (LLVM: invalid getelementptr indices)"
  | .call c => do
    Call.shapeOk m c
    req (c.callee matches .intrinsic _ → c.tail != .musttail) "musttail call to an intrinsic"

/-- An instruction is well formed in context `Γ`. -/
def Inst.wf (m : Module) (Γ : Ctx) (i : Inst) : Check := do
  Opd.checkAll m Γ i.opdTys
  i.shapeOk m

/-- Check a block's instructions in order, each in the context extended by the results before
it; `k` is the index of the first one (for error positions). -/
def Inst.wfList (m : Module) : Ctx → Nat → List Inst → Check
  | _, _, [] => pure ()
  | Γ, k, i :: is => do
    (Inst.wf m Γ i).at s!"instruction {k}"
    Inst.wfList m (Γ.push i.resultTy) (k + 1) is

/-! ## The claimed dominator tree and the typing contexts -/

/-- The claimed immediate dominator of block `l`. -/
def Func.idomOf (fn : Func) (l : Label) : Option Label := fn.blocks[l]?.bind (·.idom)

/-- The types a block defines: its parameters, then its instruction results. -/
def Block.localTys (b : Block) : List Ty := b.params ++ b.insts.map Inst.resultTy

/-- The typing context at the end of block `l` (the scope of its terminator): its immediate
dominator's, then its own definitions (docs: reading a module, "Dominator-scoped environments").
Claimed dominators that do not precede `l` are ignored here; the checker rejects them. -/
def Func.endCtx (fn : Func) (l : Label) : Ctx :=
  (match fn.idomOf l with
    | some p => if p < l then fn.endCtx p else #[]
    | none => #[]) ++
  ((fn.blocks[l]?.map Block.localTys).getD []).toArray
termination_by l

/-- The inherited context of block `l`: the end context of its immediate dominator. -/
def Func.inCtx (fn : Func) (l : Label) : Ctx :=
  match fn.idomOf l with
  | some p => if p < l then fn.endCtx p else #[]
  | none => #[]

theorem Func.endCtx_eq (fn : Func) (l : Label) :
    fn.endCtx l = fn.inCtx l ++ ((fn.blocks[l]?.map Block.localTys).getD []).toArray := by
  rw [Func.endCtx]; rfl

/-- `a` is an ancestor-or-self of `b` in the claimed dominator tree. -/
def Func.dominates (fn : Func) (a b : Label) : Bool :=
  a == b || match fn.idomOf b with
    | some p => if p < b then fn.dominates a p else false
    | none => false
termination_by b

/-! ## Terminators -/

/-- A control-flow edge as the checker sees it: the scope `ctx` its arguments are read in, the
values pushed before them (`extra`: the landing-pad payload), and whether it unwinds. -/
structure Edge where
  ctx : Ctx
  extra : List Ty
  unwind : Bool
  jump : Jump

/-- The edges of a terminator whose scope is `Γ`. The normal edge of an `invoke` reads its
arguments in `Γ` extended by the call result; its unwind edge pushes the payload. -/
def Term.edges (Γ : Ctx) : Term → List Edge
  | .br j => [⟨Γ, [], false, j⟩]
  | .condBr _ t f => [⟨Γ, [], false, t⟩, ⟨Γ, [], false, f⟩]
  | .switch _ _ d cs => ⟨Γ, [], false, d⟩ :: cs.map fun c => ⟨Γ, [], false, c.2⟩
  | .invoke c n u => [⟨Γ.push c.fty.ret, [], false, n⟩, ⟨Γ, [Ty.lpad], true, u⟩]
  | .indirectbr _ ts => ts.map fun j => ⟨Γ, [], false, j⟩
  | .ret _ | .resume _ | .unreachable => []

/-- The operands a terminator reads (excluding jump arguments), with their declared types;
`ret` is the function's return type. -/
def Term.opdTys (ret : Ty) : Term → List (Opd × Ty)
  | .condBr c .. => [(c, .int 1)]
  | .switch w c .. => [(c, .int w)]
  | .ret (some v) => [(v, ret)]
  | .invoke c .. => c.opdTys
  | .resume e => [(e, Ty.lpad)]
  | .indirectbr a _ => [(a, .ptr)]
  | .br _ | .ret none | .unreachable => []

/-- The target's claimed dominator is an ancestor-or-self of the edge's source: the scoping
certificate, checked per edge (docs: reading a module, "The dominator tree as a certificate"). -/
def Block.idomDominates (fn : Func) (src l : Label) (t : Block) : Check :=
  match t.idom with
  | some p => req (fn.dominates p src) s!"block {l}: claimed idom {p} does not dominate predecessor {src}"
  | none => fail s!"block {l} has a predecessor but no idom"

/-- An edge with an existing target block `t`. -/
def Edge.targetOk (m : Module) (fn : Func) (src : Label) (e : Edge) (t : Block) : Check := do
  let l := e.jump.target
  req (l != 0) "jump to the entry block"
  req (t.landing.isSome == e.unwind) s!"edge to block {l}: a landing pad is reached exactly by unwinding"
  req (t.params.length == e.extra.length + e.jump.args.length)
    s!"jump to block {l} passes {e.jump.args.length} values, it takes {t.params.length - e.extra.length}"
  req (t.params.take e.extra.length == e.extra) s!"block {l} does not start with the landing-pad payload"
  Opd.checkAll m e.ctx (e.jump.args.zip (t.params.drop e.extra.length))
  Block.idomDominates fn src l t

/-- An edge from block `src`: the target exists and is not the entry, normal edges go to
ordinary blocks and unwind edges to landing pads (LLVM `Verifier`: a landing pad is reached
only by unwinding), the arguments have the target's parameter types after the pushed ones, and
the target's claimed dominator is an ancestor-or-self of `src` (the scoping certificate). -/
def Edge.wf (m : Module) (fn : Func) (src : Label) (e : Edge) : Check :=
  match fn.blocks[e.jump.target]? with
  | none => fail s!"jump to nonexistent block {e.jump.target}"
  | some t => Edge.targetOk m fn src e t

/-- Terminator-specific rules. -/
def Term.shapeOk (m : Module) (fn : Func) : Term → Check
  | .switch w _ _ cs => do
    req (0 < w) "switch on i0"
    let ks := cs.map (·.1)
    req (ks.eraseDups.length == ks.length) "duplicate switch case"
  | .ret v => req (v.isNone == (fn.ty.ret == .void)) "ret does not match the return type"
  | .invoke c .. => do
    Call.shapeOk m c
    req (c.tail == .none) "tail marker on invoke"
    req (!(c.callee matches .intrinsic _)) "invoke of an intrinsic"
  | .resume _ => req fn.personality.isSome "resume in a function without personality"
  | _ => pure ()

/-- A terminator of block `src` whose scope is `Γ`. -/
def Term.wf (m : Module) (fn : Func) (src : Label) (Γ : Ctx) (t : Term) : Check := do
  Opd.checkAll m Γ (t.opdTys fn.ty.ret)
  t.shapeOk m fn
  allOk (t.edges Γ) (Edge.wf m fn src)

/-! ## Blocks, functions, modules -/

/-- The claimed immediate dominator: none for the entry block, a smaller label for the
others. The entry block's parameters are the function's, and it is not a landing pad. -/
def Block.idomOk (fn : Func) (l : Label) (b : Block) : Check :=
  if l = 0 then do
    req b.idom.isNone "the entry block has an idom"
    req b.landing.isNone "the entry block is a landing pad"
    req (b.params == fn.ty.params) "the entry block's parameters are not the function's"
  else match b.idom with
    | some p => req (p < l) s!"idom {p} does not precede the block"
    | none => fail "a non-entry block has no idom"

/-- The dominator certificate of block `l` (docs: reading a module, "The dominator tree as a
certificate"): its claimed idom, and `inherit` is the size of the idom's end context. -/
def Block.certOk (fn : Func) (l : Label) (b : Block) : Check := do
  Block.idomOk fn l b
  req (b.inherit == (fn.inCtx l).size)
    s!"inherit is {b.inherit}, the idom's scope has {(fn.inCtx l).size} values"

/-- A landing pad: payload first, a personality, at least one clause or `cleanup`, and
type-info globals that exist. -/
def LandingPad.wf (m : Module) (fn : Func) (b : Block) (lp : LandingPad) : Check := do
  req (b.params.head? == some Ty.lpad) "the landing-pad payload is not the first parameter"
  req fn.personality.isSome "landing pad in a function without personality"
  req (lp.cleanup || !lp.catches.isEmpty) "landingpad without clauses or cleanup"
  req (lp.catches.all fun | .typeinfo g => g < m.globals.size | .all => true)
    "catch clause names an unknown global"

/-- `musttail` (LangRef `call`): the call immediately precedes a `ret` of its result (or a
`ret void`), and caller and callee have the same prototype. `base` is the level of the block's
first instruction result. -/
def Block.musttailOk (fn : Func) (base : Nat) (b : Block) : Check :=
  allOk b.insts.zipIdx fun (i, j) => match i with
    | .call c => if c.tail == .musttail then do
        req (j + 1 == b.insts.length) "musttail call is not followed by ret"
        req (match b.term with
          | .ret (some (.loc lvl)) => lvl == base + j
          | .ret none => c.fty.ret == .void
          | _ => false) "musttail call is not followed by a ret of its result"
        req (c.fty == fn.ty) "musttail callee prototype differs from the caller's"
        req (c.cc == fn.cc) "musttail callee calling convention differs from the caller's"
      else pure ()
    | _ => pure ()

/-- The instruction defining each slot of block `l`'s final scope: `none` for a parameter (as
`Func.endCtx` for types; docs: reading a module, "Dominator-scoped environments"). -/
def Func.endDefs (fn : Func) (l : Label) : Array (Option Inst) :=
  (match fn.idomOf l with
    | some p => if p < l then fn.endDefs p else #[]
    | none => #[]) ++
  ((fn.blocks[l]?.map fun b => b.params.map (fun _ => none) ++ b.insts.map some).getD []).toArray
termination_by l

/-- `llvm.lifetime.start`/`end` take `poison` or an `alloca`'s result (LangRef: "Otherwise, the
IR is considered ill-formed"; `llvm-as` 23.1.3 rejects it). This also makes the front end's
`startsDead` flag exact. -/
def Block.lifetimeOk (fn : Func) (l : Label) (b : Block) : Check :=
  let defs := fn.endDefs l
  allOk b.insts fun
    | .call { callee := .intrinsic .lifetimeStart, args := [a], .. }
    | .call { callee := .intrinsic .lifetimeEnd, args := [a], .. } =>
      req (match a.val with
        | .const (.poison _) => true
        | .loc lvl => (defs[lvl]? matches some (some (.alloca ..)))
        | _ => false) "lifetime marker on a value that is neither an alloca nor poison"
    | _ => pure ()

/-- The rules on calls that look past one instruction: `musttail` and the lifetime markers'
operands. -/
def Block.callsOk (fn : Func) (l : Label) (base : Nat) (b : Block) : Check := do
  Block.musttailOk fn base b
  Block.lifetimeOk fn l b

/-- The landing pad of a block, if it has one. -/
def Block.landingOk (m : Module) (fn : Func) (b : Block) : Check :=
  match b.landing with
  | some lp => lp.wf m fn b
  | none => pure ()

/-- Block `l` of `fn`. -/
def Block.wf (m : Module) (fn : Func) (l : Label) (b : Block) : Check := do
  Block.certOk fn l b
  req (b.params.all Ty.sized) "unsized block parameter"
  Block.landingOk m fn b
  Inst.wfList m (fn.inCtx l ++ b.params.toArray) 0 b.insts
  Block.callsOk fn l (b.inherit + b.params.length) b
  (Term.wf m fn l (fn.endCtx l) b.term).at "terminator"

/-- A function type of a declaration or definition. -/
def FnTy.wf (s : FnTy) : Check := do
  req (s.params.all Ty.sized) "unsized parameter type"
  req (s.ret.sized || s.ret == .void) "unsized return type"

def Decl.wf (d : Decl) : Check := do
  d.ty.wf
  req (d.paramAttrs.length ≤ d.ty.params.length) "more parameter attributes than parameters"
  req ((d.paramAttrs.zip d.ty.params).all fun (a, t) => a.okFor t)
    "parameter attributes do not fit the parameter type"
  req (d.retAttrs.okFor d.ty.ret) "return attributes do not fit the return type"
  req ((d.paramAttrs.zip d.ty.params).all fun (a, t) => !a.returned || returnedTyOk t d.ty.ret)
    "returned parameter whose type differs from the return type"

def Global.wf (m : Module) (g : Global) : Check := do
  req g.ty.sized "unsized global"
  req (g.init.all fun c => c.wf m && c.ty == g.ty) "ill-typed initializer"
  req (g.align.all isPow2) "alignment is not a power of two"

/-- Whether the body of `fn` calls `llvm.va_start`. -/
def Func.callsVaStart (fn : Func) : Bool :=
  fn.blocks.any fun b => b.insts.any fun i =>
    match i with
    | .call c => (c.callee matches .intrinsic .vaStart)
    | _ => false

/-- A function definition. Only a variadic one calls `llvm.va_start` (LLVM's verifier: "va_start
called in a non-varargs function"). -/
def Func.wf (m : Module) (fn : Func) : Check := do
  fn.toDecl.wf
  req (fn.ty.varargs || !fn.callsVaStart) "llvm.va_start in a function that is not variadic"
  req (fn.personality.all fun c => c.wf m && c.ty == .ptr) "ill-formed personality"
  req (0 < fn.blocks.size) "function without blocks"
  allOk fn.blocks.toList.zipIdx fun (b, l) => (Block.wf m fn l b).at s!"block {l}"

/-! ## Address spaces (docs: modules and global values, "Address spaces of a target")

A module uses the address spaces of its target only (`Module.target`, `IR/Target.lean`): the space
of every pointer type it writes (in an instruction, a block parameter, a signature, a global, a
constant, an attribute), so also of every access (`AccSpace.via`, the space of the pointer
operand's type), every `getelementptr` (its base's type) and every constant `null` and global
address. Every `addrspacecast`, of an instruction or a constant expression, converts between two
different spaces of the target. The `!noalias.addrspace` ranges of an access are well formed
(`AccSpace.rangesOk`). A global of a read-only space is constant, and one of a space the target
does not initialise has no initialiser but `undef` or `poison` (`ASInfo.staticInit`).

The checker collects each of these into a list (`Module.spaces`, `Module.casts`,
`Module.accesses`) and checks the list, so that what it establishes is one statement per list
(`Module.spaces_supported`, `Module.x86_spaces`, `Module.x86_access`, `Module.x86_cast` in
`Syntax/Sound.lean`). -/

mutual
/-- The address spaces of the pointer types in a type. -/
def Ty.spaces : Ty → List AddrSpace
  | .ptr as => [as]
  | .vec _ t | .arr _ t => t.spaces
  | .struct _ ts => Ty.spacesList ts
  | .void | .int _ | .byte _ | .fp _ => []
def Ty.spacesList : List Ty → List AddrSpace
  | [] => []
  | t :: ts => t.spaces ++ Ty.spacesList ts
end

mutual
/-- The address spaces a constant writes: of its types, of its `null` pointers and of the
globals whose address it takes. A function, a declaration and a label have type `ptr`, space 0,
which every target supports (`Target.uniform`). -/
def Const.spaces : Const → List AddrSpace
  | .int .. | .func _ | .extern _ | .blockaddr .. => []
  | .poison t | .undef t | .zero t => t.spaces
  | .null as | .global _ as => [as]
  | .vec elt cs | .arr elt cs => elt.spaces ++ Const.spacesList cs
  | .struct _ cs => Const.spacesList cs
  | .bin _ _ _ a b => a.spaces ++ b.spaces
  | .cast _ _ src dst c => src.spaces ++ dst.spaces ++ c.spaces
  | .gep _ t base idxs => t.spaces ++ base.spaces ++ Const.spacesList idxs
def Const.spacesList : List Const → List AddrSpace
  | [] => []
  | c :: cs => c.spaces ++ Const.spacesList cs
end

mutual
/-- The `addrspacecast`s of a constant and of its subexpressions, as (source, destination) spaces. -/
def Const.casts : Const → List (AddrSpace × AddrSpace)
  | .cast op _ src dst c =>
    (if op == .addrspacecast then [(src.ptrSpace, dst.ptrSpace)] else []) ++ c.casts
  | .vec _ cs | .arr _ cs | .struct _ cs => Const.castsList cs
  | .bin _ _ _ a b => a.casts ++ b.casts
  | .gep _ _ base idxs => base.casts ++ Const.castsList idxs
  | _ => []
def Const.castsList : List Const → List (AddrSpace × AddrSpace)
  | [] => []
  | c :: cs => c.casts ++ Const.castsList cs
end

def Opd.spaces : Opd → List AddrSpace
  | .const c => c.spaces
  | .loc _ => []

def Opd.casts : Opd → List (AddrSpace × AddrSpace)
  | .const c => c.casts
  | .loc _ => []

/-- The spaces of operands and of their declared types. -/
def Opd.tySpaces (os : List (Opd × Ty)) : List AddrSpace :=
  os.flatMap fun (o, t) => o.spaces ++ t.spaces

def FnTy.spaces (s : FnTy) : List AddrSpace := s.ret.spaces ++ s.params.flatMap Ty.spaces

/-- The types of `sret(T)` and `byval(T)`. -/
def ParamAttrs.spaces (a : ParamAttrs) : List AddrSpace :=
  (a.sret.map Ty.spaces).getD [] ++ (a.byval.map Ty.spaces).getD []

/-- A call's signature, operands (the callee pointer and the arguments, with their types) and
attribute types. -/
def Call.spaces (c : Call) : List AddrSpace :=
  c.fty.spaces ++ Opd.tySpaces c.opdTys ++ c.args.flatMap (·.attrs.spaces) ++ c.retAttrs.spaces

/-- An instruction's operands with their declared types (which include the space of an access's
and of a `getelementptr`'s pointer, `Inst.opdTys`), its result type, the allocated type of an
`alloca`, the source type of a `getelementptr`, and a call's. -/
def Inst.spaces (i : Inst) : List AddrSpace :=
  Opd.tySpaces i.opdTys ++ i.resultTy.spaces ++ match i with
    | .alloca t .. | .gep _ t .. => t.spaces
    | .call c => c.spaces
    | _ => []

/-- The `addrspacecast` an instruction is, and those of its operands' constants. -/
def Inst.casts (i : Inst) : List (AddrSpace × AddrSpace) :=
  (match i with
    | .cast .addrspacecast _ src dst _ => [(src.ptrSpace, dst.ptrSpace)]
    | _ => []) ++ i.opdTys.flatMap (·.1.casts)

/-- The address-space part of an access: of a `load`, a `store`, a `cmpxchg` or an `atomicrmw`. -/
def Inst.accSpace? : Inst → Option AccSpace
  | .load _ _ _ _ _ _ sp | .store _ _ _ _ _ _ sp | .cmpxchg _ _ _ _ _ _ _ _ _ _ sp
  | .atomicrmw _ _ _ _ _ _ _ sp => some sp
  | _ => none

/-- The jumps of a terminator. -/
def Term.jumps : Term → List Jump
  | .br j => [j]
  | .condBr _ t f => [t, f]
  | .switch _ _ d cs => d :: cs.map (·.2)
  | .invoke _ n u => [n, u]
  | .indirectbr _ ts => ts
  | .ret _ | .resume _ | .unreachable => []

/-- A terminator's operands with their types (`ret` is the function's return type), its jump
arguments, and an `invoke`'s call. -/
def Term.spaces (ret : Ty) (t : Term) : List AddrSpace :=
  Opd.tySpaces (t.opdTys ret) ++ t.jumps.flatMap (·.args.flatMap Opd.spaces) ++ match t with
    | .invoke c .. => c.spaces
    | _ => []

def Term.casts (ret : Ty) (t : Term) : List (AddrSpace × AddrSpace) :=
  (t.opdTys ret).flatMap (·.1.casts) ++ t.jumps.flatMap (·.args.flatMap Opd.casts)

def Block.spaces (ret : Ty) (b : Block) : List AddrSpace :=
  b.params.flatMap Ty.spaces ++ b.insts.flatMap Inst.spaces ++ b.term.spaces ret

def Block.casts (ret : Ty) (b : Block) : List (AddrSpace × AddrSpace) :=
  b.insts.flatMap Inst.casts ++ b.term.casts ret

def Decl.spaces (d : Decl) : List AddrSpace :=
  d.ty.spaces ++ d.paramAttrs.flatMap ParamAttrs.spaces ++ d.retAttrs.spaces

def Func.spaces (fn : Func) : List AddrSpace :=
  fn.toDecl.spaces ++ (fn.personality.map Const.spaces).getD [] ++
    fn.blocks.toList.flatMap (Block.spaces fn.ty.ret)

def Func.casts (fn : Func) : List (AddrSpace × AddrSpace) :=
  (fn.personality.map Const.casts).getD [] ++ fn.blocks.toList.flatMap (Block.casts fn.ty.ret)

/-- A global's own space, its type and its initialiser. -/
def Global.spaces (g : Global) : List AddrSpace :=
  g.space :: g.ty.spaces ++ (g.init.map Const.spaces).getD []

/-- Every address space the module writes. -/
def Module.spaces (m : Module) : List AddrSpace :=
  m.globals.toList.flatMap Global.spaces ++ m.decls.toList.flatMap Decl.spaces ++
    m.funcs.toList.flatMap Func.spaces

/-- Every `addrspacecast` of the module, instruction or constant expression. -/
def Module.casts (m : Module) : List (AddrSpace × AddrSpace) :=
  m.globals.toList.flatMap (fun g => (g.init.map Const.casts).getD []) ++
    m.funcs.toList.flatMap Func.casts

/-- Every instruction of the module. -/
def Module.insts (m : Module) : List Inst :=
  m.funcs.toList.flatMap fun fn => fn.blocks.toList.flatMap (·.insts)

/-- The address-space parts of the module's accesses. -/
def Module.accesses (m : Module) : List AccSpace := m.insts.filterMap Inst.accSpace?

/-- A global of the target's read-only space is constant (the memory makes its block read-only,
`Mem.allocGlobal`), and one of a space the target does not initialise has no initialiser but
`undef` or `poison` (`ASInfo.staticInit`). -/
def Global.spaceOk (T : Target) (g : Global) : Check := do
  req (!T.readOnly g.space || g.isConst)
    s!"a global of the read-only address space {g.space} is not constant"
  req (T.staticInit g.space || g.init.all fun c => c matches .undef _ | .poison _)
    s!"the target does not initialise address space {g.space}: an initialiser other than undef \
      or poison"

/-- **The address spaces of a module are its target's** (section docstring). -/
def Module.spacesOk (m : Module) : Check := do
  let T := m.target
  allOk m.spaces fun s =>
    req (T.supports s) s!"address space {s} is not one of the target's ({T.name})"
  allOk m.casts fun c =>
    req (c.1 != c.2 && T.supports c.1 && T.supports c.2)
      s!"addrspacecast from address space {c.1} to {c.2}: not two different spaces of the target"
  allOk m.accesses fun sp =>
    req (T.supports sp.via && sp.rangesOk) s!"ill-formed !noalias.addrspace ranges {sp.noalias}"
  allOk m.globals.toList fun g => (Global.spaceOk T g).at s!"global @{g.name}"

/-! ## GPU constructs

(`IR/Syntax/Gpu.lean`; docs: threads and GPU launches, "GPU kernels in the front end")

The GPU mode's constructs belong to the `nvptx64` target: kernels, globals of a kind other than
`plain`, calls of GPU intrinsics and the `convergent` attribute. The checker keeps each one to
that target and to the shape the front end gives it (`Module.gpuOk`), so that a well-formed
x86-64 module has none of them (`Module.x86_noGpu` in `Syntax/Sound.lean`). -/

/-- The calls of a module: those of its instructions and of its `invoke`s. -/
def Module.calls (m : Module) : List Call :=
  m.funcs.toList.flatMap fun fn => fn.blocks.toList.flatMap fun b =>
    (b.insts.filterMap fun | .call c => some c | _ => none) ++
      match b.term with
      | .invoke c .. => [c]
      | _ => []

/-- A global's kind fits it: a built-in variable is a declaration in space 1, dynamic shared
memory a declaration of type `[0 x T]` in space 3 (`GlobalKind`). -/
def Global.kindOk (g : Global) : Bool :=
  match g.kind with
  | .plain | .externInit => true
  | .builtinVar => g.init.isNone && g.space == 1
  | .dynShared => g.init.isNone && g.space == 3 && (g.ty matches .arr 0 _)

/-- A kernel entry names a definition of calling convention `ptx_kernel` that returns `void`,
with well-formed annotations (`LaunchBounds.ok`). -/
def Kernel.ok (m : Module) (k : Kernel) : Bool :=
  k.launch.ok && (m.funcs[k.fn]?).any fun fn => fn.cc == some ptxKernelCC && fn.ty.ret == .void

/-- A call's convergence: only on a call to a definition or of a GPU intrinsic, and on every call
of a convergent GPU intrinsic (`GpuIntrinsic.convergent`). -/
def Call.convergentOk (c : Call) : Bool :=
  match c.callee with
  | .defined _ => true
  | .intrinsic (.gpu g) => !g.convergent || c.attrs.convergent
  | _ => !c.attrs.convergent

/-- A call of a GPU intrinsic or a convergent one: a GPU construct. -/
def Call.isGpu (c : Call) : Bool := c.attrs.convergent || (c.callee matches .intrinsic (.gpu _))

/-- **The GPU constructs of a module** (section docstring): the kernels are exactly the
definitions of calling convention `ptx_kernel`, in order, each well formed (`Kernel.ok`), and no
call is to one (LLVM's verifier rejects a call of convention `ptx_kernel`, `Call.shapeOk` a call of
another convention than the callee's); every global's kind fits it (`Global.kindOk`); every
call's convergence is allowed (`Call.convergentOk`) and no declaration is `convergent`; and a
module with a kernel, a global of a kind other than `plain`, a call of a GPU intrinsic or a
`convergent` attribute is of the `nvptx64` target. -/
def Module.gpuOk (m : Module) : Check := do
  req (m.kernels.map (·.fn) ==
      (m.funcs.toList.zipIdx.filter (·.1.cc == some ptxKernelCC)).map (·.2))
    "the kernels are not the definitions of calling convention ptx_kernel"
  allOk m.kernels fun k => req (k.ok m) s!"ill-formed kernel #{k.fn}"
  allOk m.globals.toList fun g => req g.kindOk s!"global @{g.name}: ill-formed {g.kind.describe}"
  allOk m.calls fun c => req c.convergentOk "convergent call of an external function"
  allOk m.calls fun c => req (match c.callee with
      | .defined f => (m.kernel? f).isNone
      | _ => true) "call of a kernel"
  req (m.decls.all (!·.attrs.convergent)) "convergent declaration"
  let gpu := !m.kernels.isEmpty || m.globals.any (·.kind != .plain) || m.calls.any Call.isGpu ||
    m.funcs.any (·.attrs.convergent)
  req (!gpu || m.target == .nvptx) s!"GPU construct on the target {m.target.name}"

/-- **The checker** (docs: reading a module, "The checker"): every global, declaration and function
is well formed, the module uses the address spaces of its target only (`Module.spacesOk`), and its
GPU constructs are the `nvptx64` target's (`Module.gpuOk`). -/
def Module.wf (m : Module) : Check := do
  allOk m.globals.toList.zipIdx fun (g, k) => (Global.wf m g).at s!"global {k} @{g.name}"
  allOk m.decls.toList.zipIdx fun (d, k) => d.wf.at s!"declaration {k} @{d.name}"
  allOk m.funcs.toList.zipIdx fun (fn, k) => (Func.wf m fn).at s!"function {k} @{fn.name}"
  m.spacesOk
  m.gpuOk

/-- The Boolean form of the checker. -/
def Module.check (m : Module) : Bool := m.wf.ok?

theorem Module.check_iff (m : Module) : m.check = true ↔ m.wf = .ok () := Check.ok?_iff

end LLVM2Lean.IR
