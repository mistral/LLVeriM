import Init.Data.Order.Classes
import LLVM2Lean.IR.Basic
import LLVM2Lean.IR.Target
import LLVM2Lean.IR.Ops
import LLVM2Lean.IR.Value.Float.Ops
import LLVM2Lean.IR.Syntax.Gpu

/-!
# Core syntax of the supported LLVM fragment

(docs: reading a module, "The core syntax"; instructions, "UB and poison of each memory
instruction"; semantics, "The LLVM frame")

A deep embedding of LLVM IR after the front end's elaboration (docs: reading a module,
"Elaboration"):

* **Phis are block parameters** (docs: reading a module, "Phis as block parameters"). Every jump
  carries the target's phi values, evaluated in the *source* scope, so the parallel-copy semantics
  of phis holds by construction.
* **Dominator-scoped de Bruijn levels** (Appel's "SSA is functional programming"; docs: reading a
  module, "Dominator-scoped environments"). A block's scope is
  `scope(idom)[0 : inherit] ++ params ++ results-of-insts`; a local operand is `Opd.loc lvl`, an
  index into that scope counted from its bottom. A value defined in a dominator is read where it is
  used, never threaded through parameters. `idom` and `inherit` are a certificate the checker
  (`IR.Syntax.Wf`) verifies; the semantics only uses `inherit`.
* **Extrinsic typing** (docs: reading a module, "The checker"): every instruction carries the types
  its semantics needs, and the checker decides whether operands have them. The syntax itself admits
  ill-typed programs.
* **Identifiers are indices** into the module's arrays (`FnId`, `DeclId`, `GlobalId`) or the
  function's block array (`Label`); names are kept for printing and diagnostics, and the semantics
  reads a function's name to recognise the library functions it models (`Decl.builtin?`), a
  module's replacement of one (`Module.replaces?`) and `main`.

Floating-point values are their bits (docs: floating point, "Values are their bits"). Scalar IEEE
arithmetic, `fneg`, `fcmp` and the FP conversions are represented with their value flags (`FFlags`);
`fadd`, `fsub` and `fmul` also with the contractions `contract` allows them (`Contraction`).
`x86_fp80` arithmetic, the other rewrite flags (`reassoc`, `arcp`, `afn`) and the value flags on
`select`, `phi` and `call` are not.

Out of the represented fragment (the front end rejects them, docs: limits, "Constructs out of
scope"): `x86_fp80` arithmetic, vector floating-point arithmetic and vector `getelementptr`, vector
and `elementwise` atomics, `va_arg`, `callbr`, `catchswitch`/`catchpad`/`cleanuppad`, landing-pad
`filter` clauses, operand bundles (except, on `llvm.assume`, `align` and `nonnull`, as
`Intrinsic.assumeAlign` and `Intrinsic.assumeNonnull`, and `ignore` and `cold`, which are dropped),
the address spaces the module's target does not have (`Target.table`), and scalable vectors.
-/

namespace LLVM2Lean.IR

/-- A block of the enclosing function: an index into `Func.blocks`; the entry block is `0`. -/
abbrev Label := Nat
/-- A defined function: an index into `Module.funcs`. -/
abbrev FnId := Nat
/-- An external function declaration: an index into `Module.decls`. -/
abbrev DeclId := Nat
/-- A global variable: an index into `Module.globals`. -/
abbrev GlobalId := Nat

/-! ## Constants -/

/-- The flags of a constant `getelementptr`: the instruction's (`GepFlags`), and `inrange(S, E)`
(LangRef `getelementptr`): a load or store through a pointer derived from the result that accesses
memory outside `[result + S, result + E)` is UB, and a `ptrtoint` or comparison of such a pointer is
undefined unless both compared pointers are in `[result + S, result + E]`. LLVM allows `inrange` on
constant expressions only. A coercion to `GepFlags` lets the address computation ignore it; the
semantics must check it on the derived pointers (the elaborator only produces it under
`Elab.Options.pending`). -/
structure ConstGepFlags extends GepFlags where
  inrange : Option (Int × Int) := none
  deriving DecidableEq, Repr, Inhabited

instance : Coe ConstGepFlags GepFlags := ⟨ConstGepFlags.toGepFlags⟩

/-- Constants: literals, addresses resolved at module initialisation, aggregate literals, and the
constant expressions Clang emits (`getelementptr`, `ptrtoint`, `inttoptr`, `bitcast`, integer
binops over constants: LangRef "Constant Expressions").

`undef t` is kept distinct for printing, but the semantics reads it as `poison t`: poison is
strictly more undefined than `undef` (every use of `undef` may pick any value, poison taints
every use), so this over-approximates UB: a named deviation from exactness (docs: readings of
LangRef, "undef read as poison"). -/
inductive Const where
  /-- An `iN` literal. -/
  | int (w : Nat) (k : BitVec w)
  | poison (t : Ty)
  | undef (t : Ty)
  /-- `ptr addrspace(as) null`: the null block in every space; its bit pattern is the space's
  null address, all zeros on every supported target (`IR/Target.lean`). -/
  | null (as : AddrSpace := 0)
  /-- `zeroinitializer` of type `t` (also `0`/`null` of a scalar `t`). -/
  | zero (t : Ty)
  /-- The address of a global variable, of type `ptr addrspace(as)`: `as` is the global's space
  (`Global.space`), recorded here so that the constant has a type without the module; the checker
  requires the two to agree. -/
  | global (g : GlobalId) (as : AddrSpace := 0)
  /-- The address of a defined function. -/
  | func (f : FnId)
  /-- The address of an external function. -/
  | extern (d : DeclId)
  /-- `blockaddress(@f, %l)`: the target of an `indirectbr`. -/
  | blockaddr (f : FnId) (l : Label)
  /-- `<elt x, …>`; the element type is kept so that `<0 x elt>` has a type. -/
  | vec (elt : Ty) (lanes : List Const)
  /-- `[elt x, …]`, including `c"…"` strings (an array of `i8`). -/
  | arr (elt : Ty) (elts : List Const)
  | struct (packed : Bool) (fields : List Const)
  /-- Constant expression: integer binary operation. -/
  | bin (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Const)
  /-- Constant expression: conversion. -/
  | cast (op : CastOp) (fl : CastFlags) (src dst : Ty) (c : Const)
  /-- Constant expression: `getelementptr`, with `inrange` in its flags. -/
  | gep (fl : ConstGepFlags) (srcTy : Ty) (base : Const) (idxs : List Const)
  deriving Repr, Inhabited

mutual
/-- The type a constant claims. Whether the claim is consistent (lanes of the element type,
operands of the expression's types) is checked by `Const.wf` in `IR.Syntax.Wf`. -/
def Const.ty : Const → Ty
  | .int w _ => .int w
  | .poison t | .undef t | .zero t => t
  | .null as | .global _ as => .ptr as
  | .func _ | .extern _ | .blockaddr .. => .ptr
  | .gep _ _ base _ => .ptr base.ty.ptrSpace
  | .vec elt lanes => .vec lanes.length elt
  | .arr elt elts => .arr elts.length elt
  | .struct p fs => .struct p (Const.tyList fs)
  | .bin _ _ w _ _ => .int w
  | .cast _ _ _ dst _ => dst
def Const.tyList : List Const → List Ty
  | [] => []
  | c :: cs => c.ty :: Const.tyList cs
end

/-! ## Operands and instructions -/

/-- An instruction operand: a local of the current scope by de Bruijn **level** (docs: reading a
module, "Dominator-scoped environments"), or a constant. -/
inductive Opd where
  | loc (lvl : Nat)
  | const (c : Const)
  deriving Repr, Inhabited

/-- An operand of a contracted fused multiply-add (`Contraction`): `o`, read at format `src` and
widened to the instruction's format by `fpext` when `src` is set (the instruction's format when it
is `none`), then negated when `neg`. Widening and negation are exact, so the multiply-add still
rounds once; `fpext` and `fneg` are what LLVM's contractions look through. -/
structure FmaOpd where
  /-- The operand, in the scope of the instruction that carries the contraction. -/
  o : Opd
  /-- The format `o` is read at, widened to the instruction's by `fpext`; `none`: no widening. -/
  src : Option FTy := none
  /-- Negate the (widened) value: an `fneg` LLVM folds into the multiply-add. -/
  neg : Bool := false
  deriving Repr, Inhabited

/-- A contraction (LangRef "Fast-Math Flags", `contract`, `LangRef c46feed:4539-4543`): the
instruction carrying it may instead return `fma(a, b, c)`, rounded once, in its format. The front
end records one for each multiply-add LLVM may fuse there (docs: floating point, "Contractions"):
the instruction's operands and the operands of the `fmul` it reads, through `fneg` and `fpext`,
every instruction of the pattern carrying `contract` (`LangRef c46feed:4495-4500`: "all of the
instructions have the necessary rewrite-based flag"). `fl` is the join of the value flags of the
instructions of the pattern: each flag of any of them applies to the fused result, which
over-approximates what LLVM gives the fused node. -/
structure Contraction where
  /-- The multiplicand. -/
  a : FmaOpd
  /-- The multiplier. -/
  b : FmaOpd
  /-- The addend. -/
  c : FmaOpd
  /-- The value flags the fused result is under: those of every instruction of the pattern. -/
  fl : FFlags := {}
  /-- The `i1` operand and the value it must have for the contraction to apply: the condition of
  the `select` whose arm is the product (`none`: unconditional). When it reads the other way the
  contraction gives the instruction's own result; when it is poison, poison (as the `select`). The
  condition of a `phi` the product flows through is the front end's `i1` parameter that says the
  block was entered from the product's predecessor. -/
  guard : Option (Opd × Bool) := none
  /-- **A contraction LLVM may form that the semantics makes no claim on**: through an instruction
  without `contract` (LangRef's letter against the backends), or through a `phi` without `contract`
  (formed after the middle end moves the instructions together, which LangRef's letter excludes),
  or through a `phi` whose product's operands are not available where the instruction reads them,
  or that would need two guards (a product through a `phi` or on a `select` arm, again through a
  `phi` or on a `select` arm), whose guard is then the outer one; or an operand read from memory,
  a call or a parameter, in a module where a product may reach one through memory or a call
  (`Elab.contractCrosses`, `Elab.opaqueLeaf`).
  Where its guard holds the step is `unsupported` (`Contraction.cands`); elsewhere it gives the
  instruction's own result. Its operands are not read. -/
  refused : Bool := false
  deriving Repr, Inhabited

/-- Built-in callees (LangRef "Intrinsic Functions"), closed: a call of any other `llvm.*` name is
rejected by the front end, but for the no-ops it drops and `llvm.is.constant`, which it folds.
Overloaded intrinsics take their types from the call's `FnTy`; immediate arguments
(`memcpy`'s `isvolatile`, `ctlz`'s `is_zero_poison`, `abs`'s `is_int_min_poison`, `objectsize`'s
flags) are ordinary `i1` constant arguments. `fabs`/`copysign` are bit operations on the sign bit
(docs: floating point, "Values are their bits"); `fma`, `fmuladd`, `sqrt`, the round-to-integral
`fround` and the minimum and maximum `fminmax` are floating-point math operations (`IR.fmaVal`,
`IR.fmuladdVal`, `IR.Intrinsic.fUnaryCands`, `IR.FP.minMax`). -/
inductive Intrinsic where
  | lifetimeStart | lifetimeEnd
  | memcpy | memmove | memset
  /-- `llvm.memcpy.inline`: `memcpy` whose ranges "are not allowed to overlap" (LangRef
  c46feed:16755), where `memcpy`'s "must either be equal or non-overlapping" (:16700). LangRef also
  calls it "equivalent to the behavior of `llvm.memcpy.*`" (:16760); the semantics makes ranges
  that overlap from different addresses UB and equal ranges defined (docs: readings of LangRef,
  "llvm.memcpy.inline and overlapping ranges"), as LLVM reads them (`checkInlineRanges`). -/
  | memcpyInline
  | assume | expect
  | umin | umax | smin | smax | abs
  | ctlz | cttz | ctpop | bswap | bitreverse | fshl | fshr
  | saddWithOverflow | uaddWithOverflow | ssubWithOverflow | usubWithOverflow
  | smulWithOverflow | umulWithOverflow
  | saddSat | uaddSat | ssubSat | usubSat | ushlSat | sshlSat
  | trap | sideeffect
  | stacksave | stackrestore
  | objectsize
  | noaliasScopeDecl
  | fabs | copysign
  /-- `llvm.fma`: IEEE 754 `fusedMultiplyAdd` (`LangRef c46feed:17882-17885`). -/
  | fma
  /-- `llvm.fmuladd`: `a * b + c`, fused or not, at the implementation's choice
  (`LangRef c46feed:20261-20265`). -/
  | fmuladd
  /-- `llvm.sqrt`: IEEE 754 `squareRoot`, as a conforming libm `sqrt`
  (`LangRef c46feed:17009-17011`). -/
  | sqrt
  /-- The round-to-integral intrinsics, by direction (`FRound`): `llvm.floor`, `llvm.ceil`,
  `llvm.trunc`, `llvm.round`, `llvm.roundeven`. `llvm.rint` and `llvm.nearbyint` are
  `fround .roundeven`: LLVM assumes the default floating-point environment, whose rounding mode is
  to nearest, ties to even (`LangRef c46feed:18436-18440`, `:18473-18477`; `:4342-4343`),
  and they differ only in the inexact exception, which that environment does not observe. -/
  | fround (d : FRound)
  /-- The minimum and maximum intrinsics, by kind (`FMinMax`): `llvm.minnum`, `llvm.maxnum`,
  `llvm.minimum`, `llvm.maximum`, `llvm.minimumnum`, `llvm.maximumnum` (`LangRef
  c46feed:17970-18270`), floating-point math operations whose result is an operand or a NaN
  (`IR.FP.minMax`). -/
  | fminmax (k : FMinMax)
  /-- `llvm.ucmp` and `llvm.scmp`: three-way unsigned and signed comparison, `-1`, `0` or `1`
  in a result of at least two bits (`LangRef c46feed:16608-16656`). -/
  | ucmp | scmp
  /-- `call void @llvm.assume(i1 true) ["align"(ptr %p, iA %align, iO %offset)]`, one of the two
  assume operand bundles with a meaning that the syntax keeps (LangRef "Assume Operand Bundles"):
  it is not an LLVM intrinsic of its own, the elaborator turns the bundle into a call of it with
  arguments `(%p, %align, %offset)` (`%offset = i64 0` when absent) at type
  `(ptr, iA, iO) → void`. UB unless `%p - %offset` is `%align`-aligned, a non-power-of-two
  `%align` requiring the pointer to be all-zero (`IR.alignVerdict`); a poison operand when some of
  its values violate the bundle. -/
  | assumeAlign
  /-- `"nonnull"(ptr %p)` on `llvm.assume` (LangRef "Assume Operand Bundles": equivalent to the
  `nonnull` attribute on `%p`, a violated guarantee being UB), kept as `assumeAlign` is: a call of it
  at `(ptr) → void`. UB when `%p`'s address is 0 or `%p` is poison. -/
  | assumeNonnull
  /-- **The closing check of an `llvm.assume`'s checked bundle** (`assumeAlign`, `assumeNonnull`):
  the elaborator calls it once per bundle, with that bundle's operands and signature, after all
  the bundles' calls. `unsupported` where the bundle's verdict depends on a reading LangRef leaves
  open (a non-power-of-two alignment where `%p` and `%p - %offset` differ in being null) or on a
  block with no record, so every bundle's decided UB comes first (docs: semantics, "Refusals come
  after decided UB"). -/
  | assumeKnown
  /-- `llvm.eh.typeid.for(ptr @ti)`: the landing-pad selector of a type-info (`Sem/Eh.lean`). -/
  | ehTypeidFor
  /-- The variable argument intrinsics (`LangRef c46feed:14713-14856`) on the x86-64 `va_list`
  (`Sem/VaList.lean`): `llvm.va_start(ptr)` fills the 24-byte tag with the activation's register
  save and overflow areas, `llvm.va_end(ptr)` destroys it, `llvm.va_copy(ptr, ptr)` copies it as
  `memcpy` does. The `va_arg` instruction is not in the fragment: Clang lowers `va_arg` to loads
  through the tag. -/
  | vaStart | vaEnd | vaCopy
  /-- `llvm.ptrmask(ptr %p, i64 %mask)` (`LangRef c46feed:27947-27953`, `:27965`): `%p` with the bits of its
  address outside `%mask` cleared, as `getelementptr i8, ptr %p, (addr & mask) - addr`: the same
  provenance, the address not exposed; poison for a pointer derived through an `inrange` index, as
  `ptrtoint` (`IR.Intrinsic.exec`). -/
  | ptrmask
  /-- `llvm.load.relative(ptr %p, iN %off)`: `%p` plus the `i32` loaded at `%p + %off`, sign
  extended (`LangRef`, "`llvm.load.relative`"; `IR.Intrinsic.exec`). -/
  | loadRelative
  /-- `llvm.returnaddress(i32 level)`: "a target-specific value indicating the return address" of
  the current function or one of its callers; `unsupported` when it runs. -/
  | returnAddress
  /-- An NVPTX intrinsic of the GPU mode (`IR/Syntax/Gpu.lean`): thread identity, the block's
  barrier, address-space tests. Only a module of the `nvptx64` target calls one
  (`Module.gpuOk`); the semantics runs none of them before the launch stage. -/
  | gpu (g : GpuIntrinsic)
  /-- **A system call through the raw entry** (x86-64's `syscall` instruction; `Sem/Sys/Raw.lean`):
  the number and `n` argument registers, all `i64`, and the result register. `mem` records the
  `~{memory}` clobber, without which a call that reads or writes a buffer is UB. Recognised
  inline assembly gives it; it has no `llvm.` name. -/
  | syscall (n : Nat) (mem : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- What a call invokes. `indirect` calls through a pointer operand; the callee it resolves to
must match the call's function type (docs: calls, "Calls at another type"). -/
inductive Callee where
  | defined (f : FnId)
  | external (d : DeclId)
  | indirect (p : Opd)
  | intrinsic (i : Intrinsic)
  deriving Repr, Inhabited

/-- A calling convention other than the C one (LangRef "Calling Conventions"): its LLVM number
(`CallingConv::ID`, `fastcc` = 8, `coldcc` = 9, `cc N` = N). The C convention (`ccc`, 0) is
`none` wherever a convention is optional. Calling a function with a convention other than its own
is UB (LangRef `call`). -/
abbrev CallConv := Nat

/-- A function type. `varargs` admits extra arguments after `params`: the call site's types
(`printf`'s checks), and for a defined function the x86-64 register save and overflow areas
(`Sem/VaList.lean`). -/
structure FnTy where
  params : List Ty
  ret : Ty
  varargs : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-! ## Attributes (docs: attributes and operand bundles, "Where attributes are checked") -/

/-- Access rights of one location kind in `memory(...)`. -/
inductive Access where
  | none | read | write | readwrite
  deriving DecidableEq, Repr, Inhabited

/-- `memory(...)`: per location kind (LangRef "Function Attributes", `memory`). `other` is the
default kind: globals and escaped blocks. The default value imposes no restriction. -/
structure MemEffects where
  argmem : Access := .readwrite
  inaccessiblemem : Access := .readwrite
  errnomem : Access := .readwrite
  other : Access := .readwrite
  deriving DecidableEq, Repr, Inhabited

/-- Observable address information that a callee may capture (LangRef "Pointer Capture"). -/
inductive CaptureAddress where
  | none | isNull | all
  deriving DecidableEq, Repr, Inhabited

/-- Memory access provenance that a callee may capture, independently of address information. -/
inductive CaptureProvenance where
  | none | read | all
  deriving DecidableEq, Repr, Inhabited

instance : LE CaptureAddress := ⟨fun a b => a = .none ∨ a = b ∨ b = .all⟩
instance : LE CaptureProvenance := ⟨fun a b => a = .none ∨ a = b ∨ b = .all⟩

instance (a b : CaptureAddress) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = .none ∨ a = b ∨ b = .all))
instance (a b : CaptureProvenance) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = .none ∨ a = b ∨ b = .all))

instance : Std.IsPartialOrder CaptureAddress where
  le_refl a := Or.inr (Or.inl rfl)
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

instance : Std.IsPartialOrder CaptureProvenance where
  le_refl a := Or.inr (Or.inl rfl)
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

def CaptureAddress.join : CaptureAddress → CaptureAddress → CaptureAddress
  | .all, _ | _, .all => .all
  | .isNull, _ | _, .isNull => .isNull
  | .none, .none => .none

def CaptureProvenance.join : CaptureProvenance → CaptureProvenance → CaptureProvenance
  | .all, _ | _, .all => .all
  | .read, _ | _, .read => .read
  | .none, .none => .none

/-- Capture permissions form a product order: address and provenance permissions are independent.
The parser upgrades `nocapture` to `captures(none)`. Return/non-return locations still share one
permission pair. -/
structure Captures where
  address : CaptureAddress := .none
  provenance : CaptureProvenance := .none
  deriving DecidableEq, Repr, Inhabited

def Captures.none : Captures := {}
def Captures.all : Captures := ⟨.all, .all⟩

theorem Captures.all_eq : Captures.all = ⟨.all, .all⟩ := rfl

/-- Keep full capture named so default attribute records retain their syntactic form. -/
@[simp] theorem Captures.mk_all : (⟨.all, .all⟩ : Captures) = .all := rfl

@[simp] theorem Captures.all_address : Captures.all.address = .all := rfl
@[simp] theorem Captures.all_provenance : Captures.all.provenance = .all := rfl

@[simp] theorem Captures.eq_all (c : Captures) :
    c = .all ↔ c.address = .all ∧ c.provenance = .all := by
  cases c with
  | mk a p => cases a <;> cases p <;> decide

@[simp] theorem Captures.beq_all (c : Captures) :
    (c == .all) = (c.address == .all && c.provenance == .all) := by
  cases c with
  | mk a p => cases a <;> cases p <;> rfl

instance : LE Captures :=
  ⟨fun a b => a.address ≤ b.address ∧ a.provenance ≤ b.provenance⟩
instance (a b : Captures) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.address ≤ b.address ∧ a.provenance ≤ b.provenance))

instance : Std.IsPartialOrder Captures where
  le_refl a := ⟨Std.IsPreorder.le_refl a.address, Std.IsPreorder.le_refl a.provenance⟩
  le_trans a b c hab hbc :=
    ⟨Std.IsPreorder.le_trans _ _ _ hab.1 hbc.1,
     Std.IsPreorder.le_trans _ _ _ hab.2 hbc.2⟩
  le_antisymm a b hab hba := by
    cases a; cases b
    congr
    · exact Std.IsPartialOrder.le_antisymm _ _ hab.1 hba.1
    · exact Std.IsPartialOrder.le_antisymm _ _ hab.2 hba.2

/-- Least upper bound, taken separately in each capture dimension. -/
def Captures.join (a b : Captures) : Captures :=
  ⟨a.address.join b.address, a.provenance.join b.provenance⟩

instance : Max Captures := ⟨Captures.join⟩

instance : Std.LawfulOrderSup Captures where
  max_le_iff a b c := by
    rcases a with ⟨aa, ap⟩; rcases b with ⟨ba, bp⟩; rcases c with ⟨ca, cp⟩
    have ha : aa.join ba ≤ ca ↔ aa ≤ ca ∧ ba ≤ ca := by
      cases aa <;> cases ba <;> cases ca <;> decide
    have hp : ap.join bp ≤ cp ↔ ap ≤ cp ∧ bp ≤ cp := by
      cases ap <;> cases bp <;> cases cp <;> decide
    change (aa.join ba ≤ ca ∧ ap.join bp ≤ cp) ↔
      (aa ≤ ca ∧ ap ≤ cp) ∧ (ba ≤ ca ∧ bp ≤ cp)
    rw [ha, hp]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩

/-- What the comparison of a call site's ABI attributes with its callee's needs beyond the other
fields of `ParamAttrs` (LangRef c46feed:1317-1325: attributes "that affect how values are passed
to/from functions" "must be specified *both* at the function declaration/definition and call-site,
otherwise the behavior may be undefined"; `IR.ParamAttrs.abiDiff`):

* the ABI attributes without meaning of their own in this semantics: `zeroext`, `signext` (the
  extension of a small integer, :1335-1345), `inreg` (:1353), `nest` (:1620), `swiftself`,
  `swiftasync` (the self and async context registers, :1685-1696) and `alignstack(n)` (the stack
  slot of a parameter, :1793). `noext` "is the same as default behavior" (:1347-1351), so it is not
  one: the front end drops it;
* `typeId`, the type of `byval(T)` or `sret(T)` as LLVM identifies it, printed by the front end
  (`Elab.abiTypeId`): "Literal types are uniqued structurally, but identified types are never
  uniqued" (:652-653), so two named structures with one body are two types, which `Ty` (struct names
  erased) cannot tell apart. `none` without `byval`/`sret`, and in a module
  built without the front end.

The other ABI attributes are `sret` and `byval` (with `byval`'s `align`), kept in `ParamAttrs` for
their meaning; `byref`, `inalloca`, `preallocated` and `swifterror` are rejected by the front end. -/
structure AbiAttrs where
  zeroext : Bool := false
  signext : Bool := false
  inreg : Bool := false
  nest : Bool := false
  swiftself : Bool := false
  swiftasync : Bool := false
  alignstack : Option Nat := none
  typeId : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Parameter and return attributes. The default value is "no attribute". `align` is `none`
when absent; `deref`/`derefOrNull` are `0` when absent (`dereferenceable(0)` claims nothing).
`nofreeobj` (LLVM 24, LangRef "Parameter Attributes"): the underlying object is not freed during
the call (on a parameter) or after the return (on the return value). `sret`/`byval` carry their
type; `byval` changes the call's meaning: the callee receives a copy (`IR.makeCopies`).

`deadOnUnwind`/`deadOnReturn` (LangRef `dead_on_unwind`, `dead_on_return`) say which memory the
argument leaves dead when the callee ends (`IR.ParamAttrs.deadExtent`, `Mem.poisonArg`), each
attribute its own flag: `deadOnUnwind`, the block it points into on
unwind; `deadOnReturn`, on return and on unwind (it "always implies `dead_on_unwind`"), the block
it points into when `deadOnReturnBytes = none` (no byte count), else only the bytes
`[p, p + N)` of `dead_on_return(N)` ("only writes within the specified range are overwritten
with poison"; `dead_on_unwind` is "implied only for that range").

`range = some (lo, hi)` is the wrapping interval `[lo, hi)` with `lo ≠ hi`, bounds in `[0, 2^w)`;
`range(iN 0, 0)`, the **empty** set (every value is poison, LangRef `range`), is `rangeEmpty`
(with `range = none`): equal bounds in `range` would read as the full set (`IR.Sem.inRange`).
`initializes` lists the byte ranges `[p + lo, p + hi)` the callee writes before reading them
(LangRef `initializes`); empty when absent. -/
structure ParamAttrs where
  noundef : Bool := false
  nonnull : Bool := false
  writable : Bool := false
  noalias : Bool := false
  readonly : Bool := false
  writeonly : Bool := false
  readnone : Bool := false
  nofree : Bool := false
  nofreeobj : Bool := false
  returned : Bool := false
  deadOnUnwind : Bool := false
  deadOnReturn : Bool := false
  align : Option Nat := none
  deref : Nat := 0
  derefOrNull : Nat := 0
  captures : Captures := .all
  /-- The address a `captures(other, ret: r)` on a definition lets the return carry, `r`'s, which
  `captures` does not keep (it keeps the meet of the two, `elabCaptures`): the `ret` check reads it
  (`StG.retCaptured`, through `ParamShadow.retAddr`). `none`: as `captures.address`. -/
  capturesRetAddr : Option CaptureAddress := none
  range : Option (Int × Int) := none
  rangeEmpty : Bool := false
  sret : Option Ty := none
  byval : Option Ty := none
  initializes : List (Int × Int) := []
  /-- The byte count `N` of `dead_on_return(N)`; `none` without one (`deadOnReturn`). -/
  deadOnReturnBytes : Option Nat := none
  /-- The ABI attributes that only have to match between the call site and the callee. -/
  abi : AbiAttrs := {}
  /-- `nofpclass(mask)` (LangRef `nofpclass`, `LangRef c46feed:1738-1750`) on a value of format
  `f` (or a vector of it): a value in an excluded class is poison. The mask is `llvm.is.fpclass`'s
  (`FP.isClass`); the format is kept because 16 bits are `half` or `bfloat`. -/
  nofpclass : Option (FTy × BitVec 10) := none
  deriving DecidableEq, Repr, Inhabited

/-- Function attributes with a semantics (docs: attributes and operand bundles, "Where attributes
are checked"). Code-generation-only attributes (`noinline`, `uwtable`, …) are dropped by the front
end. -/
structure FnAttrs where
  mem : MemEffects := {}
  mustprogress : Bool := false
  nounwind : Bool := false
  willreturn : Bool := false
  noreturn : Bool := false
  nofree : Bool := false
  nosync : Bool := false
  nocallback : Bool := false
  speculatable : Bool := false
  /-- LangRef `norecurse`: the function never occurs inside a cycle in the dynamic call graph,
  i.e. no activation of it starts while another activation of it is on the stack (UB if one
  does). -/
  norecurse : Bool := false
  /-- LangRef `convergent` (`LangRef c46feed:2203-2213`): the function, or the call, may
  communicate with the threads that execute it together, a set that control flow decides
  (`ConvergentOperations.rst:22-24` at `llvmorg-23.1.3`); it "has no effect on how it is treated
  for memory model purposes" (`:880-885`). The front end sets it only in the GPU mode, on a
  definition, on a call to a definition or to a GPU intrinsic, and on every call of a convergent
  GPU intrinsic (`GpuIntrinsic.convergent`); elsewhere it rejects `convergent` (an external
  convergent call may synchronise in ways the environment does not model) or drops it (a
  definition outside the GPU mode). The semantics does not read it. -/
  convergent : Bool := false
  /-- LangRef `allocsize(n[, m])` on an external function: its result points to at least the
  product of the integer arguments `n` and `m` bytes, or is null (`IR.allocSizeOf`). The front end
  keeps it on declarations and on calls to them, a fact about the environment. -/
  allocSize : Option (Nat × Option Nat) := none
  /-- LangRef `"alloc-family"="F"` on an external function: the allocator family of its result; a
  block of the `malloc` family may be freed by `free` (`IR.envAllocKind`). Kept as `allocSize`. -/
  allocFamily : Option String := none
  /-- LangRef `allockind("alloc,zeroed")` on an external function (the kinds hold both): its
  result is null or a new block of zero bytes (`IR.envResult`). Kept as `allocSize`. -/
  allocZeroed : Bool := false
  /-- LangRef `allockind("realloc,…")` on an external function: its non-null result keeps the
  contents of its `allocptr` argument, which is not modelled (`IR.reallocRefused?`: such a result
  is `unsupported`). Kept as `allocSize`. -/
  allocRealloc : Bool := false
  /-- LangRef `allockind("alloc,…")` on an external function, zeroed or not: "the function returns
  a new block of memory or null" (`LangRef c46feed:2134`), at its start, never a block that exists
  already and never poison (`IR.envResult`). Kept as `allocSize`; `allocZeroed` implies it. -/
  allocNew : Bool := false
  /-- LangRef `allockind("free")` on an external function: it "frees the block of memory specified
  by `allocptr`" (`LangRef c46feed:2140-2141`), which is not modelled for a non-null argument
  (`IR.freeKindRefused?`: its return is `unsupported`). Kept as `allocSize`. -/
  allocFree : Bool := false
  /-- LangRef `nocreateundeforpoison` on an external function: "the result of the function (prior
  to application of return attributes/metadata) will not be undef or poison if all arguments are
  not undef and not poison" (`LangRef c46feed:3003-3007`). The environment's poison result under it
  is `unsupported` (`IR.noCreatePoisonRefused?`); kept at environment sites only. -/
  noCreatePoison : Bool := false
  /-- On a call: the calling function's floating-point environment may not be the default one, in
  which the `<math.h>` built-ins compute IEEE 754's results. It is `strictfp` (LangRef `strictfp`:
  the rounding mode and the exception flags need not be the defaults), or its denormal mode is not
  IEEE (`denormal_fpenv`, or the strings `"denormal-fp-math"`, `"denormal-fp-math-f32"`). The front
  end sets it on the calls that may reach a built-in, an external or indirect one; a built-in of
  `<math.h>` reached by such a call is `unsupported` (`Libc.prelude`). -/
  fpEnvNonDefault : Bool := false
  /-- LangRef `returns_twice` (`LangRef c46feed:2705-2709`): the function, or the call, can return
  twice, as C's `setjmp` does. The front end keeps it at every site. Entering a declaration
  through a call or a call site so marked is `unsupported` (`IR.Callee.resolve`, `IR.exitStep`):
  the semantics has no non-local jump that would make it return a second time. A defined function
  returns at most once in the semantics, so on a definition, or a call to one, it changes nothing. -/
  returnsTwice : Bool := false
  /-- The positions of a declaration's parameters whose `captures(other, ret: r)` gives the return
  a provenance permission other than the other locations' (LangRef `captures`,
  `LangRef c46feed:1556-1575`). The front end joins the two into the parameter's `captures`
  (`Elab.elabCaptures`), so the environment may keep a pointer it may only return; the environment
  frame's return is `unsupported` when such a parameter has a pointer argument
  (`IR.capturesRetRefused?`). Set on declarations only (`Elab.capturesRetJoined`). -/
  capturesRetJoined : List Nat := []
  /-- LLVM infers no attribute for the function. On a declaration: it is `nobuiltin` or `optnone`,
  or carries `"no-builtins"` or a `"no-builtin-<name>"` string, so InferFunctionAttrs gives it none
  of the attributes it gives a C library name (`InferFunctionAttrs.cpp:29-31` at `llvmorg-23.1.6`;
  TargetLibraryInfo reads the strings per function, `TargetLibraryInfo.h:285-295`):
  `Decl.allocKindLib` is false. On a definition: it is `optnone` (FunctionAttrs leaves it out,
  `FunctionAttrs.cpp:2199-2200` at `llvmorg-23.1.3`, a function unchanged at 23.1.6), or its
  definition is not exact (`linkonce_odr`, `weak_odr`, or not `dso_local` under the
  `SemanticInterposition` module flag: `hasExactDefinition`, `:2158`):
  `Module.wrInferred` is false. The front end sets it; only those two read it. -/
  noInfer : Bool := false
  /-- `optnone`: no function pass runs on the definition (the pass manager skips it,
  `Passes/StandardInstrumentations.cpp:1039-1046` at `llvmorg-23.1.6`), nothing is inlined into it
  (`Analysis/InlineCost.cpp:3234`) and, being `noinline` (`LangRef c46feed:2600-2612`), it is
  inlined nowhere. The front end sets it; only `Module.allOptnone` reads it. -/
  optnone : Bool := false
  /-- A call site's return attributes under its `noalias`, carried with its function attributes to
  the environment frame of a declaration the environment runs (`IR.Code.siteAttrs`, set by
  `IR.beginCall`; `IR.EnvFrame.retAttrs` reads it): the result is drawn as under a declaration's
  `noalias`, null or a fresh block. `none` on a declaration, a definition and a call as written. -/
  siteRet : Option ParamAttrs := none
  deriving DecidableEq, Repr, Inhabited

/-- Both access rights hold (`MemoryEffects::operator&`): what both allow. -/
def Access.meet : Access → Access → Access
  | .readwrite, b => b
  | a, .readwrite => a
  | .read, .read => .read
  | .write, .write => .write
  | _, _ => .none

/-- Either access right (`MemoryEffects::operator|`): what either allows. -/
def Access.join : Access → Access → Access
  | .none, b => b
  | a, .none => a
  | .read, .read => .read
  | .write, .write => .write
  | _, _ => .readwrite

@[simp] theorem Access.join_readwrite (a : Access) : a.join .readwrite = .readwrite := by
  cases a <;> rfl

@[simp] theorem Access.readwrite_join (a : Access) : Access.join .readwrite a = .readwrite := by
  cases a <;> rfl

@[simp] theorem Access.join_self (a : Access) : a.join a = a := by cases a <;> rfl

@[simp] theorem Access.join_none (a : Access) : a.join .none = a := by cases a <;> rfl

@[simp] theorem Access.none_join (a : Access) : Access.join .none a = a := by cases a <;> rfl

/-- Both `memory(...)` attributes hold, kind by kind (`LangRef c46feed:2371-2374`; docs: attributes
and operand bundles, "Call site attributes"). -/
def MemEffects.meet (a b : MemEffects) : MemEffects :=
  { argmem := a.argmem.meet b.argmem, inaccessiblemem := a.inaccessiblemem.meet b.inaccessiblemem
    errnomem := a.errnomem.meet b.errnomem, other := a.other.meet b.other }

/-- **`memory(...)` tells an access based on a pointer argument apart** (`bindRoots` then roots the
pointer arguments, `needsRoot`): its `argmem` right differs from `other`'s, or covers some access
`errnomem` does not (an access to the `errno` object based on an argument counts under both,
`Act.errnoView`). -/
def MemEffects.argKinds (e : MemEffects) : Bool :=
  e.argmem != e.other || e.argmem.join e.errnomem != e.errnomem

@[simp] theorem MemEffects.argKinds_eq (e : MemEffects) :
    e.argKinds = (e.argmem != e.other || e.argmem.join e.errnomem != e.errnomem) := rfl

/-- **`memory(...)` tells an access based on a pointer argument apart, for a call whose arguments
point (`errnoArg`) or do not point to the running thread's `errno` object**: `argmem` differs from
`other`, or, when an argument points to the object, `argmem` covers some access `errnomem` does not.
A pointer stays in its block, so without such an argument no access based on one reaches the
object, and the `errnomem` disjunct of `argKinds` decides nothing (`bindRoots`). -/
def MemEffects.rootKinds (e : MemEffects) (errnoArg : Bool) : Bool :=
  e.argmem != e.other || errnoArg && e.argmem.join e.errnomem != e.errnomem

/-- With an argument at the `errno` object, `rootKinds` is `argKinds`. -/
@[simp] theorem MemEffects.rootKinds_true (e : MemEffects) : e.rootKinds true = e.argKinds := rfl

/-- Without an argument at the `errno` object, `rootKinds` compares `argmem` with `other` alone. -/
@[simp] theorem MemEffects.rootKinds_false (e : MemEffects) :
    e.rootKinds false = (e.argmem != e.other) := by
  simp [MemEffects.rootKinds]

/-- A `memory(...)` that does not tell `argmem` apart (`argKinds`) does not for any call. -/
theorem MemEffects.rootKinds_of_argKinds {e : MemEffects} (h : e.argKinds = false) (b : Bool) :
    e.rootKinds b = false := by
  cases b
  · simp only [rootKinds_false]
    simp only [argKinds_eq, Bool.or_eq_false_iff] at h
    exact h.1
  · exact h

/-- With `argmem` equal to `other`, no call's `memory(...)` tells `argmem` apart without an argument
at the `errno` object. -/
theorem MemEffects.rootKinds_false_of_eq {e : MemEffects} (h : e.argmem = e.other) :
    e.rootKinds false = false := by
  simp [h]

/-- A `memory(...)` that tells `argmem` apart for one call (`rootKinds`) does at all (`argKinds`). -/
theorem MemEffects.argKinds_of_rootKinds {e : MemEffects} {b : Bool} (h : e.rootKinds b = true) :
    e.argKinds = true := by
  cases b
  · simp only [rootKinds_false] at h
    simp [h]
  · exact h

/-- **`rootKinds` is `argKinds` for every call** when it is without an argument at the `errno`
object: every `memory(...)` but one that gives `argmem` the right of `other` and some access
`errnomem` does not have, such as `memory(readwrite, errnomem: none)`. -/
theorem MemEffects.rootKinds_eq {e : MemEffects} (h : e.rootKinds false = e.argKinds) (b : Bool) :
    e.rootKinds b = e.argKinds := by
  cases b
  · exact h
  · rfl

/-- The access right of a `memory(...)` that gives every location kind the same one (`none`,
`read`, `write`, `readwrite`, the default); `none` when the kinds differ. Telling the kinds apart
(`argmem` from `other`) needs "based on" provenance, which the memory model does not have. -/
def MemEffects.uniform? (e : MemEffects) : Option Access :=
  if e.argmem = e.other ∧ e.inaccessiblemem = e.other ∧ e.errnomem = e.other then some e.other
  else none

/-- Both attribute lists hold: the call site's and the callee's (`LangRef c46feed:1325-1326`; docs:
attributes and operand bundles, "Call site attributes"). The allocator facts `allocSize` and
`allocFamily` are the callee's `a` alone: dropping a call site's only gives the environment more
results; `allocZeroed`, `allocRealloc`, `allocNew`, `allocFree` and `noCreatePoison` hold when
either side's does (the result is exact, or `unsupported`, under either). -/
def FnAttrs.meet (a b : FnAttrs) : FnAttrs where
  mem := a.mem.meet b.mem
  mustprogress := a.mustprogress || b.mustprogress
  nounwind := a.nounwind || b.nounwind
  willreturn := a.willreturn || b.willreturn
  noreturn := a.noreturn || b.noreturn
  nofree := a.nofree || b.nofree
  nosync := a.nosync || b.nosync
  nocallback := a.nocallback || b.nocallback
  speculatable := a.speculatable || b.speculatable
  norecurse := a.norecurse || b.norecurse
  convergent := a.convergent || b.convergent
  allocSize := a.allocSize
  allocFamily := a.allocFamily
  allocZeroed := a.allocZeroed || b.allocZeroed
  allocRealloc := a.allocRealloc || b.allocRealloc
  allocNew := a.allocNew || b.allocNew
  allocFree := a.allocFree || b.allocFree
  noCreatePoison := a.noCreatePoison || b.noCreatePoison
  fpEnvNonDefault := a.fpEnvNonDefault || b.fpEnvNonDefault
  returnsTwice := a.returnsTwice || b.returnsTwice
  capturesRetJoined :=
    a.capturesRetJoined ++ b.capturesRetJoined.filter (!a.capturesRetJoined.contains ·)
  noInfer := a.noInfer || b.noInfer
  optnone := a.optnone || b.optnone
  siteRet := a.siteRet.or b.siteRet

/-- `tail`/`musttail`/`notail` markers. Only `musttail` constrains the program (it must be
followed by a `ret` of its result, checked by `Func.wf`); the others are hints. -/
inductive TailKind where
  | none | tail | musttail | notail
  deriving DecidableEq, Repr, Inhabited

/-- Value metadata on a `load` result or a call's return value (LangRef "`range` Metadata",
"`nonnull`", "`noundef`", "`align`" under `load`). A violation makes the value poison, or is
UB with `noundef` (docs: memory access and addressing operations, "Metadata on a load"; attributes
and operand bundles, "Value checks"). The front end must keep them: dropping one removes poison or
UB, which is unsound for safety (docs: reading a module, "What the front end refuses"). `range` is a
union of half-open `[lo, hi)` intervals (wrapping as in LangRef); `nonnull`/`align` apply to pointer
values only (`Func.wf` checks it). -/
structure ValMd where
  range : Option (List (Int × Int)) := none
  nonnull : Bool := false
  noundef : Bool := false
  align : Option Nat := none
  /-- `!nofpclass` on a load (`LangRef c46feed:7886-7910`), as the `nofpclass` attribute
  (`ParamAttrs.nofpclass`): a loaded value in an excluded class is poison. -/
  nofpclass : Option (FTy × BitVec 10) := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Atomics (docs: memory model and atomic orderings, "Which atomic accesses are modelled") -/

/-- An atomic ordering (LangRef "Atomic Memory Ordering Constraints", `LangRef c46feed:4186-4290`).
Not named `Ordering`, which is core's result of a comparison. On one thread every ordering reads and
writes as the plain access does; the orderings matter to the concurrent bindings, which read them
off the access's label (`IR/Concurrency/Label.lean`), to `nosync` (`nosyncLate`) and to progress
(`Atomic.countsAs`). -/
inductive AtomicOrd where
  | unordered | monotonic | acquire | release | acqRel | seqCst
  deriving DecidableEq, Repr, Inhabited

/-- `syncscope("…")` (`LangRef c46feed:4292-4312`): `system` when absent (every thread),
`singleThread` for `syncscope("singlethread")` (the thread itself and its signal handlers), and a
target-specific scope by name. The front end refuses `target` on every target (`Elab.elabScope`:
x86-64 defines none, and nvptx64's are not in the semantics); the constructor keeps the syntax for
the GPU targets (docs: memory model and atomic orderings, "Synchronisation scopes and
unordered"). -/
inductive SyncScope where
  | system | singleThread
  | target (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- The atomic part of an access: its ordering and its scope. A non-atomic access has none
(`Option Atomic` on `load` and `store`). -/
structure Atomic where
  ord : AtomicOrd
  scope : SyncScope := .system
  deriving DecidableEq, Repr, Inhabited

/-- The ordering may make the access synchronise with another thread: stronger than `monotonic`
(LangRef `nosync`: "synchronization is considered possible in the presence of `atomic` accesses
that enforce an order, thus not "unordered" and "monotonic"", `LangRef c46feed:2552-2554`), at a
scope other than the thread alone (`syncscope("singlethread")` synchronises only with the thread's
own signal handlers, `LangRef c46feed:4294-4298`). -/
def Atomic.maySync (a : Atomic) : Bool :=
  a.scope != .singleThread && match a.ord with
    | .unordered | .monotonic => false
    | .acquire | .release | .acqRel | .seqCst => true

/-- The `atomicrmw` operations the semantics covers (LangRef `atomicrmw`, `LangRef
c46feed:12753-12776`, `:12810-12832`): every integer one, `xchg`, and the floating-point `fadd` and
`fsub`, the two whose result the scalar IEEE layer computes (`fbinCands`). `fmax`, `fmin`,
`fmaximum`, `fminimum`, `fmaximumnum` and `fminimumnum`, the operations of the `llvm.maxnum`
family of intrinsics (`FMinMax`, `IR.FP.minMax`), are not covered as `atomicrmw` operations: the
front end refuses them. -/
inductive RmwOp where
  | xchg | add | sub | and | nand | or | xor | max | min | umax | umin
  | uincWrap | udecWrap | usubCond | usubSat
  | fadd | fsub
  deriving DecidableEq, Repr, Inhabited

/-- A call argument: its type (written at the call site; for a variadic callee the extra
arguments have no other source of type), value and call-site attributes. -/
structure Arg where
  ty : Ty
  val : Opd
  attrs : ParamAttrs := {}
  deriving Repr, Inhabited

/-- A call site (LangRef `call`, docs: calls, "Calls at another type"). `fty` is the call's function
type: for direct calls it must equal the callee's, for indirect calls it is the only type
information. -/
structure Call where
  callee : Callee
  fty : FnTy
  args : List Arg
  attrs : FnAttrs := {}
  retAttrs : ParamAttrs := {}
  tail : TailKind := .none
  /-- Metadata on the returned value (`!range` on a call). -/
  md : ValMd := {}
  /-- The call's calling convention; `none` is C. It must equal the callee's (`Decl.cc`), else
  the call is UB. -/
  cc : Option CallConv := none
  deriving Repr, Inhabited

/-- Instructions of the supported fragment; each defines one slot of the scope (`Val.unit` when
its result type is `void`). Integer arithmetic, `icmp`, `select`, `freeze`, casts and the vector
instructions take scalars and vectors.

Every operand has a **declared type** written in the instruction, as in LLVM's textual syntax
(`Inst.opdTys`): the checker compares it with the operand's type, and the semantics may rely on
it. Integer operands whose width LLVM leaves free (vector and `alloca` counts, `getelementptr`
indices) carry their width.

Floating-point arithmetic, `fneg` and `fcmp` are scalar (`f` is the format); FP conversions take
the types they convert between. `va_arg` is not represented: the front end rejects it (docs: limits,
"Constructs out of scope").

Atomics (docs: memory model and atomic orderings, "Which atomic accesses are modelled"): `load` and
`store` carry their atomic part (`none` for a plain access); the read-modify-writes `cmpxchg` and
`atomicrmw` and the `fence` are their own constructors. Their accesses are scalar: the front end
refuses vector and `elementwise` atomics. -/
inductive Inst where
  /-- Integer arithmetic on `iN` (`w` is `N`), or lane-wise on `<n x iN>` when `lanes` is `some n`
  (`Ty.intOrVec`). A pattern on `bin` must name `lanes` (`..` or a variable): a pattern of five
  arguments only matches the scalar case. -/
  | bin (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Opd) (lanes : Option Nat := none)
  /-- `t` is the operand type (`iN`, `ptr`, or a vector of them). -/
  | icmp (pred : ICmpPred) (samesign : Bool) (t : Ty) (a b : Opd)
  | cast (op : CastOp) (fl : CastFlags) (src dst : Ty) (a : Opd)
  /-- `fadd`, `fsub`, `fmul`, `fdiv`, `frem` on format `f`. `contr`: the contractions the
  instruction may compute instead (`Contraction`), from its `contract` flag and that of the
  instructions it reads; empty without the flag. A pattern on `fbin` must name it (`..` or a
  variable): a wildcard-free pattern of five arguments only matches the empty list. -/
  | fbin (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Opd) (contr : List Contraction := [])
  /-- `fneg`: flips the sign bit, not a math operation (`LangRef c46feed:4367-4370`). -/
  | fneg (fl : FFlags) (f : FTy) (a : Opd)
  /-- `fcmp` on format `f`; the result is an `i1`. -/
  | fcmp (pred : FCmpPred) (fl : FFlags) (f : FTy) (a b : Opd)
  /-- An FP conversion from `src` to `dst`; `nneg` is `uitofp`'s (`LangRef c46feed:13429-13430`). -/
  | fcast (op : FCastOp) (fl : FFlags) (nneg : Bool) (src dst : Ty) (a : Opd)
  /-- `select condTy c, t a, t b`: `condTy` is `i1`, or `<n x i1>` for a vector `t`. -/
  | select (condTy t : Ty) (c a b : Opd)
  | freeze (t : Ty) (a : Opd)
  /-- `t` is the aggregate type; `idxs` the constant path. -/
  | extractValue (t : Ty) (a : Opd) (idxs : List Nat)
  /-- `insertvalue t a, et v, idxs`: `et` is the type at the end of the path. -/
  | insertValue (t : Ty) (a : Opd) (et : Ty) (v : Opd) (idxs : List Nat)
  /-- `t` is the vector type; the index is an `i(iw)`. -/
  | extractElement (t : Ty) (v : Opd) (iw : Nat) (idx : Opd)
  | insertElement (t : Ty) (v elt : Opd) (iw : Nat) (idx : Opd)
  /-- `t` is the operand vector type; `none` in the mask is a `poison` lane. -/
  | shuffleVector (t : Ty) (a b : Opd) (mask : List (Option Nat))
  /-- `bitextract t, bt src, i32 off` (`LangRef c46feed:11944-11990`): the bits
  `[off, off + bits t)` of the value `src` of the byte type `bt`, as a value of type `t` (an
  integer, floating-point, pointer or byte type) "as if by a `bitcast`". -/
  | bitextract (t bt : Ty) (src off : Opd)
  /-- `bitinsert bt base, t v, i32 off` (`LangRef c46feed:11992-12037`): the value `base` of the byte
  type `bt` with its bits `[off, off + bits t)` replaced by those of `v`. -/
  | bitinsert (bt t : Ty) (base v off : Opd)
  /-- `alloca t, i(cw) count, align a`. `startsDead`: the alloca's own result is an operand of some
  `llvm.lifetime.start` of the function, so the object starts dead (`LangRef c46feed:12338-12339`);
  recorded by the front end from the SSA names (a de Bruijn level is shared by sibling blocks). -/
  | alloca (t : Ty) (cw : Nat) (count : Opd) (align : Nat) (startsDead : Bool := false)
  /-- `atomic`: the ordering and scope of a `load atomic` (`LangRef c46feed:12384-12389`); `sp`:
  the space of the pointer operand's type and the `!noalias.addrspace` ranges (`AccSpace`). -/
  | load (t : Ty) (ptr : Opd) (align : Nat) (volatile : Bool) (md : ValMd := {})
      (atomic : Option Atomic := none) (sp : AccSpace := {})
  /-- `atomic`: the ordering and scope of a `store atomic` (`LangRef c46feed:12522-12528`); `sp` as
  for `load`. -/
  | store (t : Ty) (v ptr : Opd) (align : Nat) (volatile : Bool) (atomic : Option Atomic := none)
      (sp : AccSpace := {})
  /-- `cmpxchg [weak] [volatile] ptr p, t cmp, t new [syncscope] success failure, align a`
  (`LangRef c46feed:12649-12734`): yields `{ t, i1 }`, the value read and whether `new` was
  written. `t` is an integer or a pointer type. `sp` as for `load`: LangRef attaches
  `!noalias.addrspace` to `cmpxchg` and `atomicrmw` (`LangRef c46feed:9263-9267`). -/
  | cmpxchg (t : Ty) (ptr cmp new : Opd) (align : Nat) (weak volatile : Bool)
      (success failure : AtomicOrd) (scope : SyncScope) (sp : AccSpace := {})
  /-- `atomicrmw [volatile] op ptr p, t v [syncscope] ordering, align a`
  (`LangRef c46feed:12736-12841`): yields the value read. `sp` as for `cmpxchg`. -/
  | atomicrmw (op : RmwOp) (t : Ty) (ptr v : Opd) (align : Nat) (volatile : Bool) (atomic : Atomic)
      (sp : AccSpace := {})
  /-- `fence [syncscope] ordering` (`LangRef c46feed:12593-12646`): no access, only the ordering
  its label carries. -/
  | fence (atomic : Atomic)
  /-- Scalar `getelementptr`: `base` is a `ptr addrspace(as)`, and so is the result; each index is
  an `iN` with its width `N`. Every supported space indexes at 64 bits (`Target.uniform`), so the
  address computation does not read `as`; `inbounds` off the null pointer does (`IR.gep`: another
  space's null may designate an object). -/
  | gep (fl : GepFlags) (srcTy : Ty) (base : Opd) (idxs : List (Nat × Opd)) (as : AddrSpace := 0)
  | call (c : Call)
  deriving Repr, Inhabited

/-- A control-flow edge: the target block and its phi values, read in the source scope. -/
structure Jump where
  target : Label
  args : List Opd
  deriving Repr, Inhabited

/-- Block terminators.

* `invoke`: the normal jump's arguments are read in the source scope extended by the call's
  result (at level `scope length`, `Val.unit` for `void`), so the normal target receives the
  result as a parameter. The unwind target is a landing-pad block; it receives the exception
  payload as its **first** parameter, followed by the unwind jump's arguments.
* `indirectbr`: each possible target is a full `Jump` (LangRef allows phis in the targets), the
  address selects one; an address that is not a listed `blockaddress` is UB. -/
inductive Term where
  | br (j : Jump)
  | condBr (c : Opd) (t f : Jump)
  | switch (w : Nat) (c : Opd) (dflt : Jump) (cases : List (BitVec w × Jump))
  | ret (v : Option Opd)
  | invoke (c : Call) (normal unwind : Jump)
  | resume (e : Opd)
  | unreachable
  | indirectbr (addr : Opd) (targets : List Jump)
  deriving Repr, Inhabited

/-! ## Blocks, functions, modules -/

/-- A `landingpad` clause. `filter` clauses are rejected by the front end. -/
inductive CatchClause where
  /-- `catch ptr @typeinfo`. -/
  | typeinfo (g : GlobalId)
  /-- `catch ptr null`. -/
  | all
  deriving DecidableEq, Repr, Inhabited

/-- The `landingpad` of an unwind target. Its result (the payload, usually `{ ptr, i32 }`) is the
block's first parameter. -/
structure LandingPad where
  cleanup : Bool
  catches : List CatchClause
  deriving DecidableEq, Repr, Inhabited

/-- A basic block (docs: reading a module, "The core syntax").

* `idom`: the claimed immediate dominator (`none` only for the entry block), a certificate.
* `inherit`: how many slots of the idom's final scope this block sees; equals the idom's scope
  length (`Func.wf` checks it), cached so that the semantics needs no dominator tree.
* `params`: the landing-pad payload (if `landing` is set), then the phis.
* The scope of `term` is `inherit + params.length + insts.length` slots. -/
structure Block where
  idom : Option Label
  inherit : Nat
  params : List Ty
  insts : List Inst
  term : Term
  landing : Option LandingPad := none
  deriving Repr, Inhabited

/-- An external function: a name, a type and the attributes the caller may rely on. -/
structure Decl where
  name : String
  ty : FnTy
  /-- Positional; missing entries mean no attribute. -/
  paramAttrs : List ParamAttrs := []
  retAttrs : ParamAttrs := {}
  attrs : FnAttrs := {}
  /-- The function's calling convention; `none` is C. -/
  cc : Option CallConv := none
  deriving Repr, Inhabited

/-- A defined function: its declaration (the contract it must prove, docs: attributes and operand
bundles, "Value checks") and its body. The entry block is `blocks[0]`; its parameters are the
function's. -/
structure Func extends Decl where
  /-- `personality ptr @p`, required when the body has a landing pad. -/
  personality : Option Const := none
  blocks : Array Block
  /-- The unreachable blocks of the source whose address is taken (`blockaddress`), which the
  front end drops: they keep the labels `blocks.size ..< blocks.size + deadLabels`, which have an
  address and no code (an `indirectbr` lists only reachable blocks, so one to them is UB). -/
  deadLabels : Nat := 0
  deriving Repr, Inhabited

/-- The labels that have an address: the blocks, then the dropped address-taken ones. -/
def Func.addrCount (fn : Func) : Nat := fn.blocks.size + fn.deadLabels

/-- A global variable; `init = none` is an external one. -/
structure Global where
  name : String
  ty : Ty
  /-- Its block is read-only: a `constant`, or a global of a read-only space of the module's
  target (`Target.readOnly`; the front end sets it, the checker requires it,
  `Global.spaceOk`), where a store is UB. -/
  isConst : Bool
  init : Option Const
  align : Option Nat := none
  /-- `unnamed_addr`/`local_unnamed_addr` (LangRef "Global Variables"): the address is not
  significant. A constant so marked may be merged with an equal constant or duplicated, so its
  address is not a function of the program; observing it is `unsupported` (`Mem.unnamedAt`). -/
  unnamedAddr : Bool := false
  /-- `linkonce_odr`/`weak_odr` (LangRef "Linkage Types"): the linker may keep another module's
  equivalent definition instead, so only the ABI alignment of its type is known when it has no
  `align` (`Global.blockAlign`). -/
  odr : Bool := false
  /-- Placed in a named section (`section "…"`): LLVM gives it exactly its `align` there, and raises
  an `align` below its type's ABI alignment elsewhere (`Global.blockAlign`). -/
  inSection : Bool := false
  /-- The global's address space (`addrspace(n)`), its block's home (`Fixed.space`). -/
  space : AddrSpace := 0
  /-- How its object is given (`GlobalKind`): `plain` but in the GPU mode, where the launch gives
  externally initialised contents, the built-in variables and dynamic shared memory. -/
  kind : GlobalKind := .plain
  deriving Repr, Inhabited

/-- A kernel of a GPU module (docs: threads and GPU launches, "GPU kernels in the front end"): the
defined function `fn`, of the calling convention `ptx_kernel` (`ptxKernelCC`), which the host's
launch enters once per thread of a grid and no call enters, and its launch annotations. -/
structure Kernel where
  /-- The kernel's definition. -/
  fn : FnId
  /-- Its `"nvvm.reqntid"` and `"nvvm.maxntid"` annotations. -/
  launch : LaunchBounds := {}
  deriving DecidableEq, Repr, Inhabited

structure Module where
  globals : Array Global := #[]
  decls : Array Decl := #[]
  funcs : Array Func := #[]
  /-- The defined functions marked `unnamed_addr`/`local_unnamed_addr`: identical functions may
  be merged (LangRef "Functions"), so their addresses are not observable (`Mem.unnamedAt`). -/
  unnamedFns : List FnId := []
  /-- The module's target (its `target triple`), which fixes its address spaces
  (`IR/Target.lean`). The checker admits only the target's spaces (`Module.spacesOk`); the
  memory's rules are the table's on every supported target (`Target.reaches_eq`), and the
  semantics reads it only for the K&R calls x86-64 defines (`Call.knrOk`). -/
  target : Target := .x86
  /-- The kernels (GPU mode, `Kernel`): exactly the definitions of calling convention
  `ptx_kernel`, in the order of `funcs` (`Module.gpuOk`). Empty outside the `nvptx64` target. -/
  kernels : List Kernel := []
  /-- The blocks (definition, label) whose terminator carries `!llvm.loop` with
  `llvm.loop.mustprogress`, as written. Only a flagged block that ends a back edge makes a loop owe
  progress (`Module.mpLoop`, `IR/Syntax/Loop.lean`): LLVM reads the metadata on a loop's latches.
  A side table rather than a field of `Block` or `Func`, whose constructors the program logic
  matches by position. -/
  mpLatches : List (FnId × Label) := []
  /-- The headers (definition, label) of the loops a flagged latch would make owe progress whose
  loop identifier LLVM does not find: their latches carry different `!llvm.loop` nodes, or the
  flagged node does not refer to itself (`Loop::getLoopID`). Whether such a loop owes progress is
  open (LangRef attaches the property to a branch, `LangRef c46feed:8196-8198`): it owes under the
  reading with more UB only (`Module.openHeaders`, `IR.loopAtR`), so a violation in it is a run the
  readings do not decide. A side table, as `mpLatches`. -/
  mpOpen : List (FnId × Label) := []
  /-- The globals of `internal` or `private` linkage that nothing outside the module names
  (`Elab.localSyms`: no alias or ifunc of another linkage refers to them, and `@llvm.used` and
  `@llvm.compiler.used` do not list them): the environment cannot name them ("This corresponds to
  the notion of the `static` keyword in C", `LangRef c46feed:224-227`). A side table, as
  `mpLatches`. The blocks of the other globals, of the definitions not in `localFns` and of the
  declarations are those the environment can name (`Module.namedBlocks`, `Addrs.named`): they
  escape at each environment step (`Mem.envEscape`), and a local one only through its address
  (docs: calls, "Blocks the environment can name"). -/
  localGlobals : List GlobalId := []
  /-- The definitions of `internal` or `private` linkage that nothing outside the module names,
  as for `localGlobals`: the environment calls one back only once its address has escaped, or while
  a live external call holds it (`exportedFns`). -/
  localFns : List FnId := []
  deriving Repr, Inhabited

/-- **Every definition of the module is `optnone`** (`FnAttrs.optnone`): no function pass and no
inlining transforms any of its code, so none moves, merges or deletes an `inttoptr` or a
`ptrtoint` in it (`StG.exposedRes`, which refuses exposure's answer into a stack or heap block
otherwise; docs: pointers, "Resolving a pointer made from an integer"). True of a module without
definitions. -/
def Module.allOptnone (m : Module) : Bool := m.funcs.all (·.attrs.optnone)

/-- The kernel entry of definition `f`, if it is a kernel (`Module.kernels`). -/
def Module.kernel? (m : Module) (f : FnId) : Option Kernel := m.kernels.find? (·.fn == f)

/-! ## Result types -/

/-- The landing-pad payload type: `{ ptr, i32 }`, the exception pointer and the selector of the
Itanium C++ ABI, the only personality Clang emits on x86-64 (docs: modules and global values, "The
two targets"). Every landing pad receives it as its first parameter and every `resume` takes it. -/
def Ty.lpad : Ty := .struct false [.ptr, .int 32]

/-- The type of field `i` of an aggregate. -/
def Ty.field? : Ty → Nat → Option Ty
  | .struct _ fs, i => fs[i]?
  | .arr n t, i => if i < n then some t else none
  | _, _ => none

/-- The type at the end of an `extractvalue`/`insertvalue` path. -/
def Ty.path? (t : Ty) : List Nat → Option Ty
  | [] => some t
  | i :: is => (t.field? i).bind (·.path? is)

/-- The element type of a vector; junk `void` for other types (the checker rejects those). -/
def Ty.vecElt : Ty → Ty
  | .vec _ t => t
  | _ => .void

/-- `i1`, or `<n x i1>` for a vector `t`: the result shape of `icmp` and of vector selects. -/
def Ty.boolLike : Ty → Ty
  | .vec n _ => .vec n (.int 1)
  | _ => .int 1

/-- `iN`, or `<n x iN>` when `lanes` is `some n`: the operand and result type of an integer
arithmetic instruction. -/
@[simp] def Ty.intOrVec (w : Nat) : Option Nat → Ty
  | none => .int w
  | some n => .vec n (.int w)

/-- The type of the slot an instruction defines: `void` for `store` and void calls. Total: when
the instruction's own annotations are inconsistent (an `extractvalue` path that does not exist, a
vector instruction on a non-vector) the result is junk, and the checker rejects the
instruction. -/
def Inst.resultTy : Inst → Ty
  | .bin _ _ w _ _ n => .intOrVec w n
  | .icmp _ _ t _ _ => t.boolLike
  | .cast _ _ _ dst _ => dst
  | .fbin _ _ f _ _ _ | .fneg _ f _ => .fp f
  | .fcmp .. => .int 1
  | .fcast _ _ _ _ dst _ => dst
  | .select _ t .. | .freeze t _ | .insertValue t .. | .insertElement t .. | .load t .. => t
  | .extractValue t _ is => (t.path? is).getD .void
  | .extractElement t .. => t.vecElt
  | .shuffleVector t _ _ mask => .vec mask.length t.vecElt
  | .bitextract t .. | .bitinsert t .. => t
  | .alloca .. => .ptr
  | .gep _ _ _ _ as => .ptr as
  | .store .. | .fence _ => .void
  | .cmpxchg t .. => .struct false [t, .int 1]
  | .atomicrmw _ t .. => t
  | .call c => c.fty.ret

/-- The operands of a call with their declared types: the callee pointer of an indirect call,
then the arguments. -/
def Call.opdTys (c : Call) : List (Opd × Ty) :=
  (match c.callee with | .indirect p => [(p, .ptr)] | _ => []) ++ c.args.map fun a => (a.val, a.ty)

/-- The operand of a contracted multiply-add at its declared type: the format it is read at. -/
def FmaOpd.opdTy (o : FmaOpd) (f : FTy) : Opd × Ty := (o.o, .fp (o.src.getD f))

/-- The operands of a contraction of an instruction of format `f`, with their declared types. -/
def Contraction.opdTys (c : Contraction) (f : FTy) : List (Opd × Ty) :=
  [c.a.opdTy f, c.b.opdTy f, c.c.opdTy f] ++ (c.guard.map fun g => (g.1, .int 1)).toList

/-- The operands of an instruction with the types it declares for them (docs: reading a module, "The
checker"). The checker requires each operand to have its declared type; the soundness theorem
(`IR.Syntax.Sound`) turns this into "every read yields a value of the declared type". -/
def Inst.opdTys : Inst → List (Opd × Ty)
  | .bin _ _ w a b n => [(a, .intOrVec w n), (b, .intOrVec w n)]
  | .icmp _ _ t a b => [(a, t), (b, t)]
  | .cast _ _ src _ a => [(a, src)]
  | .fbin _ _ f a b cs => [(a, .fp f), (b, .fp f)] ++ cs.flatMap (·.opdTys f)
  | .fcmp _ _ f a b => [(a, .fp f), (b, .fp f)]
  | .fneg _ f a => [(a, .fp f)]
  | .fcast _ _ _ src _ a => [(a, src)]
  | .select ct t c a b => [(c, ct), (a, t), (b, t)]
  | .freeze t a => [(a, t)]
  | .extractValue t a _ => [(a, t)]
  | .insertValue t a et v _ => [(a, t), (v, et)]
  | .extractElement t v iw idx => [(v, t), (idx, .int iw)]
  | .insertElement t v elt iw idx => [(v, t), (elt, t.vecElt), (idx, .int iw)]
  | .shuffleVector t a b _ => [(a, t), (b, t)]
  | .bitextract _ bt src off => [(src, bt), (off, .int 32)]
  | .bitinsert bt t base v off => [(base, bt), (v, t), (off, .int 32)]
  | .alloca _ cw count _ _ => [(count, .int cw)]
  | .load _ p _ _ _ _ sp => [(p, .ptr sp.via)]
  | .store t v p _ _ _ sp => [(v, t), (p, .ptr sp.via)]
  | .gep _ _ base idxs as => (base, .ptr as) :: idxs.map fun (w, o) => (o, .int w)
  | .cmpxchg t p c n .. => [(p, .ptr), (c, t), (n, t)]
  | .atomicrmw _ t p v .. => [(p, .ptr), (v, t)]
  | .fence _ => []
  | .call c => c.opdTys

end LLVM2Lean.IR
