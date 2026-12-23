import Equiv.Fragment

/-!
# Fragments F2 to F6: deciders

Decidable, **syntactic and conservative** predicates on Vellvm's AST (`Equiv.Fragment.Prog`) for
the fragments F2 to F6 of `CLAIMS.md`'s table. They extend `Equiv.Fragment`'s F1
(`f1fr?`): every helper below is `Fragment`'s helper
**or** a clause guarded by the fragment level `k` (`2 ≤ k`, `3 ≤ k`, …), so the delta of each
fragment is one visible clause, and the fragments are cumulative by construction
(`F1fr ⊆ F2fr ⊆ … ⊆ F6fr`: proved in `Equiv/FragmentXMono.lean`, `fxfr?_mono` and
`f1fr?_f2fr?`). This is the only copy of the logic: the `Prop` fragments `InF2` …
`InF6fr` are defined from it in `Equiv/FragmentXMono.lean`.

`fxfr? k fr p`: the program `p` is in F`k` (`2 ≤ k ≤ 6`), with `freeze` allowed iff `fr` (the `…fr`
fragments of the E2 statements at a fixed oracle, as for F0fr/F1fr: D-0037). `f2? … f6?` are
`fxfr? k false`, `f2fr? … f6fr?` take `fr`.

As in `Equiv.Fragment`, well-typedness and SSA come from `Corr`, not from these checkers: they only
say which *constructs* may appear. Everything not listed is outside. Common to every level (from
F0/F1, unchanged): no `mustprogress`/`willreturn` (D-0035, `inertFnAttr`/`inertGroup`), no
parameter or return attributes on definitions and calls (D-0013, D-0014, D-0015, D-0017, D-0022,
D-0023, D-0024, D-0025, D-0029, D-0030, D-0031, D-0032), no metadata but Vellvm's source positions
(`mdOk`: no `!tbaa` D-0018, no `!noundef` D-0016, no `!llvm.loop`), no constant expressions
(operands are atoms: D-0010), no fast-math flags anywhere (D-0034, and `contract`, D-0040's
candidate), no named types (`TYPE_Identified`), no packed structs, no indirect calls.

## F2: aggregates and vectors (`opF2`, `atomX`, `tyOk`)
Types: `[n x t]`, `{t, …}` and `<n x iN>` of the fragment's types, in every register position
(parameters, results, φ, `select`). Atoms: struct, array and vector literals of atoms,
`zeroinitializer`, `c"…"`. Operations: `extractvalue`, `insertvalue`, `extractelement`,
`insertelement`, `shufflevector`, and the vector forms of F0's `ibinop`, `icmp`, `trunc`/`zext`/
`sext` and `select` (`i1` or `<n x i1>` condition). Excluded: FP vectors (LLVM2Lean's front end
rejects FP vector arithmetic), vectors of pointers. D-0006 (`{i8, i128}` layout) and
D-0015 (`range` on a vector parameter) do not apply: no memory, no parameter attributes.

## F3: stack memory (`opF3`, `instrF3`, `memTyOk`, `accessAnnOk`)
`alloca` (annotation `align` only: no `inalloca`, no element count, D-0036), `load` and `store`
(exactly the annotations `align a` with `a ∈ {1, 2, 4, 8}`: no `volatile`/atomic D-0031, no
metadata), `getelementptr` with any flags, and the pointer type `ptr` in registers (parameters,
φ, `select`, call arguments, `getelementptr`'s base). The **memory types** (`memTyOk`: what
`alloca`, `load`, `store`, `getelementptr` and globals name) are `i8`, `i16`, `i32`, `i64` (no
`i1`, `i24`, `i128`, …), arrays, structs and integer vectors of them, then `float`/`double` (F5)
and `ptr` (F6 only). Excluded, with the entries it keeps out:
* non-byte-sized and wide memory types: D-0012, D-0016 (non-byte-sized loads), D-0026 (`i24`
  store size), D-0006 (`i128` field layout);
* an access without `align`: D-0003 (Vellvm does not check it, LLVM2Lean checks the ABI alignment);
  an `align` above 8: D-0039 (with F4's `malloc`, 8-aligned in Vellvm);
* pointers in memory and pointer results (`memTyOk`, `protoX`: `ptr` is neither stored, loaded,
  nor returned, nor part of a returned aggregate, below F6). So an `alloca`'s address never
  outlives its frame (D-0001: a load of a callee's returned `alloca`) and pointer bytes are never
  read as integers (the integer reading of an address, D-0020, is F6's);
* `tail` calls in a function that has an `alloca` (D-0021: the callee reads the caller's
  `alloca`); `musttail` is excluded everywhere;
* `ptrtoint`, `inttoptr`, `icmp` on pointers, `bitcast` (F6, or never for `bitcast`);
* `llvm.lifetime.*` (D-0028): not a declaration F4 allows.
Inside F3, to be justified by the F3 statement rather than the decider:
* D-0007 (`getelementptr inbounds` out of its object: poison in LLVM2Lean only): flags are allowed
  so F3's E1 needs the run hypothesis "no `inbounds` step leaves its object", or the
  statement is one-directional (LLVM2Lean UB refined by Vellvm's value);
* D-0009 (alignment checked at Vellvm's one address, over every layout by LLVM2Lean):
  both-allowed, E2/E3.
* D-0045 (an access at an address that a non-`inbounds` `getelementptr` moved out of
  [0, 2^64): Vellvm's addresses are unbounded integers, so its load finds no byte and is UB, while
  LLVM2Lean wraps and reads the byte): no decider clause, as for FreeOk. F3..F6 (and `fr`) take
  the run hypothesis **AccessInRange** on Vellvm's run: every byte address
  read or written by a memory operation (`load`, `store`, the source and destination of
  `llvm.memcpy`/`memmove`, and `llvm.memset`, each with nonzero length; and (F4+) the address
  passed to `free`) lies in [0, 2^64). It is decidable on the run, like FreeOk. Zero-size accesses
  are left out (Vellvm checks no byte there, D-0044). A gep that leaves the range and comes back
  is harmless in Vellvm (from Gep.lean:222-227 and Memory.lean:94-107).

## F4: globals, the heap, libc output (`tleF4`, `globalOk`, `declOk`, `callF4`)
Globals: an initialiser of atoms of a memory type; linkage, `unnamed_addr`, visibility and
preemption only (no `align` D-0002, no section, no address space, no `thread_local`), not
`externally_initialized`, not an alias; `constant` allowed. A global's address is an atom.
Declarations, each at its C/LLVM signature, without parameter attributes other than `immarg` and
without return attributes (so no `noalias` result, D-0022): `malloc` (`ptr (i64)`), `free`,
`puts`, `putchar`, `llvm.memcpy.p0.p0.i64|i32`, `llvm.memmove.p0.p0.i64|i32`,
`llvm.memset.p0.i64|i32` (Vellvm's `intrinsic_table`, overloaded names). Their calls:
* `malloc` of an integer literal `> 0` only (D-0004 `free(malloc(0))`, D-0005 two `malloc(0)`);
* `memcpy`/`memmove`/`memset` with `isvolatile` the literal `false`;
* the result of `puts`/`putchar` is never used (D-0019: Vellvm returns `i8 0` for `puts` and an
  `i8` for `putchar` at an `i32` call site).
* `puts`' argument is a global of the module, named directly (no `null`, `poison`, `alloca` or
  `malloc` block: `undef/io/puts_test1.ll` and `lib_uninit_string.ll` are outside Vellvm's scope,
  `lib_read_nullary_string.ll` and `lib_poison_argument.ll` UB on both sides; 7 corpus programs);
* below F6, and at F6 in a module with a `nofree` definition (`noNofreeDef`, D-0023),
  `free`'s argument is a local holding a `malloc` result syntactically (`freeOk`: a
  `@malloc` call, or a φ/`select` of such locals, no `getelementptr` between), which keeps out
  D-0042 (`free` of a pointer that is not a block's start: `lib_free_nullary_pointer.ll`,
  `lib_free_out_of_bound.ll`, 4 corpus programs). F6 keeps D-0042/D-0043.
A global's type has **no padding** (`padFree`, `layoutPF`): every struct field lies at its
alignment with no gap and no tail padding, under the common x86-64 layout; vectors only of a
power-of-two byte size. This keeps out D-0027 (a global initialiser's padding: poison in Vellvm,
zero in LLVM2Lean).
A module with a global keeps its **size bound** (`globalsSmallX`):
`lowBoundX p < 2^21`, 21 plus 16 per non-intrinsic declaration or definition
plus, per global, its alignment and byte size. Vellvm then places every global at an address `a`
with `a + 2·size < 2^63`, where LLVM2Lean's block (at most twice the size) fits (`GlobalsLow`), and
LLVM2Lean's `initModule` places every global and `argv` without `oom`
(`InitModuleNoOomF4.initModule_ret_inF4`). It keeps out D-0048's global variant (a `[2^47 x i8]`
global, `Differences.D0048Global`), which passes every other clause.
Inside F4, to be justified by the statement: D-0008 (a store to a `constant` global: defined in
Vellvm, UB in LLVM2Lean; F4's E1 needs "no write to a `constant` global", or is one-directional).

## F5: `float` and `double` (`opF5`)
`fadd`, `fsub`, `fmul`, `fdiv` (not `frem`: Vellvm makes no claim), `fneg`, `fcmp`,
`fptrunc`, `fpext`, `fptoui`, `fptosi`, `uitofp`/`sitofp` from at most 32 bits to `float` and at
most 64 bits to `double` (D-0033: Vellvm wraps wider integers), decimal and `0x` literals, all
**without fast-math flags** (D-0034 `nnan`/`ninf`; `contract`, D-0040's candidate). No FP vectors.
No FP intrinsics (`fabs`, `maxnum`, `minimum`: not declarations F4 allows).
A scalar `bitcast` between `i32`/`float` and `i64`/`double` (proved on both sides); no vector or
pointer `bitcast`.
Inside F5: D-0011 (the NaN payload of an operation on a signalling NaN): both-allowed; E2 differs
at `Orc.zero`, E3 holds. F5 is stated as E3: E1 fails when NaN bits reach control flow
(bitcast f2i, D-0011).

## F6: addresses (`opF6`, `memTyOk`, `protoX`)
`ptrtoint`, `inttoptr`, `icmp` on pointers; `ptr` in memory, in globals' types and as a result.
Inside F6: D-0020 (address-derived values: both-allowed, E3 reached with an oracle list), D-0039's
`heap_gap`/`heap_low4` (an address read as an integer: E3), D-0038 (an access through `inttoptr`
beyond its object: defined in Vellvm, UB in LLVM2Lean: run hypothesis), D-0001-like escapes of a
dead `alloca` through memory or an integer (run hypothesis), D-0003's reproducer (an access at an
`inttoptr` address: excluded here only when it has no `align`). D-0045-b (a wrapped pointer
stored and its bytes mixed by `llvm.memcpy` with its object's: Vellvm UB, no provenance; LLVM2Lean
defined): no decider clause; F6 and F6fr take the run hypothesis **StoreInRange** on Vellvm's run
(RunHypF6): at every Reach position, a `store` whose value has a
pointer leaf has that leaf's address in [0, 2^64). Bytes copied by `llvm.memcpy`/`memmove` are
covered by induction.
-/

namespace Equiv.FragX

open Equiv.Fragment Vellvm.Syntax.LLVMAst

/-! ## Types -/

/-- `ptr`. -/
def ptrTy : typ → Bool
  | TYPE_Pointer _ => true
  | _ => false

/-- `float` or `double` (F5). -/
def fpTy : typ → Bool
  | TYPE_FP FP_float | TYPE_FP FP_double => true
  | _ => false

/-- A vector of integers `<n x iN>` (F2). -/
def vecIntTy : typ → Bool
  | TYPE_Vector _ (TYPE_I _) => true
  | _ => false

/-- `<n x i1>`. -/
def vecI1Ty : typ → Bool
  | TYPE_Vector _ t => i1Ty t
  | _ => false

/-- `iN`, or `<n x iN>` from F2. -/
def intOrVec (k : Nat) (t : typ) : Bool := intTy t || (2 ≤ k && vecIntTy t)

mutual
/-- The register types of F`k`: `iN`; from F2 arrays, structs and integer vectors; from F3 `ptr`;
from F5 `float` and `double`. -/
def tyOk (k : Nat) : typ → Bool
  | TYPE_I _ => true
  | TYPE_Vector _ (TYPE_I _) => 2 ≤ k
  | TYPE_Array _ t => 2 ≤ k && tyOk k t
  | TYPE_Struct ts => 2 ≤ k && tyOkL k ts
  | TYPE_Pointer _ => 3 ≤ k
  | TYPE_FP FP_float | TYPE_FP FP_double => 5 ≤ k
  | _ => false
def tyOkL (k : Nat) : List typ → Bool
  | [] => true
  | t :: ts => tyOk k t && tyOkL k ts
end

/-- The integer widths memory may hold (D-0006, D-0012, D-0016, D-0026). -/
def byteWidth (sz : positive) : Bool := [8, 16, 32, 64].contains sz.toNat

mutual
/-- The memory types of F`k` (`alloca`, `load`, `store`, `getelementptr`'s source type, globals):
`i8`/`i16`/`i32`/`i64`, arrays, structs and integer vectors of them; from F5 `float`/`double`;
from F6 `ptr`. **No zero-size part** (D-0044): an array or vector has at least one element and a
struct at least one field, so every memory type has a positive store size. A zero-byte `load` or
`store` (`{}`, `[0 x i8]`) checks no block in Vellvm and is UB in LLVM2Lean through a dead, freed,
out-of-bounds or null pointer (D-0044). The clause applies wherever `memTyOk` does, so it also
excludes a zero-size `alloca` (`alloca {}`) and a `getelementptr` whose source type has a zero-size
part (`getelementptr [0 x i32], ptr %p, i64 0, i64 %i`), a global of such a type included. -/
def memTyOk (k : Nat) : typ → Bool
  | TYPE_I sz => byteWidth sz
  | TYPE_Vector n (TYPE_I sz) => n.toNat != 0 && byteWidth sz
  | TYPE_Array n t => n.toNat != 0 && memTyOk k t
  | TYPE_Struct ts => !ts.isEmpty && memTyOkL k ts
  | TYPE_Pointer _ => 6 ≤ k
  | TYPE_FP FP_float | TYPE_FP FP_double => 5 ≤ k
  | _ => false
def memTyOkL (k : Nat) : List typ → Bool
  | [] => true
  | t :: ts => memTyOk k t && memTyOkL k ts
end

mutual
/-- The `dtyp` of a memory type (`memTyOk`), without a type environment: `typ_to_dtyp` on the
types `memTyOk` accepts (`LowerF3.memDt_eq`). Used only to state `gepSizeOk` with Vellvm's own
`Store_size_dtyp`. -/
def memDt : typ → Vellvm.Syntax.DynamicTypes.dtyp
  | TYPE_I sz => .DTYPE_Base (.DTYPE_I sz)
  | TYPE_FP fp => .DTYPE_Base (.DTYPE_FP fp)
  | TYPE_Pointer _ => .DTYPE_Base .DTYPE_Pointer
  | TYPE_Vector n (TYPE_I sz) => .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))
  | TYPE_Array n t => .DTYPE_Array false n (memDt t)
  | TYPE_Struct ts => .DTYPE_Struct false (memDtL ts)
  | _ => .DTYPE_Base .DTYPE_Void
def memDtL : List typ → List Vellvm.Syntax.DynamicTypes.dtyp
  | [] => []
  | t :: ts => memDt t :: memDtL ts
end

/-- **`getelementptr`'s source type has a store size below `2^63`** (a scope
bound, not a disagreement). Every struct field offset of such a type is below `2^63`, so a `gep`
step never wraps Vellvm's unbounded offset past `2^64`, where LLVM2Lean's `nuw` would poison while
Vellvm's wrapped pointer passes (`gep nuw` off a pointer with empty provenance through a field of
`{[2^64 x i8], i8}`). Such types are beyond LLVM's `DataLayout` (type sizes are `uint64_t`, and an
object larger than `2^63` bytes cannot be addressed by a signed `i64` offset), so the clause
excludes no program LLVM accepts. -/
def gepSizeOk (t : typ) : Bool :=
  decide ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (memDt t)).toNat < 2 ^ 63)

mutual
/-- Byte size and ABI alignment of a memory type under the common x86-64 layout, when its bytes
have **no padding**: `none` for a type with a gap or tail padding in some struct, a vector whose
byte size is not a power of two (its alloc size would round up), or a type outside `memTyOk`.
Sizes: `iN` `N/8` bytes aligned `N/8`; `float` 4/4, `double` 8/8, `ptr` 8/8; `[n x t]` `n · size t`
aligned as `t`; `<n x iN>` `n · N/8` aligned at its size; a struct lays its fields at their
alignment and must need no gap and no tail padding (D-0027). -/
def layoutPF : typ → Option (Nat × Nat)
  | TYPE_I sz => if byteWidth sz then some (sz.toNat / 8, sz.toNat / 8) else none
  | TYPE_FP FP_float => some (4, 4)
  | TYPE_FP FP_double => some (8, 8)
  | TYPE_Pointer _ => some (8, 8)
  | TYPE_Vector n (TYPE_I sz) =>
      let b := n.toNat * (sz.toNat / 8)
      if byteWidth sz && b > 0 && b &&& (b - 1) == 0 then some (b, b) else none
  | TYPE_Array n t => (layoutPF t).map fun (sz, al) => (n.toNat * sz, al)
  | TYPE_Struct ts =>
      match layoutFields ts 0 1 with
      | some (sz, al) => if sz % al == 0 then some (sz, al) else none
      | none => none
  | _ => none

/-- Lays out struct fields from offset `off` with running maximum alignment `mx`; `none` as soon
as a field would need a gap before it. -/
def layoutFields : List typ → Nat → Nat → Option (Nat × Nat)
  | [], off, mx => some (off, mx)
  | t :: ts, off, mx =>
      match layoutPF t with
      | some (sz, al) =>
          if al == 0 || off % al != 0 then none else layoutFields ts (off + sz) (max mx al)
      | none => none
end

/-- A global's type has no padding bytes, so D-0027 (padding: poison in Vellvm, zero in
LLVM2Lean) cannot arise in F4's globals. -/
def padFree (t : typ) : Bool := (layoutPF t).isSome

mutual
/-- `t` contains `ptr` (a result type that contains one is F6's: D-0001). -/
def hasPtr : typ → Bool
  | TYPE_Pointer _ => true
  | TYPE_Array _ t => hasPtr t
  | TYPE_Vector _ t => hasPtr t
  | TYPE_Struct ts => hasPtrL ts
  | _ => false
def hasPtrL : List typ → Bool
  | [] => false
  | t :: ts => hasPtr t || hasPtrL ts
end

mutual
/-- Structural equality of the types the fragments allow (`typ` has no `DecidableEq`). -/
def tyEq : typ → typ → Bool
  | TYPE_I a, TYPE_I b => a == b
  | TYPE_Void, TYPE_Void => true
  | TYPE_Pointer _, TYPE_Pointer _ => true
  | TYPE_FP a, TYPE_FP b => a == b
  | TYPE_Array n t, TYPE_Array m u => n == m && tyEq t u
  | TYPE_Vector n t, TYPE_Vector m u => n == m && tyEq t u
  | TYPE_Struct ts, TYPE_Struct us => tyEqL ts us
  | _, _ => false
def tyEqL : List typ → List typ → Bool
  | [], [] => true
  | t :: ts, u :: us => tyEq t u && tyEqL ts us
  | _, _ => false
end

/-! ## Literals -/

/-- The integer an `int_syntax` denotes. -/
def litInt (x : int_syntax) : Int := (Z.of_num_int x).toInt

/-- The literal `false` (`i1 0`). -/
def falseLit : exp typ → Bool
  | EXP_Bool b => !b
  | EXP_Integer x => litInt x == 0
  | _ => false

mutual
/-- The atoms of F`k`: F0's `atom`; from F2 struct, array and vector literals of atoms,
`zeroinitializer`, `c"…"`; from F3 `null`; from F4 the address of a global of the module (`gl`);
from F5 decimal and `0x` floating-point literals. -/
def atomX (k : Nat) (gl : List global_id) : exp typ → Bool
  | EXP_Struct fs | EXP_Array fs | EXP_Vector fs => 2 ≤ k && atomXL k gl fs
  | EXP_Cstring fs => 2 ≤ k && atomXL k gl fs
  | EXP_Zero_initializer => 2 ≤ k
  | EXP_Null => 3 ≤ k
  | EXP_Ident (ID_Global g) => 4 ≤ k && gl.contains g
  | EXP_Float (FS_decimal _) | EXP_Float (FS_hex FH_X _) => 5 ≤ k
  | e => atom e
def atomXL (k : Nat) (gl : List global_id) : List (typ × exp typ) → Bool
  | [] => true
  | (t, e) :: r => tyOk k t && atomX k gl e && atomXL k gl r
end

/-- A typed atom of F`k`. -/
def tatom (k : Nat) (gl : List global_id) : typ × exp typ → Bool
  | (t, e) => tyOk k t && atomX k gl e

/-! ## Operations -/

/-- **`freeze` has no pointer part**: the
types `freeze` may take in the fr fragments. LLVM2Lean freezes a `poison` pointer to the
provenance-free `PPtr.noprov 0` (`Dyn.freezeVal`), Vellvm to `null`; F3's relation keeps no
provenance-free pointer in a local (`InstrF3.LocalsLive`'s `NoNoprov`), so a frozen pointer is kept
out until a later fragment relates it at `Orc.zero`. At other
oracles the restriction excludes a disagreement, not only an invariant gap: LLVM2Lean's `noprov c`
for a choice `c ≠ 0` is observable (`ptrtoint`) where Vellvm has null, which is **D-0037**
(both-allowed freeze value, pointer instance; `differences/D-0037-ptr.ll`). No effect below F3. -/
def frzNoPtr : typ → Bool
  | TYPE_Pointer _ => false
  | TYPE_Array _ t | TYPE_Vector _ t => frzNoPtr t
  | TYPE_Struct ts | TYPE_Packed_struct ts => frzNoPtrL ts
  | _ => true
where
  frzNoPtrL : List typ → Bool
    | [] => true
    | t :: ts => frzNoPtr t && frzNoPtrL ts

/-- F2's extra operations: vector forms of F0's, aggregate and vector element operations,
`select` of any register type, and (with `fr`) `freeze` of any register type. -/
def opF2 (k : Nat) (fr : Bool) (gl : List global_id) : exp typ → Bool
  | OP_IBinop _ t a b => vecIntTy t && atomX k gl a && atomX k gl b
  | OP_ICmp _ _ t a b => vecIntTy t && atomX k gl a && atomX k gl b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t'
  | OP_Conversion (CONV_Pure Sext) t a t' => vecIntTy t && vecIntTy t' && atomX k gl a
  | OP_Select fm (tc, c) x y =>
      fm.isEmpty && (i1Ty tc || vecI1Ty tc) && atomX k gl c && tatom k gl x && tatom k gl y
  | OP_ExtractValue v _ => tatom k gl v
  | OP_InsertValue v x _ => tatom k gl v && tatom k gl x
  | OP_ExtractElement v i => vecIntTy v.1 && tatom k gl v && intTy i.1 && atomX k gl i.2
  | OP_InsertElement v x i =>
      vecIntTy v.1 && tatom k gl v && tatom k gl x && intTy i.1 && atomX k gl i.2
  | OP_ShuffleVector v w m =>
      vecIntTy v.1 && tatom k gl v && tatom k gl w && vecIntTy m.1 && atomX k gl m.2
  | OP_Freeze x => fr && tatom k gl x && frzNoPtr x.1
  | _ => false

/-- F3's extra operation: `getelementptr` (any flags; D-0007 is a run hypothesis, module
docstring) over a memory type, with at least one integer atom index: with no index Vellvm's
`gep_steps` raises "no indices", while LLVM and LLVM2Lean return the base pointer (G1). The
source type's store size is below `2^63` (`gepSizeOk`, G6). -/
def opF3 (k : Nat) (gl : List global_id) : exp typ → Bool
  | OP_GetElementPtr _ t (pt, p) idxs =>
      memTyOk k t && ptrTy pt && atomX k gl p && !idxs.isEmpty
      && idxs.all (fun (ti, i) => intTy ti && atomX k gl i) && gepSizeOk t
  | _ => false

/-- F5's extra operations: scalar `float`/`double` arithmetic without fast-math flags (D-0034),
no `frem` (Vellvm: no claim), conversions; `[su]itofp` from at most 32 bits to `float` and 64 to
`double` (D-0033); a scalar `bitcast` between `i32`/`float` and `i64`/`double` (proved on both
sides); no vector or pointer `bitcast`. -/
def opF5 (k : Nat) (gl : List global_id) : exp typ → Bool
  | OP_FBinop fop fm t a b => fop != FRem && fm.isEmpty && fpTy t && atomX k gl a && atomX k gl b
  | OP_Fneg fm (t, a) => fm.isEmpty && fpTy t && atomX k gl a
  | OP_FCmp _ fm t a b => fm.isEmpty && fpTy t && atomX k gl a && atomX k gl b
  | OP_Conversion (CONV_Pure (Fptrunc fm)) t a t'
  | OP_Conversion (CONV_Pure (Fpext fm)) t a t' => fm.isEmpty && fpTy t && fpTy t' && atomX k gl a
  | OP_Conversion (CONV_Pure Fptoui) t a t'
  | OP_Conversion (CONV_Pure Fptosi) t a t' => fpTy t && intTy t' && atomX k gl a
  | OP_Conversion CONV_Bitcast t a t' =>
      atomX k gl a && (match t, t' with
        | TYPE_I sz, TYPE_FP FP_float | TYPE_FP FP_float, TYPE_I sz => sz.toNat == 32
        | TYPE_I sz, TYPE_FP FP_double | TYPE_FP FP_double, TYPE_I sz => sz.toNat == 64
        | _, _ => false)
  | OP_Conversion (CONV_Pure (Uitofp _)) (TYPE_I sz) a t'
  | OP_Conversion (CONV_Pure Sitofp) (TYPE_I sz) a t' =>
      atomX k gl a && (match t' with
        | TYPE_FP FP_float => sz.toNat ≤ 32
        | TYPE_FP FP_double => sz.toNat ≤ 64
        | _ => false)
  | _ => false

/-- F6's extra operations: `ptrtoint`, `inttoptr`, `icmp` on pointers (D-0020, D-0038). -/
def opF6 (k : Nat) (gl : List global_id) : exp typ → Bool
  | OP_Conversion (CONV_Impure Inttoptr) t a t' => intTy t && ptrTy t' && atomX k gl a
  | OP_Conversion (CONV_Impure Ptrtoint) t a t' => ptrTy t && intTy t' && atomX k gl a
  | OP_ICmp _ _ t a b => ptrTy t && atomX k gl a && atomX k gl b
  | _ => false

/-- The operations of F`k`: `Fragment.opOk`, then each fragment's clause. -/
def opX (k : Nat) (fr : Bool) (gl : List global_id) (e : exp typ) : Bool :=
  opOk fr e
  || (2 ≤ k && opF2 k fr gl e)
  || (3 ≤ k && opF3 k gl e)
  || (5 ≤ k && opF5 k gl e)
  || (6 ≤ k && opF6 k gl e)

/-! ## Calls -/

/-- What a function body may call: the definitions and (F4) the allowed declarations, with
their prototypes; the module's globals; whether the calling function has an `alloca` (D-0021). -/
structure Env where
  sigs : List (function_id × typ)
  gl : List global_id
  /-- The declared (library) functions; a definition is never a library function here. -/
  libs : List function_id

def nm (s : String) : function_id := Name (string.ofString s)

/-- The libc and intrinsic declarations of F4, with the prototype each must have. -/
def libDecls : List (function_id × typ) :=
  let p := TYPE_Pointer none
  let i n := TYPE_I n
  [ (nm "malloc", TYPE_Function p [i 64] false),
    (nm "free", TYPE_Function TYPE_Void [p] false),
    (nm "puts", TYPE_Function (i 32) [p] false),
    (nm "putchar", TYPE_Function (i 32) [i 32] false),
    (nm "llvm.memcpy.p0.p0.i64", TYPE_Function TYPE_Void [p, p, i 64, i 1] false),
    (nm "llvm.memcpy.p0.p0.i32", TYPE_Function TYPE_Void [p, p, i 32, i 1] false),
    (nm "llvm.memmove.p0.p0.i64", TYPE_Function TYPE_Void [p, p, i 64, i 1] false),
    (nm "llvm.memmove.p0.p0.i32", TYPE_Function TYPE_Void [p, p, i 32, i 1] false),
    (nm "llvm.memset.p0.i64", TYPE_Function TYPE_Void [p, i 8, i 64, i 1] false),
    (nm "llvm.memset.p0.i32", TYPE_Function TYPE_Void [p, i 8, i 32, i 1] false) ]

/-- `puts` or `putchar`, whose result must stay unused (D-0019). -/
def outputFn (f : function_id) : Bool := f == nm "puts" || f == nm "putchar"

def memIntrinsic (f : function_id) : Bool :=
  (libDecls.drop 4).any (fun d => d.1 == f)

/-- The call `t @f(args)` matches the prototype `ft`. -/
def sigX (ft t : typ) (args : List typ) : Bool :=
  match ft with
  | TYPE_Function r ps false => tyEq r t && tyEqL ps args
  | _ => false

/-- The arguments a library call needs beyond its prototype: `malloc` of a literal whose `i64`
value, the literal mod `2^64`, is `> 0` (D-0004, D-0005: `malloc(0)`, and a literal that wraps to 0
such as `2^64`). Both front ends wrap a wide literal: LLVM's parser truncates it (`APSInt::extOrTrunc`,
LLVM2Lean `Frontend/Raw.lean`), Vellvm's `coerce_integer_to_int` takes `repr`; `isvolatile` the literal `false` for the memory intrinsics; `puts`' string is a global of
the module (`gl`), named directly. The last rule keeps out `puts` of `null`, `poison`, an
uninitialised `alloca` or `malloc` block (`undef/io/puts_test1.ll`, `lib_uninit_string.ll`: Vellvm
reads no string from them, scope-vellvm; `lib_read_nullary_string.ll`, `lib_poison_argument.ll`:
UB on both sides, outside the theorems' claim). -/
def libArgsOk (libs : List function_id) (gl : List global_id) (f : function_id)
    (args : List (exp typ)) : Bool :=
  if !libs.contains f then true
  else if f == nm "malloc" then
    (match args with
     | [EXP_Integer x] => litInt x % 2 ^ 64 > 0
     | _ => false)
  else if f == nm "puts" then
    (match args with
     | [EXP_Ident (ID_Global g)] => gl.contains g
     | _ => false)
  else if memIntrinsic f then
    (match args.getLast? with
     | some e => falseLit e
     | none => false)
  else true

/-- A call of a declared memory intrinsic is not `tail` (`notail` only, as
`memIntrCallOk`). -/
def memIntrNoTail {T : Type} (libs : List function_id) (f : function_id) (anns : List (annotation T)) :
    Bool :=
  !(libs.contains f && memIntrinsic f) || anns.all (fun | ANN_tail Tail => false | _ => true)

/-- `malloc` or `free`, F4's heap functions. -/
def heapFn (f : function_id) : Bool := f == nm "malloc" || f == nm "free"

/-- A call of the declared `malloc` or `free` is not `tail`: the heap call sites
(`mallocCallOk`/`freeCallOk`) are `notail`-only,
as `memIntrNoTail`'s. The two semantics agree on such a call in an `alloca`-free function (LLVM2Lean's
`hideFrame` is the identity on an empty top frame, and Vellvm ignores `tail`). -/
def heapNoTail {T : Type} (libs : List function_id) (f : function_id) (anns : List (annotation T)) :
    Bool :=
  !(libs.contains f && heapFn f) || anns.all (fun | ANN_tail Tail => false | _ => true)

/-- A direct call of F`k` (F1's `callOk`, widened): to a definition or (F4) an allowed
declaration, at its prototype; typed atom arguments without attributes; no bundles; `tail` only in
a function without `alloca` (D-0021) and never on a memory intrinsic (`memIntrNoTail`) or on
`malloc`/`free` (`heapNoTail`), `notail`. The `tail` condition does not depend on `k`
(below F3 there is no `alloca`, so it changes nothing there), which keeps `callX` monotone in
`k`. -/
def callX (k : Nat) (env : Env) (hasAlloca : Bool) (id : instr_id) : instr typ → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      (match env.sigs.find? (fun d => d.1 == f) with
       | some (_, ft) => sigX ft t (args.map fun ((ty, _), _) => ty)
       | none => false)
      && libArgsOk env.libs env.gl f (args.map fun ((_, e), _) => e)
      && obs.isEmpty
      && args.all (fun (a, attrs) => tatom k env.gl a && attrs.isEmpty)
      && anns.all (fun
          | ANN_tail Tail => !hasAlloca
          | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | TYPE_Void, IVoid _ => true
          | TYPE_Void, IId _ => false
          | t, IId _ => tyOk k t
          | _, _ => false)
      && memIntrNoTail env.libs f anns
      && heapNoTail env.libs f anns
  | _ => false

/-! ## Instructions, blocks, functions -/

/-- `align a` with `a ∈ {1, 2, 4, 8}`. -/
def alignOk : annotation typ → Bool
  | ANN_align a => [1, 2, 4, 8].contains (litInt a)
  | _ => false

/-- The annotations of a `load`/`store` (F3): an explicit `align` (D-0003) of at most 8 (D-0039),
and nothing else (no `volatile`, atomics, metadata). -/
def accessAnnOk (anns : List (annotation typ)) : Bool :=
  !anns.isEmpty && anns.all alignOk

/-- `x` is a power of two `2^i` with `i ≤ 32`, i.e. `1 ≤ x ≤ 2^32` (LangRef's `align` range). -/
def pow2Le32 (x : Int) : Bool := (List.range 33).any fun i => x == (2 : Int) ^ i

/-- An `alloca`'s annotation (F3): an `align a` with `a` a power of two, `1 ≤ a ≤ 2^32`.
LLVM's parser and LLVM2Lean's well-formedness
check (`Syntax/Wf.lean`, `isPow2`) reject `align 0` and non-powers of two; Vellvm does not, and an
`align 0` would place the block with no alignment (`RunHypF3Align`, `hpos`). -/
def allocaAlignOk : annotation typ → Bool
  | ANN_align a => pow2Le32 (litInt a)
  | _ => false

/-- F3's memory instructions. -/
def instrF3 (k : Nat) (gl : List global_id) : instr_id × instr typ → Bool
  | (IId _, INSTR_Alloca t anns) =>
      memTyOk k t && anns.all allocaAlignOk
  | (IId _, INSTR_Load t (pt, p) anns) => memTyOk k t && ptrTy pt && atomX k gl p && accessAnnOk anns
  | (IVoid _, INSTR_Store (t, v) (pt, p) anns) =>
      memTyOk k t && atomX k gl v && ptrTy pt && atomX k gl p && accessAnnOk anns
  | _ => false

/-- An instruction of F`k`: F0's (`instrOk fr none`), an operation of `opX`, a call of `callX`,
or (F3) a memory instruction. -/
def instrX (k : Nat) (fr : Bool) (env : Env) (hasAlloca : Bool) (i : instr_id × instr typ) : Bool :=
  instrOk fr none i
  || (match i with
      | (IId _, INSTR_Op op) => opX k fr env.gl op
      | (id, c@(INSTR_Call ..)) => callX k env hasAlloca id c
      | _ => false)
  || (3 ≤ k && instrF3 k env.gl i)

/-- A terminator of F`k` in a function returning `rt` (`none`: `void`): F0's, or a `ret` of any
register type (F2). -/
def termX (k : Nat) (gl : List global_id) (rt : Option typ) (t : terminator typ) : Bool :=
  termOk (rt.map fun _ => ()) t
  || (2 ≤ k && match t with
      | TERM_Ret v => rt.isSome && tatom k gl v
      | _ => false)

/-- A φ-node of F`k`: F0's, or (F2) one of any register type. -/
def phiX (k : Nat) (gl : List global_id) (ph : phi typ) : Bool :=
  phiOk ph
  || (2 ≤ k && match ph with
      | Phi fm t args => fm.isEmpty && tyOk k t && args.all (fun (_, e) => atomX k gl e))

def blockX (k : Nat) (fr : Bool) (env : Env) (hasAlloca : Bool) (rt : Option typ)
    (b : block typ) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiX k env.gl ph && mdOk md)
  && b.blk_code.all (fun (i, md) => instrX k fr env hasAlloca i && mdOk md)
  && (let ((_, t), md) := b.blk_term; termX k env.gl rt t && mdOk md)

/-- The prototype of a definition of F`k` other than `@main`: parameters of register types,
result `void` or a register type without `ptr` below F6 (D-0001). `none` if outside. -/
def protoX (k : Nat) : typ → Option (Option typ)
  | TYPE_Function r ps false =>
      if tyOkL k ps then
        match r with
        | TYPE_Void => some none
        | r => if tyOk k r && (6 ≤ k || !hasPtr r) then some (some r) else none
      else none
  | _ => none

/-! ### Uses of a local (for D-0019) -/

mutual
/-- `e` mentions the local `x` (complete on the expressions the fragments allow). -/
def mentions (x : local_id) : exp typ → Bool
  | EXP_Ident (ID_Local y) => y == x
  | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
      mentionsL x fs
  | OP_IBinop _ _ a b | OP_ICmp _ _ _ a b | OP_FBinop _ _ _ a b | OP_FCmp _ _ _ a b =>
      mentions x a || mentions x b
  | OP_Fneg _ (_, a) | OP_Conversion _ _ a _ | OP_Freeze (_, a) | OP_ExtractValue (_, a) _
  | EXP_Splat (_, a) => mentions x a
  | OP_GetElementPtr _ _ (_, p) idxs => mentions x p || mentionsL x idxs
  | OP_ExtractElement (_, a) (_, b) | OP_InsertValue (_, a) (_, b) _ =>
      mentions x a || mentions x b
  | OP_InsertElement (_, a) (_, b) (_, c) | OP_ShuffleVector (_, a) (_, b) (_, c)
  | OP_Select _ (_, a) (_, b) (_, c) => mentions x a || mentions x b || mentions x c
  | _ => false
def mentionsL (x : local_id) : List (typ × exp typ) → Bool
  | [] => false
  | (_, e) :: r => mentions x e || mentionsL x r
end

def instrMentions (x : local_id) : instr typ → Bool
  | INSTR_Op e => mentions x e
  | INSTR_Call (_, f) args _ _ => mentions x f || args.any (fun ((_, e), _) => mentions x e)
  | INSTR_Load _ (_, p) _ => mentions x p
  | INSTR_Store (_, v) (_, p) _ => mentions x v || mentions x p
  | _ => false

def termMentions (x : local_id) : terminator typ → Bool
  | TERM_Ret (_, v) | TERM_Br (_, v) _ _ | TERM_Switch (_, v) _ _ => mentions x v
  | _ => false

def blockMentions (x : local_id) (b : block typ) : Bool :=
  b.blk_phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => mentions x e))
  || b.blk_code.any (fun ((_, i), _) => instrMentions x i)
  || termMentions x b.blk_term.1.2

def blocksOf (d : definition typ (block typ × List (block typ))) : List (block typ) :=
  d.df_instrs.1 :: d.df_instrs.2

/-- The results of `puts`/`putchar` are unused (D-0019). -/
def outputUnused (libs : List function_id) (d : definition typ (block typ × List (block typ))) :
    Bool :=
  let bs := blocksOf d
  let outs := bs.flatMap fun b => b.blk_code.filterMap fun
    | ((IId x, INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _), _) =>
        if outputFn f && libs.contains f then some x else none
    | _ => none
  outs.all fun x => !bs.any (blockMentions x)

/-! ### `free` of a block's start (D-0042) -/

/-- One step of `mallocRoots`: the locals defined by a call to `@malloc`, or by a φ or a `select`
whose value operands are all locals already in `S`. -/
def mallocStep (bs : List (block typ)) (S : List local_id) : List local_id :=
  bs.flatMap fun b =>
    (b.blk_phis.filterMap fun ((x, Phi _ _ args), _) =>
      if !args.isEmpty && args.all (fun
          | (_, EXP_Ident (ID_Local y)) => S.contains y
          | _ => false) then some x else none)
    ++ (b.blk_code.filterMap fun
      | ((IId x, INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _), _) =>
          if f == nm "malloc" then some x else none
      | ((IId x, INSTR_Op (OP_Select _ _ (_, EXP_Ident (ID_Local a)) (_, EXP_Ident (ID_Local b)))),
          _) => if S.contains a && S.contains b then some x else none
      | _ => none)

/-- The locals of a function that hold a `malloc` result syntactically: a `malloc` call, or
transitively a φ/`select` of them, with no `getelementptr` (or anything else) in between. The
iteration count bounds the chain length by the number of definitions. -/
def mallocRoots (d : definition typ (block typ × List (block typ))) : List local_id :=
  let bs := blocksOf d
  let n := bs.foldl (fun n b => n + b.blk_phis.length + b.blk_code.length) 0
  (List.range (n + 1)).foldl (fun S _ => mallocStep bs S) []

/-- Every `free` (when declared, `libs`) takes a local of `mallocRoots` (D-0042: `free` of a
pointer that is not a heap block's start). The run-time forms (a double free, `free` of a
`malloc` result reached through memory) stay with the theorem: they are LLVM2Lean UB only. F4's
`equiv_F4` excludes them by the run hypothesis `GlueF4.FreeOk` on Vellvm's run (a `RunHypF4`
conjunct: every `free` is of null or of the start of a live heap block of the
pointer's own allocation). -/
def freeOk (libs : List function_id) (d : definition typ (block typ × List (block typ))) : Bool :=
  !libs.contains (nm "free") ||
  let roots := mallocRoots d
  (blocksOf d).all fun b => b.blk_code.all fun
    | ((_, INSTR_Call (_, EXP_Ident (ID_Global f)) args _ _), _) =>
        f != nm "free" || (match args with
          | [((_, EXP_Ident (ID_Local x)), _)] => roots.contains x
          | _ => false)
    | _ => true

def hasAllocaDef (d : definition typ (block typ × List (block typ))) : Bool :=
  (blocksOf d).any fun b => b.blk_code.any fun
    | ((_, INSTR_Alloca ..), _) => true
    | _ => false

/-- **`argv` unused** (F3 and above; D-0020). It
holds for every definition other than `@main`, and for `@main` at `i32 ()`. At `i32 (i32, ptr)`,
`@main`'s second parameter (`argv`) must not be mentioned in its body (`blockMentions`). The
harness writes `argv`'s memory, a pointer array. A load of it at a non-pointer type would read
pointer bytes (D-0020). If `argv` is unused, no instruction of the program reaches that memory.
The check is syntactic, so it is a decider clause (`defX`, `3 ≤ k`). F1 and F2 have no pointer
operations, but their deciders do not check operand types, so `F2 ⊆ F3` takes `argvUnusedP`
(through `x3OkP`, `FragmentXMono.InF2.inF3`). -/
def argvUnused (d : definition typ (block typ × List (block typ))) : Bool :=
  !isMain d.df_prototype.dc_name ||
    match d.df_args with
    | [_, a] => !(blocksOf d).any (blockMentions a)
    | _ => true

/-! ### Constants with pointer leaves (F3 and above) -/

/-- `t` has no `ptr` part: integers, floating-point, vectors of them, arrays and structs of such
types (no named type, so that `typ_to_dtyp` keeps the shape: `Corr.ptrFreeD_ft`). -/
def ptrFreeTy : typ → Bool
  | TYPE_I _ | TYPE_FP _ => true
  | TYPE_Vector _ (TYPE_I _) | TYPE_Vector _ (TYPE_FP _) => true
  | TYPE_Array _ t => ptrFreeTy t
  | TYPE_Struct ts | TYPE_Packed_struct ts => ptrFreeTyL ts
  | _ => false
where
  ptrFreeTyL : List typ → Bool
    | [] => true
    | t :: ts => ptrFreeTy t && ptrFreeTyL ts

mutual
/-- `e` has no pointer leaf: no `null`, no global's address, and every field of an aggregate
literal is of a `ptrFreeTy` type. -/
def noPtrLeaf : exp typ → Bool
  | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
      noPtrLeafL fs
  | EXP_Null => false
  | EXP_Ident (ID_Global _) => false
  | _ => true
def noPtrLeafL : List (typ × exp typ) → Bool
  | [] => true
  | (t, e) :: r => ptrFreeTy t && noPtrLeaf e && noPtrLeafL r
end

/-- `e` is a local. -/
def isLocal : exp typ → Bool
  | EXP_Ident (ID_Local _) => true
  | _ => false

/-- **A typed operand of F3 and above**: of type `ptr` (`null`, a local, or
from F4 a global's address), a local, or a constant with no pointer leaf at a `ptrFreeTy` type.
This keeps out aggregate constants that hold a pointer (`{ptr} {ptr null}`, `zeroinitializer` at
`{i32, ptr}`): Vellvm's F3 atoms add `null` only at the top level. -/
def opdPtrOk : typ × exp typ → Bool
  | (t, e) => ptrTy t || isLocal e || (ptrFreeTy t && noPtrLeaf e)

/-- The typed operands of an operation. -/
def opOpds : exp typ → List (typ × exp typ)
  | OP_IBinop _ t a b | OP_ICmp _ _ t a b | OP_FBinop _ _ t a b | OP_FCmp _ _ t a b => [(t, a), (t, b)]
  | OP_Fneg _ x | OP_Freeze x | OP_ExtractValue x _ | EXP_Splat x => [x]
  | OP_Conversion _ t a _ => [(t, a)]
  | OP_GetElementPtr _ _ p idxs => p :: idxs
  | OP_ExtractElement a b | OP_InsertValue a b _ => [a, b]
  | OP_InsertElement a b c | OP_ShuffleVector a b c | OP_Select _ a b c => [a, b, c]
  | _ => []

/-- The typed operands of an instruction. -/
def instrOpds : instr typ → List (typ × exp typ)
  | INSTR_Op e => opOpds e
  | INSTR_Call _ args _ _ => args.map Prod.fst
  | INSTR_Load _ p _ => [p]
  | INSTR_Store v p _ => [v, p]
  | _ => []

/-- The typed operands of a terminator. -/
def termOpds : terminator typ → List (typ × exp typ)
  | TERM_Ret v | TERM_Br v _ _ | TERM_Switch v _ _ => [v]
  | _ => []

/-- **No aggregate constant with a pointer leaf** in `d` (`opdPtrOk` at every typed operand of
its φ-nodes, instructions and terminators). -/
def ptrConstOk (d : definition typ (block typ × List (block typ))) : Bool :=
  (blocksOf d).all fun b =>
    b.blk_phis.all (fun ((_, Phi _ t args), _) => args.all (fun (_, e) => opdPtrOk (t, e)))
    && b.blk_code.all (fun ((_, i), _) => (instrOpds i).all opdPtrOk)
    && (termOpds b.blk_term.1.2).all opdPtrOk

/-- The per-definition clauses that start at F3: `argvUnused` and `ptrConstOk`. -/
def x3Ok (d : definition typ (block typ × List (block typ))) : Bool :=
  argvUnused d && ptrConstOk d

/-- A function attribute other than `nofree`. -/
def notNofree : fn_attr → Bool
  | FNATTR_Nofree => false
  | _ => true

/-- A function attribute that is not `nofree`, directly or through a group: every group numbered
`n` of `p` has no `nofree`. -/
def noNofreeAttr (p : Prog) : fn_attr → Bool
  | FNATTR_Attr_grp n => p.all (fun
      | TLE_Attribute_group m attrs => m != n || attrs.all notNofree
      | _ => true)
  | a => notNofree a

/-- **No definition of `p` is `nofree`**, directly or through a group. LLVM2Lean makes a free UB
when the block is older than an activation on the stack whose function is `nofree`
(`StG.fnNofreeOnly`, `fnNofreeWhy`), and Vellvm
ignores `nofree` (D-0023). Below F6, `freeOk` keeps every freed block younger than every activation.
F6 drops `freeOk` only for a module without `nofree` definitions. Declarations cannot be the problem:
`free`'s may not be `nofree` (`declOk`), and the other library functions free nothing. -/
def noNofreeDef (p : Prog) : Bool :=
  (defs p).all fun d => d.df_prototype.dc_attrs.all (noNofreeAttr p)

/-- A definition of F`k`. -/
def defX (k : Nat) (p : Prog) (fr : Bool) (env : Env)
    (d : definition typ (block typ × List (block typ))) : Bool :=
  let dc := d.df_prototype
  let rt? : Option (Option typ) :=
    if isMain dc.dc_name then (if mainProtoOk dc.dc_type then some (some (TYPE_I 32)) else none)
    else protoX k dc.dc_type
  match rt? with
  | none => false
  | some rt =>
      let ha := hasAllocaDef d
      dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
      && dc.dc_attrs.all (fnAttrOk p) && dc.dc_annotations.all defAnnOk
      && (blocksOf d).all (blockX k fr env ha rt)
      && (outputUnused env.libs d && (k < 3 || x3Ok d))
      && ((6 ≤ k && noNofreeDef p) || freeOk env.libs d)

/-! ## Module level (F4) -/

/-- The annotations a global may carry: no `align` (D-0002), section, address space,
`thread_local`. -/
def globalAnnOk : annotation typ → Bool
  | ANN_linkage _ | ANN_preemption_specifier _ | ANN_visibility _ | ANN_unnamed_addr _ => true
  | _ => false

/-- A global of F4: a memory type, an initialiser of atoms, no alias. `constant` is allowed
(D-0008: run hypothesis, module docstring). -/
def globalOk (k : Nat) (gl : List global_id) (g : global typ) : Bool :=
  !g.g_alias && !g.g_externally_initialized && memTyOk k g.g_typ && padFree g.g_typ
  && (match g.g_exp with
      | some e => atomX k gl e
      | none => false)
  && g.g_annotations.all globalAnnOk

/-- A declaration of F4: one of `libDecls`, at its prototype, with only `immarg` parameter
attributes and inert function attributes; `free`'s is not `nofree` (a
`nofree` `free` is LLVM2Lean UB on a block older than the call, D-0023, and Vellvm ignores it). -/
def declOk (p : Prog) (d : declaration typ) : Bool :=
  (match libDecls.find? (fun l => l.1 == d.dc_name) with
   | some (_, ft) =>
       (match ft, d.dc_type with
        | TYPE_Function r ps va, TYPE_Function r' ps' va' => va == va' && tyEq r r' && tyEqL ps ps'
        | _, _ => false)
   | none => false)
  && d.dc_param_attrs.1.isEmpty
  && d.dc_param_attrs.2.all (fun as => as.all fun
      | PARAMATTR_Immarg => true
      | _ => false)
  && d.dc_attrs.all (fnAttrOk p) && d.dc_annotations.all defAnnOk
  && (d.dc_name != nm "free" || d.dc_attrs.all (noNofreeAttr p))

def globals (p : Prog) : List (global typ) :=
  p.filterMap fun
    | TLE_Global g => some g
    | _ => none

def decls (p : Prog) : List (declaration typ) :=
  p.filterMap fun
    | TLE_Declaration d => some d
    | _ => none

/-- What one global of type `t` adds to the module-size bound: its alignment plus its byte size,
from `layoutPF` (0 when `t` is outside it, which `globalOk`'s `padFree` excludes). On the
lowered global of a `padFree` type it is meant to be Vellvm's preferred alignment plus store size
(`MemInvInitF4.gcost`; the identification is the plan side's `LowerF4`). -/
def gcostX (t : typ) : Nat :=
  match layoutPF t with
  | some (sz, al) => al + sz
  | none => 0

/-- **The module-size bound** of F4: `build_main_args`' keys (below 21), 16
per declaration or definition slot that is not a Vellvm intrinsic, and `gcostX` per global:
`MemInvInitF4.lowBound` of the lowered module, computed on the source. -/
def lowBoundX (p : Prog) : Nat :=
  21 + 16 * (((decls p).map (·.dc_name) ++ defNames p).filter
      fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n).length +
    ((globals p).map fun g => gcostX g.g_typ).sum

/-- **F4's globals clause**: a module with a global keeps `lowBoundX` below `2^21` (`LiveBound.BV`).
`lowBoundX` is a total, not a per-global bound: `21 + 16·(non-intrinsic declarations and
definitions) + Σ gcostX`, with `gcostX = alignment + size` per global, so it counts every global's
alignment padding and bytes together. Then every global's Vellvm address `a` has `a + 2·size < 2^63`
(`MemInvInitF4.GlobalsLow`), and LLVM2Lean's `initModule` places every global without `oom`: its
live bytes stay within `PlaceOk.B = 2^22` (`alloc_ne_oom`). Under `2^62` alone,
`@a = global [2^47 x i8]` was in F4 and LLVM2Lean ends in `oom` before `@main`
(D-0048's global variant, `Differences.D0048Global`).
A module without globals passes (F1..F3, and F4 without globals: no address to bound). -/
def globalsSmallX (p : Prog) : Bool :=
  (globals p).isEmpty || decide (lowBoundX p < 2 ^ 21)

/-- The bytes of `__llvm2lean.`, the reserved prefix of LLVM2Lean's start link (one `ascii` per
byte, as `string%` writes them). -/
def reservedPrefix : List ascii := string.list_ascii_of_string (string% "__llvm2lean.")

/-- A name that starts with the reserved prefix `__llvm2lean.` (an unnamed `Anon`/`Raw` one does
not). -/
def reservedName : raw_id → Bool
  | Name s => reservedPrefix.isPrefixOf (string.list_ascii_of_string s)
  | _ => false

/-- **The reserved-prefix clause** (D-0057): no global and
no declaration of `p` is named `__llvm2lean.…`. It mirrors LLVM2Lean's start link, which refuses
such a module (`Start.refusal?`, ../../llvm2lean/LLVM2Lean/IR/Sem/Libc/
Start.lean:202-205): the link's own symbols carry the prefix (the global `@__llvm2lean.errno`,
`Start.errnoName`, which the unlinked entry makes the library's `errno` object, `Start.errnoAddr`,
D-0057; the start built-ins `@__llvm2lean.argc`/`argv`/`envp`, declarations). Definitions are not
checked: F1 … F3 have definitions only, so the clause is vacuous below F4 and `F3 ⊆ F4` keeps no
premise; on the unlinked entry (`runL`) no definition is looked up by name. `fxfr?` takes it from
F4 on (`reservedOk`). -/
def reservedFree (p : Prog) : Bool :=
  ((decls p).map (·.dc_name) ++ (globals p).map (·.g_ident)).all fun n => !reservedName n

/-- `fxfr? k`'s reserved-prefix clause: `reservedFree` from F4 on (F4 … F6, F4fr … F6fr). -/
def reservedOk (k : Nat) (p : Prog) : Bool := decide (k < 4) || reservedFree p

/-- A module-level entity of F`k`: F1's (`tleOk`), or (F4) a global or a declaration. -/
def tleX (k : Nat) (p : Prog) (gl : List global_id) :
    toplevel_entity typ (block typ × List (block typ)) → Bool
  | e => tleOk e || (4 ≤ k && match e with
      | TLE_Global g => globalOk k gl g
      | TLE_Declaration d => declOk p d
      | _ => false)

/-- `argvUnused` for every definition of `p` (the premise of `F2 ⊆ F3`). -/
def argvUnusedP (p : Prog) : Bool := (defs p).all argvUnused

/-- `x3Ok` for every definition of `p` (the premise of `F2 ⊆ F3`: `argvUnused` and
`ptrConstOk`). -/
def x3OkP (p : Prog) : Bool := (defs p).all x3Ok

/-! ## The fragments -/

/-- **F`k`** (`2 ≤ k ≤ 6`), with `freeze` allowed or not (`fr`). The next-to-last clause is
D-0046's, as in `f0fr?`/`f1fr?`: no definition is named as a Vellvm intrinsic (`malloc`, `free`,
`llvm.*`). The last is `globalsSmallX` (it only bites from F4, where globals exist) with, from F4
on, the reserved-prefix clause (`reservedOk`, `reservedFree`: no `__llvm2lean.` symbol). -/
def fxfr? (k : Nat) (fr : Bool) (p : Prog) : Bool :=
  let gl := (globals p).map (·.g_ident)
  let names := defNames p ++ (decls p).map (·.dc_name) ++ gl
  let env : Env :=
    { sigs := defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)), gl,
      libs := (decls p).map (·.dc_name) }
  p.all (tleX k p gl) && (defNames p).contains (Name (string% "main")) && names.Nodup
  && (defs p).all (defX k p fr env)
  && (defNames p).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)
  && (globalsSmallX p && reservedOk k p)

def f2fr? (fr : Bool) (p : Prog) : Bool := fxfr? 2 fr p
def f3fr? (fr : Bool) (p : Prog) : Bool := fxfr? 3 fr p
def f4fr? (fr : Bool) (p : Prog) : Bool := fxfr? 4 fr p
def f5fr? (fr : Bool) (p : Prog) : Bool := fxfr? 5 fr p
def f6fr? (fr : Bool) (p : Prog) : Bool := fxfr? 6 fr p

/-- **F2**: F1 with aggregates and vectors. -/
def f2? (p : Prog) : Bool := f2fr? false p
/-- **F3**: F2 with `alloca`, `load`, `store`, `getelementptr`. -/
def f3? (p : Prog) : Bool := f3fr? false p
/-- **F4**: F3 with globals, `malloc`/`free`, memory intrinsics, `puts`/`putchar`. -/
def f4? (p : Prog) : Bool := f4fr? false p
/-- **F5**: F4 with `float`/`double`. -/
def f5? (p : Prog) : Bool := f5fr? false p
/-- **F6**: F5 with `ptrtoint`, `inttoptr`, pointer comparisons, pointers in memory. -/
def f6? (p : Prog) : Bool := f6fr? false p

/-! ## Tests of the type clauses (`#guard`, checked at build time)

Positive and negative cases per level's type clause; the whole-program deciders were checked
against the corpus's recorded fragment counts during development. -/

-- Register types: aggregates from F2, `ptr` from F3, floating point from F5.
#guard !tyOk 1 (TYPE_Array 2 (TYPE_I 32)) && tyOk 2 (TYPE_Array 2 (TYPE_I 32))
#guard !tyOk 1 (TYPE_Vector 4 (TYPE_I 8)) && tyOk 2 (TYPE_Vector 4 (TYPE_I 8))
#guard !tyOk 2 (TYPE_Pointer none) && tyOk 3 (TYPE_Pointer none)
#guard !tyOk 4 (TYPE_FP FP_double) && tyOk 5 (TYPE_FP FP_double)
#guard !tyOk 6 (TYPE_FP FP_x86_fp80)
-- Memory types: byte widths only (D-0006, D-0012); `ptr` in memory only from F6.
#guard memTyOk 3 (TYPE_I 32) && !memTyOk 3 (TYPE_I 1) && !memTyOk 6 (TYPE_I 24)
#guard !memTyOk 5 (TYPE_Pointer none) && memTyOk 6 (TYPE_Pointer none)
#guard !memTyOk 4 (TYPE_FP FP_float) && memTyOk 5 (TYPE_FP FP_float)
-- No zero-size memory type (D-0044).
#guard !memTyOk 6 (TYPE_Struct []) && !memTyOk 6 (TYPE_Array 0 (TYPE_I 8))
#guard !memTyOk 6 (TYPE_Vector 0 (TYPE_I 32)) && !memTyOk 6 (TYPE_Struct [TYPE_I 32, TYPE_Struct []])
#guard memTyOk 3 (TYPE_Struct [TYPE_I 32]) && memTyOk 3 (TYPE_Array 1 (TYPE_I 8))
-- Padding-free global types (F4, D-0027).
#guard padFree (TYPE_Struct [TYPE_I 32, TYPE_I 32])
#guard padFree (TYPE_Struct [TYPE_I 64, TYPE_I 32, TYPE_I 32])
#guard padFree (TYPE_Array 3 (TYPE_Struct [TYPE_I 8, TYPE_I 8]))
#guard !padFree (TYPE_Struct [TYPE_I 8, TYPE_I 32])      -- gap after the i8
#guard !padFree (TYPE_Struct [TYPE_I 32, TYPE_I 8])      -- tail padding
#guard !padFree (TYPE_Array 2 (TYPE_Struct [TYPE_I 64, TYPE_I 8]))
#guard padFree (TYPE_Vector 4 (TYPE_I 32)) && !padFree (TYPE_Vector 3 (TYPE_I 32))
#guard layoutPF (TYPE_Struct [TYPE_I 16, TYPE_I 16, TYPE_I 32]) == some (8, 4)
-- Scalar `bitcast` (F5): i32<->float, i64<->double only; no vector/pointer/other-width bitcast.
#guard opX 5 false [] (OP_Conversion CONV_Bitcast (TYPE_FP FP_double) (EXP_Ident (ID_Local (nm "x"))) (TYPE_I 64))
#guard !opX 4 false [] (OP_Conversion CONV_Bitcast (TYPE_FP FP_double) (EXP_Ident (ID_Local (nm "x"))) (TYPE_I 64))
#guard opX 5 false [] (OP_Conversion CONV_Bitcast (TYPE_I 32) (EXP_Ident (ID_Local (nm "x"))) (TYPE_FP FP_float))
#guard !opX 6 false [] (OP_Conversion CONV_Bitcast (TYPE_I 32) (EXP_Ident (ID_Local (nm "x"))) (TYPE_FP FP_double))
#guard !opX 6 false [] (OP_Conversion CONV_Bitcast (TYPE_I 64) (EXP_Ident (ID_Local (nm "x"))) (TYPE_I 64))

-- The reserved prefix `__llvm2lean.` (F4+, `Start.refusal?`): D-0057.ll's global
-- `@__llvm2lean.errno` and the start built-ins carry it; `@g`, `@__llvm2lean` (no dot) and
-- `@x__llvm2lean.y` do not.
#guard reservedName (nm "__llvm2lean.errno") && reservedName (nm "__llvm2lean.argc")
#guard !reservedName (nm "g") && !reservedName (nm "__llvm2lean") && !reservedName (nm "x__llvm2lean.y")
#guard !reservedName (Anon 0) && !reservedName (Raw 0)
#guard reservedOk 3 [TLE_Global (global.mk_global (nm "__llvm2lean.errno") (TYPE_I 32) false none false false [])]
#guard !reservedOk 4 [TLE_Global (global.mk_global (nm "__llvm2lean.errno") (TYPE_I 32) false none false false [])]
#guard reservedOk 4 [TLE_Global (global.mk_global (nm "g") (TYPE_I 32) false none false false [])]

end Equiv.FragX
