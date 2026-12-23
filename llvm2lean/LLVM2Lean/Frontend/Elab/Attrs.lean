import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.Frontend.Elab.Types
import LLVM2Lean.Frontend.Metadata
import LLVM2Lean.IR.Value.Float

/-!
# Elaboration of attributes and value metadata

(docs: attributes and operand bundles, "Where attributes are checked")

Raw attribute lists (attribute groups already expanded by the parser) become the records of
`IR.Syntax.Ast`: `FnAttrs` for functions and call sites, `ParamAttrs` for parameters, return
values and arguments. Attributes apply in order, so a later attribute of the same kind wins over an
earlier one (the parser merges the groups `#N` after the inline attributes, in reference order,
`Parser.mergeGroups`).

**Legacy spellings** (LLVM still parses them, `LLParser.cpp`, `AutoUpgrade.cpp`): `readnone`,
`readonly`, `writeonly`, `argmemonly`, `inaccessiblememonly`, `inaccessiblemem_or_argmemonly` on a
function are `memory(…)`; `nocapture` is `captures(none)`. Memory attributes combine by
intersection (`MemoryEffects::operator&`), as LLVM's upgrade does.

**What is not represented.** Every attribute LLVM 23 accepts falls in one class:

* *mapped*: it has a field in `FnAttrs`/`ParamAttrs`;
* *code generation only* (inlining and optimisation hints, unwind tables, stack protectors,
  sanitizer switches, `immarg`, string attributes, `noext`, which "is the same as default
  behavior", LangRef c46feed:1347-1351): no IR semantics, dropped;
* *floating-point environment* (`denormal_fpenv`, `strictfp`, and the string attributes
  `"denormal-fp-math"` and `"denormal-fp-math-f32"`): dropped here, but a definition with
  floating-point math is rejected when one of them says other than IEEE in-order arithmetic
  (`checkFpScope`, `Frontend/Elab/Func.lean`);
* *ABI attributes without meaning of their own* (`zeroext`, `signext`, `inreg`, `nest`,
  `swiftself`, `swiftasync`, `alignstack(n)` on a parameter or result, LangRef c46feed:1317-1325):
  kept in `ParamAttrs.abi`, since they must match between a call site and its callee
  (`IR.abiMismatch`); so is the identity of a `byval`/`sret` type (`abiTypeId`);
* *callee guarantee* (`allocsize`, `allockind`, `nocreateundeforpoison`, `allocptr`): a violation
  is UB in LLVM. On a declaration (or a call to one, or to an intrinsic) it is a fact about the
  environment: `allocsize` and the kinds of `allockind` are kept (`IR.envResult`: an `alloc`
  result is a new block or null; `realloc` and `free` act on their `allocptr` argument, which is
  not modelled, so a non-null `realloc` result and the return of a `free` with a non-null
  pointer argument are `unsupported`, `IR.reallocRefused?`, `IR.freeKindRefused?`);
  `nocreateundeforpoison` is kept (`FnAttrs.noCreatePoison`: a poison result from arguments without
  poison is `unsupported`, `IR.noCreatePoisonRefused?`); `allocptr` is dropped (it matters only for
  the `realloc` and `free` kinds, which are refused where it would). On a
  definition, a call to a definition or an indirect call it is an obligation whose check at the
  definition's return the semantics does not make, so it is **rejected** (`unsupported`; docs:
  attributes and operand bundles, "Attributes the semantics does not judge");
* *checked on definitions* (`norecurse`): mapped to a field (`FnAttrs.norecurse`) that the
  semantics checks on entering a definition (`IR.enterActive`). At `env` sites it is kept too, a
  guarantee about the environment: a `norecurse` external's callbacks never close a cycle through
  it (`IR.extTargetCut`, `IR.StG.extReentryCut?`, the callback cut);
* *checked with "based on" roots* (`initializes`): mapped to a field (`ParamAttrs.initializes`)
  whose shadow the semantics keeps per activation (`IR.bindRoots`, `IR.checkEffect`,
  `IR.finalizeInit`). It is kept at every site: on a declaration the environment frame poisons the
  ranges at the call (`IR.poisonInitializes`); a call site's, on any call, and a built-in's
  declaration's are `unsupported` at run time (`IR.beginCall`, `IR.envStep`): a deterministic
  callee would leave the bytes it does not write unchanged, where LangRef makes them undef;
* *possible synchronization* (`convergent`): rejected on a declaration and at every call site, a
  call that may synchronize with another thread; dropped on a definition. In the GPU mode it is
  kept on a definition and at a call to a definition or of a GPU intrinsic
  (`IR.FnAttrs.convergent`, `Elab.elabDecl`, `Elab.elabCall`);
* *a call that may return twice* (`returns_twice`): mapped to `FnAttrs.returnsTwice` at every
  site; entering a declaration through a call or a call site so marked is `unsupported`
  (`IR.Callee.resolve`, and the exit handlers' `IR.exitStep`), since the semantics has no non-local
  jump (a primitive the front end recognises is `unsupported` wherever its semantics does not
  run). A defined function returns at most once in the semantics, so on a definition, or a call to
  one, it changes nothing;
* *poison conditions on floating-point values* (`nofpclass`): mapped to `ParamAttrs.nofpclass`
  with the value's format, on a format or a vector of one; on an aggregate or `x86_fp80`
  rejected;
* *unsupported* (`null_pointer_is_valid`, `naked`, coroutines, `inalloca`,
  `preallocated`, `byref`, `elementtype`, `swifterror`): rejected everywhere.

An attribute not in these lists is rejected: a new LLVM attribute must be classified before it is
accepted.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean

/-- Where an attribute list sits: whether a callee guarantee without a field can be dropped
(declarations, calls to declarations or intrinsics) or must be rejected (definitions, calls to
definitions, indirect calls). -/
inductive AttrSite where
  | env
  | checked
  /-- A `checked` site where pending attributes are kept in their field (`Options.pending`). -/
  | checkedPending
  deriving DecidableEq

/-- The site of a definition's attributes: `checked`, `checkedPending` under `Options.pending`,
and `env` when coverage is being measured with `Options.assumeUnmodelled` (unsound: treats the
definition's guarantees as assumptions). -/
def AttrSite.forDefinition (opts : Options) : AttrSite :=
  if opts.assumeUnmodelled then .env
  else if opts.pending then .checkedPending else .checked

/-! ## Memory effects -/

/-- Access rights as (read, write). -/
def Access.ofBits : Bool → Bool → IR.Access
  | false, false => .none
  | true, false => .read
  | false, true => .write
  | true, true => .readwrite

def Access.reads : IR.Access → Bool
  | .read | .readwrite => true
  | _ => false

def Access.writes : IR.Access → Bool
  | .write | .readwrite => true
  | _ => false

/-- Intersection of access rights. -/
def Access.meet (a b : IR.Access) : IR.Access :=
  Access.ofBits (Access.reads a && Access.reads b) (Access.writes a && Access.writes b)

def Access.ofModRef : Raw.ModRef → IR.Access
  | .none => .none
  | .read => .read
  | .write => .write
  | .readwrite => .readwrite

def MemEffects.meet (a b : IR.MemEffects) : IR.MemEffects :=
  { argmem := Access.meet a.argmem b.argmem
    inaccessiblemem := Access.meet a.inaccessiblemem b.inaccessiblemem
    errnomem := Access.meet a.errnomem b.errnomem
    other := Access.meet a.other b.other }

/-- All location kinds with the same access. -/
def MemEffects.all (a : IR.Access) : IR.MemEffects :=
  { argmem := a, inaccessiblemem := a, errnomem := a, other := a }

/-- `memory(k, loc: k, …)`: locations not written get the default kind, `none` when absent
(`LLParser::parseMemoryAttr` starts from `MemoryEffects::none()`). `target_mem*` locations are
target-specific memory the model does not have: their entries restrict nothing it can observe and
are skipped. -/
def MemEffects.ofMemory (dflt : Option Raw.ModRef) (locs : List (Raw.MemLoc × Raw.ModRef)) :
    IR.MemEffects :=
  locs.foldl (init := MemEffects.all (Access.ofModRef (dflt.getD .none))) fun m (loc, k) =>
    let a := Access.ofModRef k
    match loc with
    | .argmem => { m with argmem := a }
    | .inaccessiblemem => { m with inaccessiblemem := a }
    | .errnomem => { m with errnomem := a }
    | .target_mem | .target_mem0 | .target_mem1 => m

/-! ## Classification -/

/-- Function attributes without IR semantics (code generation, optimisation hints, tooling): `hot`
says the function "is a hot spot of the program execution" and is "optimized more aggressively"
(`LangRef c46feed:2266-2275`), `optforfuzzing` that it "should be optimized for maximum fuzzing
signal" (`:2596-2598`), `disable_sanitizer_instrumentation` that no sanitizer instruments it
(`:2219-2231`). -/
def fnAttrsDropped : List String :=
  ["alwaysinline", "noinline", "inlinehint", "optnone", "optsize", "minsize", "optdebug",
   "cold", "hot", "noredzone", "ssp", "sspreq", "sspstrong", "nonlazybind", "noimplicitfloat",
   "nomerge", "noduplicate", "nocf_check", "noprofile", "skipprofile",
   "nosanitize_bounds", "nosanitize_coverage", "sanitize_address", "sanitize_thread",
   "sanitize_type", "sanitize_memory", "sanitize_hwaddress", "sanitize_memtag",
   "sanitize_numerical_stability", "sanitize_realtime", "sanitize_realtime_blocking",
   "sanitize_alloc_token", "speculative_load_hardening", "safestack", "shadowcallstack",
   "fn_ret_thunk_extern", "hybrid_patchable", "nooutline", "noipa", "jumptable", "flatten",
   "strictfp", "nodivergencesource", "builtin", "nobuiltin", "disable_sanitizer_instrumentation",
   "optforfuzzing"]

/-- Parameter and return attributes without IR semantics. -/
def paramAttrsDropped : List String := ["immarg", "noext"]

/-- `a` with the ABI attribute `n` (`IR.AbiAttrs`) set; `none` if `n` is not one. -/
def abiAttr (a : IR.AbiAttrs) : String → Option IR.AbiAttrs
  | "zeroext" => some { a with zeroext := true }
  | "signext" => some { a with signext := true }
  | "inreg" => some { a with inreg := true }
  | "nest" => some { a with nest := true }
  | "swiftself" => some { a with swiftself := true }
  | "swiftasync" => some { a with swiftasync := true }
  | _ => none

/-- Parameter attributes that are callee guarantees without a field in `ParamAttrs`. -/
def paramAttrsGuarantee : List String := ["allocptr"]

/-- The reason an attribute is rejected. -/
def rejectAttr {α : Type} (what : String) : M α :=
  throw s!"unsupported attribute {what}"

/-- A callee guarantee without a field: dropped at `env` sites, rejected at checked ones. -/
def guarantee (site : AttrSite) (what : String) : M Unit :=
  if site == .env then pure ()
  else throw s!"unsupported attribute {what} on a definition or a call to one: a callee \
    guarantee the syntax cannot carry (a violation is UB)"

/-- An attribute whose semantics is not exact yet (none today; `initializes` was one): `keep` it in its field at
`checkedPending` sites, drop it at `env` sites (a fact about the environment), reject it at
`checked` sites. -/
def pendingAttr {α : Type} (site : AttrSite) (what : String) (a : α) (keep : α) : M α :=
  match site with
  | .env => pure a
  | .checkedPending => pure keep
  | .checked => throw s!"unsupported attribute {what} on a definition or a call to one: the \
      semantics does not check it exactly yet (a violation is UB)"

/-! ## Function attributes -/

/-- `argmemonly`-style effects: read-write on the selected kinds, nothing elsewhere. -/
def only (argmem inaccessiblemem : Bool) : IR.MemEffects :=
  let k (b : Bool) : IR.Access := if b then .readwrite else .none
  { argmem := k argmem, inaccessiblemem := k inaccessiblemem, errnomem := .none, other := .none }

def applyFnAttr (site : AttrSite) (a : IR.FnAttrs) : Raw.Attr → M IR.FnAttrs
  | .enum n => match n with
    | "nounwind" => pure { a with nounwind := true }
    | "willreturn" => pure { a with willreturn := true }
    | "noreturn" => pure { a with noreturn := true }
    | "mustprogress" => pure { a with mustprogress := true }
    | "nofree" => pure { a with nofree := true }
    | "nosync" => pure { a with nosync := true }
    | "nocallback" => pure { a with nocallback := true }
    | "speculatable" => pure { a with speculatable := true }
    -- A `convergent` call may synchronize with other threads, even one that accesses no memory
    -- (LangRef c46feed:2206-2217, 2552-2554), which the environment does not model
    -- (`IR.FnAttrs.maySync`): rejected on a declaration, and on every call site but, in the GPU
    -- mode, a call to a definition or of a GPU intrinsic (`Elab.elabCall`). On a definition the
    -- body is the module's, whose synchronization the semantics sees (its atomics carry their
    -- orderings, judged by `IR.nosyncLate`; other convergent calls are rejected): dropped here
    -- (the GPU mode keeps it, `Elab.elabDecl`).
    | "convergent" =>
      if site == .env then throw "unsupported attribute convergent on a declaration or a call to \
        one: a convergent call may synchronize with another thread, which the environment does \
        not model"
      else pure a
    | "norecurse" => pure { a with norecurse := true }
    -- Kept at every site: entering a declaration through a call or a call site so marked is
    -- `unsupported` (`IR.Callee.resolve`, `IR.exitStep`), since no non-local jump is modelled.
    | "returns_twice" => pure { a with returnsTwice := true }
    -- A callee guarantee: kept at an environment site (`IR.noCreatePoisonRefused?`), rejected
    -- elsewhere (`guarantee`).
    | "nocreateundeforpoison" => do
      guarantee site n
      pure (if site == .env then { a with noCreatePoison := true } else a)
    -- Legacy memory spellings; the parser already folds them into `memory(…)`, so these only
    -- occur in hand-built raw modules.
    | "readnone" => pure { a with mem := MemEffects.meet a.mem (MemEffects.all .none) }
    | "readonly" => pure { a with mem := MemEffects.meet a.mem (MemEffects.all .read) }
    | "writeonly" => pure { a with mem := MemEffects.meet a.mem (MemEffects.all .write) }
    | "argmemonly" => pure { a with mem := MemEffects.meet a.mem (only true false) }
    | "inaccessiblememonly" => pure { a with mem := MemEffects.meet a.mem (only false true) }
    | "inaccessiblemem_or_argmemonly" => pure { a with mem := MemEffects.meet a.mem (only true true) }
    | n =>
      if fnAttrsDropped.contains n then pure a
      else rejectAttr n
  | .memory d locs => pure { a with mem := MemEffects.meet a.mem (MemEffects.ofMemory d locs) }
  -- An allocator's result at an environment site (`IR.envResult`): its size and kinds, kept
  -- (`alloc`: a new block or null, `zeroed` too: of zero bytes; `realloc` and `free`: their
  -- `allocptr` argument's block is not modelled, `unsupported` where it matters).
  | .allocSize n m => do guarantee site "allocsize"; pure { a with allocSize := some (n, m) }
  | .allocKind ks => do guarantee site "allockind"; pure <|
    let k := ks.splitOn ","
    if site != .env then a
    else { a with allocZeroed := a.allocZeroed || (k.contains "alloc" && k.contains "zeroed"),
                  allocRealloc := a.allocRealloc || k.contains "realloc",
                  allocNew := a.allocNew || k.contains "alloc",
                  allocFree := a.allocFree || k.contains "free" }
  -- An allocator's family at an environment site (`IR.envAllocKind`), kept; elsewhere a string
  -- attribute without semantics.
  | .str "alloc-family" (some f) =>
    pure (if site == .env then { a with allocFamily := some f } else a)
  -- Dropped at every site, under the named assumption `alloc-variant-zeroed`: LLVM's dead-store
  -- elimination may replace a call followed by a zeroing `memset` of its result with a call of
  -- the zeroed variant this string attribute names (`tryFoldIntoCalloc`,
  -- `DeadStoreElimination.cpp` at `llvmorg-23.1.6`), while the semantics runs the call and the
  -- `memset`. A variant the module defines is refused (`checkZeroedVariants`); LLVM's verifier's
  -- rules on the value and on a variant the module declares are checked before
  -- (`checkZeroedVariant`).
  | .str "alloc-variant-zeroed" _ => pure a
  | .uwtable _ | .alignStack _ | .vscaleRange .. | .denormalFPEnv _ | .str .. => pure a
  | .align _ => pure a  -- function alignment: the placement of code, no IR semantics
  | _ => rejectAttr "(not a function attribute)"

/-- Elaborate a function attribute list (one attribute per kind: the parser resolves duplicates
and groups as LLVM's `AttrBuilder` does). -/
def elabFnAttrs (site : AttrSite) (as : List Raw.Attr) : M IR.FnAttrs :=
  as.foldlM (applyFnAttr site) {}

/-! ## Library calls LLVM does not recognise -/

/-- **Why LLVM does not recognise a direct call of the library function `name`** (docs: library
functions, "Functions linked under a C library name"), if it does not: the declaration
(`declNoBuiltin`) or the call site is `nobuiltin` and the call site is not `builtin` ("the callee
function at a call site is not recognized as a built-in function … unless the call site uses the
`builtin` attribute", `LangRef c46feed:2401-2406`, `:2188-2193`), or the calling function carries
`"no-builtins"` or `"no-builtin-<name>"` (Clang's `-fno-builtin`, `-ffreestanding`,
`-fno-builtin-<name>`; LLVM's `TargetLibraryInfo` reads them per calling function,
`TargetLibraryInfo.h:280-300` at `llvmorg-23.1.6`; LangRef does not document them). Not recognising a call only stops the compiler from assuming the callee's
meaning: it adds no UB, and at run time the call reaches the function linked under the name. The
semantics runs it as the C library's (the built-in), under the named assumption that a function
linked under a C library name is the C library's (`llvm2lean-run --assumptions`' `library-linked`,
which lists these calls; docs: library functions, "Functions linked under a C library name"). -/
def unrecognisedLibCall? (caller : List Raw.Attr) (declNoBuiltin : Bool) (site : List Raw.Attr)
    (name : String) : Option String :=
  let str (k : String) : Raw.Attr → Bool
    | .str k' _ => k' == k
    | _ => false
  if caller.any (str "no-builtins") then
    some "the caller is \"no-builtins\""
  else if caller.any (str s!"no-builtin-{name}") then
    some s!"the caller is \"no-builtin-{name}\""
  else if (declNoBuiltin || site.contains (.enum "nobuiltin")) && !site.contains (.enum "builtin")
  then some "nobuiltin, and the call site is not builtin"
  else none

/-! ## Parameter and return attributes -/

/-- One capture component contributes to only its address or provenance dimension. -/
def elabCaptureComp : Raw.CaptureComp → IR.Captures
  | .none => .none
  | .address => ⟨.all, .none⟩
  | .address_is_null => ⟨.isNull, .none⟩
  | .read_provenance => ⟨.none, .read⟩
  | .provenance => ⟨.none, .all⟩

/-- The least upper bound of independently specified capture components. -/
def captureJoin (cs : List Raw.CaptureComp) : IR.Captures :=
  cs.foldl (fun c x => c.join (elabCaptureComp x)) .none

/-- The lower of two address-capture permissions (`none ≤ address_is_null ≤ address`). -/
def addrMeet : IR.CaptureAddress → IR.CaptureAddress → IR.CaptureAddress
  | .none, _ | _, .none => .none
  | .isNull, _ | _, .isNull => .isNull
  | .all, .all => .all

/-- `captures(other, ret: r)` (LangRef `captures`, `c46feed:1556-1575`): `r` bounds what the
function captures through its return value, `other` what it captures through every other location.
The syntax keeps one permission pair per value, so each dimension is merged as the semantics
reads it:

* *provenance*, which the semantics judges ("based on" roots, docs: pointers, "Capture") and whose
  capture has a consequence (`:3909-3911`): at a checked site the two must agree, or the attribute
  is refused, since their join would drop the other channel's restriction (less UB). At an
  environment site they are joined: exact for a built-in, whose own behaviour is judged against
  the declaration (`Libc.prelude`, `ArgEffect.breaks`: `memcpy` captures its destination through
  its return only); for any other external the join lets the environment keep a pointer it may
  only return (`IR.Captures.escapes`), behaviours the declaration excludes: the declaration lists
  such parameters (`capturesRetJoined`), and the environment frame's return is `unsupported` when
  one has a pointer argument (`IR.capturesRetRefused?`; docs: pointers, "Capture through the return
  channel"). The exact form keeps the two channels apart;
* *address*, whose breach LLVM's passes act on (`corpus/llvm-readings/c62`-`c64`): a read of it
  while the call runs, which a run cannot judge (`:3956-3957`), decides an `unsupported` answer;
  a `ret` of a pointer based on the parameter is UB unless the `ret:` list lets the address go
  (`IR.StG.retCaptured`, which reads `r`'s address: `IR.ParamAttrs.capturesRetAddr`, never extra
  UB). At a checked site the lower of the two is kept, so a check
  that cannot tell the channels apart refuses whatever either forbids (a refusal, never extra
  UB; the join would let a forbidden capture run as defined); at an environment site, where the
  environment does not act on it, the join. -/
def elabCaptures (site : AttrSite) (other : List Raw.CaptureComp)
    (ret : Option (List Raw.CaptureComp)) : M IR.Captures := do
  let o := captureJoin other
  match ret with
  | some r =>
      let r := captureJoin r
      if site != .env && r.provenance != o.provenance then
        throw "unsupported attribute captures(…, ret: …) whose return provenance differs from the \
          other on a definition or a call to one: the semantics keeps one provenance permission \
          per value"
      return if site == .env then o.join r else ⟨addrMeet o.address r.address, o.provenance⟩
  | none => return o

/-- **The parameters whose `captures(…, ret: …)` an environment site joins** (`elabCaptures`): the
positions `i` of `params` (each parameter's attribute list) whose return provenance differs from
the other locations'. The declaration keeps them (`IR.FnAttrs.capturesRetJoined`), and the
environment frame's return is `unsupported` when one has a pointer argument
(`IR.capturesRetRefused?`): the join lets the environment keep a pointer it may only return. -/
def capturesRetJoined (params : List (List Raw.Attr)) : List Nat :=
  params.zipIdx.filterMap fun (as, i) =>
    if as.any (fun
        | .captures o (some r) => (captureJoin r).provenance != (captureJoin o).provenance
        | _ => false) then some i else none

/-- Canonical representative of an integer of width `w`: in `[0, 2^w)` (LLVM stores range
bounds as `APInt`s of the type's width, so `-1` and `2^w - 1` are the same bound). -/
def unsignedRep (w : Nat) (k : Int) : Int := ((BitVec.ofInt w k).toNat : Int)

/-- The identity of a `byval`/`sret` type for the ABI comparison (`IR.AbiAttrs.typeId`): the type
as LLVM holds it (`aliasFreeTy`), printed, so that two named structures are two types even with one
body ("identified types are never uniqued", LangRef c46feed:649-650). -/
def abiTypeId (types : TypeDefs) (t : Raw.Ty) : String := showTy (aliasFreeTy types.named t)

/-- The ABI attributes (`abiAttr`) whose type LLVM's verifier restricts
(`AttributeFuncs::typeIncompatible`, `Attributes.cpp:2483-2554` at `llvmorg-23.1.3`: "Attribute
'…' applied to incompatible type!"): `zeroext`/`signext` only on an integer, `nest` only on a
pointer. The other kept attributes are checked by `Module.wf` (`IR.ParamAttrs.typeOk`). -/
def abiAttrTypeOk (n : String) (t : IR.Ty) : Bool :=
  if n == "zeroext" || n == "signext" then t matches .int _
  else if n == "nest" then t matches .ptr _
  else true

/-- The 10-bit mask of `nofpclass`'s test names (LangRef `nofpclass`, `LangRef c46feed:1773-1790`):
bit 0 signalling NaN, 1 quiet NaN, 2 −∞, 3 negative normal, 4 negative subnormal, 5 −0, 6 +0,
7 positive subnormal, 8 positive normal, 9 +∞ (`FP.classIdx`). -/
def fpClassMask (tests : List String) : Nat :=
  tests.foldl (fun m t => m ||| bit t) 0
where
  bit : String → Nat
    | "nan" => 3 | "inf" => 516 | "norm" => 264 | "sub" => 144 | "zero" => 96 | "all" => 1023
    | "snan" => 1 | "qnan" => 2 | "ninf" => 4 | "nnorm" => 8 | "nsub" => 16 | "nzero" => 32
    | "pzero" => 64 | "psub" => 128 | "pnorm" => 256 | "pinf" => 512
    | _ => 0

/-- The format of a value of type `t` that `nofpclass` (`what`) annotates: a format or a vector of
one. An aggregate of them (LangRef allows the fast-math return types, `LangRef c46feed:1739-1742`)
and `x86_fp80`, whose classes the value layer does not compute, are refused. -/
def noFPClassFormat (what llvmMsg : String) (t : IR.Ty) : M IR.FTy :=
  match t with
  | .fp f | .vec _ (.fp f) =>
    if f.arith then pure f else throw s!"unsupported {what} on x86_fp80"
  | .arr .. | .struct .. => throw s!"unsupported {what} on an aggregate"
  | _ => throw s!"{what} on a value that is not floating-point (LLVM: {llvmMsg})"

/-- Apply one parameter or return attribute to `a`, for a value of type `t` (the type of the
parameter, argument or return value). -/
def applyParamAttr (types : TypeDefs) (site : AttrSite) (t : IR.Ty) (a : IR.ParamAttrs) :
    Raw.Attr → M IR.ParamAttrs
  | .enum n => match n with
    | "noundef" => pure { a with noundef := true }
    | "nonnull" => pure { a with nonnull := true }
    | "writable" => pure { a with writable := true }
    | "noalias" => pure { a with noalias := true }
    | "readonly" => pure { a with readonly := true }
    | "writeonly" => pure { a with writeonly := true }
    | "readnone" => pure { a with readnone := true }
    | "nofree" => pure { a with nofree := true }
    | "nofreeobj" => pure { a with nofreeobj := true }
    | "returned" => pure { a with returned := true }
    | "dead_on_unwind" => pure { a with deadOnUnwind := true }
    -- `dead_on_return` without a byte count: the whole block, on return and on unwind (it
    -- "always implies `dead_on_unwind`", `IR.ParamAttrs.deadExtent`).
    | "dead_on_return" => pure { a with deadOnReturn := true, deadOnReturnBytes := none }
    | "nocapture" => pure { a with captures := .none }
    -- "The returned value must either have the specified alignment or be the null pointer"
    -- (`LangRef c46feed:1802-1808`): a guarantee on an allocator's result that the environment's
    -- results do not honour (`IR.envResult` aligns only to a return's `align`) and that the
    -- semantics does not check at a definition's return, so it is refused at every site.
    | "allocalign" => throw "unsupported attribute allocalign: the result is aligned to the \
        argument or null, which the semantics does not model"
    | n =>
      if let some abi := abiAttr a.abi n then
        if abiAttrTypeOk n t then pure { a with abi }
        else throw s!"attribute {n} applied to incompatible type"
      else if paramAttrsDropped.contains n then pure a
      else if paramAttrsGuarantee.contains n then do guarantee site n; pure a
      else rejectAttr n
  | .align n => pure { a with align := some n }
  | .bytes "dereferenceable" n => pure { a with deref := n }
  | .bytes "dereferenceable_or_null" n => pure { a with derefOrNull := n }
  -- `dead_on_return(N)`: only the first `N` bytes are dead, on return and on unwind
  -- (`dead_on_unwind` is implied only for them, `IR.ParamAttrs.deadExtent`).
  | .bytes "dead_on_return" n => pure { a with deadOnReturn := true, deadOnReturnBytes := some n }
  | .captures o r =>
    return { a with captures := ← elabCaptures site o r,
                    capturesRetAddr := if site == .env then none else r.map (captureJoin · |>.address) }
  | .range rt lo hi => do
    match ← elabTy types rt with
    | .int w =>
      -- LLVM's verifier: the range's width is the value's scalar width (`typeIncompatible`).
      unless (match t with | .int w' | .vec _ (.int w') => w' == w | _ => false) do
        throw s!"attribute range(i{w} …) applied to incompatible type"
      let (l, h) := (unsignedRep w lo, unsignedRep w hi)
      -- `range(iN 0, 0)` is the empty set (the value is always poison, LangRef `range`); equal
      -- bounds in `ParamAttrs.range` would read as the full set (`IR.Sem.inRange`), so the empty
      -- set is the separate flag `rangeEmpty` (`IR.checkAttrs` poisons every integer leaf). LLVM
      -- rejects any other pair of equal bounds.
      if l == h then
        unless l == 0 do throw s!"range attribute with equal bounds {lo}, {hi} (only 0, 0 is the \
          empty range)"
        pure { a with range := none, rangeEmpty := true }
      else pure { a with range := some (l, h), rangeEmpty := false }
    | _ => throw "range attribute on a non-integer type"
  | .type "sret" st =>
    return { a with sret := some (← elabTyUnsized types st),
                    abi := { a.abi with typeId := some (abiTypeId types st) } }
  | .type "byval" bt =>
    return { a with byval := some (← elabTy types bt),
                    abi := { a.abi with typeId := some (abiTypeId types bt) } }
  | .type n _ => rejectAttr s!"{n}(…)"
  | .initializes rs => do
    -- LangRef `initializes`: non-empty ranges, ascending, neither overlapping nor adjacent.
    unless !rs.isEmpty && rs.all (fun (lo, hi) => lo < hi) &&
        (rs.zip (rs.drop 1)).all fun (p, q) => p.2 < q.1 do
      throw "malformed initializes: ranges must be non-empty, ascending, disjoint, not adjacent"
    -- Kept at every site: on a declaration the environment
    -- frame poisons the ranges (`IR.poisonInitializes`); a call site's, and a built-in's, are
    -- `unsupported` at run time (`IR.beginCall`, `IR.envStep`).
    return { a with initializes := rs }
  | .noFPClass tests mask => do
    let f ← noFPClassFormat "nofpclass" "Attribute 'nofpclass' applied to incompatible type!" t
    pure { a with nofpclass := some (f, BitVec.ofNat 10 (mask.getD (fpClassMask tests))) }
  -- `alignstack(n)`: the stack slot of the value in calling-convention lowering, an ABI attribute.
  | .alignStack n => pure { a with abi := { a.abi with alignstack := some n } }
  | .str .. => pure a
  | .bytes n _ => rejectAttr s!"{n}(…)"
  | _ => rejectAttr "(not a parameter attribute)"

/-- The attributes the checker admits on pointers of space 0 only (`ParamAttrs.okFor`): `nonnull`
speaks of a null value whose address the layout fixes in space 0 only (`IR/Target.lean`), and the
others are not yet checked against the semantics of the other spaces. -/
def spaceZeroAttrs (a : IR.ParamAttrs) : Bool :=
  a.noalias || a.nonnull || a.readnone || a.readonly || a.captures != .all || a.align.isSome ||
    a.deref != 0 || a.derefOrNull != 0 || a.sret.isSome || a.byval.isSome ||
    !a.initializes.isEmpty || a.writable || a.deadOnUnwind || a.deadOnReturn

/-- Elaborate a parameter or return attribute list, for a value of type `t`. The pointer
attributes of a pointer of a space other than 0 are refused (`spaceZeroAttrs`). -/
def elabParamAttrs (types : TypeDefs) (site : AttrSite) (t : IR.Ty) (as : List Raw.Attr) :
    M IR.ParamAttrs := do
  let a ← as.foldlM (applyParamAttr types site t) {}
  if t.ptrSpace != 0 && spaceZeroAttrs a then
    throw s!"unsupported pointer attribute on {showIRTy t}: only the pointers of address space 0 \
      carry them in the semantics"
  return a

/-! ## Value metadata -/

/-- The attachment of a kind (the parser keeps one per kind, the last written, as
`Instruction::setMetadata`). -/
def attachment? (md : List (String × Raw.Md)) (kind : String) : Option Raw.Md :=
  (md.find? (·.1 == kind)).map (·.2)

/-- Lift a decoder result (LLVM verifier messages) into elaboration. -/
def decoded {α : Type} (kind : String) : Except String α → M α
  | .ok a => .ok a
  | .error e => .error s!"malformed !{kind}: {e}"

/-- `!range`, `!nonnull`, `!noundef`, `!align` of a load or call result of type `t` (LangRef
"`range` Metadata", `load`): each is a poison or UB condition on the value, so a malformed payload
is an error, never ignored. Decoded with the verifier's rules (`Raw.MdIndex.decode*`); range
bounds are in `[0, 2^w)` for the scalar width `w` of `t`. -/
def elabValMd (ix : Raw.MdIndex) (t : IR.Ty) (md : List (String × Raw.Md)) : M IR.ValMd := do
  let mut r : IR.ValMd := {}
  if let some x := attachment? md "range" then
    let w ← match t with
      | .int w | .vec _ (.int w) => pure w
      | _ => throw "!range on a value that is not an integer"
    let rs ← decoded "range" (ix.decodeRange w x)
    r := { r with range := some (rs.map fun (lo, hi) => ((lo : Int), (hi : Int))) }
  if let some x := attachment? md "nonnull" then
    decoded "nonnull" (ix.decodeFlag "nonnull" x)
    r := { r with nonnull := true }
  if let some x := attachment? md "noundef" then
    decoded "noundef" (ix.decodeFlag "noundef" x)
    r := { r with noundef := true }
  if let some x := attachment? md "align" then
    r := { r with align := some (← decoded "align" (ix.decodeAlign x)) }
  if let some x := attachment? md "nofpclass" then
    let mask ← decoded "nofpclass" (ix.decodeNoFPClass x)
    let f ← noFPClassFormat "!nofpclass" "nofpclass only applies to floating-point typed loads" t
    r := { r with nofpclass := some (f, BitVec.ofNat 10 mask) }
  if t.ptrSpace != 0 && (r.nonnull || r.align.isSome) then
    throw s!"unsupported !nonnull or !align on a load of {showIRTy t}: only the pointers of \
      address space 0 carry them in the semantics"
  return r

/-- `!noalias.addrspace` of a load, a store, a `cmpxchg` or an `atomicrmw` (`LangRef
c46feed:9261-9292`): the ranges of `i32` address spaces the accessed object may not be allocated
in, decoded as `!range` is (the verifier checks it so, `Verifier::visitNoaliasAddrspaceMetadata`;
it admits these four and a call, `Verifier.cpp:5806-5810` at `llvmorg-23.1.6`). -/
def elabNoaliasAS (ix : Raw.MdIndex) (md : List (String × Raw.Md)) : M (List (Nat × Nat)) := do
  match attachment? md "noalias.addrspace" with
  | some x => decoded "noalias.addrspace" (ix.decodeRange 32 x)
  | none => pure []

/-- Instruction metadata kinds the semantics does not read: debug locations, profile and
optimisation hints, and the alias metadata (`!tbaa`, `!tbaa.struct`, `!alias.scope`, `!noalias`,
`!llvm.access.group`, `Frontend.aliasMdKinds`), whose violation is UB. The module the elaborator
produces is the same without them, `Frontend.strip` (the strip contract, `Frontend/Strip.lean`):
a proof about it holds for a binary built from that module (`llvm2lean-run --emit-verified`), and
`Options.noAliasMd` rejects them instead. The alias kinds are checked as LLVM's verifier checks
them and read into the table beside the module (`Elab.verifyAliasMd`, `Elab.elabModuleAA`), which
the alias judgement reads. `!llvm.loop` is handled by the terminator. -/
def mdKindsDropped : List String :=
  ["dbg", "tbaa", "tbaa.struct", "alias.scope", "noalias", "prof", "heapallocsite",
   "inline_history", "srcloc", "annotation", "nosanitize", "nontemporal", "unpredictable",
   "llvm.access.group", "pcsections", "callsite", "memprof", "DIAssignID", "coro.outside.frame",
   "func_sanitize", "kcfi_type", "make.implicit", "llvm.loop"]

/-- The value metadata kinds `elabValMd` reads. -/
def mdKindsValue : List String := ["range", "nonnull", "noundef", "align", "nofpclass"]

/-- The access metadata kinds a load, a store, a `cmpxchg` or an `atomicrmw` reads
(`elabNoaliasAS`). -/
def mdKindsAccess : List String := ["noalias.addrspace"]

/-- Reject metadata kinds that carry semantics the syntax does not represent (`!dereferenceable`,
`!invariant.load`, `!callees`, …) or that are unknown. `valueOk` admits the value kinds, `accessOk`
the access kinds (`mdKindsAccess`). An attachment naming an undefined node is an error, as in
`LLParser` ("use of undefined metadata"), also for the kinds that are dropped. -/
def checkMdKinds (ix : Raw.MdIndex) (md : List (String × Raw.Md)) (valueOk : Bool)
    (accessOk : Bool := false) : M Unit :=
  md.forM fun (k, v) => do
    if let .ref n := v then
      unless ix.nodes.contains n do throw s!"use of undefined metadata !{n} (in !{k})"
    if mdKindsDropped.contains k || (valueOk && mdKindsValue.contains k) ||
        (accessOk && mdKindsAccess.contains k) then pure ()
    else throw s!"unsupported metadata !{k}"

end LLVM2Lean.Frontend.Elab
