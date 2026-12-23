import LLVM2Lean.Frontend.Parser.Values

/-!
# Attributes (`LLParser::parseEnumAttribute`, `parseFnAttributeValuePairs`,
`parseOptionalParamOrReturnAttrs`)

Every attribute of LLVM 23 is known by name, argument form and the positions where it may appear
(`llvm/include/llvm/IR/Attributes.td` at `llvmorg-23.1.6`, whose 104 attributes `attrTable` lists,
with the legacy spellings below). A word that is not an attribute of
the current position ends the attribute list, exactly as in `LLParser`: the next parse step then
reports it if it is not what comes next (`define void @f() foo {` fails on `foo` expecting `{`).
So an unknown attribute is always a parse error, never silently skipped. No attribute is
rejected for policy reasons: `byval`, `sret`, `inalloca`, … are data for the semantics.

Argument values are checked as `LLParser` checks them (`nofpclass` tests, `allockind` kinds,
`denormal_fpenv` modes, `range` width and emptiness, ordered `initializes`, `captures(none)`
alone, alignments powers of two, non-zero byte counts). Lists are then *resolved* like LLVM's
`AttrBuilder` (see *Resolution* below): one attribute per kind, groups on top, legacy memory
keywords on functions folded into `memory(…)`.
-/

namespace LLVM2Lean.Frontend.Parser

open Raw

/-- Where an attribute may appear (`Attributes.td` `FnAttr`, `ParamAttr`, `RetAttr`). -/
structure AttrPos where
  fn : Bool := false
  param : Bool := false
  ret : Bool := false

/-- How an attribute's argument is written. -/
inductive AttrForm where
  /-- No argument. -/
  | plain
  /-- `align N` / `align(N)` / `align=N`. -/
  | align
  /-- `alignstack(N)` / `alignstack=N`. -/
  | alignStack
  /-- `name(N)`; for `dead_on_return` the argument is optional. -/
  | bytes (optional : Bool)
  /-- `name(T)`. -/
  | type
  | range | initializes | captures | memory | noFPClass | allocSize | allocKind | uwtable
  | vscaleRange | denormalFPEnv

/-- LLVM 23's attributes. -/
def attrTable : List (String × AttrForm × AttrPos) :=
  let F : AttrPos := { fn := true }
  let Pa : AttrPos := { param := true }
  let PR : AttrPos := { param := true, ret := true }
  let FP : AttrPos := { fn := true, param := true }
  let all : AttrPos := { fn := true, param := true, ret := true }
  [("align", .align, PR), ("allocalign", .plain, Pa), ("allocptr", .plain, Pa),
   ("allocsize", .allocSize, F),
   ("alwaysinline", .plain, F), ("builtin", .plain, F), ("byval", .type, Pa),
   ("byref", .type, Pa), ("noundef", .plain, PR), ("cold", .plain, F),
   ("convergent", .plain, F), ("dereferenceable", .bytes false, PR),
   ("dereferenceable_or_null", .bytes false, PR), ("elementtype", .type, PR),
   ("flatten", .plain, F), ("fn_ret_thunk_extern", .plain, F), ("hybrid_patchable", .plain, F),
   ("inalloca", .type, Pa), ("initializes", .initializes, Pa), ("inlinehint", .plain, F),
   ("inreg", .plain, PR), ("jumptable", .plain, F), ("memory", .memory, F),
   ("nofpclass", .noFPClass, PR), ("minsize", .plain, F), ("naked", .plain, F),
   ("nest", .plain, Pa), ("noalias", .plain, PR), ("nobuiltin", .plain, F),
   ("nocallback", .plain, F), ("captures", .captures, Pa),
   ("nocreateundeforpoison", .plain, F), ("nodivergencesource", .plain, F),
   ("noduplicate", .plain, F), ("noext", .plain, PR), ("nofree", .plain, FP),
   ("dead_on_unwind", .plain, Pa), ("dead_on_return", .bytes true, Pa),
   ("noimplicitfloat", .plain, F), ("noinline", .plain, F), ("nooutline", .plain, F),
   ("noipa", .plain, F), ("nonlazybind", .plain, F), ("nomerge", .plain, F),
   ("nonnull", .plain, PR), ("norecurse", .plain, F), ("noredzone", .plain, F),
   ("noreturn", .plain, F), ("nosync", .plain, F), ("nocf_check", .plain, F),
   ("noprofile", .plain, F), ("skipprofile", .plain, F), ("nounwind", .plain, F),
   ("nosanitize_bounds", .plain, F), ("nosanitize_coverage", .plain, F),
   ("null_pointer_is_valid", .plain, F), ("optdebug", .plain, F),
   ("optforfuzzing", .plain, F), ("optsize", .plain, F), ("optnone", .plain, F),
   ("preallocated", .type, FP), ("range", .range, PR), ("readnone", .plain, FP),
   ("readonly", .plain, FP), ("returned", .plain, Pa), ("immarg", .plain, Pa),
   ("returns_twice", .plain, F), ("safestack", .plain, F), ("shadowcallstack", .plain, F),
   ("signext", .plain, PR), ("alignstack", .alignStack, all), ("speculatable", .plain, F),
   ("ssp", .plain, F), ("sspreq", .plain, F), ("sspstrong", .plain, F),
   ("strictfp", .plain, F), ("sret", .type, Pa), ("sanitize_address", .plain, F),
   ("sanitize_thread", .plain, F), ("sanitize_type", .plain, F),
   ("sanitize_memory", .plain, F), ("sanitize_hwaddress", .plain, F),
   ("sanitize_memtag", .plain, F), ("sanitize_numerical_stability", .plain, F),
   ("sanitize_realtime", .plain, F), ("sanitize_realtime_blocking", .plain, F),
   ("sanitize_alloc_token", .plain, F), ("speculative_load_hardening", .plain, F),
   ("swifterror", .plain, Pa), ("swiftself", .plain, Pa), ("swiftasync", .plain, Pa),
   ("uwtable", .uwtable, F), ("vscale_range", .vscaleRange, F), ("willreturn", .plain, F),
   ("writable", .plain, Pa), ("writeonly", .plain, FP), ("zeroext", .plain, PR),
   ("mustprogress", .plain, F), ("presplitcoroutine", .plain, F),
   ("coro_only_destroy_when_complete", .plain, F), ("coro_elide_safe", .plain, F),
   ("denormal_fpenv", .denormalFPEnv, F), ("allockind", .allocKind, F), ("hot", .plain, F),
   ("disable_sanitizer_instrumentation", .plain, F),
   -- Legacy function memory attributes, upgraded by LLVM to `memory(…)` (`upgradeMemoryAttr`).
   ("argmemonly", .plain, F), ("inaccessiblememonly", .plain, F),
   ("inaccessiblemem_or_argmemonly", .plain, F),
   -- `nocapture` is the legacy spelling of `captures(none)` on parameters.
   ("nocapture", .plain, Pa),
   -- `nofreeobj` (`LangRef c46feed:1594-1616`) is new since LLVM 23, whose `llvm-as` rejects it, so
   -- Clang 23.1.5 never emits it; the semantics gives it a meaning (docs: attributes and operand
   -- bundles, "nofree and nofreeobj"), so it is parsed.
   ("nofreeobj", .plain, PR)]

/-- The positions an attribute list is parsed at. -/
inductive AttrCtx where
  | fn | param | ret
  deriving BEq

def lookupAttr (ctx : AttrCtx) (name : String) : Option AttrForm :=
  match attrTable.find? (·.1 == name) with
  | some (_, form, pos) =>
    let ok := match ctx with | .fn => pos.fn | .param => pos.param | .ret => pos.ret
    -- `align` on a function is moved to the function's alignment (`LLParser.cpp:7172-7176`).
    if ok || (ctx == .fn && name == "align") then some form else none
  | none => none

def modRef? : String → Option ModRef
  | "none" => some .none | "read" => some .read | "write" => some .write
  | "readwrite" => some .readwrite | _ => none

def memLoc? : String → Option MemLoc
  | "argmem" => some .argmem | "inaccessiblemem" => some .inaccessiblemem
  | "errnomem" => some .errnomem | "target_mem" => some .target_mem
  | "target_mem0" => some .target_mem0 | "target_mem1" => some .target_mem1 | _ => none

def captureComp? : String → Option CaptureComp
  | "none" => some .none | "address" => some .address
  | "address_is_null" => some .address_is_null | "provenance" => some .provenance
  | "read_provenance" => some .read_provenance | _ => none

/-- A word, or the name of a label token (`argmem:` is lexed as a label). -/
def parseWordOrLabel : P (String × Bool) := do
  match ← peek with
  | .kw s => bump; return (s, false)
  | .label (.named s) => bump; return (s, true)
  | _ => expected "a keyword"

/-! ## Memory effects

`memory(…)` and the legacy function keywords `readnone`, `readonly`, `writeonly`, `argmemonly`,
`inaccessiblememonly`, `inaccessiblemem_or_argmemonly` all denote one `MemoryEffects` value
(`llvm/Support/ModRef.h`): an access kind per location. The parser computes it and stores it as a
single canonical `Attr.memory` (`resolveFnAttrs`). -/

/-- An access kind as (read, write) bits. -/
def modRefBits : ModRef → Bool × Bool
  | .none => (false, false) | .read => (true, false) | .write => (false, true)
  | .readwrite => (true, true)

def modRefOfBits : Bool × Bool → ModRef
  | (false, false) => .none | (true, false) => .read | (false, true) => .write
  | (true, true) => .readwrite

def modRefMeet (a b : ModRef) : ModRef :=
  modRefOfBits ((modRefBits a).1 && (modRefBits b).1, (modRefBits a).2 && (modRefBits b).2)

/-- A `MemoryEffects` value: the access kind of each location. -/
structure MemEff where
  argmem : ModRef
  inaccessiblemem : ModRef
  errnomem : ModRef
  other : ModRef
  target_mem0 : ModRef
  target_mem1 : ModRef
  deriving BEq

def MemEff.all (k : ModRef) : MemEff := ⟨k, k, k, k, k, k⟩

def MemEff.meet (a b : MemEff) : MemEff :=
  ⟨modRefMeet a.argmem b.argmem, modRefMeet a.inaccessiblemem b.inaccessiblemem,
   modRefMeet a.errnomem b.errnomem, modRefMeet a.other b.other,
   modRefMeet a.target_mem0 b.target_mem0, modRefMeet a.target_mem1 b.target_mem1⟩

/-- Set the access kind of a written location (`target_mem` sets both target locations). -/
def MemEff.set (m : MemEff) (l : MemLoc) (k : ModRef) : MemEff :=
  match l with
  | .argmem => { m with argmem := k }
  | .inaccessiblemem => { m with inaccessiblemem := k }
  | .errnomem => { m with errnomem := k }
  | .target_mem => { m with target_mem0 := k, target_mem1 := k }
  | .target_mem0 => { m with target_mem0 := k }
  | .target_mem1 => { m with target_mem1 := k }

/-- The effects a `memory(…)` attribute denotes: locations start at `none`, a default sets them
all, then each `loc: kind` overrides its location (`LLParser::parseMemoryAttr`). -/
def MemEff.ofAttr (dflt : Option ModRef) (locs : List (MemLoc × ModRef)) : MemEff :=
  locs.foldl (fun m (l, k) => m.set l k) (MemEff.all (dflt.getD .none))

/-- The canonical `memory(…)` of an effects value, spelled as LLVM prints it
(`Attribute::getAsString`): the default kind (the `other` location) unless it is `none` and some
location differs, then every location whose kind differs from the default, the two target
locations as one `target_mem` when they agree. -/
def MemEff.toAttr (m : MemEff) : Attr :=
  let targets : List (MemLoc × ModRef) :=
    if m.target_mem0 == m.target_mem1 then [(.target_mem, m.target_mem0)]
    else [(.target_mem0, m.target_mem0), (.target_mem1, m.target_mem1)]
  let locs : List (MemLoc × ModRef) :=
    (([(.argmem, m.argmem), (.inaccessiblemem, m.inaccessiblemem), (.errnomem, m.errnomem)] :
      List (MemLoc × ModRef)) ++ targets).filter (·.2 != m.other)
  .memory (if m.other != .none || locs.isEmpty then some m.other else none) locs

/-- The effects of a legacy function memory keyword (`LLParser::upgradeMemoryAttr`). -/
def legacyMemory? : String → Option MemEff
  | "readnone" => some (.all .none)
  | "readonly" => some (.all .read)
  | "writeonly" => some (.all .write)
  | "argmemonly" => some { MemEff.all .none with argmem := .readwrite }
  | "inaccessiblememonly" => some { MemEff.all .none with inaccessiblemem := .readwrite }
  | "inaccessiblemem_or_argmemonly" =>
    some { MemEff.all .none with argmem := .readwrite, inaccessiblemem := .readwrite }
  | _ => none

/-! ## Attribute arguments -/

/-- `memory(…)` after the keyword (`LLParser::parseMemoryAttr`). -/
partial def parseMemoryArgs : P Attr := do
  expectSym '('
  let rec go (dflt : Option ModRef) (locs : Array (MemLoc × ModRef)) (seenTarget : Bool) :
      P Attr := do
    let line ← curLine
    let (w, isLabel) ← parseWordOrLabel
    let loc? ← if isLabel || (← isSym ':') then
        let _ ← eatSym ':'
        match memLoc? w with
        | some l => pure (some l)
        | none => failAt line s!"unknown memory location '{w}'"
      else pure none
    let (dflt, locs, seenTarget) ← match loc? with
      | some l =>
        let (k, _) ← parseWordOrLabel
        match modRef? k with
        | some mr =>
          if l == .target_mem && seenTarget then
            failAt line "target memory default access kind must be specified first"
          pure (dflt, locs.push (l, mr), seenTarget || l == .target_mem0 || l == .target_mem1)
        | none => failPrev s!"expected access kind (none, read, write, readwrite), found '{k}'"
      | none =>
        match modRef? w with
        | some mr =>
          if !locs.isEmpty then failAt line "default access kind must be specified first"
          pure (some mr, locs, seenTarget)
        | none => failAt line s!"expected memory location or access kind, found '{w}'"
    if ← eatSym ')' then return .memory dflt locs.toList
    expectSym ','
    go dflt locs seenTarget
  go none #[] false

/-- `captures(…)` after the keyword (`LLParser::parseCapturesAttr`): components of the other
uses, then optionally `ret:` and the components of the returned copies. `none` stands alone in its
part. -/
partial def parseCapturesArgs : P Attr := do
  expectSym '('
  let rec go (other : Array CaptureComp) (ret : Option (Array CaptureComp)) : P Attr := do
    let line ← curLine
    let (w, isLabel) ← parseWordOrLabel
    let (w, ret) ← if isLabel || (w == "ret" && (← isSym ':')) then
        if w != "ret" then failAt line s!"expected 'ret:', found '{w}:'"
        let _ ← eatSym ':'
        if ret.isSome then failAt line "duplicate 'ret' location"
        let (w', _) ← parseWordOrLabel
        pure (w', some #[])
      else pure (w, ret)
    let some c := captureComp? w
      | failPrev s!"expected one of 'none', 'address', 'address_is_null', 'provenance' or \
          'read_provenance', found '{w}'"
    let part := ret.getD other
    if !part.isEmpty && (c == .none || part.contains .none) then
      failPrev "cannot use 'none' with other component"
    let (other, ret) := match ret with
      | some r => (other, some (r.push c))
      | none => (other.push c, ret)
    if ← eatSym ')' then return .captures other.toList (ret.map (·.toList))
    expectSym ','
    go other ret
  go #[] none

/-- A two's-complement value of `w` bits, as a natural number in `[0, 2^w)`. -/
def wrapTo (w : Nat) (v : Int) : Nat := (v % (2 ^ w : Nat)).toNat

/-- The width of the `APSInt` the lexer makes of a literal (`APSInt(StringRef)`): the active bits
of a non-negative value, the significant bits of a negative one, at least 1. -/
def literalWidth (v : Int) : Nat :=
  if v ≥ 0 then max 1 (Nat.log2 v.toNat + 1)
  else if v == -1 then 1 else Nat.log2 (-v - 1).toNat + 2

/-- `range(iN lo, hi)` after the keyword (`LLParser::parseRangeAttr`): integer type, bounds that
fit the width, and `lo ≠ hi` unless both are 0 (`range(iN 0, 0)` is the empty set). -/
def parseRangeArgs : P Attr := do
  expectSym '('
  let line ← curLine
  let t ← parseType
  let .int w := t | failAt line "the range must have integer type!"
  let bound : P Int := do
    let line ← curLine
    let v ← parseInt
    if literalWidth v > w then
      failAt line "integer is too large for the bit width of specified type"
    return v
  let lo ← bound
  expectSym ','
  let hi ← bound
  if wrapTo w lo == wrapTo w hi && wrapTo w lo != 0 then
    fail "the range represent the empty set but limits aren't 0!"
  expectSym ')'
  return .range t lo hi

/-- `initializes((lo, hi), …)` after the keyword (`LLParser::parseInitializesAttr`): non-empty
intervals, ordered and separated (`ConstantRangeList::isOrderedRanges`), on 64-bit offsets. -/
def parseInitializesArgs : P Attr := do
  let line ← curLine
  expectSym '('
  let rs ← sepByComma false do
    expectSym '('
    let lo ← parseInt
    expectSym ','
    let hi ← parseInt
    expectSym ')'
    if lo == hi then fail "the range should not represent the full or empty set!"
    return (lo, hi)
  expectSym ')'
  let signed64 (v : Int) : Int := let u := wrapTo 64 v; if u ≥ 2 ^ 63 then u - 2 ^ 64 else u
  let rec ordered : List (Int × Int) → Option Int → Bool
    | [], _ => true
    | (lo, hi) :: rest, prevHi =>
      let lo := signed64 lo
      let hi := signed64 hi
      lo < hi && (prevHi.all (· < lo)) && ordered rest (some hi)
  if !ordered rs none then failAt line "Invalid (unordered or overlapping) range list"
  return .initializes rs

/-- The test names of `nofpclass` (`LLParser.cpp` `keywordToFPClassTest`). -/
def fpClassTests : List String :=
  ["all", "nan", "snan", "qnan", "inf", "ninf", "pinf", "norm", "nnorm", "pnorm", "sub", "nsub",
   "psub", "zero", "nzero", "pzero"]

/-- `nofpclass(test …)` or `nofpclass(mask)` after the keyword (`LLParser::parseNoFPClassAttr`). -/
partial def parseNoFPClassArgs : P Attr := do
  expectSym '('
  match ← peek with
  | .int n =>
    let line ← curLine
    bump
    if n ≤ 0 || n > 1023 then failAt line "invalid mask value for 'nofpclass'"
    expectSym ')'
    return .noFPClass [] (some n.toNat)
  | _ =>
    let rec go (acc : Array String) : P Attr := do
      match ← peek with
      | .kw s =>
        if !fpClassTests.contains s then expected "nofpclass test mask"
        bump; go (acc.push s)
      | .sym ')' =>
        if acc.isEmpty then expected "nofpclass test mask"
        bump; return .noFPClass acc.toList none
      | _ => expected "nofpclass test mask"
    go #[]

/-- `allockind("k,…")` after the keyword (`LLParser::parseAllocKind`). -/
def parseAllocKindArgs : P Attr := do
  expectSym '('
  let line ← curLine
  let s ← parseStr
  for k in s.splitOn "," do
    unless ["alloc", "realloc", "free", "uninitialized", "zeroed", "aligned"].contains k do
      failAt line s!"unknown allockind {k}"
  expectSym ')'
  return .allocKind s

/-- One `mode` or `mode|mode` of `denormal_fpenv` (`LLParser::parseDenormalFPEnvEntry`). -/
def parseDenormalEntry : P String := do
  let kind : P String := do
    match ← peek with
    | .kw k =>
      if ["ieee", "preservesign", "positivezero", "dynamic"].contains k then bump; return k
      expected "denormal behavior kind (ieee, preservesign, positivezero, dynamic)"
    | _ => expected "denormal behavior kind (ieee, preservesign, positivezero, dynamic)"
  let out ← kind
  if ← eatSym '|' then return out ++ "|" ++ (← kind)
  return out

/-- `denormal_fpenv(mode[, float: mode])` after the keyword (`LLParser::parseDenormalFPEnvAttr`);
stored as its canonical text. -/
def parseDenormalFPEnvArgs : P Attr := do
  expectSym '('
  let dflt ← if (← peek) == .label (.named "float") then pure none
    else pure (some (← parseDenormalEntry))
  let comma ← eatSym ','
  let f32 ← if (← peek) == .label (.named "float") then
      if dflt.isSome && !comma then expected "',' before float:"
      bump
      pure (some (← parseDenormalEntry))
    else pure none
  if comma && f32.isNone then expected "'float:'"
  expectSym ')'
  let parts := dflt.toList ++ (f32.map ("float: " ++ ·)).toList
  return .denormalFPEnv (", ".intercalate parts)

/-- `( N )` with `N > 0`, for `dereferenceable`, `dereferenceable_or_null`, `dead_on_return`
(`LLParser::parseOptionalAttrBytes`). -/
def parseBytesArg : P Nat := do
  expectSym '('
  let line ← curLine
  let n ← parseNat
  if n == 0 then failAt line "byte count specified must be non-zero"
  expectSym ')'
  return n

/-- A stack alignment: a power of two (`LLParser::parseOptionalStackAlignment`). -/
def parseStackAlignValue : P Nat := do
  let line ← curLine
  let n ← parseNat
  if !isPowerOfTwo n then failAt line "stack alignment is not a power of two"
  return n

/-- The argument of an attribute, after its name. `inGroup` selects the `name=N` spellings that
attribute groups use for `align` and `alignstack`. -/
partial def parseAttrArgs (name : String) (form : AttrForm) (inGroup : Bool) : P Attr := do
  match form with
  | .plain => return .enum name
  | .align =>
    if inGroup then expectSym '='; return .align (← parseAlignValue)
    if ← eatSym '(' then
      let a ← parseAlignValue
      expectSym ')'
      return .align a
    return .align (← parseAlignValue)
  | .alignStack =>
    if inGroup then expectSym '='; return .alignStack (← parseStackAlignValue)
    expectSym '('
    let a ← parseStackAlignValue
    expectSym ')'
    return .alignStack a
  | .bytes optional =>
    if optional && !(← isSym '(') then return .enum name
    return .bytes name (← parseBytesArg)
  | .type =>
    expectSym '('
    let t ← parseType
    expectSym ')'
    return .type name t
  | .range => parseRangeArgs
  | .initializes => parseInitializesArgs
  | .captures => parseCapturesArgs
  | .memory => parseMemoryArgs
  | .noFPClass => parseNoFPClassArgs
  | .allocSize =>
    expectSym '('
    let a ← parseNat
    let line ← curLine
    let b ← if ← eatSym ',' then pure (some (← parseNat)) else pure none
    if b == some a then failAt line "'allocsize' indices can't refer to the same parameter"
    expectSym ')'
    return .allocSize a b
  | .allocKind => parseAllocKindArgs
  | .uwtable =>
    if ← eatSym '(' then
      let k ← match ← next with
        | .kw "sync" => pure "sync"
        | .kw "async" => pure "async"
        | _ => failPrev "expected unwind table kind"
      expectSym ')'
      return .uwtable (some k)
    return .uwtable none
  | .vscaleRange =>
    expectSym '('
    let a ← parseNat
    let b ← if ← eatSym ',' then pure (some (← parseNat)) else pure none
    expectSym ')'
    return .vscaleRange a b
  | .denormalFPEnv => parseDenormalFPEnvArgs

/-- A string attribute `"key"` or `"key"="value"`. -/
def parseStrAttr : P Attr := do
  let k ← parseStr
  if ← eatSym '=' then return .str k (some (← parseStr))
  return .str k none

/-! ## Resolution (`AttrBuilder`)

LLVM keeps at most one attribute per kind: adding one replaces the previous attribute of its kind
(`AttrBuilder::addAttributeImpl`), so within a written list the last of a kind wins. A function
attribute list additionally upgrades the legacy memory keywords: their effects are intersected and,
if any was written, replace any `memory(…)` of the list at its end
(`LLParser::parseFnAttributeValuePairs`). Attribute groups `#N` referenced by the list are merged
on top afterwards, in reference order (`LLParser::validateEndOfModule`), so a group's attribute
replaces an inline attribute of its kind. A group's own body is resolved the same way when it is
defined; redefining a group replaces it. The result has at most one attribute per kind, in
first-written order. -/

/-- The kind of an attribute: attributes of one kind replace each other. `nocapture` is
`captures(none)` and `dead_on_return` with or without bytes is one kind. -/
def attrKind : Attr → String := Attr.kind

/-- Add an attribute: replace the attribute of its kind in place, or append it. `nocapture` is
stored as `captures(none)`; a `memory(…)` is stored canonically (`MemEff.toAttr`). -/
def addAttr (acc : Array Attr) (a : Attr) : Array Attr :=
  let a := match a with
    | .enum "nocapture" => .captures [.none] none
    | .memory d ls => (MemEff.ofAttr d ls).toAttr
    | a => a
  let k := attrKind a
  match acc.findIdx? (attrKind · == k) with
  | some i => acc.set! i a
  | none => acc.push a

/-- Resolve a written function attribute list (no group references): last of a kind wins, then
the legacy memory keywords replace `memory(…)`. -/
def resolveFnList (written : Array Attr) : Array Attr := Id.run do
  let mut acc : Array Attr := #[]
  let mut legacy : Option MemEff := none
  for a in written do
    match a with
    | .enum n =>
      match legacyMemory? n with
      | some e => legacy := some ((legacy.getD (.all .readwrite)).meet e)
      | none => acc := addAttr acc a
    | _ => acc := addAttr acc a
  if let some e := legacy then acc := addAttr acc e.toAttr
  return acc

/-- Merge resolved groups on top of a resolved list, in order. -/
def mergeGroups (acc : Array Attr) (groups : Array (List Attr)) : List Attr :=
  (groups.foldl (fun acc g => g.foldl addAttr acc) acc).toList

/-- One attribute of a list at `ctx`, or `none` at the first token that is not one. -/
def parseOneAttr (ctx : AttrCtx) : P (Option Attr) := do
  match ← peek with
  | .str _ => return some (← parseStrAttr)
  | .kw w =>
    match lookupAttr ctx w with
    | some form => bump; return some (← parseAttrArgs w form false)
    | none => return none
  | _ => return none

/-- Parameter or return attributes, resolved: as many as the current tokens spell (`LLParser`
`parseOptionalParamOrReturnAttrs`). -/
partial def parseParamAttrs (ctx : AttrCtx) : P (List Attr) := do
  let rec go (acc : Array Attr) : P (List Attr) := do
    match ← parseOneAttr ctx with
    | some a => go (addAttr acc a)
    | none => return acc.toList
  go #[]

/-- Function attributes (also of call sites and globals), with group references `#N` merged on
top (`parseFnAttributeValuePairs`). A reference to an undefined group contributes nothing, as in
LLVM, which merges only the groups it finds. -/
partial def parseFnAttrs : P (List Attr) := do
  let rec go (written : Array Attr) (groups : Array (List Attr)) : P (List Attr) := do
    if let .attrGrp n := ← peek then
      bump
      go written (groups.push ((← get).groups.getD n []))
    else match ← parseOneAttr .fn with
      | some a => go (written.push a) groups
      | none => return mergeGroups (resolveFnList written) groups
  go #[] #[]

/-- The body of `attributes #N = { … }`, after the `{`, resolved. Groups hold function
attributes (and `align`, `LLParser.cpp:1730-1734`); they are used by functions, call sites and
globals. -/
partial def parseGroupBody : P (List Attr) := do
  let rec go (acc : Array Attr) : P (List Attr) := do
    match ← peek with
    | .sym '}' => bump; return (resolveFnList acc).toList
    | .str _ => go (acc.push (← parseStrAttr))
    | .attrGrp _ => fail "cannot have an attribute group reference in an attribute group"
    | .kw w =>
      match lookupAttr .fn w with
      | some form => bump; go (acc.push (← parseAttrArgs w form true))
      | none =>
        if (attrTable.find? (·.1 == w)).isSome then
          fail s!"this attribute does not apply to functions: '{w}'"
        fail s!"unknown attribute '{w}' in attribute group"
    | t => fail s!"unexpected {t.describe} in attribute group"
  go #[]

end LLVM2Lean.Frontend.Parser
