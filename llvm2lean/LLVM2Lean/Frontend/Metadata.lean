import Std.Data.HashMap
import LLVM2Lean.Frontend.Raw

/-!
# The metadata payloads the semantics reads

Metadata is kept in `Raw` as an uninterpreted tree, with attachments by kind (one per kind on an
instruction, the last written, as LLVM keeps it). This module decodes the payloads the semantics
honours (`LangRef.md` "Metadata"; docs: reading a module, "Flags and metadata the parser keeps"):

* `!range !{iN lo, iN hi, …}` on loads and calls: the value lies in one of the half-open,
  possibly wrapping, intervals, else the result is poison;
* `!align !{i64 n}` on pointer loads: the pointer is `n`-aligned, else poison;
* `!nonnull !{}` on pointer loads: not null, else poison;
* `!noundef !{}` on loads: poison or undef is immediate UB;
* `!llvm.loop` with `llvm.loop.mustprogress` on a latch branch: the loop must make progress
  (docs: termination and progress, "Loops that owe progress");
* `!nofpclass !{i32 mask}` on floating-point loads: a value in an excluded class is poison;
* `!noalias.addrspace` on loads and stores: the accessed object is in none of the ranges of
  address spaces, else UB (decoded as `!range` is, `Elab.elabNoaliasAS`).

It also reads the `!llvm.loop` hints that let LLVM's vectorizer reorder floating-point reductions
(`loopReorders`), which the elaborator rejects in a module with floating-point math
(`Elab.checkFpHints`).

**Malformed payloads are errors, never "absent".** Dropping a malformed `!noundef` would make a
load more defined than LLVM's (LLVM's verifier rejects the module instead), so every decoder
returns `Except String`, with the conditions of `llvm/lib/IR/Verifier.cpp` at `llvmorg-23.1.3`
(`verifyRangeLikeMetadata`, `visitInstruction` for `!nonnull`/`!noundef`/`!align`). The `…?`
wrappers return `none` exactly on those errors.

Lookups of numbered nodes go through an `MdIndex` (a hash map built once per module); decoding a
module's attachments should build it once (`Module.mdIndex`) and use the `MdIndex.*` decoders.
-/

namespace LLVM2Lean.Frontend.Raw

/-- The numbered metadata nodes of a module, by number. -/
structure MdIndex where
  nodes : Std.HashMap Nat Md

/-- Index a module's numbered nodes (linear, once). -/
def Module.mdIndex (m : Module) : MdIndex :=
  ⟨m.mdNodes.foldl (fun h (i, n) => h.insert i n) {}⟩

/-- Follow references to numbered nodes (bounded by the number of nodes, so cycles end). -/
def MdIndex.resolve (ix : MdIndex) (md : Md) : Md :=
  go ix.nodes.size md
where
  go : Nat → Md → Md
    | 0, md => md
    | k + 1, .ref n => match ix.nodes.get? n with
      | some md' => go k md'
      | none => .ref n
    | _, md => md

/-- The elements of a tuple, after resolving references. -/
def MdIndex.tuple? (ix : MdIndex) (md : Md) : Option (List Md) :=
  match ix.resolve md with
  | .tuple _ es => some es
  | _ => none

/-- An integer constant used as metadata (`i64 4`), as its width and value reduced to
`[0, 2^w)` (LLVM truncates a literal to its type's width). -/
def Md.intConst? : Md → Option (Nat × Nat)
  | .value ⟨.int w, .int v⟩ => some (w, (v % (2 ^ w : Nat)).toNat)
  | .value ⟨.int 1, .bool b⟩ => some (1, if b then 1 else 0)
  | _ => none

/-- Signed value of a `w`-bit two's-complement number given in `[0, 2^w)`. -/
def toSigned (w v : Nat) : Int := if v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

/-- Whether two wrapping ranges of `w` bits intersect: each is one or two unsigned intervals. -/
def rangesIntersect (w : Nat) (a b : Nat × Nat) : Bool :=
  let parts (r : Nat × Nat) : List (Nat × Nat) :=
    if r.1 < r.2 then [r] else [(r.1, 2 ^ w), (0, r.2)].filter fun (l, h) => l < h
  (parts a).any fun (l1, h1) => (parts b).any fun (l2, h2) => l1 < h2 && l2 < h1

/-- `!range`: the intervals `[lo, hi)` (values in `[0, 2^w)`) of an `iw` value
(`Verifier::verifyRangeLikeMetadata`): a non-empty even number of integer operands of type `iw`,
each interval neither empty nor full, the intervals disjoint, ordered by signed lower bound, and
not contiguous (also the last with the first when there are more than two). -/
def MdIndex.decodeRange (ix : MdIndex) (w : Nat) (md : Md) : Except String (List (Nat × Nat)) := do
  let some es := ix.tuple? md | throw "!range is not a metadata tuple"
  if es.length % 2 != 0 then throw "Unfinished range!"
  if es.isEmpty then throw "It should have at least one range!"
  let cs ← es.mapM fun e => match e.intConst? with
    | some (w', v) => if w' == w then pure v else throw "Range types must match instruction type!"
    | none => throw "The lower limit must be an integer!"
  let rec pairs : List Nat → List (Nat × Nat)
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []
  let rs := pairs cs
  let contiguous (a b : Nat × Nat) := a.2 == b.1 || a.1 == b.2
  let mut last : Option (Nat × Nat) := none
  for (lo, hi) in rs do
    if lo == hi then
      if lo != 0 && lo != 2 ^ w - 1 then
        throw "The upper and lower limits cannot be the same value"
      throw "Range must not be empty!"
    if let some l := last then
      if rangesIntersect w (lo, hi) l then throw "Intervals are overlapping"
      if toSigned w lo ≤ toSigned w l.1 then throw "Intervals are not in order"
      if contiguous (lo, hi) l then throw "Intervals are contiguous"
    last := some (lo, hi)
  if rs.length > 2 then
    match rs.head?, last with
    | some f, some l =>
      if rangesIntersect w f l then throw "Intervals are overlapping"
      if contiguous f l then throw "Intervals are contiguous"
    | _, _ => pure ()
  return rs

/-- `!align !{i64 n}` (`Verifier::visitInstruction`): one `i64` operand, a power of two not
above `2^32`. -/
def MdIndex.decodeAlign (ix : MdIndex) (md : Md) : Except String Nat := do
  let some es := ix.tuple? md | throw "!align is not a metadata tuple"
  let [e] := es | throw "align takes one operand!"
  let some (64, v) := e.intConst? | throw "align metadata value must be an i64!"
  if v == 0 || v &&& (v - 1) != 0 then throw "align metadata value must be a power of 2!"
  if v > 2 ^ 32 then throw "alignment is larger that implementation defined limit"
  return v

/-- `!nonnull` and `!noundef` (`Verifier::visitInstruction`): the payload must be the empty tuple
`!{}`; `kind` names the attachment in the error. -/
def MdIndex.decodeFlag (ix : MdIndex) (kind : String) (md : Md) : Except String Unit := do
  match ix.tuple? md with
  | some [] => pure ()
  | _ => throw s!"{kind} metadata must be empty"

/-- `!nofpclass` (LangRef "`nofpclass` Metadata", `LangRef c46feed:7890-7897`): one `i32` constant,
a nonzero 10-bit mask of `nofpclass`'s format (`Verifier::visitNoFPClassMetadata`,
`Verifier.cpp:4538-4556` at `llvmorg-23.1.3`, whose messages these are). -/
def MdIndex.decodeNoFPClass (ix : MdIndex) (md : Md) : Except String Nat := do
  let some es := ix.tuple? md | throw "nofpclass must have exactly one entry"
  let [e] := es | throw "nofpclass must have exactly one entry"
  let some (32, v) := e.intConst? | throw "nofpclass entry must be a constant i32"
  if v == 0 then throw "'nofpclass' must have at least one test bit set"
  if v > 1023 then throw "Invalid value for 'nofpclass' test mask"
  return v

/-- The loop identifier lets LLVM's loop vectorizer reorder floating-point reductions:
`llvm.loop.vectorize.enable` with a nonzero value, or `llvm.loop.vectorize.width` above 1
(`LoopVectorizeHints::allowReordering`, `LoopVectorizationLegality.cpp:250-256` at
`llvmorg-23.1.3`), among its properties or in a followup property. A followup
(`llvm.loop.distribute.followup_all`, …: every property whose name contains `.followup`) lists the
properties of the loops a transformation makes from this one (`makeFollowupLoopID`,
`LoopUtils.cpp:316-327`): Clang writes `#pragma clang loop distribute(enable) vectorize(enable)` as
a vectorize hint inside `llvm.loop.distribute.followup_all` (`CGLoopInfo.cpp:360`), and loop
distribution runs before the vectorizer (`PassBuilderPipelines.cpp:1640`, `:1351`). Followups are
read recursively; a numbered node is entered once, and when more followups remain than `fuel` allows
the answer is "reorders" (only a module that inlines followup tuples within followup tuples can get
there). -/
def MdIndex.loopReorders (ix : MdIndex) (md : Md) : Bool :=
  match ix.tuple? md with
  | some (_ :: props) => go (ix.nodes.size + props.length + 1) props {}
  | _ => false
where
  /-- `work`: the properties left to read; `seen`: the numbered nodes already read; `fuel`: the
  followup properties that may still be entered. -/
  go (fuel : Nat) (work : List Md) (seen : Std.HashSet Nat) : Bool :=
    match work with
    | [] => false
    | p :: rest =>
      let fresh := match p with
        | .ref n => !seen.contains n
        | _ => true
      let seen := match p with
        | .ref n => seen.insert n
        | _ => seen
      if !fresh then go fuel rest seen else
      match ix.tuple? p with
      | some (n :: ops) => match (ix.resolve n).string?, ops.map fun v => (ix.resolve v).intConst? with
        | some "llvm.loop.vectorize.enable", [some (_, k)] => k != 0 || go fuel rest seen
        | some "llvm.loop.vectorize.width", [some (_, k)] => 1 < k || go fuel rest seen
        | some name, _ =>
          if (name.splitOn ".followup").length < 2 then go fuel rest seen
          else match fuel with
            | 0 => true
            | f + 1 => go f (ops ++ rest) seen
        | none, _ => go fuel rest seen
      | _ => go fuel rest seen
  termination_by (fuel, work.length)

/-- The properties of a loop identifier `!llvm.loop !N`: its tuple is `distinct !{!N, props…}`,
each property a tuple whose first element is a name (`!{!"llvm.loop.mustprogress"}`); other
operands (debug locations) are skipped. -/
def MdIndex.loopProps (ix : MdIndex) (md : Md) : List String :=
  match ix.tuple? md with
  | some (_ :: props) => props.filterMap fun p =>
      match ix.tuple? p with
      | some (n :: _) => (ix.resolve n).string?
      | _ => none
  | _ => []

/-! ## Module-level wrappers (build the index per call; for occasional lookups) -/

def Module.resolveMd (m : Module) (md : Md) : Md := m.mdIndex.resolve md

def Module.mdTuple? (m : Module) (md : Md) : Option (List Md) := m.mdIndex.tuple? md

/-- `!range` of an `iw` value, or `none` when malformed (see `MdIndex.decodeRange`). The type
returned is the operand type. -/
def Module.rangeMd? (m : Module) (md : Md) : Option (Ty × List (Int × Int)) :=
  let ix := m.mdIndex
  match ix.tuple? md with
  | some (e :: _) => match e.intConst? with
    | some (w, _) => match ix.decodeRange w md with
      | .ok rs => some (.int w, rs.map fun (lo, hi) => ((lo : Int), (hi : Int)))
      | .error _ => none
    | none => none
  | _ => none

/-- `!align`, or `none` when malformed. -/
def Module.alignMd? (m : Module) (md : Md) : Option Nat :=
  match m.mdIndex.decodeAlign md with
  | .ok n => some n
  | .error _ => none

/-- Whether a node is the empty tuple `!{}` (the only well-formed payload of `!nonnull` and
`!noundef`; anything else is an error, not "absent"). -/
def Module.isEmptyMd (m : Module) (md : Md) : Bool :=
  m.mdTuple? md == some []

def Module.loopProps (m : Module) (md : Md) : List String := m.mdIndex.loopProps md

/-- Whether a loop identifier carries `llvm.loop.mustprogress`. -/
def Module.loopMustProgress (m : Module) (md : Md) : Bool :=
  (m.loopProps md).contains "llvm.loop.mustprogress"

end LLVM2Lean.Frontend.Raw
