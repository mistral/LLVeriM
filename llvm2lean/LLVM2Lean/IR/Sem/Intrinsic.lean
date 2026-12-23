import LLVM2Lean.IR.Sem.Eh
import LLVM2Lean.IR.Sem.Float
import LLVM2Lean.IR.Sem.VaList
import LLVM2Lean.IR.Sem.Sys.Raw

/-!
# Intrinsics (docs: intrinsic functions, "How an intrinsic is recognised")

`Intrinsic.exec i args fty` runs a call to the intrinsic `i` at the overloaded instance `fty`, on
argument values already evaluated left to right. Integer intrinsics apply lane-wise to vectors
through the value layer (`IUnIntr`, `IBinIntr`, `FunnelDir`, `OvfIntr`).

* `assume false` is UB; `assume poison` is UB too (LangRef: the argument must be true). The
  `align` bundle (`assumeAlign`) is UB on a misaligned address (`alignVerdict`), the `nonnull`
  bundle (`assumeNonnull`) on address 0, each also when some value of a poison operand violates
  it; a verdict that depends on a reading is `unsupported` at the bundles' end (`assumeKnown`),
  after their decided UB.
* `expect v, e` is `v`.
* `trap` throws `.trap`; `sideeffect` emits `Event.sideeffect`; `noalias.scope.decl` is a no-op.
* `memcpy`/`memmove`/`memset`: a poison length is UB (docs: intrinsic functions, "Standard C library
  intrinsics"); a set `isvolatile` runs the plain operation after a `sideeffect` event, or is
  `unsupported` where its effect is the target's (`volatileBulk`). A nonzero-length one is an
  access, checked against the active functions' `memory(...)` (`checkEffect`). `memcpy.inline` is
  `memcpy` whose ranges may not overlap from different addresses; equal ranges are defined, as for
  `memcpy` (`checkInlineRanges`).
* `fabs`/`copysign` are bit operations on the sign bit (docs: floating point, "Values are their
  bits"): poison propagates.
* `fma`/`fmuladd` are floating-point math operations (`fmaVal`, `fmuladdVal`), under the
  floating-point configuration (`SemCfg.fp`); so are `sqrt` and the round-to-integral `fround`
  (`Intrinsic.fUnaryCands`), and the minimum and maximum `fminmax` (`FP.minMax`: an operand or a
  NaN), on scalars of a format with arithmetic; `minnum`/`maxnum` order `-0` below `+0`, as
  LangRef does (`FMinMax.rule`).
* `ucmp`/`scmp` compare lane-wise into a narrower or wider integer (`cmp3`).
* `objectsize` is `unsupported`.
* `va_start`, `va_end` and `va_copy` are x86-64's variable arguments (`Sem/VaList.lean`).
* `syscall` is a system call through the raw entry, whole within the call's step (`Sys.raw`,
  `Sem/Sys/Raw.lean`), under the run's configuration, as the built-ins' calls are: the kernel's
  register as an `i64`; `exit_group` ends the run with its status, `exit` (one thread's end) is
  `unsupported`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

/-- **The window of the generic space a block lies in on `nvptx64`**, as `isspacep` tests it: its
home space when the IR allocated it in a specific one (1 global, 3 shared, 4 const, 5 local); for a
block of the generic space, local for an `alloca` (the backend places allocas in local memory,
`NVPTXLowerAlloca`), global for a module global and for the heap (the backend moves globals of the
generic space to the global one, `NVPTXGenericToNVVM`; the device heap is global memory). A
function, a `byval` copy (kernel parameters live in the parameter space, which this semantics
does not represent) and a label have no window here: `none`, which `isspacep` answers
`unsupported`. -/
def Fixed.gpuWindow (b : Fixed) : Option AddrSpace :=
  if b.copy || b.label then none
  else if b.space != 0 then some b.space
  else match b.kind with
    | .stack => some 5
    | .heap _ | .global | .const => some 1
    | .func => none

/-- `Fixed.gpuWindow` on a block's whole record. -/
def BlockMeta.gpuWindow (b : BlockMeta) : Option AddrSpace :=
  if b.copy || b.label then none
  else if b.space != 0 then some b.space
  else match b.kind with
    | .stack => some 5
    | .heap _ | .global | .const => some 1
    | .func => none

/-- **`llvm.nvvm.isspacep.<sp>(p)`** over the memory `m`: poison for a poison pointer; for a
pointer with provenance into an existing block, whether the block's window is `sp`
(`BlockMeta.gpuWindow`). `none` (answered `unsupported`) for the null pointer, an address without
provenance (which window it falls in depends on addresses this semantics does not lay out by
space), a pointer outside its block (`[0, size]`: its address may lie in any window, the same
reason), a block without a window, or an operand that is not one pointer. -/
def isspacepOf (sp : AddrSpace) (m : Mem) : List Val → Option (PVal 1)
  | [.ptr .poison] => some .poison
  | [.ptr (.val q)] =>
    if q.blk == 0 then none
    else match m.meta? q.blk with
      | some k =>
        if q.off.toNat ≤ k.size then k.gpuWindow.map fun w => .val (if w == sp then 1 else 0)
        else none
      | none => none
  | _ => none

/-- `isspacepOf` from the fixed fields `k?` of the operand's block, as the record request `fixedOf`
answers them. -/
def isspacepF (sp : AddrSpace) (k? : Option Fixed) : List Val → Option (PVal 1)
  | [.ptr .poison] => some .poison
  | [.ptr (.val q)] =>
    if q.blk == 0 then none
    else match k? with
      | some k =>
        if q.off.toNat ≤ k.size then k.gpuWindow.map fun w => .val (if w == sp then 1 else 0)
        else none
      | none => none
  | _ => none

/-- Lanes of a value of an integer-like type of lane width `w`, with a rebuild function. -/
def intLanes (t : Ty) (v : Val) : MG H ((w : Nat) × List (PVal w) × Bool) :=
  match t with
  | .int w => do return ⟨w, [← v.asInt w], false⟩
  | .fp f => do return ⟨f.width, [← v.asInt f.width], false⟩
  | .vec _ (.int w) => do return ⟨w, ← v.asIntLanes w, true⟩
  | .vec _ (.fp f) => do return ⟨f.width, ← v.asIntLanes f.width, true⟩
  | _ => throwIllFormed "intrinsic: not an integer-like type"

/-- Rebuild a value from lanes: a scalar, or a vector. -/
def ofLanes (w : Nat) (isVec : Bool) (xs : List (PVal w)) : MG H Val :=
  if isVec then pure (Val.ofLanes w xs)
  else match xs with
    | [x] => pure (.int w x)
    | _ => throwIllFormed "intrinsic: lane count"

/-- A lane-wise unary integer intrinsic. -/
def lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) : MG H Val := do
  let ⟨w, xs, v⟩ ← intLanes t a
  ofLanes w v (xs.map f)

/-- A lane-wise binary integer intrinsic. -/
def lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) : MG H Val := do
  let ⟨w, xs, v⟩ ← intLanes t a
  let ys ← if v then b.asIntLanes w else do pure [← b.asInt w]
  unless xs.length = ys.length do throwIllFormed "intrinsic: lane count mismatch"
  ofLanes w v (List.zipWith f xs ys)

/-- A lane-wise ternary integer intrinsic. -/
def lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) : MG H Val := do
  let ⟨w, xs, v⟩ ← intLanes t a
  let ys ← if v then b.asIntLanes w else do pure [← b.asInt w]
  let zs ← if v then c.asIntLanes w else do pure [← c.asInt w]
  unless xs.length = ys.length ∧ ys.length = zs.length do
    throwIllFormed "intrinsic: lane count mismatch"
  ofLanes w v (List.zipWith (fun x (y, z) => f x y z) xs (ys.zip zs))

/-- The candidates of a unary floating-point math intrinsic on a defined operand `x` of format
`f`: IEEE's result, or LangRef's NaNs under `nd` when it is a NaN (`FP.Res.cands`); none for an
intrinsic of another kind. -/
def Intrinsic.fUnaryCands (i : Intrinsic) (nd : NanDefault) (f : FTy) (x : BitVec f.width) :
    List (BitVec f.width) :=
  match i with
  | .sqrt => (FP.sqrt nd f x).cands
  | .fround d => (FP.roundInt d nd f x).cands
  | _ => []

/-- The `i1` immediate of `ctlz`/`cttz`/`abs`/`memcpy`: a literal (the checker requires one). -/
def immBool (v : Val) : MG H Bool := do
  match ← v.asInt 1 with
  | .val b => return b == 1
  | .poison => throwIllFormed "intrinsic: poison immediate argument"

/-- A defined length operand of `memcpy`/`memmove`/`memset`: poison is UB (docs: intrinsic
functions, "Standard C library intrinsics"). -/
def memLen (w : Nat) (v : Val) : MG H Nat := do
  return (← PVal.getDefined "memory intrinsic: poison length" (← v.asInt w)).toNat

/-- The overflow-checking arithmetic an intrinsic is (`llvm.*.with.overflow`), if it is one. -/
def OvfIntr.ofIntrinsic : Intrinsic → Option OvfIntr
  | .saddWithOverflow => some .sadd
  | .uaddWithOverflow => some .uadd
  | .ssubWithOverflow => some .ssub
  | .usubWithOverflow => some .usub
  | .smulWithOverflow => some .smul
  | .umulWithOverflow => some .umul
  | _ => none

/-- The integer binary operation an intrinsic is (`llvm.umin`, `llvm.sadd.sat`, …), if it is
one. -/
def IBinIntr.ofIntrinsic : Intrinsic → Option IBinIntr
  | .umin => some .umin
  | .umax => some .umax
  | .smin => some .smin
  | .smax => some .smax
  | .saddSat => some .saddSat
  | .uaddSat => some .uaddSat
  | .ssubSat => some .ssubSat
  | .usubSat => some .usubSat
  | .ushlSat => some .ushlSat
  | .sshlSat => some .sshlSat
  | _ => none

/-- The sign bit of a `w`-bit value. -/
def signMask (w : Nat) : BitVec w := BitVec.twoPow w (w - 1)

/-- **A checked `llvm.assume` bundle's verdict** on its operands: every reading satisfies the
guarantee (`sat`), some value of the poison operands violates it under every reading (`viol`: UB),
or the verdict depends on a reading LangRef leaves open, or on a block with no record (`unk`:
`unsupported`). -/
inductive BundleV where
  | sat | viol | unk
  deriving DecidableEq, Repr

/-- **The verdict of `"align"(ptr %p, iA %align, iO %offset)`** (LangRef "Assume Operand Bundles":
"if any of the provided guarantees are violated at runtime the behavior is undefined",
`LangRef c46feed:3308-3309`), `k` the fixed fields of `p`'s block. With `q = p - sext(offset)`
modulo `2^64` (the offset is signed: `"align"(ptr 0xFFFFFFFFFFFFFFF8, i32 512, i8 -8)` holds):
* a power-of-two `align`: `q` is `align`-aligned by **the alignment rule** `Mem.alignedAt` (for a
  pointer into a block, the block's alignment and `q`'s offset, whatever address the block has; for
  a provenance-less pointer, its address), the predicate an access checks (`Mem.check`), so an
  `assume` proves the aligned accesses it is used for;
* another `align` (0 included): "the pointer value must be all-zero" (`:3322-3325`), where "the
  pointer value" may be `%p` or `q`; they are both null (`sat`) or both non-null (`viol`), or the
  readings differ (`unk`).
A poison operand stands for every value of its type (`:5549-5551`: poison in an operand position
some of whose values make the instruction UB is UB, the criterion of `sdiv` and `assume(poison)`;
an accepted reading, docs: attributes and operand bundles, "llvm.assume bundles with poison
operands"): the bundle is violated when some value violates it, e.g. `"align"(ptr poison, i64 8)`,
and holds for `"align"(ptr poison, i64 1)`. Only the alignment rule at a power of two of 2 or more
with a known offset reads the address of `p`'s block: for a block with no record (`addrF` none) that
one case is `unk`, and the violations that need no address (a poison offset at such an alignment;
`%p` and `q` both non-null under an alignment that is not a power of two, a poison alignment's value
0 included) stay `viol`. -/
def alignVerdict (k : Option Fixed) (aw ow : Nat) (p : PPtr) (a : PVal aw) (o : PVal ow) :
    BundleV :=
  let isNull : PPtr → Bool
    | .val r => r.blk == 0 && r.off == 0
    | .noprov x .. => x == 0
    | .poison => false
  let pow2 (al : Nat) : Bool := al != 0 && al &&& (al - 1) == 0
  let one (al : Nat) : BundleV :=
    match p, o with
    | .poison, _ => if al == 1 then .sat else .viol
    | _, .poison =>
      if pow2 al then (if al == 1 then .sat else .viol)
      else if isNull p then .unk else .viol
    | _, .val off =>
      let q : PPtr := match p with
        | .val r => .val { r with off := r.off - off.signExtend 64 }
        | .noprov x .. => .noprov (x - off.signExtend 64)
        | .poison => .poison
      if pow2 al then
        if al == 1 then .sat
        else if (p matches .val _) && p.addrF k = none then .unk
        else if Mem.alignedAtF k q al || q.maskAligns al then .sat else .viol
      else match isNull p, isNull q with
        | true, true => .sat
        | false, false => .viol
        | _, _ => .unk
  let als : List Nat := match a with
    | .val al => [al.toNat]
    | .poison => 0 :: (List.range aw).map (2 ^ ·)
  if als.any (one · == .viol) then .viol
  else if als.any (one · == .unk) then .unk
  else .sat

/-- **The verdict of `"nonnull"(ptr %p)`** (equivalent to the `nonnull` attribute on `%p`,
LangRef "Assume Operand Bundles"): violated at address 0, and for poison (`LangRef
c46feed:5549-5551`: the null value violates it; an accepted reading, docs: attributes and operand
bundles, "llvm.assume bundles with poison operands"); `unk` for a block with no record. -/
def nonnullVerdict (k : Option Fixed) (p : PPtr) : BundleV :=
  match p with
  | .poison => .viol
  | _ =>
    match p.addrF k with
    | some a => if a = 0 then .viol else .sat
    | none => .unk

/-- **`"align"(ptr %p, iA %align, iO %offset)` on `llvm.assume`**, `Intrinsic.assumeAlign` at the
signature `(ptr, iA, iO) → void`: UB when the bundle is violated (`alignVerdict`); a verdict that
depends on a reading (`unk`) is left to the bundles' closing `assumeKnown` calls, after every
bundle's decided UB. -/
def assumeAlignExec (aw ow : Nat) (p a o : Val) : MG H Unit := do
  let p ← p.asPtr
  let a ← a.asInt aw
  let o ← o.asInt ow
  let k ← p.fixedR
  match alignVerdict k aw ow p a o with
  | .viol =>
    ub (match p, a, o with
      | .poison, _, _ => "assume align: poison pointer"
      | _, .poison, _ => "assume align: poison alignment"
      | _, _, .poison => "assume align: poison offset"
      | _, .val al, _ => s!"assume align: the pointer minus the offset is not {al.toNat}-aligned")
  | _ => pure ()

/-- The intrinsics that read or write memory through their pointer arguments (a system call:
through its address words): hidden from the
caller's stack under a `tail` marker (`beginCall`) and checked against the activations' limits
(`checkEffect`). -/
def Intrinsic.accessesMemory : Intrinsic → Bool
  | .memcpy | .memcpyInline | .memmove | .memset | .vaEnd | .vaCopy | .loadRelative | .syscall .. =>
    true
  | _ => false

/-- **`llvm.memcpy.inline`'s ranges** (`Intrinsic.memcpyInline`; LangRef c46feed:16755-16757: they
"are not allowed to overlap", where `memcpy`'s "must either be equal or non-overlapping",
:16700-16702; and :16760-16761 calls it "equivalent to the behavior of `llvm.memcpy.*`"). Two
ranges that overlap from different start addresses are UB under either sentence
(`Mem.addrOverlapF`; `Mem.memcpy` checks the same). Equal ranges are UB by the first sentence and
defined by the second; the semantics follows LLVM 23.1.6, which reads them as defined (a recorded
reading, docs: readings of LangRef, "llvm.memcpy.inline and overlapping ranges"): InstCombine erases
a copy whose source is its destination as a no-op (`InstCombineCalls.cpp:1969-1971`), and llubi runs
it as defined (`Interpreter.cpp:755-761`), so equal ranges are left to `Mem.memcpy`, which copies
the bytes onto themselves. Overlap is a matter of addresses, not of block ids: a dead block occupies
nothing, so a live block may take its addresses, and a read of the dead one is not UB: it reads
poison while no live block overlaps it (docs: pointers, "Dead blocks whose addresses were reused"),
and is `unsupported` once one does (`Mem.reused`). Nothing for `memcpy` and `memmove`, for a zero
length, or for a pointer into no block, without provenance or poison (left to `Mem.memcpy`). -/
def checkInlineRanges (i : Intrinsic) (d s : PPtr) (len : Nat) : MG H Unit :=
  match i, d, s with
  | .memcpyInline, .val p, .val q => do
    match ← LHeap.access ‹Who› (.fixedOf p.blk), ← LHeap.access ‹Who› (.fixedOf q.blk) with
    | some kd, some ks =>
      if len ≠ 0 ∧ Mem.addrOverlapF ks kd p q len then
        ub "llvm.memcpy.inline with overlapping ranges"
      else pure ()
    | _, _ => pure ()
  | _, _, _ => pure ()

/-- **A copy's ranges overlap from different addresses** (`llvm.memcpy`'s "must either be equal or
non-overlapping", `LangRef c46feed:16700-16702`, and `llvm.memcpy.inline`'s, which "are not allowed
to overlap", `:16755-16757`; `Mem.addrOverlapF`), checked through the record request `fixedOf`
before a refusal of a volatile copy (`volatileBulk`) or of a copy over the interpreter's cap
(`Intrinsic.exec`): UB, with the message `Mem.memcpy` would give (two offsets of one block, or two
blocks). Nothing for a zero length, or a pointer into no block, without provenance or poison. -/
def copyOverlapUB (d s : PPtr) (len : Nat) : MG H Unit :=
  match d, s with
  | .val p, .val q => do
    match ← LHeap.access ‹Who› (.fixedOf p.blk), ← LHeap.access ‹Who› (.fixedOf q.blk) with
    | some kd, some ks =>
      if len ≠ 0 ∧ Mem.addrOverlapF ks kd p q len then
        ub (if p.blk = q.blk then "memcpy with overlapping ranges"
          else "memcpy with ranges overlapping in the address space")
      else pure ()
    | _, _ => pure ()
  | _, _ => pure ()

/-- **A volatile `llvm.memcpy`, `llvm.memmove` or `llvm.memset`** (`isvolatile`, `vol`, set; nothing
otherwise; `i` the intrinsic, `s` a copy's source, `none` for `memset`), before the plain operation:
"a volatile operation. The detailed access behavior is not very cleanly specified"
(`LangRef c46feed:16694-16696`). The target may split it into accesses of any width, which no
operation of the module observes, so it runs as the plain one after a `sideeffect` event (a
volatile access is an interaction with the environment, `:2960-2963`, as for a volatile `load` or
`store`, `volatilePre`). At a nonzero length, first the decided UB: a poison operand (`:5554-5556`);
for an operand in the module's memory (`StG.volatileReaches`), its access check (`checkR`: a write
to read-only memory) and, for the source, the activations' limits (`checkRead`). For the
destination, a volatile write to an unmarked `initializes` byte is UB (`:1881-1882`): when the
operation runs, tested without a change of state (`StG.unmarkedInits`), so that the plain
operation's own checks, the source's read before the destination's write, see the state they see
without `isvolatile` (a write check marks the bytes it writes, `Act.noteWrite`, and a source byte
so marked would not read as poison under `writeonly`); before a refusal, the volatile write's
check itself (`checkAtomicWrite`). An operand outside the module's memory keeps no other check:
LangRef lets a volatile operation use "addresses which do not point to memory" (`:4059-4063`).
Then, where the effect is the target's (an operand outside the module's memory, an activation
whose `memory(...)` excludes inaccessible memory, `volatileEffects`), a copy's ranges that overlap
from different addresses (`copyOverlapUB`, both operands with a record: UB for `memcpy`,
`:16699-16702`, and for `memcpy.inline`, `:16755-16757`), then `unsupported`. -/
def volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    MG H Unit :=
  if !vol then pure () else
  if n = 0 then SemM.emit Event.sideeffect else
  if (d matches .poison) || (s matches some .poison) then
    ub "volatile llvm.memcpy, llvm.memmove or llvm.memset through a poison pointer"
  else do
  let st ← get
  let rd := st.volatileReaches d n
  let rs := s.all (st.volatileReaches · n)
  let runs := rd && rs && (kindExcluded? st.acts volatileEffects).isNone
  (if rd then
      (if runs then
          (if (st.unmarkedInits d n).isSome then
            ub "initializes: an atomic or volatile write to a byte not yet initialized"
          else pure () : MG H Unit)
        else discard (checkAtomicWrite d n)) >>= fun _ =>
        (match d with
          | .val p => discard (checkR p n 1 .write)
          | _ => pure () : MG H Unit)
    else pure () : MG H Unit)
  (match s with
    | some (.val q) =>
      if rs then
        discard (checkR q n 1 .read) >>= fun _ => discard (checkRead (.val q) n)
      else pure ()
    | _ => pure () : MG H Unit)
  if runs then SemM.emit Event.sideeffect else do
  (match s with
    | some s => if i == .memcpy || i == .memcpyInline then copyOverlapUB d s n else pure ()
    | none => pure () : MG H Unit)
  if !(rd && rs) then
    unsupported "volatile llvm.memcpy, llvm.memmove or llvm.memset outside the module's memory: \
      the target's semantics"
  else
    unsupported "volatile access under a memory(...) that excludes inaccessible memory: whether \
      it touches inaccessible memory is the target's"

/-- **A volatile memory intrinsic's environment answer** (`vol`, `isvolatile`, set; nothing
otherwise), after the plain operation's checks: one answer that may end the run with a trap, as a volatile
`load` or `store` reads after its event (`volatileTraps`; "Volatile operations are permitted to
trap. The compiler may not assume that execution will continue after a volatile operation",
`LangRef c46feed:4076-4077`): after a copy, a `memset`'s write check (`checkEffect`). Not after
the event (`volatileBulk`): part of the operation's decided UB is the plain operation's, checked
after the event (`checkInlineRanges`, the activations' limits, a `memcpy`'s overlapping ranges),
and a trap never hides it. -/
def volatileAfter (vol : Bool) : MG H Unit := do
  if vol then
    if volatileTraps (← chooseEnv) then throw .trap

/-- **The alignment an address keeps through a mask**, from what is known of it: its bits below `K`
(a power of two) are those of `v` on every layout, the others may be anything. The masked address
then has the bits of `v &&& mask` below `K` and, above, any bit the mask keeps; the result is the
largest power of two that divides it on every layout (`2 ^ 64` when every bit is cleared), `0`
when `K` is not a power of two (nothing is known). -/
def maskAlign (K : Nat) (v mask : BitVec 64) : Nat :=
  if K = 0 ∨ K &&& (K - 1) ≠ 0 then 0 else
  let lo := BitVec.ofNat 64 (K - 1)
  let z := (v &&& mask &&& lo) ||| (mask &&& ~~~lo)
  if z = 0 then 2 ^ 64 else (z &&& (0 - z)).toNat

/-- **`llvm.ptrmask` of `r` sets its offset to `off`** in a block aligned to `B`: the alignment the
masked address has on every layout (`maskAlign`), from the block's alignment and from the anchors
`r` carries, is recorded as an anchor (`Root.mask`) when it exceeds `B`, which the block clause of
the alignment rule cannot see (the offset was set from the run's address). Older anchors stay valid
(they are facts about the block's base); those whose alignment the new one reaches are dropped, as
it implies them, so a pointer carries at most one anchor per power of two. -/
def Ptr.masked (r : Ptr) (B : Nat) (mask off : BitVec 64) : Ptr :=
  let g := (r.tags.filterMap fun
      | .mask o g => some (maskAlign g (r.off - BitVec.ofNat 64 o) mask)
      | _ => none).foldl max (maskAlign B r.off mask)
  if B < g then
    { r with off, tags := .mask off.toNat g :: r.tags.filter fun
        | .mask _ g' => decide (g < g')
        | _ => true }
  else { r with off }

/-- **`llvm.ptrmask` reads the address of `r`**, in a block with fixed fields `fx`: the mask clears
a bit of the address that the block's alignment does not fix, so the result's offset depends on the
block's base. While the offset lies in `[0, size]` the address is below the address bound
`Mem.layout.top` (`2 ^ 47`, `Layout.Static.fits`), so clearing a bit at or above it, as a mask
that strips a tag from the top bits does, reads nothing; past the block a carry may reach any bit. -/
def maskReadsAddr (fx : Fixed) (r : Ptr) (mask : BitVec 64) : Bool :=
  let cleared :=
    if r.off.toNat ≤ fx.size then ~~~mask &&& BitVec.ofNat 64 (Mem.layout.top - 1) else ~~~mask
  !decide (cleared.toNat < fx.align)

/-- A call to an intrinsic (docs: intrinsic functions, "How an intrinsic is recognised") on
evaluated arguments, under the run's configuration `cfg`: its interpreter-only cap
`SemCfg.bulkLimit` on the length of `memcpy`/`memmove`/`memset`, its floating-point configuration
`SemCfg.fp`, and for `syscall` the whole of it, as a built-in's call has (`Sys.raw`): the start a
first OS entry installs is the configured one (`SemCfg.osStart`). -/
def Intrinsic.exec (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg := {}) :
    MG H Val :=
  let t := fty.ret
  match i, args with
  -- Memory (docs: intrinsic functions, "Standard C library intrinsics"; memory,
  -- "llvm.lifetime.start and llvm.lifetime.end").
  | .lifetimeStart, [p] => do LHeap.access ‹Who› (.lifetime true (← p.asPtr)); return .unit
  | .lifetimeEnd, [p] => do LHeap.access ‹Who› (.lifetime false (← p.asPtr)); return .unit
  | .memcpy, [d, s, n, vol] | .memcpyInline, [d, s, n, vol] | .memmove, [d, s, n, vol] => do
    let d ← d.asPtr
    let s ← s.asPtr
    let w ← match fty.params with
      | [_, _, .int w, _] => pure w
      | _ => throwIllFormed "memcpy: signature"
    let n ← memLen w n
    -- Pointers without provenance resolved to their contributors' blocks (docs: pointers,
    -- "Resolving a pointer made from an integer").
    let d ← d.resolveP n
    let s ← s.resolveP n
    let vb ← immBool vol
    volatileBulk vb i d (some s) n
    checkInlineRanges i d s n
    if cfg.bulkLimit.any (· < n) then
      -- The plain path's decided UB first, in its order, so that an invalid call stays UB under
      -- the cap: the effect checks (the source's read, `checkRead`, then the destination's write,
      -- `checkEffect`; what they note of the access is left unused), then `Mem.memcpy`'s: the
      -- dereferences' UB (`Mem.derefsUB`), the destination's write check, which refuses nothing,
      -- a copy's overlapping ranges (`copyOverlapUB`, before the source's read check: a dead
      -- source an alive block reused is refused after that UB, `Mem.copySrc`), the source's read
      -- check, a pointer without provenance (`Mem.noprovAccess`); then a read only a right `none`
      -- forbids (`poisonInits`).
      let (_, pz) ← checkRead s n
      discard <| checkEffect d n true
      liftExcept (Mem.derefsUB d s n)
      (match Mem.deref d n 1, Mem.deref s n 1 with
        | .ok d', .ok s' => do
          discard <| checkR d' n 1 .write
          if i == .memcpy || i == .memcpyInline then copyOverlapUB d s n
          discard <| checkR s' n 1 .read
        | .ok d', .error _ => discard <| checkR d' n 1 .write
        | .error _, .ok s' => discard <| checkR s' n 1 .read
        | .error _, .error _ => pure () : MG H Unit)
      discard <| liftExcept (Mem.deref d n 1)
      discard <| liftExcept (Mem.deref s n 1)
      poisonInits (InitPz.outside pz d n)
      unsupported s!"llvm.memcpy/memmove of {n} bytes: too large for the interpreter"
    -- The source's bytes the read finds unwritten under `memory(write)`/`writeonly`, or unmarked
    -- `initializes` bytes (`checkRead`), are copied as poison, a write of the destination; the
    -- source keeps both (`poisonInits` writes nothing).
    let (ur, pz) ← if n ≠ 0 then do
        let r ← checkRead s n
        discard <| checkEffect d n true
        pure r
      else pure ([], none)
    LHeap.access ‹Who› (.copy (i = .memmove) d s n vb)
    poisonInits (InitPz.outside pz d n)
    unless ur.isEmpty do LHeap.access ‹Who› (.maskCopied d s ur)
    volatileAfter vb
    return .unit
  | .memset, [d, v, n, vol] => do
    let d ← d.asPtr
    let v ← v.asInt 8
    let w ← match fty.params with
      | [_, _, .int w, _] => pure w
      | _ => throwIllFormed "memset: signature"
    let n ← memLen w n
    let d ← d.resolveP n
    let vb ← immBool vol
    volatileBulk vb .memset d none n
    if cfg.bulkLimit.any (· < n) then
      -- The plain path's decided UB first, in its order: the effect check (`checkEffect`), then
      -- `Mem.memset`'s dereference and write check.
      discard <| checkEffect d n true
      discard <| checkR (← liftExcept (Mem.deref d n 1)) n 1 .write
      unsupported s!"llvm.memset of {n} bytes: too large for the interpreter"
    if n ≠ 0 then discard <| checkEffect d n true
    volatileAfter vb
    LHeap.access ‹Who› (.memset d v n vb)
    return .unit
  | .stacksave, [] => do
    let c ← chooseInt
    return .ptr (.val (← LHeap.access ‹Who› (.stacksave c)))
  | .stackrestore, [p] => do LHeap.access ‹Who› (.stackrestore (← p.asPtr)); return .unit
  | .objectsize, _ => unsupported "llvm.objectsize"
  -- Variable arguments (`Sem/VaList.lean`).
  | .vaStart, [p] => do vaStartExec p; return .unit
  | .vaEnd, [p] => do vaEndExec p; return .unit
  | .vaCopy, [d, s] => do vaCopyExec d s; return .unit
  -- Assumptions, hints and events.
  | .assume, [c] => do
    match ← c.asInt 1 with
    | .val 1 => return .unit
    | _ => ub "llvm.assume of false or poison"
  | .assumeAlign, [p, a, o] => do
    match fty.params with
    | [_, .int aw, .int ow] => do assumeAlignExec aw ow p a o; return .unit
    | _ => throwIllFormed "assume align: signature"
  -- `"nonnull"(ptr %p)`: UB at address 0 and on poison (`nonnullVerdict`); a block with no
  -- record is left to `assumeKnown`.
  | .assumeNonnull, [p] => do
    let p ← p.asPtr
    let k ← p.fixedR
    match nonnullVerdict k p with
    | .viol =>
      ub (if p matches .poison then "assume nonnull: poison pointer"
        else "assume nonnull: a null pointer")
    | _ => return .unit
  -- The bundles' closing calls, one per checked bundle with its operands, after every bundle's
  -- decided UB: `unsupported` where the verdict depends on a reading LangRef leaves open or on a
  -- block with no record.
  | .assumeKnown, [p, a, o] => do
    match fty.params with
    | [_, .int aw, .int ow] => do
      let p ← p.asPtr
      let a ← a.asInt aw
      let o ← o.asInt ow
      let k ← p.fixedR
      match alignVerdict k aw ow p a o with
      | .unk =>
        unsupported "llvm.assume \"align\" with a non-power-of-two alignment where %p and %p - \
          %offset differ in being null (LangRef: \"the pointer value must be all-zero\"), or on a \
          block with no record"
      | _ => return .unit
    | _ => throwIllFormed "assume known: signature"
  | .assumeKnown, [p] => do
    let p ← p.asPtr
    let k ← p.fixedR
    match nonnullVerdict k p with
    | .unk => unsupported "llvm.assume \"nonnull\" on a pointer to a block with no record"
    | _ => return .unit
  | .expect, [v, _] => pure v
  | .noaliasScopeDecl, [] => pure .unit
  | .trap, [] => throw .trap
  | .sideeffect, [] => do SemM.emit Event.sideeffect; return .unit
  -- Integer intrinsics.
  | .abs, [a, b] => do let f ← immBool b; lanes1 t (fun x => (IUnIntr.abs f).eval x) a
  | .ctlz, [a, b] => do let f ← immBool b; lanes1 t (fun x => (IUnIntr.ctlz f).eval x) a
  | .cttz, [a, b] => do let f ← immBool b; lanes1 t (fun x => (IUnIntr.cttz f).eval x) a
  | .ctpop, [a] => lanes1 t (fun x => IUnIntr.ctpop.eval x) a
  | .bswap, [a] => lanes1 t (fun x => IUnIntr.bswap.eval x) a
  | .bitreverse, [a] => lanes1 t (fun x => IUnIntr.bitreverse.eval x) a
  | .fshl, [a, b, c] => lanes3 t (fun x y z => FunnelDir.left.eval x y z) a b c
  | .fshr, [a, b, c] => lanes3 t (fun x y z => FunnelDir.right.eval x y z) a b c
  | .umin, [a, b] | .umax, [a, b] | .smin, [a, b] | .smax, [a, b]
  | .saddSat, [a, b] | .uaddSat, [a, b] | .ssubSat, [a, b] | .usubSat, [a, b]
  | .ushlSat, [a, b] | .sshlSat, [a, b] =>
    match IBinIntr.ofIntrinsic i with
    | some f => lanes2 t (fun x y => f.eval x y) a b
    | none => throwIllFormed "intrinsic: not a binary integer intrinsic"
  | .saddWithOverflow, [a, b] | .uaddWithOverflow, [a, b] | .ssubWithOverflow, [a, b]
  | .usubWithOverflow, [a, b] | .smulWithOverflow, [a, b] | .umulWithOverflow, [a, b] =>
    match OvfIntr.ofIntrinsic i, t with
    | some f, .struct _ [et, _] => do
      let ⟨w, xs, v⟩ ← intLanes et a
      let ys ← if v then b.asIntLanes w else do pure [← b.asInt w]
      unless xs.length = ys.length do throwIllFormed "with.overflow: lane count mismatch"
      let rs := List.zipWith (f.eval · ·) xs ys
      return .agg [← ofLanes w v (rs.map (·.1)), ← ofLanes 1 v (rs.map (·.2))]
    | _, _ => throwIllFormed "with.overflow: signature"
  -- Sign-bit operations on floating-point bits (docs: floating point, "Values are their bits").
  | .fabs, [a] => lanes1 t (fun {w} x => x.map fun b => b &&& ~~~(signMask w)) a
  | .copysign, [a, b] =>
    lanes2 t (fun {w} x y => PVal.lift2 (fun p q =>
      .val ((p &&& ~~~(signMask w)) ||| (q &&& signMask w))) x y) a b
  -- Floating-point math (`Sem/Float.lean`).
  | .fma, [a, b, c] => fmaVal cfg.fp t a b c
  | .fmuladd, [a, b, c] => fmuladdVal cfg.fp t a b c
  -- `sqrt` and the round-to-integral intrinsics: `pick` over the candidates (`fUnaryCands`), none
  -- on a poison operand, as `fmaVal`. `x86_fp80` (no arithmetic here) and vectors (out of scope)
  -- are `unsupported`, where the front end rejects the calls of `llvm.fma`. Written here rather
  -- than as a step of its own, so that the per-step lemma families need no new case.
  | .sqrt, [a] | .fround _, [a] =>
    match t with
    | .fp f => do
      if !f.arith then unsupported "llvm.sqrt or a round-to-integral intrinsic on x86_fp80"
      let x ← a.asInt f.width
      let cs := match x with
        | .val x => i.fUnaryCands cfg.fp.nan f x
        | .poison => []
      return .int f.width (← pick cfg.fp cs)
    | .vec .. =>
      unsupported "llvm.sqrt or a round-to-integral intrinsic on vectors (vectors are out of scope)"
    | _ => throwIllFormed "llvm.sqrt or a round-to-integral intrinsic: signature"
  -- The minimum and maximum intrinsics (`FP.minMax`): `pick` over the candidates, none on a
  -- poison operand, as `sqrt`; `x86_fp80` and vectors are `unsupported`.
  | .fminmax k, [a, b] =>
    match t with
    | .fp f => do
      if !f.arith then unsupported "llvm.minnum or its family on x86_fp80"
      let x ← a.asInt f.width
      let y ← b.asInt f.width
      -- `llvm.minnum`/`llvm.maxnum` of `+0` and `-0` without `nsz`: `-0` is below `+0`
      -- (`LangRef c46feed:18001-18002`, `FMinMax.rule`). Its warning that a backend may not order
      -- them (`:18023-18025`) concerns x86-64 too: LLVM 23.1.6's native code does not order the
      -- zeros (`corpus/llvm-readings/c61-minmax-zeros.ll`); the semantics follows the text, the
      -- rule's step 1 (docs: readings of LangRef, "Signed zeros in llvm.minnum and llvm.maxnum").
      let cs := match x, y with
        | .val x, .val y => FP.minMax k cfg.fp.nan f x y
        | _, _ => []
      return .int f.width (← pick cfg.fp cs)
    | .vec .. =>
      unsupported "llvm.minnum or its family on vectors (vectors are out of scope)"
    | _ => throwIllFormed "llvm.minnum or its family: signature"
  -- Three-way comparison, lane-wise (`cmp3`), into the result's width.
  | .ucmp, [a, b] | .scmp, [a, b] =>
    match fty.params, t with
    | [.int w, _], .int rw => do
      let x ← a.asInt w
      let y ← b.asInt w
      return .int rw (cmp3 (i matches .scmp) rw x y)
    | [.vec _ (.int w), _], .vec _ (.int rw) => do
      let xs ← a.asIntLanes w
      let ys ← b.asIntLanes w
      unless xs.length = ys.length do throwIllFormed "llvm.ucmp/scmp: lane count mismatch"
      return Val.ofLanes rw (List.zipWith (cmp3 (i matches .scmp) rw) xs ys)
    | _, _ => throwIllFormed "llvm.ucmp/scmp: signature"
  -- Exception handling: the selector of a type-info (`Sem/Eh.lean`).
  | .ehTypeidFor, [ti] => Eh.typeidFor ti
  -- `llvm.ptrmask`: `getelementptr i8, ptr %p, (addr & mask) - addr` (`LangRef c46feed:27947-27953`),
  -- the address read without exposure ("only captures the pointer argument through the return
  -- value", `:27965`). A pointer derived through an `inrange` index gives poison: the expansion's
  -- `ptrtoint` is poison (`PPtr.toInt`). A pointer whose address the semantics does not give
  -- (`unnamed_addr`, a label, a block with no record) is `unsupported`. Clang rounds a `va_list`'s
  -- overflow pointer up to a type's alignment with it (`Sem/VaList.lean`).
  | .ptrmask, [p, m] => do
    let q ← p.asPtr
    match ← m.asInt 64, q with
    | .poison, _ | _, .poison => return .ptr .poison
    | .val mask, .noprov a r s st => return .ptr (.noprov (a &&& mask) r s st)
    | .val mask, .val r => do
      let k ← LHeap.access ‹Who› (.fixedOf r.blk)
      match k with
      | some fx =>
        if !r.inrFree then return .ptr .poison
        else if fx.unnamed || fx.label then
          unsupported "llvm.ptrmask of a pointer whose address the semantics does not give"
        else
          let a := fx.addr + r.off
          -- The bits the mask clears below the block's alignment are the offset's; one between
          -- it and the address bound is the block address's, which the result's offset then
          -- carries (`maskReadsAddr`). LLVM 23.1.6 does not count the mask as a capture of the
          -- address: CaptureTracking passes it through to the result's uses
          -- (`CaptureTracking.cpp:283-285`, `ValueTracking.cpp:7018-7019` at `llvmorg-23.1.6`), and
          -- -O2 puts `captures(none)` on a parameter that is only masked and accessed (clang -O1 on
          -- `__builtin_align_down(p, 64)` and a load). So the mask is not refused under a
          -- `captures` that keeps the address private: an access through the result is judged by
          -- the alignment rule (`Ptr.masked`), a conversion or an integer read of it by the
          -- checks on its roots, which it keeps, and a comparison of it within its block reads
          -- the address, as its anchor says (`Ptr.maskAnchored`, `PPtr.sameBlockIn`). A mask that
          -- reads the address but records no anchor (it clears a bit above the block's alignment
          -- and keeps one below it, as `-33` on a 16-aligned block does) leaves no mark a later
          -- read could consult: refused here while the address is kept private.
          -- The masked address is aligned on every layout to what the mask leaves of the
          -- known low bits, which the block's alignment alone may not show (`Ptr.masked`).
          let r' := r.masked fx.align mask (r.off + ((a &&& mask) - a))
          if maskReadsAddr fx r mask && !r'.maskAnchored && (← get).ptrAddrRefused (.val r) then
            capBreach ((← get).addrCaptureBarred r) "llvm.ptrmask that sets an offset from the \
              address of a pointer based on a parameter whose captures forbids capturing it, \
              without an anchor that records it, while the call runs"
          return .ptr (.val r')
      | none => unsupported "llvm.ptrmask of a pointer into an unknown block"
  -- `llvm.load.relative`: the `i32` at `%p + %off` (a load, with its UB: a poison address, bounds,
  -- a freed block), sign-extended and added to `%p`. LangRef states no alignment for the load and
  -- LLVM lowers it to a 4-aligned one, so an address that is not 4-aligned is `unsupported`, after
  -- the load's UB (the letter against the backend). A result from a pointer with provenance is
  -- `unsupported`: LLVM folds the call to the object the table entry was computed from
  -- (`i32 trunc(x - %p)` folds to `x`), which may be another block, a zero-size one inside `%p`'s
  -- range included, and the semantics does not know which. A pointer without provenance gives the
  -- address, with its cast's stamp and contributor kept as a `getelementptr` keeps them, a poison
  -- entry poison.
  | .loadRelative, [p, o] => do
    let q ← p.asPtr
    let w ← match fty.params with
      | [_, .int w] => pure w
      | _ => throwIllFormed "llvm.load.relative: signature"
    let a : PPtr := match ← o.asInt w, q with
      | .val off, .val r => .val { r with off := r.off + off.signExtend 64 }
      | .val off, .noprov x r s st => .noprov (x + off.signExtend 64) r s st
      | _, _ => .poison
    let (ur, _) ← checkRead a 4
    let v ← LHeap.access ‹Who› (.load {} (.int 32) a 1 ur none)
    let ka ← a.fixedR
    if !(Mem.alignedAtF ka a 4 || a.maskAligns 4) then
      unsupported "llvm.load.relative at an address that is not 4-aligned: LangRef states no \
        alignment, LLVM lowers it to a 4-aligned load"
    else
      match v, q with
      | .int 32 (.val x), .noprov y r s st => return .ptr (.noprov (y + x.signExtend 64) r s st)
      | .int 32 (.val _), .val _ =>
        unsupported "llvm.load.relative of a pointer with provenance: the result is the object \
          the table entry was computed from (LLVM folds i32 trunc(x - %p) to x), which the \
          semantics does not know"
      | _, _ => return .ptr .poison
  | .returnAddress, [_] =>
    unsupported "llvm.returnaddress: the return address is a target-specific value"
  -- GPU intrinsics (`IR/Syntax/Gpu.lean`, docs: threads and GPU launches, "A launch"). A
  -- special-register read returns the value of the running thread's place (`Who.place`,
  -- `GpuCtx.read`), within LLVM's `range` (`GpuCtx.read_range`); outside a launch there is none.
  -- The barrier's arrival and wait are the launch's thread step (`IR/Concurrency/Launch.lean`,
  -- `barArrive`), which runs the call's step with the flag `Who.passed` once its phase has
  -- completed: the call then runs as a no-op; anywhere else it is `unsupported`, so that no path
  -- runs a barrier without its synchronisation. A space test reads the window of the pointer's
  -- block (`isspacepOf`). One arm for every GPU intrinsic, so that the outer `match` reduces on
  -- `.gpu g` alone.
  | .gpu g, args =>
    match g, args with
    | .sreg r d, [] =>
      match ‹Who›.place with
      | some c => return .int 32 (.val (BitVec.ofNat 32 (c.read r d)))
      | none => unsupported s!"{(GpuIntrinsic.sreg r d).name}: outside a GPU launch"
    | .barrierSync, _ =>
      match ‹Who›.place with
      | some _ =>
        if ‹Who›.passed then return .unit
        else unsupported s!"{GpuIntrinsic.barrierSync.name}: not answered by the launch's barrier"
      | none => unsupported s!"{GpuIntrinsic.barrierSync.name}: outside a GPU launch"
    | .isspacep sp, args => do
      let k ← match args with
        | [.ptr p] => p.fixedR
        | _ => pure none
      match isspacepF sp k args with
      | some b => return .int 1 b
      | none => unsupported s!"{(GpuIntrinsic.isspacep sp).name}: the null pointer, an address \
          without provenance, a pointer outside its block, or a block of no space window (a \
          function, a byval copy, a label)"
    | g, _ => unsupported s!"{g.name}: a GPU intrinsic not modelled yet, or outside a launch"
  -- A system call through the raw entry (`Sem/Sys/Raw.lean`), whole within this step: the
  -- kernel's register; the process's end (`exit_group`) ends the run with its status, as `_exit`
  -- does, without the exit handlers. The run's configuration applies, as to a built-in's call: the
  -- interpreter's cap to its copies, and the start a first OS entry installs is the configured one
  -- (`--os-config`), else drawn from the environment oracle.
  | .syscall _ mem, num :: regs => do
    match ← Sys.raw cfg mem num regs with
    | .done r => return .int 64 (.val (Sys.rawWord r))
    | .exitGroup st => throw (.exit (BitVec.ofNat 32 st))
    | .exitThread _ => unsupported Sys.rawExitMsg
    | .next _ => unsupported Sys.rawLongMsg
  | _, _ => throwIllFormed "intrinsic: argument count"

end LLVM2Lean.IR
