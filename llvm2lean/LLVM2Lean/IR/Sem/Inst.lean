import LLVM2Lean.IR.Sem.Atomic
import FVM.Core.Effects.EnvFrame

/-!
# Instruction semantics

(docs: types and values, "Values and their types"; instructions, "UB and poison of each memory
instruction"; conversion and other operations, "Comparing pointers with icmp")

`Inst.exec ρ i` runs one non-call, non-`alloca` instruction in the environment `ρ` and returns
the value of the slot it defines (`Val.unit` for `store`). Operands are read left to right
(`Opd.eval`). Calls and `alloca`s are executed by the frame step (`Sem/Step.lean`: a call suspends
the frame, an `alloca` is charged to the stack budget and may start dead); both are ill-formed
here.

UB and poison choices (each exact, `unsupported` or a named deviation; docs: instructions, "UB and
poison of each memory instruction"; readings of LangRef, "Deviations that add undefined behaviour"):

* integer arithmetic, `icmp` on integers, integer casts, `select`, aggregates: the value layer
  (`IR/Value/*`);
* `icmp` on pointers (`ptrIcmp`; docs: conversion and other operations, "Comparing pointers with
  icmp") compares their addresses (`PPtr.addr?`), poison if either is poison; a label address
  compared with anything but null is UB (LangRef `blockaddress`); the checker admits pointers of
  space 0 only (`Ty.isIntOrPtrLike`): the addresses of another space are in its numbering, which the
  layout does not model (`IR/Target.lean`);
* `freeze`: one `chooseInt` per scalar leaf, in leaf order, and per byte of a byte value, whose
  poison bits it replaces (`Val.freezeWith`);
* `bitextract` and `bitinsert` (`bitextractVal`, `bitinsertVal`): a bit range of a byte value,
  converted by `bitcast`'s rules for the byte type;
* floating-point instructions: `Sem/Float.lean`, under the configuration `fp` (`FpCfg`): a NaN
  result is an internal choice among LangRef's candidates;
* `alloca` is run by the frame step (`allocaStep`, `Sem/Step.lean`), which charges the stack
  budget: here it is ill-formed, as a call is;
* `load`/`store`: `Mem.loadVia`/`Mem.storeVia` through the space of the pointer operand's type
  (`AccSpace`), which are `Mem.load`/`Mem.store` after the address-space check
  (`IR/Memory/Space.lean`); a volatile access runs as the plain one after a `sideeffect` event
  and an environment answer that may end the run with a trap (`volatileOk`, `volatileEffects`,
  `volatileTraps`; docs: memory, "Volatile accesses"), or is `unsupported`; on a load, `!range`,
  `!nonnull` and `!align` violations make the (lane's) value poison, then `!noundef` on a value
  with any poison leaf is UB (LangRef `load`). `!nonnull` and `!align n` (and the `nonnull`/`align`
  attributes, `checkAttrs`) test the pointer's address.
* atomics (docs: memory model and atomic orderings, "Atomic accesses on one thread"): on one thread
  an atomic `load` or `store` is the plain access, its ordering and scope only label it
  (`IR/Concurrency/Label.lean`); `nosync` is judged at the end of the instruction's step
  (`nosyncLate`, `Sem/Step.lean`). `cmpxchg` and `atomicrmw` are one memory operation, `Mem.rmw`,
  with the updates of `Sem/Atomic.lean`, each behind the address-space check of the access
  (`rmwVia`, `!noalias.addrspace`); the internal choices they need (a `weak` `cmpxchg`'s
  spurious failure, the NaN candidate of `fadd`/`fsub`) are drawn before it. A read-modify-write
  that reads bytes as poison (`ur` not empty: bytes a `memory(write)` activation has not written
  yet, or, for a `cmpxchg`, unmarked `initializes` bytes, `checkRmw`) is `unsupported`, after the
  access's decided UB: the read would see them as poison and the write would not, which `Mem.rmw`
  does not model, and LangRef does not say how a `cmpxchg` compares poison. A `cmpxchg`'s decided UB
  there, and before a volatile one's refusals (`volatilePre`), is its read's access check: a failed
  one is an atomic load (`LangRef c46feed:12711-12713`), so the access's rules for a write
  (read-only memory, a dead or hidden block) apply only once it succeeds, in `Mem.rmw`. A `fence`
  does nothing to memory: on one thread it orders nothing.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

/-! ## Pointer comparison (docs: conversion and other operations, "Comparing pointers with icmp") -/

section
variable [Who]

/-- A comparison of `a` and `b` is defined with respect to `inrange` (LangRef `getelementptr`:
undefined "with the exception of comparisons in the case where both operands are in the closed range
`[Start, End]`"): every window either carries contains both, in its block. -/
def inrCmpOK (a b : PPtr) : Bool :=
  let inWin (c : Ptr) (lo hi : Int) : PPtr → Bool
    | .val q => q.blk == c.blk && Root.inrHas lo hi q.off.toNat 0
    | _ => false
  let ok : PPtr → Bool
    | .val c => c.tags.all fun
      | .inr lo hi => inWin c lo hi a && inWin c lo hi b
      | .arg .. | .env | .mask .. => true
    | _ => true
  (a.inrFree && b.inrFree) || (ok a && ok b)

/-- `some off` for a pointer into a label address's block (`Mem.labelAt`), at offset `off`. -/
def PPtr.labelOff? (m : Mem) : PPtr → Option (BitVec 64)
  | .val q => if m.labelAt q.blk then some q.off else none
  | _ => none

/-- A label address (`blockaddress`) is defined only as an `indirectbr` operand or compared with
null, which it never equals (`LangRef c46feed:5620-5624`): comparing one, or a pointer computed
from one by `getelementptr` (any offset into its block, `labelOff?`), with any other pointer,
poison included, is UB. -/
def labelCmpUB (m : Mem) (a b : PPtr) : Bool :=
  ((a.labelOff? m).isSome && b.addr? m != some 0) || ((b.labelOff? m).isSome && a.addr? m != some 0)

/-- `labelOff?` from the fixed fields `k` of the pointer's block (`Mem.fixedP`). -/
def PPtr.labelOffF (k : Option Fixed) : PPtr → Option (BitVec 64)
  | .val q => if Fixed.labelOf k then some q.off else none
  | _ => none

end

@[simp] theorem PPtr.labelOffF_fixedP (m : Mem) (p : PPtr) :
    p.labelOffF (m.fixedP p) = p.labelOff? m := by
  cases p <;> simp [PPtr.labelOffF, PPtr.labelOff?, Mem.fixedP]

section
variable [Who]

/-- A pointer into an `unnamed_addr` constant or function, from the fixed fields `k` of its block
(`ptrIcmp`). -/
def PPtr.unnamedF (k : Option Fixed) : PPtr → Bool
  | .val _ => Fixed.unnamedOf k
  | _ => false

end

@[simp] theorem PPtr.unnamedF_val (m : Mem) (q : Ptr) :
    (PPtr.val q).unnamedF (m.fixedP (.val q)) = m.unnamedAt q.blk := by
  simp [PPtr.unnamedF, Mem.fixedP]

section
variable [Who]

/-- `labelCmpUB` from the fixed fields `ka`, `kb` of the pointers' blocks. -/
def labelCmpUBF (ka kb : Option Fixed) (a b : PPtr) : Bool :=
  ((a.labelOffF ka).isSome && b.addrF kb != some 0) ||
    ((b.labelOffF kb).isSome && a.addrF ka != some 0)

end

@[simp] theorem labelCmpUBF_fixedP (m : Mem) (a b : PPtr) :
    labelCmpUBF (m.fixedP a) (m.fixedP b) a b = labelCmpUB m a b := by
  simp only [labelCmpUBF, labelCmpUB, PPtr.labelOffF_fixedP, PPtr.addrF_fixedP]

/-! ### What a pointer comparison reads of an address

LangRef counts as a capture of the address "any information about the address, including the fact
that it does not equal one specific value", and tells apart the fact "that the address is/isn't
null" (`LangRef c46feed:3896-3899`, the clause `address_is_null`, `:1551`, `:1569`). A comparison
reads, of its operand `x`'s address:
* nothing when both operands lie in one block, offsets in `[0, size]` (one past the end
  included): their addresses differ by their offsets whatever the block's, which every block below
  the address bound keeps from wrapping (docs: pointers, "The address bound 2^47"), so the answer
  does not change with the address (`:3956-3957`), unless `llvm.ptrmask` set an offset from the
  address (`Ptr.maskAnchored`);
* nothing when a pointer inside its block is compared with the address 0 (`PPtr.inBlock`);
* whether it is null when the other operand is the address 0 and the answer is a function of that
  (`ICmpPred.nullCapture`), unless `samesign` also reads its sign;
* the whole address otherwise (`:3959-3967`). A comparison whose two answers lead to the same
  behaviour captures nothing (`:3974-3990`, `memmove`'s runtime alias check), but one run sees only
  one answer, so such a comparison is refused too. -/

/-- **What `icmp p x null` reads of `x`'s address**: `eq`, `ne`, `ugt` (`x ≠ 0`) and `ule`
(`x = 0`) whether it is null; `ult` and `uge` nothing (always false, always true); a signed
predicate its sign too, so the whole address. -/
def ICmpPred.nullCapture : ICmpPred → CaptureAddress
  | .eq | .ne | .ugt | .ule => .isNull
  | .ult | .uge => .none
  | .sgt | .sge | .slt | .sle => .all

/-- **What `icmp p null y` reads of `y`'s address**: `ICmpPred.nullCapture` with the operands
swapped (`ult`: `y ≠ 0`, `uge`: `y = 0`; `ugt` and `ule` are constant). -/
def ICmpPred.nullCaptureR : ICmpPred → CaptureAddress
  | .eq | .ne | .ult | .uge => .isNull
  | .ugt | .ule => .none
  | .sgt | .sge | .slt | .sle => .all

/-- **Two pointers into one block, both within `[0, size]`**, `k` the block's fixed fields
(`Fixed.size`): the difference of their addresses is the difference of their offsets, whatever the
block's address, unless an offset was set from the address (`Ptr.maskAnchored`: `llvm.ptrmask`
aligned it beyond the block's alignment, so it differs between placements). -/
def PPtr.sameBlockIn (k : Option Fixed) : PPtr → PPtr → Bool
  | .val q, .val r =>
    q.blk == r.blk && !q.maskAnchored && !r.maskAnchored &&
      k.any fun k => q.off.toNat ≤ k.size && r.off.toNat ≤ k.size
  | _, _ => false

/-- **A pointer inside a block other than the null block**, offset in `[0, size]` (one past the end
included), `k` the block's fixed fields: every placement puts its address in `(0, 2^47)` (docs:
pointers, "The address bound 2^47"), so it is never null and its sign bit is clear. -/
def PPtr.inBlock (k : Option Fixed) : PPtr → Bool
  | .val q => q.blk != 0 && k.any fun k => q.off.toNat ≤ k.size
  | _ => false

/-- **The part of `x`'s address a comparison of `x` with `y` reads** (`CaptureAddress`), `kx`, `ky`
their blocks' fixed fields, `nullPart` what it reads when `y` is the address 0
(`ICmpPred.nullCapture` or `nullCaptureR`, by `x`'s side). Against the address 0 a pointer inside
its block (`PPtr.inBlock`) reads nothing: every placement gives the same answer, so no pass that
chooses placements can change it (`corpus/llvm-readings/c68-capnone-nullchk.ll`: InstCombine's
`foldAllocaCmp` and MemCpyOpt's stack move act beside a `captures(none)` null check, and the run
observes the same; llubi defined). -/
def cmpCapture (nullPart : CaptureAddress) (samesign : Bool) (kx ky : Option Fixed) (x y : PPtr) :
    CaptureAddress :=
  if PPtr.sameBlockIn kx x y then .none
  else if y.addrF ky == some 0 && x.inBlock kx then .none
  else if !samesign && y.addrF ky == some 0 then nullPart
  else .all

/-- The refusal of a comparison that reads what `captures` keeps private. -/
def cmpCaptureMsg : String :=
  "a comparison that reads the address (or whether it is null) of a pointer based on a parameter \
    whose captures forbids capturing it, while the call runs or of a copy of it once the call has \
    ended (a run cannot tell whether the function's behaviour depends on it)"

/-- A comparison of `a` with `b` reads, of an operand whose live activation's `captures` keeps it
private, more than the clause allows (`StG.addrCaptureBarredAt`, `cmpCapture`). Only arguments
with provenance outside the null block carry the roots that say so (`needsRoot`): a parameter
passed null, or an address without provenance, keeps nothing private in that call, as no block's
placement can change what it does (LLVM's passes read the call's `captures` only to choose
placements of blocks, `CaptureTracking.cpp:302-310` at `llvmorg-23.1.6`;
`Pairs/Capture.lean`, `nullArgSrc`). -/
def StG.cmpCaptureBarred (s : StG H) (p : ICmpPred) (samesign : Bool) (ka kb : Option Fixed)
    (a b : PPtr) : Bool :=
  (match a with
    | .val q => s.addrCaptureBarredAt (cmpCapture p.nullCapture samesign ka kb a b) q
    | _ => false) ||
  (match b with
    | .val q => s.addrCaptureBarredAt (cmpCapture p.nullCaptureR samesign kb ka b a) q
    | _ => false)

/-- `p` is the null pointer: block `0`, offset `0`. -/
def PPtr.isNullPtr : PPtr → Bool
  | .val p => p.blk == 0 && p.off == 0
  | _ => false

/-- **A comparison of `a` with `b` compares a copy of an ended call's pointer with a pointer other
than null** (`StG.addrEnded`): in the same block too, since the clause is no longer known and
InstCombine folds the caller's comparison of the copy with the `alloca` it passed under
`captures(none)` (`foldAllocaCmp`, `InstCombineCompares.cpp:834-900` at `llvmorg-23.1.6`;
`Pairs/KnownGaps.lean`, `globCapture`). A comparison with null is not refused: no pass that acts
after the call reads it (the fold compares the `alloca` itself). -/
def StG.cmpEnded (s : StG H) (a b : PPtr) : Bool :=
  (match a with
    | .val q => !b.isNullPtr && s.addrEnded q
    | _ => false) ||
  (match b with
    | .val q => !a.isNullPtr && s.addrEnded q
    | _ => false)

/-- A comparison with null compares no copy of an ended call's pointer with another pointer. -/
@[simp] theorem StG.cmpEnded_null (s : StG H) (a : PPtr) :
    s.cmpEnded a (.val Ptr.null) = false := by
  cases a <;> simp [StG.cmpEnded, PPtr.isNullPtr, Ptr.null]

/-- A comparison of `a` with `b` reads some of the address of an operand that carries the root of
an activation the step does not see (`StG.addrUnseen`, `cmpCapture` other than `none`), or compares
a copy of an ended call's pointer (`StG.cmpEnded`): answered `unsupported`, as `StG.addrUnseen` and
`StG.addrEnded` say. -/
def StG.cmpUnseen (s : StG H) (p : ICmpPred) (samesign : Bool) (ka kb : Option Fixed)
    (a b : PPtr) : Bool :=
  (match a with
    | .val q => !(cmpCapture p.nullCapture samesign ka kb a b matches .none) && s.addrUnseen q
    | _ => false) ||
  (match b with
    | .val q => !(cmpCapture p.nullCaptureR samesign kb ka b a matches .none) && s.addrUnseen q
    | _ => false) ||
  s.cmpEnded a b

/-- **A comparison of `a` with `b` is refused** (`capBreach`): exactly (`StG.cmpCaptureBarred`) or
over-approximating (`StG.cmpUnseen`). -/
def StG.cmpRefused (s : StG H) (p : ICmpPred) (samesign : Bool) (ka kb : Option Fixed)
    (a b : PPtr) : Bool :=
  s.cmpCaptureBarred p samesign ka kb a b || s.cmpUnseen p samesign ka kb a b

section
variable [Who]

/-- `icmp p` on two pointers: the addresses compared as integers (`LangRef.md`, `icmp`), poison if
either pointer is poison or the comparison involves an `inrange` window (`inrCmpOK`). Cross-block orders depend on the layout, an internal choice: a theorem
that holds for every oracle cannot depend on them (`Mem.cmp_both_outcomes`). `samesign` reads the
signs of the 64-bit addresses, as on the `ptrtoaddr` of the pointers: poison when their top bits
differ (`LangRef c46feed:13857-13860`, `:13866-13867`). Every block lies below the target's
address bound (`Target.layout`, 2^47), so an address inside a block, one-past included, has its
sign bit clear (`Mem.Wf.msb_addr`): `samesign` between it and a low address (null, a boxed scalar
`inttoptr i64 5`) is never poison by sign. Against an address at or above 2^63 outside any block
(`inttoptr i64 -1`, or a pointer moved out of its block by a `gep` without `inbounds`) it is. The
bound is an assumption about the target (docs: conversion and other operations, "Comparing pointers
with icmp"; pointers, "The address bound 2^47").

A label address, or a pointer computed from one by `getelementptr`, compared with a pointer other
than null is UB (`labelCmpUB`): LangRef lists a label address's defined uses, and a comparison with
anything but null is not one (`LangRef c46feed:5620-5627`; ledger row R38, step 1). llubi compares
the addresses of a label's block of size 0 as any other and does not settle it, and `-O2` folds
such a comparison: it puts unreachable labels at `inttoptr (i32 1 to ptr)` and folds the
`getelementptr` comparison to the labels' (`Tests/IR/Sem/Pairs/label_gep_eq.ll`: llubi 2, `-O2` 1;
docs: readings of LangRef, "Inspecting a label address").

A comparison that reads more of an address than a live activation's `captures` allows is
refused (`StG.cmpCaptureBarred`, `cmpCapture`, the verdict `capBreach`): a run cannot tell whether
the function's behaviour depends on the address, as for `ptrtoint` (`StG.addrCaptureBarred`; docs: pointers, "Address capture on definitions").
This costs runs that LLVM's own inference produces: LLVM 23.1.6 puts `captures(none)` on every
pointer parameter of a read-only, `nounwind`, `willreturn` function that returns `void`, without
looking at its uses (`FunctionAttrs.cpp:1260-1267` at `llvmorg-23.1.6`), so a comparison of such a
parameter other than within one block is refused there. -/
def ptrIcmp (p : ICmpPred) (samesign : Bool) (a b : PPtr) : MG H (PVal 1) := do
  -- The fixed fields of both blocks, through the heap's record requests.
  let ka ← a.fixedR
  let kb ← b.fixedR
  if labelCmpUBF ka kb a b then
    ub "icmp of a label address (blockaddress) with a pointer other than null"
  -- An `unnamed_addr` constant or function may be merged with another or duplicated (LangRef
  -- "Global Variables": comparing such pointers is unspecified), so only a comparison with null
  -- is determined.
  let isNull (k : Option Fixed) (x : PPtr) : Bool := x.addrF k == some 0
  if (a.unnamedF ka && !isNull kb b) || (b.unnamedF kb && !isNull ka a) then
    unsupported "icmp on the address of an unnamed_addr constant or function"
  match a.addrF ka, b.addrF kb with
  | some x, some y =>
    if inrCmpOK a b then
      -- A live activation's parameter may forbid what the comparison reads of an address
      -- (`StG.cmpCaptureBarred`); a poison answer reads nothing.
      let s ← get
      if s.cmpRefused p samesign ka kb a b then
        capBreach (s.cmpCaptureBarred p samesign ka kb a b) cmpCaptureMsg
      return p.eval samesign (.val x) (.val y)
    else return .poison
  | _, _ => return .poison

/-- **A pointer `cmpxchg`'s comparison under `captures`**: `res` is the `cmpxchg`'s result, whose
first field is the value read; at pointer type `t` it was compared with `cmp` by address, as
`icmp eq` compares (`cmpxchgEq`), so the comparison reads what `icmp eq` reads of both addresses
and is refused where that `icmp` is (`StG.cmpCaptureBarred` at `eq`, without `samesign`, through
the blocks' fixed fields). LangRef counts any information about an address, "the fact that it does
not equal one specific value" included, as capturing it (`LangRef c46feed:3896-3899`), and lists
`cmpxchg` among the instructions that capture the address of their value operands (`:4039`);
LLVM 23.1.6's CaptureTracking gives the compare and new operands every component
(`CaptureTracking.cpp:346-357` at `llvmorg-23.1.6`). Checked after the read-modify-write, which
gives the value read: a comparison `cmpxchgEq` refuses (poison, a label address) has already
stopped the run, so only a comparison that was made is judged. -/
def cmpxchgCapture (t : Ty) (cmp res : Val) : MG H Unit :=
  match t, cmp, res with
  | .ptr, .ptr c, .agg (.ptr old :: _) => do
    let ko ← old.fixedR
    let kc ← c.fixedR
    let s ← get
    if s.cmpRefused .eq false ko kc old c then
      capBreach (s.cmpCaptureBarred .eq false ko kc old c) cmpCaptureMsg
  | _, _, _ => pure ()

/-- `icmp` at operand type `t`: integers through the value layer, pointers of space 0 through
`ptrIcmp`, lane-wise on vectors. -/
def icmpVal (p : ICmpPred) (samesign : Bool) (t : Ty) (a b : Val) : MG H Val :=
  match t with
  | .ptr => do return .int 1 (← ptrIcmp p samesign (← a.asPtr) (← b.asPtr))
  | .vec _ .ptr => do
    let as ← (← a.asVec).mapM Val.asPtr
    let bs ← (← b.asVec).mapM Val.asPtr
    unless as.length = bs.length do throwIllFormed "icmp: lane count mismatch"
    return .vec (← (as.zip bs).mapM fun (x, y) => do return .int 1 (← ptrIcmp p samesign x y))
  | .int w | .vec _ (.int w) => Val.icmp p samesign w a b
  | _ => throwIllFormed "icmp: operand type"

/-! ## `freeze` -/

/-- `n` internal choices, in order (docs: types and values, "Freeze"). -/
def chooseInts : Nat → MG H (List Nat)
  | 0 => pure []
  | n + 1 => do
    let c ← chooseInt
    return c :: (← chooseInts n)

/-- The freeze choice function of a list of oracle answers: leaf `k` of width `w` gets answer `k`
truncated to `w` bits. -/
def FreezeChoice.ofList (cs : List Nat) : FreezeChoice := fun k w => BitVec.ofNat w (cs.getD k 0)

/-- `freeze v`: one internal choice per scalar leaf, poison leaves replaced by their choice
(`LangRef c46feed:14110-14112`). A poison pointer becomes an address without provenance. -/
def freezeVal (v : Val) : MG H Val := do
  let cs ← chooseInts v.leaves
  return (v.freezeWith (FreezeChoice.ofList cs) 0).1

/-! ## `bitextract` and `bitinsert` (`LangRef c46feed:11944-12037`) -/

/-- **`bitextract t, bN src, i32 off`** (`LangRef c46feed:11969-11976`): the bits
`[off, off + bits t)` of `src`, as a `t` by `bitcast`'s rules for a value of the byte type
(`Bytes.castR`); poison if `off` is poison or the range ends past `N`. A range on byte boundaries
is a slice of `src`'s bytes, pointer fragments included. Any other range is read from the bytes it
touches with their fragments resolved to address bits (`Bytes.resolveR`). An integer or
floating-point result strips their provenance without exposing it, as `bitcast` does
(`LangRef c46feed:13697-13698`); a pointer result is poison if a bit is poison, otherwise a pointer
without provenance at the bits' value (`:13689-13690`: fragments lie on byte boundaries, so bits
taken off one are never "from the same pointer and correctly ordered"). Either is `unsupported`
when bits it takes come from a fragment whose address the model does not give (`Bytes.lostIn`) and
no other bit in the range is poison. A result of a byte type off byte boundaries that touches a
pointer fragment is `unsupported`: LangRef keeps those bits as pointer bits, which a byte of this
semantics cannot hold beside data bits. A result off byte boundaries that is not poison and takes
bits of a pointer whose address a live activation's `captures` keeps private is refused
(`StG.bytesAddrBarred`, `capBreach`), as `Bytes.castR` is on byte boundaries. -/
def bitextractVal (t : Ty) (src off : Val) : MG H Val := do
  let bs ← src.asBytes
  match ← off.asInt 32 with
  | .poison => return Val.poisonOf t
  | .val o =>
    let o := o.toNat
    let n := t.bits
    if 8 * bs.length < o + n then return Val.poisonOf t
    if o % 8 == 0 && n % 8 == 0 then Bytes.castR t ((bs.drop (o / 8)).take (n / 8))
    else
      let lo := o / 8
      let ts := (bs.drop lo).take ((o + n + 7) / 8 - lo)
      if (t matches .byte _) && !(Bytes.ptrs ts).isEmpty then
        unsupported "bitextract of pointer bits off byte boundaries into a byte type"
      else
        let rs ← Bytes.resolveR ts
        let ex := Bytes.extractRaw rs (o % 8) n
        let rs0 := (ts.zip rs).map fun (b, r) =>
          if (b matches .frag ..) && r == Byte.poison then Byte.ofBits 0 else r
        if !ex.all Byte.defined && (Bytes.extractRaw rs0 (o % 8) n).all Byte.defined then
          unsupported "bitextract of pointer bits whose address the semantics does not give"
        -- Each byte of `ts` gives the range bits, so a fragment among them gives address bits
        -- (`Bytes.castR`'s check, made here on the bytes before they are resolved); a poison
        -- result reads none.
        else if ex.all Byte.defined && (← get).bytesAddrRefused ts then
          capBreach ((← get).bytesAddrBarred ts) addrCaptureMsg
        else Bytes.castR t ex

/-- **`bitinsert bN base, t v, i32 off`** (`LangRef c46feed:12018-12025`): `base` with its bits
`[off, off + bits t)` replaced by those of `v` as a `bitcast` to a byte type gives them (the bytes a
`store t v` writes, `encode`); poison if `off` is poison or the range ends past `N`. On byte
boundaries the bytes are replaced, pointer fragments kept on both sides. Otherwise the bytes outside
the range's bytes are kept, and the bytes it touches, and `v`'s, are merged bit by bit: every bit
outside the range keeps its kind (integer or poison). When those bytes hold a pointer fragment
(`base`'s or `v`'s) the call is `unsupported`: LangRef keeps the bits as pointer bits, which a byte
of this semantics cannot hold beside data bits. -/
def bitinsertVal (bt t : Ty) (base v off : Val) : MG H Val := do
  let bs ← base.asBytes
  match ← off.asInt 32 with
  | .poison => return Val.poisonOf bt
  | .val o =>
    let o := o.toNat
    let n := t.bits
    if 8 * bs.length < o + n then return Val.poisonOf bt
    let vb := encode t v
    if o % 8 == 0 && n % 8 == 0 then
      return .byte (bs.take (o / 8) ++ vb ++ bs.drop ((o + n) / 8))
    else
      let lo := o / 8
      let hi := (o + n + 7) / 8
      let ts := (bs.drop lo).take (hi - lo)
      if !(Bytes.ptrs (ts ++ vb)).isEmpty then
        unsupported "bitinsert off byte boundaries into or of pointer bits"
      else return .byte (bs.take lo ++ Bytes.insertRaw ts (o % 8) n vb ++ bs.drop hi)

/-! ## Value metadata on loads -/

/-- `x` (of width `w`) is in the wrapping half-open interval `[lo, hi)` (LangRef "`range`
Metadata"); `lo ≡ hi` is the full range. -/
def inRange {w : Nat} (x : BitVec w) (lo hi : Int) : Bool :=
  let l := (BitVec.ofInt w lo).toNat
  let h := (BitVec.ofInt w hi).toNat
  let v := x.toNat
  if l < h then l ≤ v && v < h
  else if h < l then l ≤ v || v < h
  else true

/-- `!range`/`!nonnull`/`!align` on one scalar leaf (and the `nonnull`, `align` and `range`
attributes, `checkAttrs`): poison on violation. `!nonnull` tests the pointer's address
(`PPtr.addr?`); `!align n` and `align n` test the address too, the one this run gives the pointer
(`Mem.alignedRun`; an accepted reading: the placement of the blocks is a
nondeterministic choice of the run, the data layout being the module's, so the poison is decided
on the run's address, LangRef's test; docs: readings of LangRef, "Alignment decided on the run's
address"). The accesses' alignment stays the alignment rule over every placement (`Mem.check`),
which implies this test. -/
def ValMd.applyLeaf (md : ValMd) : Val → MG H Val
  | .int w (.val x) => do
    match md.range with
    | some rs => if rs.any (fun (lo, hi) => inRange x lo hi) then return .int w (.val x)
                 else return .int w .poison
    | none => return .int w (.val x)
  | .ptr p => do
    let k ← p.fixedR
    match p.addrF k with
    | some a =>
      if md.nonnull && a == 0 then return .ptr .poison
      if !md.align.all (Mem.alignedRunF k p ·) then return .ptr .poison
      return .ptr p
    | none => return .ptr .poison
  | v => pure v

end

/-- **Per-site equation** (record requests at `Mem`): a pointer's metadata check before them. -/
theorem ValMd.applyLeaf_ptr_mem {w : Who} (md : ValMd) (p : PPtr) :
    (md.applyLeaf (.ptr p) : M Val) = do
      let mm ← getMem
      match p.addr? mm with
      | some a =>
        if md.nonnull && a == 0 then return .ptr .poison
        if !md.align.all (mm.alignedRun p ·) then return .ptr .poison
        return .ptr p
      | none => return .ptr .poison := by
  simp only [ValMd.applyLeaf, PPtr.fixedR_mem, bind_assoc, pure_bind, PPtr.addrF_fixedP,
    Mem.alignedRunF_fixedP]

section
variable [Who]

mutual
/-- Some scalar leaf of the value is poison, or some bit of a byte value. -/
def Val.hasPoison : Val → Bool
  | .int _ .poison | .ptr .poison => true
  | .int _ (.val _) | .ptr (.val _) | .ptr (.noprov _ ..) | .unit => false
  | .byte bs => !bs.all Byte.defined
  | .vec vs | .agg vs => Val.hasPoisonList vs
def Val.hasPoisonList : List Val → Bool
  | [] => false
  | v :: vs => v.hasPoison || Val.hasPoisonList vs
end

/-- Apply a load's metadata: poison for `!nofpclass`/`!range`/`!nonnull`/`!align` violations
(lane-wise on vectors), then UB if `!noundef` and the value has a poison leaf. Loads only: a boundary value's
`noundef` (a parameter, a return value, a call result) is checked by `checkAttrs`/`checkAttrsAll`,
whose messages name the boundary, so that a UB-kind comparison does not read
it as a load's. -/
def ValMd.apply (md : ValMd) (v : Val) : MG H Val := do
  let v := v.noFPClass md.nofpclass
  let v ← match v with
    | .vec vs => do pure (Val.vec (← vs.mapM md.applyLeaf))
    | v => md.applyLeaf v
  if md.noundef && v.hasPoison then ub "!noundef: the loaded value is poison"
  return v

/-- The poison conditions of `ValMd.apply` alone (`!range`/`!nonnull`/`!align`, lane-wise),
without `!noundef`: for the boundary checks, which raise their own `noundef` UB (`checkAttrs`,
`checkAttrsAll`). -/
def ValMd.applyPoison (md : ValMd) (v : Val) : MG H Val :=
  match v with
  | .vec vs => do pure (Val.vec (← vs.mapM md.applyLeaf))
  | v => md.applyLeaf v

/-! ## Instructions -/

/-- The alignment an instruction uses: its own, or `t`'s ABI alignment when omitted (`0`). -/
def alignOr (t : Ty) (a : Nat) : Nat := if a = 0 then t.abiAlign else a

/-- **A volatile `load` or `store` the semantics runs** on target `tgt` (docs: memory, "Volatile
accesses"): an integer of whole bytes, a byte type, a pointer or a floating-point value, of 1, 2, 4
or 8 bytes, at an alignment that is a multiple of its size; on x86-64 (`Target.x86`), at any
alignment. On the target such an access is one instruction of its width, which the backend may
neither split nor merge (`LangRef c46feed:4079-4083`, the rationale `:4086-4092`). It runs as the
plain access in program order, with "no cross-thread synchronization behavior" (`:4053-4054`),
after `Event.sideeffect` and an environment answer that may end the run (`volatileTraps`): LangRef
counts a volatile access as an interaction with the environment (`mustprogress`, `:2960-2963`), so
a loop that polls a volatile object is not a silent cycle. Other types and sizes, and on another
target other alignments, which the backend may split, stay `unsupported`.

On x86-64 the legalizer splits a load or store for its alignment only when the target does not
allow the misaligned access (`LegalizeDAG.cpp:695-697`, `:522-525`, with
`TargetLoweringBase.cpp:2166-2174`, at `llvmorg-23.1.6`), and the x86 backend allows misaligned
accesses of any size (`allowsMisalignedMemoryAccesses`, `X86ISelLoweringCall.cpp:386-387`). The
declared alignment stays an assumption: an address it does not divide is UB (`volatilePre`). -/
def volatileOk (tgt : Target) (t : Ty) (a : Nat) : Bool :=
  let n := t.storeSize
  (match t with
    | .int w | .byte w => w == 8 * n
    | .ptr .. => true
    | .fp _ => true
    | _ => false) && (n == 1 || n == 2 || n == 4 || n == 8) && (tgt == .x86 || a % n == 0)

/-- **The memory effect a volatile access may have** besides its own location: read and write of
inaccessible memory (LangRef: a volatile operation "can read and/or modify state which is not
accessible via a regular load or store in this module", `LangRef c46feed:4057-4059`, which is
`inaccessiblemem`, `:2350-2351`; LLVM's `Instruction::getMemoryEffects` gives a volatile access
`inaccessibleOrArgMemOnly()`). Whether a given access does is the target's, so under a live
activation whose `memory(...)` excludes it (`kindExcluded?`: `none`, or `read`, which forbids the
write) the access is `unsupported`. Under `inaccessiblemem: write` it runs: a read of inaccessible
state before writing it is poison there, not UB (`LangRef c46feed:2337-2340`), and the module never
observes that state. -/
def volatileEffects : MemEffects :=
  { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .none }

/-- **The actions a volatile access's environment answer may take**: continue (`ret`) or end the
run with a trap (`abort`). "Volatile operations are permitted to trap. The compiler may not assume
that execution will continue after a volatile operation" (`LangRef c46feed:4076-4077`); "A
volatile operation may not call any code in the current module" (`:4069`), so no callback and no
`exit` (whose handlers are module code); it returns no exception. A trap is a defined end of the
run (`Outcome.trap`), not UB. LLVM agrees: `Instruction::willReturn` is false for every volatile
operation, so no pass deletes one before an `unreachable`. -/
def volatileAllowed : EnvAct → Bool
  | .ret | .abort => true
  | _ => false

/-- **Whether the environment answer `k` ends the run at a volatile access**: the Core's decoder
(`EnvAct.decode`, as for an external call, `FnAttrs.envDecode`) at `volatileAllowed`, falling back
to `ret`. The zero answer continues, so the interpreter's default runs on. -/
def volatileTraps (k : Nat) : Bool :=
  EnvAct.decode volatileAllowed .ret k == .abort

/-- **A volatile access's checks, in the check order** (docs: semantics, "Refusals come after
decided UB"): the decided UB first, then the refusals, then the `sideeffect` event (a volatile
access is an interaction with the environment, `LangRef c46feed:2960-2963`), then one environment
answer (`volatileTraps`), which may end the run with a trap (`:4076-4077`). The event comes first: a
trapping access is still one of the volatile operations whose number the optimizers keep
(`:4050-4051`), and the text lets execution stop "after a volatile operation"; the plain access
follows the answer. The decided UB: a poison pointer (`:5554-5556`); an overestimated alignment
(`:12405`, `Mem.alignedAt` for a pointer into a block, the address for one without provenance); for
a pointer into the module's memory (`StG.volatileReaches`), the access check (`checkR`: a write to
read-only memory). A pointer outside the module's memory keeps no other check: LangRef lets a
volatile operation use "addresses which do not point to memory" (`:4059-4063`). The refusals: a
type, width or alignment the semantics does not run (`okTy`, `volatileOk` for a `load` or `store`),
a live `memory(...)` that excludes inaccessible memory (`volatileEffects`), an address outside the
module's memory. -/
def volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat) (acc : Mem.Access) :
    MG H Unit := do
  (match p with
    | .poison => ub "memory access through a poison pointer"
    | .noprov x .. => if 0 < a && x.toNat % a != 0 then ub "misaligned access" else pure ()
    | .val q => do
      if (← get).volatileReaches p n then discard (checkR q n a acc)
      else do
        let k ← p.fixedR
        if Mem.alignedAtF k p a || p.maskAligns a then pure () else ub "misaligned access" :
          MG H Unit)
  let st ← get
  if !okTy then
    unsupported s!"volatile {what} of a type, width or alignment the semantics does not run \
      (scalars of 1, 2, 4 or 8 natural bytes)"
  else if (kindExcluded? st.acts volatileEffects).isSome then
    unsupported "volatile access under a memory(...) that excludes inaccessible memory: whether \
      it touches inaccessible memory is the target's"
  else if !st.volatileReaches p n then
    unsupported "volatile access outside the module's memory: the target's semantics"
  else do
    SemM.emit Event.sideeffect
    if volatileTraps (← chooseEnv) then throw .trap

/-- One non-call, non-`alloca` instruction (docs: instructions, "UB and poison of each memory
instruction"). `ur` is a `load`'s mask from its effect check (`checkInstEffect`): the offsets of the
bytes of its block it reads before the write of an activation that restricts the read to its own
writes (`memory(write)`, `argmem: write`, `writeonly`), which it reads as poison (`Mem.maskUnread`,
LangRef `memory`: "Reading the location prior to writing it results in a poison value"); memory
keeps them. Other instructions ignore it. `fp` is the floating-point configuration (`SemCfg.fp`),
which only the FP instructions read. `tgt` is the module's target (`Module.target`), which only a
volatile `load` or `store` reads (`volatileOk`). -/
def Inst.exec (ρ : Env) (i : Inst) (ur : List Nat := []) (fp : FpCfg := {}) (sl : I2PSlice := {})
    (tgt : Target := .x86) : MG H Val :=
  match i with
  | .bin op fl w a b _ => do Val.binOp op fl w (← a.eval ρ) (← b.eval ρ)
  | .icmp p s t a b => do icmpVal p s t (← a.eval ρ) (← b.eval ρ)
  | .cast op fl src dst a => do provRes ρ sl (← castVal op fl src dst (← a.eval ρ))
  | .fbin op fl f a b cs => do fbinCVal fp op fl f cs ρ (← a.eval ρ) (← b.eval ρ)
  | .fneg fl f a => do fnegVal fp fl f (← a.eval ρ)
  | .fcmp p fl f a b => do fcmpVal p fl f (← a.eval ρ) (← b.eval ρ)
  | .fcast op fl nn src dst a => do fcastVal fp op fl nn src dst (← a.eval ρ)
  | .select _ t c a b => do Val.select t (← c.eval ρ) (← a.eval ρ) (← b.eval ρ)
  | .freeze _ a => do freezeVal (← a.eval ρ)
  | .extractValue _ a idxs => do Val.extractValue (← a.eval ρ) idxs
  | .insertValue _ a _ v idxs => do Val.insertValue (← a.eval ρ) (← v.eval ρ) idxs
  | .extractElement t v iw idx => do Val.extractElement t iw (← v.eval ρ) (← idx.eval ρ)
  | .insertElement t v e iw idx => do
    Val.insertElement t iw (← v.eval ρ) (← e.eval ρ) (← idx.eval ρ)
  | .shuffleVector t a b mask => do Val.shuffle t.vecElt (← a.eval ρ) (← b.eval ρ) mask
  | .bitextract t _ src off => do bitextractVal t (← src.eval ρ) (← off.eval ρ)
  | .bitinsert bt t base v off => do bitinsertVal bt t (← base.eval ρ) (← v.eval ρ) (← off.eval ρ)
  | .alloca .. => throwIllFormed "alloca: executed by the frame step (Sem/Step.lean, allocaStep)"
  | .load t p align vol md ao sp => do
    let (p, al) ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t align)
    if vol then volatilePre (volatileOk tgt t (alignOr t align)) "load" p t.storeSize al .read
    -- An integer read of a pointer's bytes reads its address (`Fixed.loadAddrBarred`): the
    -- parameters whose address a live `captures` keeps private go with the load.
    let bar ← if t.readsAddrBits then do pure (← get).addrBarSet else pure []
    let v ← LHeap.access ‹Who› (.load sp t p al ur ao bar vol)
    md.apply v
  | .store t v p align vol ao sp => do
    let v ← v.eval ρ
    let (p, al) ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t align)
    -- A volatile write to an unmarked `initializes` byte is UB in the effect check
    -- (`checkInstEffect`, as an atomic write: `checkAtomicWrite`), before this step.
    if vol then volatilePre (volatileOk tgt t (alignOr t align)) "store" p t.storeSize al .write
    LHeap.access ‹Who› (.store sp t p v al ao vol)
    return .unit
  | .cmpxchg t p c n align weak vol so fo sc sp => do
    let (p, al) ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (cmpxchgAlign t align)
    -- Checked as a read: a failed `cmpxchg` writes nothing (`LangRef c46feed:12711-12713`), so
    -- before it is known to succeed only the read's access rules decide UB; `Mem.rmw` checks the
    -- write's once it succeeds.
    if vol then volatilePre true "cmpxchg" p t.storeSize al .read
    -- Bytes it reads as poison (a `memory(write)` activation has not written them, or they are
    -- unmarked `initializes` bytes, `checkRmw`): `unsupported`, after the access's decided UB
    -- (`Mem.deref`'s, then the read's access check: whether it writes is not known).
    unless ur.isEmpty do
      let q ← liftExcept (Mem.deref p t.storeSize al)
      discard (checkR q t.storeSize al .read)
      unsupported "cmpxchg of bytes it reads as poison (a memory(write) activation has not written \
        them, or initializes has not): whether it succeeds is not modelled"
    let c ← c.eval ρ
    let n ← n.eval ρ
    let spurious ← if weak then do pure (spuriousOf (← chooseInt)) else pure false
    let r ← LHeap.access ‹Who› (.rmw t p al (rmwVia sp p (cmpxchgUpd t c n spurious)) ⟨so, sc⟩
      ⟨fo, sc⟩ vol)
    -- A pointer comparison reads what `captures` may keep private (`cmpxchgCapture`).
    cmpxchgCapture t c r
    return r
  | .atomicrmw op t p v align vol ao sp => do
    let (p, al) ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t align)
    if vol then volatilePre true "atomicrmw" p t.storeSize al .write
    unless ur.isEmpty do
      let q ← liftExcept (Mem.deref p t.storeSize al)
      discard (checkR q t.storeSize al .write)
      unsupported "atomicrmw of bytes a memory(write) activation has not written"
    let v ← v.eval ρ
    match op, t with
    | .fadd, .fp f => do
      let c ← chooseInt
      LHeap.access ‹Who› (.rmw t p al (rmwVia sp p (rmwFpUpd fp.nan .fadd f c v)) ao ao vol)
    | .fsub, .fp f => do
      let c ← chooseInt
      LHeap.access ‹Who› (.rmw t p al (rmwVia sp p (rmwFpUpd fp.nan .fsub f c v)) ao ao vol)
    | _, _ => LHeap.access ‹Who› (.rmw t p al (rmwVia sp p (rmwIntUpd op t v)) ao ao vol)
  | .fence a => do LHeap.access ‹Who› (.fence a); return .unit
  | .gep fl t base idxs as => do
    let b ← (← base.eval ρ).asPtr
    let is ← idxs.mapM fun (w, o) => do return (⟨w, ← (← o.eval ρ).asInt w⟩ : (w : Nat) × PVal w)
    return .ptr (← LLVM2Lean.IR.gep fl t b is as)
  | .call _ => throwIllFormed "call: executed by the frame step (Sem/Step.lean)"

end

end LLVM2Lean.IR
