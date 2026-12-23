/-!
# The LLVM value vocabulary shared by every LLVM module

(docs: types and values, "Types and poison granularity"; memory, "Blocks")

Types, poison-carrying scalars, pointers and dynamic values. Operations on them live in their
owners' modules (`IR.Value.Int`, `IR.Memory.Mem`, …); this file only fixes the data so that
syntax, values, memory and calls agree on it.

* Typing is extrinsic (docs: reading a module, "The checker"): `Ty` is data and `Val` is a dynamic
  value; a value has a type by a decidable predicate, not by construction.
* Floating-point values are their bits (docs: floating point, "Values are their bits"): a `double`
  is `Val.int 64 v`.
* Poison is per scalar leaf; vectors and aggregates carry it per element, and a value of the byte
  type `bN` per bit.
-/

namespace LLVM2Lean.IR

/-- Floating-point formats. Values are raw bits of `FTy.width`; their arithmetic is in
`LLVM2Lean.IR.Value.Float` (every format but `x86_fp80`, whose arithmetic is not modelled).
`ppc_fp128` is not one: it is PowerPC's, and the semantics fixes x86-64 Linux (the front end
rejects it). -/
inductive FTy where
  | half | bfloat | float | double | x86_fp80 | fp128
  deriving DecidableEq, Repr, Inhabited

def FTy.width : FTy → Nat
  | .half | .bfloat => 16
  | .float => 32
  | .double => 64
  | .x86_fp80 => 80
  | .fp128 => 128

/-- An LLVM address space number (LangRef "Pointer Type", `ptr addrspace(N)`). Space `0` is the
default one: on x86-64 the only one, on a GPU target the generic (flat) space. What the other
numbers mean is the target's (`IR/Target.lean`, docs: modules and global values, "Address spaces of
a target"). -/
abbrev AddrSpace := Nat

/-- `void` and the first-class LLVM types of the supported fragment. Named struct types are
resolved to their structure by the front end; pointers are opaque and carry their address space,
`0` by default (the only one on x86-64; which spaces a target has is `Target.space?`); vectors
are fixed-length. -/
inductive Ty where
  | void
  | int (w : Nat)
  /-- The byte type `bN` (`LangRef c46feed:4745-4782`): `N` bits of raw memory data, each an
  integer bit, part of a pointer, or poison (`Val.byte`). -/
  | byte (w : Nat)
  | fp (f : FTy)
  | ptr (as : AddrSpace := 0)
  | vec (n : Nat) (elt : Ty)
  | arr (n : Nat) (elt : Ty)
  | struct (packed : Bool) (fields : List Ty)
  deriving Repr, Inhabited

-- `deriving DecidableEq` does not handle the nesting through `List` (Lean v4.35), so equality
-- is decided by mutual structural recursion; the same holds for `Val` below.
mutual
def Ty.decEq : (a b : Ty) → Decidable (a = b)
  | .void, .void => isTrue rfl
  | .int w, .int w' =>
    if h : w = w' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .fp f, .fp f' =>
    if h : f = f' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ptr a, .ptr a' =>
    if h : a = a' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .vec n t, .vec n' t' =>
    if hn : n = n' then
      match Ty.decEq t t' with
      | isTrue ht => isTrue (hn ▸ ht ▸ rfl)
      | isFalse ht => isFalse (by intro e; cases e; exact ht rfl)
    else isFalse (by intro e; cases e; exact hn rfl)
  | .arr n t, .arr n' t' =>
    if hn : n = n' then
      match Ty.decEq t t' with
      | isTrue ht => isTrue (hn ▸ ht ▸ rfl)
      | isFalse ht => isFalse (by intro e; cases e; exact ht rfl)
    else isFalse (by intro e; cases e; exact hn rfl)
  | .struct p fs, .struct p' fs' =>
    if hp : p = p' then
      match Ty.decEqList fs fs' with
      | isTrue h => isTrue (hp ▸ h ▸ rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    else isFalse (by intro e; cases e; exact hp rfl)
  | .byte w, .byte w' =>
    if h : w = w' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .void, .int _ | .void, .byte _ | .void, .fp _ | .void, .ptr _ | .void, .vec .. | .void, .arr ..
  | .void, .struct .. | .int _, .void | .int _, .byte _ | .int _, .fp _ | .int _, .ptr _
  | .int _, .vec .. | .int _, .arr .. | .int _, .struct .. | .byte _, .void | .byte _, .int _
  | .byte _, .fp _ | .byte _, .ptr _ | .byte _, .vec .. | .byte _, .arr .. | .byte _, .struct ..
  | .fp _, .void | .fp _, .int _ | .fp _, .byte _ | .fp _, .ptr _ | .fp _, .vec ..
  | .fp _, .arr .. | .fp _, .struct .. | .ptr _, .void | .ptr _, .int _ | .ptr _, .byte _
  | .ptr _, .fp _ | .ptr _, .vec .. | .ptr _, .arr .. | .ptr _, .struct .. | .vec .., .void
  | .vec .., .int _ | .vec .., .byte _ | .vec .., .fp _ | .vec .., .ptr _ | .vec .., .arr ..
  | .vec .., .struct .. | .arr .., .void | .arr .., .int _ | .arr .., .byte _ | .arr .., .fp _
  | .arr .., .ptr _ | .arr .., .vec .. | .arr .., .struct .. | .struct .., .void
  | .struct .., .int _ | .struct .., .byte _ | .struct .., .fp _ | .struct .., .ptr _
  | .struct .., .vec .. | .struct .., .arr .. => isFalse (by intro e; cases e)
def Ty.decEqList : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | t :: ts, t' :: ts' =>
    match Ty.decEq t t', Ty.decEqList ts ts' with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq Ty := Ty.decEq

/-- An `iN` value: `N` defined bits, or poison as a whole (docs: types and values, "Types and poison
granularity"). -/
inductive PVal (w : Nat) where
  | val (b : BitVec w)
  | poison
  deriving DecidableEq, Repr, Inhabited

/-- Block identifiers; block `0` is the null block (docs: memory, "Blocks"). -/
abbrev BlockId := Nat

/-- **What an `inttoptr` saw at the cast** (`PPtr.noprov`'s `st`; docs: pointers, "Resolving a
pointer made from an integer"): the blocks whose address had been exposed then (`exposed`, by
`ptrtoint` or by reaching the environment, `BlockMeta.escaped`), and the cast's own address
(`addr`). Blocks are named by identity, never reused. -/
structure I2PStamp where
  exposed : List BlockId
  addr : BitVec 64
  deriving DecidableEq, Repr

/-- What an access through a pointer based on an argument may still do once the argument's
activation has ended (LangRef `captures`, `LangRef c46feed:3908-3920`: "accesses that are based on
the argument and are performed after the function returns (or unwinds) cause undefined behavior"
when provenance is not captured; under `read_provenance` only stores do): `none` (`captures(none)`,
`captures(address…)`), `read` (`captures(read_provenance)`), `all` (provenance captured). -/
inductive Keep where
  | none | read | all
  deriving DecidableEq, Repr, Inhabited

/-- A "based on" root a pointer carries:
- `arg act i keep`: based on argument `i` of activation `act` (ids from `1`, `St.nextAct`), created
  at call entry only when an attribute of that activation consults it (`initializes`, `noalias`
  under the exact check, `captures`, a parameter `readonly`/`writeonly`/`readnone`/`nofree`/
  `nofreeobj`, or a kind-distinguishing `memory(argmem: …)`); `keep` is what it allows once `act`
  has ended;
- `inr lo hi`: derived from an `inrange(S, E)` constant GEP whose result was at offset `o`: the
  window is the `hi - lo = E - S` offsets of the pointer's block from `lo = (o + S) mod 2^64`,
  modulo `2^64` (pointer arithmetic wraps), `Root.inrHas`;
- `env`: produced by the environment (a callback's argument, a fragment it wrote), so based on one
  of the pointers it holds into the block, which are the roots it stands for (`St.rootSets`);
- `mask o g`: not a "based on" root but an alignment fact `llvm.ptrmask` records (`Sem/Intrinsic.lean`)
  when it sets the pointer's offset from the address its block has in the run: offset `o` of the
  block lies at an address `g` divides, for a `g` above the block's own alignment, so the pointer's
  address is aligned to every `k` dividing `g` and `off - o` (`Ptr.maskAligns`). The mask makes that
  address `g`-aligned whatever the block's base, so the fact holds on every layout, as the alignment
  rule's does (docs: memory access and addressing operations, "One alignment rule over every
  layout"). The access rules (`Fixed.alignsFor`), `assume`, `llvm.load.relative` and a volatile
  access outside the module's memory read it, so an access it aligns beyond the block's alignment
  is defined. It forbids nothing (`rootsForbid`) and is no argument's root. -/
inductive Root where
  | arg (act i : Nat) (keep : Keep := .all)
  | inr (lo hi : Int)
  | env
  | mask (o g : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The `inrange` window `Root.inr lo hi` holds the bytes `[x, x + n)` of its block, offsets
modulo `2^64`: `(x - lo) mod 2^64 + n ≤ hi - lo`. With `n = 0` it is the closed range of a
comparison (LangRef: "both operands are in the closed range `[Start, End]`"). The one window test
of the accesses (`rootsForbid`) and the comparisons (`inrCmpOK`). -/
def Root.inrHas (lo hi : Int) (x n : Nat) : Bool :=
  ((x : Int) - lo) % 2 ^ 64 + n ≤ hi - lo

/-- A pointer with provenance: the block it may access, an offset into it, and the "based on"
roots it carries (`tags`, empty unless an attribute or `inrange` created one). A pointer fragment
in memory holds the whole pointer, so roots survive a store and reload. The null pointer is
`⟨0, 0, []⟩`; a pointer without roots behaves exactly as before roots existed. -/
structure Ptr where
  blk : BlockId
  off : BitVec 64
  tags : List Root := []
  deriving DecidableEq, Repr, Inhabited

def Ptr.null : Ptr := ⟨0, 0, []⟩

/-- The pointer carries no `inrange` window (`Root.inr`): its address may be compared and
converted to an integer (LangRef `getelementptr`, `inrange`). -/
def Ptr.inrFree (p : Ptr) : Bool := p.tags.all fun
  | .inr .. => false
  | .arg .. | .env | .mask .. => true

/-- `p` without its roots: the pointer as an address and a block, for tables of addresses. -/
def Ptr.untagged (p : Ptr) : Ptr := { p with tags := [] }

/-- A pointer value: a pointer with provenance, an address without provenance (the result of
`inttoptr`, usable for comparisons and arithmetic; docs: pointers, "inttoptr: an address without
provenance"), or poison.

An address without provenance `noprov a res sole st` may carry what the `inttoptr` that made it knows
of the pointers it is based on (LangRef c46feed:3869-3871: "all pointer values that contribute
(directly or indirectly) to the computation of the pointer's value"), read off the `ptrtoint`s of
its integer operand's static slice (`Func.i2pSlice`, `provRes`):
* `res`: the contributor whose block's closed range `[base, base + size]` held `a` at the cast,
  when exactly one block did; an access through the pointer is checked against that block
  (`PPtr.resolveR`), otherwise it is `unsupported`, UB at address 0 (`Mem.noprovAccess`);
* `sole`: that block is the only one contributing (every leaf of the slice is a `ptrtoint` into it
  or an integer constant), which `getelementptr inbounds` needs (`gep`).
* `st`: what the cast saw (`I2PStamp`), `none` where nothing was recorded.
All three default to nothing known, so a pattern that must match every such pointer is written
`.noprov a ..`. -/
inductive PPtr where
  | val (p : Ptr)
  | noprov (a : BitVec 64) (res : Option Ptr := none) (sole : Bool := false)
      (st : Option I2PStamp := none)
  | poison
  deriving DecidableEq, Repr, Inhabited

/-- A pointer value carrying no `inrange` window (`Ptr.inrFree`). -/
def PPtr.inrFree : PPtr → Bool
  | .val p => p.inrFree
  | _ => true

/-- A byte of memory (docs: memory, "Bytes"): eight data bits with a per-bit poison mask, one of the
eight little-endian fragments of a pointer, or an unspecified byte (`unspec`). It is also the unit
of a value of the byte type `bN` (`Val.byte`), whose bits are each an integer bit, part of a
pointer, or poison (`LangRef c46feed:4764-4768`). The raw view and the encodings are in
`LLVM2Lean.IR.Memory.Byte` and `LLVM2Lean.IR.Memory.Encode`. -/
inductive Byte where
  /-- Data bits `v`; a set bit of `pm` makes that bit poison (`v`'s bit is then irrelevant). -/
  | bits (v pm : BitVec 8)
  /-- The `i`-th little-endian byte of the pointer `p` stored at type `ptr addrspace(as)`. Every
  supported space has 8-byte pointers (`IR/Target.lean`); the space is recorded because a pointer
  reloaded at another space's type would mean other bits there (a shared-memory address read as a
  generic one), so `PPtr.decode` gives poison for it. -/
  | frag (p : Ptr) (i : Fin 8) (as : AddrSpace)
  /-- A byte whose bits are unspecified: some value the text leaves open and the semantics does not
  choose (the tag `llvm.va_end` "destroys", `LangRef c46feed:14814-14815`, which "may modify" it,
  C17 7.16.1.3p2). A write replaces it, a copy carries it (`memcpy`, `memmove`, `realloc`, a `byval`
  copy), a read masked as unwritten sees poison, and a read of it at a leaf of the loaded type is
  `unsupported` (`Bytes.unspecHit`, `Mem.loadU`). -/
  | unspec
  deriving DecidableEq, Repr

/-- The fully poisoned byte: what an absent (never written) byte reads as. -/
def Byte.poison : Byte := .bits 0 0xFF

instance : Inhabited Byte := ⟨Byte.poison⟩

/-- A defined data byte. -/
abbrev Byte.ofBits (v : BitVec 8) : Byte := .bits v 0

/-- `n` poison bytes: uninitialised memory, padding, and the encoding of a poison value. -/
abbrev Byte.poisons (n : Nat) : List Byte := List.replicate n Byte.poison

/-- The `k` low little-endian bytes of data `v` with poison mask `pm` (the inverse of the raw view
`Bytes.raw`, `LLVM2Lean.IR.Memory.Byte`). -/
def Bytes.ofRaw : Nat → Nat → Nat → List Byte
  | 0, _, _ => []
  | k + 1, v, pm => .bits (BitVec.ofNat 8 v) (BitVec.ofNat 8 pm) :: ofRaw k (v / 256) (pm / 256)

@[simp] theorem Bytes.length_ofRaw (k v pm : Nat) : (Bytes.ofRaw k v pm).length = k := by
  induction k generalizing v pm <;> simp [Bytes.ofRaw, *]

/-- A dynamic value: what environments, memory and the call boundary carry (docs: types and values,
"Dynamic values and typed operations"). Floating-point values are `int` bits (docs: floating point,
"Values are their bits"). `byte bs` is a value of a byte type `bN`: its bits as the `N / 8` memory
bytes `bs` hold them, little endian (`LangRef c46feed:4745-4782`; only multiples of 8 are
supported). `unit` is the result slot of a `void` instruction. -/
inductive Val where
  | int (w : Nat) (v : PVal w)
  | ptr (p : PPtr)
  | byte (bs : List Byte)
  | vec (lanes : List Val)
  | agg (elts : List Val)
  | unit
  deriving Repr, Inhabited

mutual
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .int w v, .int w' v' =>
    if hw : w = w' then
      if hv : hw ▸ v = v' then isTrue (by subst hw; subst hv; rfl)
      else isFalse (by intro e; cases e; exact hv rfl)
    else isFalse (by intro e; cases e; exact hw rfl)
  | .ptr p, .ptr p' =>
    if h : p = p' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .vec xs, .vec ys =>
    match Val.decEqList xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .agg xs, .agg ys =>
    match Val.decEqList xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .byte bs, .byte bs' =>
    if h : bs = bs' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .unit, .unit => isTrue rfl
  | .int .., .ptr _ | .int .., .byte _ | .int .., .vec _ | .int .., .agg _ | .int .., .unit
  | .ptr _, .int .. | .ptr _, .byte _ | .ptr _, .vec _ | .ptr _, .agg _ | .ptr _, .unit
  | .byte _, .int .. | .byte _, .ptr _ | .byte _, .vec _ | .byte _, .agg _ | .byte _, .unit
  | .vec _, .int .. | .vec _, .ptr _ | .vec _, .byte _ | .vec _, .agg _ | .vec _, .unit
  | .agg _, .int .. | .agg _, .ptr _ | .agg _, .byte _ | .agg _, .vec _ | .agg _, .unit
  | .unit, .int .. | .unit, .ptr _ | .unit, .byte _ | .unit, .vec _ | .unit, .agg _ =>
    isFalse (by intro e; cases e)
def Val.decEqList : (a b : List Val) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match Val.decEq x y, Val.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq Val := Val.decEq

end LLVM2Lean.IR
