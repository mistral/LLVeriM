import LLVM2Lean.IR.Sem.Effect
import LLVM2Lean.IR.Value.Aggregate
import LLVM2Lean.IR.Value.Intrinsic
import LLVM2Lean.IR.Value.Float

/-!
# `getelementptr` (docs: memory access and addressing operations, "getelementptr")

`gep fl T base idxs` adds `Σ sext(idx)·size` to the base offset, modulo 2⁶⁴, walking `T` with the
`DataLayout` (`Ty.allocSize` for the first index and array elements, `Ty.storeSize` for vector
elements as LLVM's `getSequentialElementStride` does, `Ty.fieldOffsets` for structure fields).
The block of a pointer with provenance is kept.

Poison (docs: memory access and addressing operations, "getelementptr"):
* a poison base or index;
* with `inbounds`, `nusw` or `nuw`: an index that does not fit the 64-bit index type, a scaled
  index or partial sum of offsets that overflows (signed for `inbounds`/`nusw`, unsigned for
  `nuw`);
* with `inbounds` on a pointer with provenance: the base offset or any partial sum (signed terms,
  and unsigned terms with `nuw` as well) outside `[0, size]` of its block (the block size is read
  from `Mem`; dead blocks allowed);
* with `nusw` or `nuw` without `inbounds` on a pointer with provenance: the successive addition of
  the address and the offsets (signed for `nusw`, unsigned for `nuw`) wraps (`LangRef
  c46feed:12979-12981,12992-12995`), on the address this run's layout gave the block
  (`blockAddr?`). A computation that stays inside `[0, size]` of its block cannot wrap, since
  every block lies below the target's bound (`Target.layout`), so the address is read only when
  it leaves the block; in a space other than 0 that address is the target's (`unsupported`);
* with `inbounds` into the null block, or on the address 0 without provenance, of space 0: any
  nonzero index (null has no object to be in); with `nusw`/`nuw` the address of a pointer without
  provenance or into the null block is known (the null block is at 0) and the wrap check is exact.

`unsupported`, each after the poison the wrap rules decide on a known address:
* `inbounds` with a nonzero index into the null block (or the address 0 without provenance) of a
  space other than 0 (`as`, the base's space): LangRef assumes the null pointer
  non-dereferenceable in space 0 only (`LangRef c46feed:4876-4878`), so another space's null may
  point to an object at address 0, in whose bounds the result may be. `nusw` and `nuw` alone read
  only the address, which is 0 there too.
* `inbounds` with a nonzero index on a pointer without provenance at a nonzero address: LangRef
  bases such a pointer on the pointers its integer came from (`LangRef c46feed:3869-3871`), so it
  may be in bounds of their object, which the model does not track through integers.

All-zero indices are always in bounds (LangRef "`getelementptr`").
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

section
variable [Who]

/-- The signed range of the 64-bit index type. -/
def inI64 (x : Int) : Bool := -(2 ^ 63 : Int) ≤ x && x < 2 ^ 63

/-- The unsigned range of the 64-bit index type. -/
def inU64 (x : Int) : Bool := 0 ≤ x && x < 2 ^ 64

/-- The offset each index after the first contributes, walking the indexed type: arrays scale by
the element's allocation size, vectors by the element's store size, structures take the field
offset of a constant field number. -/
def gepWalk : Ty → List Int → MG H (List Int)
  | _, [] => pure []
  | .arr _ e, i :: is => do return (i * e.allocSize) :: (← gepWalk e is)
  | .vec _ e, i :: is => do return (i * e.storeSize) :: (← gepWalk e is)
  | .struct p fs, i :: is =>
    match fs[i.toNat]?, (Ty.fieldOffsets p fs)[i.toNat]? with
    | some e, some o =>
      if 0 ≤ i then do return (o : Int) :: (← gepWalk e is)
      else throwIllFormed "gep: negative structure field index"
    | _, _ => throwIllFormed "gep: structure field index out of range"
  | _, _ :: _ => throwIllFormed "gep: indexing into a non-aggregate type"

/-- The offset of every index: the first scales by `srcTy`'s allocation size. -/
def gepTerms (srcTy : Ty) : List Int → MG H (List Int)
  | [] => pure []
  | i :: is => do return (i * srcTy.allocSize) :: (← gepWalk srcTy is)

/-- The partial sums `t₁, t₁ + t₂, …` of a list of offsets. -/
def partialSums (ts : List Int) : List Int := (ts.scanl (· + ·) 0).drop 1

/-- An index sign-extended or truncated to the 64-bit index type, and whether the truncation
keeps its signed value (`trunc nsw`, for `inbounds`/`nusw`) and its unsigned value (`trunc nuw`,
for `nuw`). -/
def idx64 {w : Nat} (x : BitVec w) : Int × Bool × Bool :=
  ((x.signExtend 64).toInt, inI64 x.toInt, decide (x.toNat < 2 ^ 64))

/-- Whether the flags' overflow conditions hold for the signed terms `ts` (and `us`, the same
terms with each index read unsigned, for `nuw`). -/
def gepNoOverflow (fl : GepFlags) (ts us : List Int) : Bool :=
  (!(fl.inbounds || fl.nusw) || (ts.all inI64 && (partialSums ts).all inI64)) &&
  (!fl.nuw || (us.all inU64 && (partialSums us).all inU64))

/-- The size of block `b`, if it exists. -/
def blockSize? [Who] (b : BlockId) : MG H (Option Nat) := do
  return (← LHeap.access ‹Who› (.fixedOf b)).map (·.size)

end

/-- The base address of block `b` in this run's layout, if the block exists (the record request
`fixedOf`). -/
def blockAddr? [Who] (b : BlockId) : MG H (Option (BitVec 64)) := do
  return (← LHeap.access ‹Who› (.fixedOf b)).map (·.addr)

/-- **Per-site equation** (record requests at `Mem`): `blockSize?`'s code before them. -/
theorem blockSize?_mem {w : Who} (b : BlockId) :
    (blockSize? b : M (Option Nat)) = do return ((← getMem).meta? b).map (·.size) := by
  simp only [blockSize?, access_fixedOf_mem, bind_assoc, pure_bind, Mem.fixedOf_map_size]

/-- **`getelementptr inbounds` off an address `a` without provenance whose only contributing block
has the fixed fields `k?`** (stage 1; `PPtr.noprov`'s `sole`; docs: memory access and addressing
operations, "getelementptr inbounds without provenance"): `ts`, `us` the index terms read signed and
unsigned. The `inbounds` rule relative to that block (`some` of whether it holds, as for a pointer
into the block) when the readings agree on the block: the address is strictly inside it, or the
result stays within its closed range `[base, base + size]`. Otherwise `none` (`unsupported`): an
address on the block's boundary may also be the end or the start of an abutting block that a
`ptrtoint` exposed, which the exposure reading may pick, so a result off this block may be in bounds
of that one. -/
def inboundsNoprov (fl : GepFlags) (a : Nat) (ts us : List Int) (k? : Option Fixed) :
    Option Bool :=
  match k? with
  | none => none
  | some k =>
    let base : Int := k.addr.toNat
    let off : Int := a - base
    let size : Int := k.size
    let total := ts.foldl (· + ·) 0
    let inb (s : Int) : Bool := 0 ≤ s && s ≤ size
    if (0 < off && off < size) || inb (off + total) then
      some (inb off && (partialSums ts).all (fun s => inb (off + s)) &&
        (!fl.nuw || (partialSums us).all (fun s => inb (off + s))))
    else none

section
variable [Who]

/-- `getelementptr fl srcTy, ptr addrspace(as) base, idxs` (docs: memory access and addressing
operations, "getelementptr"). -/
def gep (fl : GepFlags) (srcTy : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace := 0) : MG H PPtr := do
  -- A poison index makes the result poison.
  let some bits := idxs.mapM (fun ⟨_, x⟩ => match x with | .val b => some (idx64 b) | .poison => none)
    | return .poison
  let signed := fl.inbounds || fl.nusw
  let flagged := signed || fl.nuw
  if signed && !(bits.all (·.2.1)) then return .poison
  if fl.nuw && !(bits.all (·.2.2)) then return .poison
  let is := bits.map (·.1)
  let ts ← gepTerms srcTy is
  let us ← gepTerms srcTy (is.map fun i => i % 2 ^ 64)
  let total := ts.foldl (· + ·) 0
  let allZero := is.all (· == 0)
  if flagged && !gepNoOverflow fl ts us then return .poison
  -- The address checks of `nusw`/`nuw` on a known address `a`: no wrap.
  let addrOk (a : Nat) : Bool :=
    (!signed || (partialSums ts).all (fun s => inU64 (a + s))) &&
    (!fl.nuw || (partialSums us).all (fun s => inU64 (a + s)))
  match base with
  | .poison => return .poison
  | .noprov a r sole st =>
    -- The wrap rules read only the address, known here: poison they decide comes first.
    if !addrOk a.toNat then return .poison
    else if fl.inbounds && !allZero then
      if a ≠ 0 then
        -- `inbounds` relative to the resolved contributor's block, when it is the only block the
        -- address is based on (`sole`) and the readings agree (`inboundsNoprov`).
        match r, sole with
        | some q, true => do
          match inboundsNoprov fl a.toNat ts us (← LHeap.access ‹Who› (.fixedOf q.blk)) with
          | some true => return .noprov (BitVec.ofInt 64 (a.toNat + total)) r sole st
          | some false => return .poison
          | none =>
            unsupported "getelementptr inbounds off a pointer without provenance on its resolved \
              block's boundary, or outside it: an abutting block could be the one it is based on"
        | _, _ =>
          unsupported "getelementptr inbounds off a pointer without provenance: the object it is \
            based on is not tracked"
      else if as != 0 then
        unsupported s!"getelementptr inbounds off the null pointer of address space {as}, where \
          an object may sit at address 0"
      else return .poison
    else return .noprov (BitVec.ofInt 64 (a.toNat + total)) r sole st
  | .val p =>
    let off : Int := p.off.toNat
    let res := PPtr.val { p with off := BitVec.ofInt 64 (off + total) }
    if !flagged || allZero then return res
    if p.blk = 0 then
      -- Another space's null may designate an object at address 0 (module docstring); its address
      -- is 0 in every space, so the wrap rules decide first.
      if fl.inbounds && as != 0 && addrOk p.off.toNat then
        unsupported s!"getelementptr inbounds off the null pointer of address space {as}, where \
          an object may sit at address 0"
      -- The null block is at address 0 and has size 0: only all-zero indices are in bounds.
      if fl.inbounds || !addrOk p.off.toNat then return .poison
      return res
    match ← blockSize? p.blk with
    | none => return .poison
    | some size =>
      let inb (s : Int) : Bool := 0 ≤ s && s ≤ size
      if inb off && (!signed || (partialSums ts).all (fun s => inb (off + s))) &&
          (!fl.nuw || (partialSums us).all (fun s => inb (off + s))) then return res
      if fl.inbounds then return .poison
      -- `nusw`/`nuw` alone: poison only if the address computation wraps, on this layout; in a
      -- space other than 0 the address is in that space's numbering, which the model does not hold.
      if as != 0 then
        unsupported s!"getelementptr nusw/nuw off its object in address space {as}: the address \
          numbering is the target's"
      else
        match ← blockAddr? p.blk with
        | some a => if addrOk (a + p.off).toNat then return res else return .poison
        | none => return .poison

end

end LLVM2Lean.IR
