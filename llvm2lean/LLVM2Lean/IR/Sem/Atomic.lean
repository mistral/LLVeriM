import LLVM2Lean.IR.Sem.Float
import LLVM2Lean.IR.Memory.Atomic

/-!
# The read-modify-writes `cmpxchg` and `atomicrmw` on one thread

(docs: memory access and addressing operations, "cmpxchg and atomicrmw")

Each is one memory operation, `Mem.rmw`, whose update is built here from the instruction and its
operands: a pure function of the block records (`Mem.fixedOf`, the fixed fields of every block,
read as the record request `fixedOf` reads them) and the value read, so that the operation stays one step of the memory (a concurrent
binding sees one update event). The internal choices an update needs are drawn before the
operation and passed in: a `weak` `cmpxchg`'s spurious failure, and the NaN candidate of an `fadd`
or `fsub` result (`decCand`, as `pick` decodes it).

* **`cmpxchg`** (`LangRef c46feed:12699-12709`): the value read is compared with `cmp`; when equal,
  and the `weak` instruction does not fail spuriously, `new` is written. The result is
  `{ value read, success }`. Integers compare by their bits. A comparison that involves a poison
  value is `unsupported`: LangRef does not say what it does, and a `cmpxchg` that both writes and
  does not write is not one the semantics can give. Pointers compare as `icmp eq` does
  (`ptrIcmp`, `IR/Sem/Inst.lean`), through the records of the blocks they point into: a label
  address compared with anything but null is UB (`LangRef c46feed:5620-5624`), a pointer computed
  from one is `unsupported`, so is the address of an `unnamed_addr` constant or function compared
  with anything but null; otherwise the two addresses (each block's address, fixed when it is
  allocated, plus the offset; docs: conversion and other operations, "Comparing pointers with icmp")
  are compared, across blocks and with null included. A pointer with an `inrange` window is
  `unsupported` (`icmp` may give poison there).
* **`atomicrmw`** (`LangRef c46feed:12804-12832`): the value read is returned and the operation's
  result written. `xchg` writes the operand as it is; the integer operations compute on the bits,
  and give poison when the value read or the operand is poison (the operations are defined as
  `add`, `icmp` and `select` are, which propagate poison); `fadd` and `fsub` are `fadd` and
  `fsub` without flags (`fbinCands`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

section
variable [Who]

/-- The block records a read-modify-write's update reads (`Mem.fixedOf`): a reader of the fixed
fields, shaped like the record request `fixedOf`. -/
abbrev Recs := BlockId → Option Fixed

/-- An integer `atomicrmw` operation on the bits (`LangRef c46feed:12810-12832`): `x` the value
read, `y` the operand. `fadd` and `fsub` are not integer operations: the checker rejects them on an
integer type (`RmwOp.tyOk`), and they leave `x` here. -/
def RmwOp.intOp {w : Nat} (op : RmwOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .xchg => y
  | .add => x + y
  | .sub => x - y
  | .and => x &&& y
  | .nand => ~~~(x &&& y)
  | .or => x ||| y
  | .xor => x ^^^ y
  | .max => if y.slt x then x else y
  | .min => if x.slt y then x else y
  | .umax => if y.ult x then x else y
  | .umin => if x.ult y then x else y
  | .uincWrap => if y.ule x then 0 else x + 1
  | .udecWrap => if x == 0 || y.ult x then y else x - 1
  | .usubCond => if y.ule x then x - y else x
  | .usubSat => if y.ule x then x - y else 0
  | .fadd | .fsub => x

/-- The update of an `atomicrmw` other than `fadd`/`fsub` at type `t` with operand `v`: the value
read is the result; `xchg` writes `v`, the integer operations `RmwOp.intOp` of the two, poison if
either is poison. It reads no record. -/
def rmwIntUpd (op : RmwOp) (t : Ty) (v : Val) (_ : Recs) (old : Val) :
    Except Outcome (Val × Option Val) :=
  match op, t with
  | .xchg, _ => .ok (old, some v)
  | _, .int w => do
    let x ← old.asInt w
    let y ← v.asInt w
    let r : PVal w := match x, y with
      | .val x, .val y => .val (op.intOp x y)
      | _, _ => .poison
    return (old, some (.int w r))
  | _, _ => throwIllFormed "atomicrmw: an integer operation on a non-integer type"

/-- The update of an `atomicrmw fadd` or `fsub` on format `f` with operand `v`: `op` without flags,
the NaN candidate chosen by the answer `c` drawn before the operation (`decCand`, which `pick`
decodes with the same answer). It reads no record. -/
def rmwFpUpd (nd : NanDefault) (op : FBinOp) (f : FTy) (c : Nat) (v : Val) (_ : Recs) (old : Val) :
    Except Outcome (Val × Option Val) := do
  let x ← old.asInt f.width
  let y ← v.asInt f.width
  let cs := match x, y with
    | .val x, .val y => fbinCands nd op {} f x y
    | _, _ => []
  return (old, some (.int f.width (decCand cs c)))

/-! ## Pointers through the block records

`icmp`'s pointer comparison (`ptrIcmp`, `IR/Sem/Inst.lean`) reads the memory: a block's address
(`PPtr.addr?`) and its `label` and `unnamed` flags. A `cmpxchg` reads them through the records
`Mem.rmw` passes to its update (`Mem.fixedOf`); `recAddr?_fixedOf`, `recLabel_fixedOf` and
`recUnnamed_fixedOf` say they are the memory's. -/

/-- A pointer's address through the records `r`: its block's address plus its offset (`none` for a
block with no record), the address itself without provenance, `none` for poison (`PPtr.addr?`). -/
def recAddr? (r : Recs) : PPtr → Option (BitVec 64)
  | .val p => (r p.blk).map (·.addr + p.off)
  | .noprov a .. => some a
  | .poison => none

/-- Block `b` is a label address, through the records `r` (`Mem.labelAt`). -/
def recLabel (r : Recs) (b : BlockId) : Bool := ((r b).map (·.label)).getD false

/-- Block `b` is an `unnamed_addr` constant or function, through the records `r` (`Mem.unnamedAt`). -/
def recUnnamed (r : Recs) (b : BlockId) : Bool := ((r b).map (·.unnamed)).getD false

end

theorem recAddr?_fixedOf (m : Mem) (a : PPtr) : recAddr? m.fixedOf a = a.addr? m := by
  cases a with
  | val p => simp only [recAddr?, Mem.fixedOf_map_addr, PPtr.addr?_val]
  | noprov _ => rfl
  | poison => rfl

theorem recLabel_fixedOf (m : Mem) (b : BlockId) : recLabel m.fixedOf b = m.labelAt b :=
  Mem.labelOf_fixedOf m b

theorem recUnnamed_fixedOf (m : Mem) (b : BlockId) : recUnnamed m.fixedOf b = m.unnamedAt b :=
  Mem.unnamedOf_fixedOf m b

section
variable [Who]

/-- A pointer is null, through the records `r`: its address is `0` (`ptrIcmp`'s `isNull`). -/
def recIsNull (r : Recs) (x : PPtr) : Bool := recAddr? r x == some 0

/-- `some off` for a pointer into a label address's block, at offset `off` (`PPtr.labelOff?`). -/
def recLabelOff? (r : Recs) : PPtr → Option (BitVec 64)
  | .val q => if recLabel r q.blk then some q.off else none
  | _ => none

/-- A pointer into an `unnamed_addr` constant or function (`ptrIcmp`'s `unnamed`). -/
def recUnnamedPtr (r : Recs) : PPtr → Bool
  | .val q => recUnnamed r q.blk
  | _ => false

/-- **Two pointers compared in a `cmpxchg`**, as `icmp eq` compares them (`ptrIcmp`), through the
records `r`: a label address, or a pointer computed from one by `getelementptr`, compared with a
pointer other than null, poison included, is UB (`labelCmpUB`, as in `ptrIcmp`); the address of an
`unnamed_addr` block compared with a pointer other than null is `unsupported`. Otherwise the addresses are compared, whatever the blocks. Where `icmp`
gives poison (a poison pointer, a block with no record), the comparison is `unsupported`, as any
comparison with poison is; a pointer with an `inrange` window is `unsupported` (its window is
not checked here, `inrCmpOK`). -/
def ptrCmpxchgEq (r : Recs) (a b : PPtr) : Except Outcome Bool :=
  if ((recLabelOff? r a).isSome && !recIsNull r b) || ((recLabelOff? r b).isSome && !recIsNull r a)
  then .error (.ub "cmpxchg: a comparison of a label address (blockaddress) with a pointer other \
    than null")
  else if (recUnnamedPtr r a && !recIsNull r b) || (recUnnamedPtr r b && !recIsNull r a)
  then .error (.unsupported "cmpxchg: a comparison on the address of an unnamed_addr constant or \
    function")
  else match recAddr? r a, recAddr? r b with
    | some x, some y =>
      if a.inrFree && b.inrFree then .ok (x == y)
      else .error (.unsupported "cmpxchg: a comparison of a pointer with an inrange window")
    | _, _ => .error (.unsupported "cmpxchg: a comparison with a poison pointer")

end

/-- `ptrCmpxchgEq` fails only with UB or `unsupported`, never `illFormed`. -/
theorem ptrCmpxchgEq_error {r : Recs} {a b : PPtr} {e : Outcome}
    (h : ptrCmpxchgEq r a b = .error e) : (∃ w, e = .ub w) ∨ ∃ w, e = .unsupported w := by
  unfold ptrCmpxchgEq at h
  split at h
  · cases h; exact .inl ⟨_, rfl⟩
  split at h
  · cases h; exact .inr ⟨_, rfl⟩
  split at h
  · split at h
    · cases h
    · cases h; exact .inr ⟨_, rfl⟩
  · cases h; exact .inr ⟨_, rfl⟩

section
variable [Who]

/-- Two values of type `t` compare equal in a `cmpxchg`: integers by their bits, pointers as
`icmp eq` compares them, through the block records `r` (`ptrCmpxchgEq`); `unsupported` for poison
(the module docstring). -/
def cmpxchgEq (r : Recs) (t : Ty) (a b : Val) : Except Outcome Bool :=
  match t with
  | .int w => do
    match ← a.asInt w, ← b.asInt w with
    | .val x, .val y => return x == y
    | _, _ => throw (.unsupported "cmpxchg: a comparison with a poison value")
  | .ptr => do ptrCmpxchgEq r (← a.asPtr) (← b.asPtr)
  | _ => throwIllFormed "cmpxchg: an operand type other than an integer or a pointer"

/-- The update of a `cmpxchg` at type `t`: compare the value read with `cmp`, through the block
records `r`; on success (equal, and not `spurious`) write `new`. The result is
`{ value read, success }`. -/
def cmpxchgUpd (t : Ty) (cmp new : Val) (spurious : Bool) (r : Recs) (old : Val) :
    Except Outcome (Val × Option Val) := do
  let ok := (← cmpxchgEq r t old cmp) && !spurious
  return (.agg [old, .int 1 (.val (if ok then 1 else 0))], if ok then some new else none)

/-- A `weak` `cmpxchg`'s spurious failure, decoded from an internal choice (docs: memory access and
addressing operations, "Spurious failure of a weak cmpxchg"): onto both answers, none at the answer
`0` of a deterministic run, and on half of the answers, so that a retry loop under random answers
ends (with `≠ 0`, almost every answer would fail, and the loop of a `compare_exchange_weak` would
almost never end). -/
def spuriousOf (c : Nat) : Bool := c % 2 == 1

end

theorem spuriousOf_onto (b : Bool) : ∃ c, spuriousOf c = b := by
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- **The address-space check of a read-modify-write**, through the block records `r`: the check a
`load` or a `store` runs (`Mem.spaceCheck`, which `recSpaceCheck_fixedOf` shows equal), on the
fixed fields it reads (the block's home space). An access whose block lies in a space its
`!noalias.addrspace` ranges exclude is UB (`LangRef c46feed:9291-9292`; the metadata on an
`atomicrmw`, `:9276-9285`). -/
def recSpaceCheck (r : Recs) (sp : AccSpace) : PPtr → Except Outcome Unit
  | .val q =>
    if q.blk = 0 then
      if sp.via = 0 then .ok ()
      else .error (.unsupported s!"access through the null pointer of address space {sp.via}, \
        where an object may sit at address 0")
    else match r q.blk with
    | some k =>
      if !AddrSpace.reaches sp.via k.space then
        .error (.ub "access through an address space that does not reach the object's")
      else if sp.excludes k.space then
        .error (.ub "!noalias.addrspace: the object is allocated in an excluded address space")
      else .ok ()
    | none => .ok ()
  | .noprov a .. =>
    if a = 0 ∧ sp.via ≠ 0 then .error (.unsupported s!"access through the address 0 of address \
      space {sp.via}, where an object may sit")
    else .ok ()
  | .poison => .ok ()

/-- Through `Mem`'s records, the check is `Mem.spaceCheck`. -/
theorem recSpaceCheck_fixedOf (m : Mem) (sp : AccSpace) (p : PPtr) :
    recSpaceCheck m.fixedOf sp p = m.spaceCheck sp p := by
  cases p with
  | val q =>
    simp only [recSpaceCheck, Mem.spaceCheck, Mem.fixedOf]
    cases m.meta? q.blk <;> rfl
  | noprov => rfl
  | poison => rfl

/-- Through space 0 without metadata the check passes. -/
@[simp] theorem recSpaceCheck_zero (r : Recs) (p : PPtr) : recSpaceCheck r {} p = .ok () := by
  unfold recSpaceCheck
  repeat' split
  all_goals simp_all [AccSpace.excludes, AddrSpace.reaches]

/-- **The update `f` of a read-modify-write at `p` through `sp`**: the address-space check
(`recSpaceCheck`), then `f`, inside the one memory operation (`Mem.rmw` passes both the same
records). It runs after the operation's own decided UB (`Mem.rmw`: `deref`, the read's `check`),
where a `load` runs it before; both are UB, so only an `unsupported` of the operation's own comes
first. Through space 0 without metadata (`sp = {}`) it is `f` (`rmwVia_zero`), as `Mem.loadVia`
is `load`. -/
def rmwVia (sp : AccSpace) (p : PPtr) (f : Mem.RmwUpd) : Mem.RmwUpd :=
  match sp with
  | ⟨0, []⟩ => f
  | sp => fun r old => do recSpaceCheck r sp p; f r old

@[simp] theorem rmwVia_zero (p : PPtr) (f : Mem.RmwUpd) : rmwVia {} p f = f := rfl

/-- On `Mem`'s records, `rmwVia` runs `Mem.spaceCheck`, then the update. -/
theorem rmwVia_fixedOf (m : Mem) (sp : AccSpace) (p : PPtr) (f : Mem.RmwUpd) (old : Val) :
    rmwVia sp p f m.fixedOf old = (do m.spaceCheck sp p; f m.fixedOf old) := by
  unfold rmwVia
  split
  · rw [← recSpaceCheck_fixedOf, recSpaceCheck_zero]; rfl
  · simp only [recSpaceCheck_fixedOf]

section
variable [Who]

/-- The alignment a `cmpxchg` accesses with: its own, and at least the operand's size ("The pointer
passed into cmpxchg must have alignment greater than or equal to the size in memory of the
operand", `LangRef c46feed:12694-12695`). Both are powers of two (`Inst.shapeOk`). -/
def cmpxchgAlign (t : Ty) (a : Nat) : Nat := max (if a = 0 then t.abiAlign else a) t.storeSize

end

end LLVM2Lean.IR
