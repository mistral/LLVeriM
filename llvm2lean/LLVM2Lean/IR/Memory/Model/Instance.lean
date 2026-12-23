import LLVM2Lean.IR.Memory.Budget
import LLVM2Lean.IR.Memory.CStr
import LLVM2Lean.IR.Memory.Split
import LLVM2Lean.IR.Memory.Atomic
import LLVM2Lean.IR.Memory.Space
import FVM.Core.Memory.Model

/-!
# LLVM's memory as an instance of the generic `MemModel`

A view over LLVM2Lean's memory `Mem` (`IR/Memory/Mem.lean`), which stays unchanged (docs: what
LLVM2Lean takes from FVM, "The memory as an instance of the generic layer"). This module gives the
data (`MemModel`); `Model.Laws` proves the laws.

* `μ := Mem`, `Blk := BlockId`, `Loc := BlockId × Nat`, `blkOf := Prod.fst`.
* `Cell := Option Byte`: the cell `(b, o)` exists iff block `b` exists and `o < size`; its content
  is the stored byte, `none` if never written (reads as poison). `Option` rather than `Byte`
  keeps `Mem` determined by its observers (`contents` holds only keys inside blocks, `Wf.contents`).
* `Info := Live`: a block's record is its lifecycle state, the block's liveness token.
* `Γ := Glob`: every record with its lifecycle state reduced to alive / not alive (`normLive`), so
  the static fields (`size`, `align`, `addr`, `kind`), the flags (`hidden`, `escaped`, `unnamed`,
  `label`, `copy`), the block count and the **set of alive blocks** (hence occupancy, the newest block and
  `floor`, in block-id order); plus the frames, `used`, `peak` and `copies` (the pending calls'
  `byval` copies). The alive set has to be global,
  not only the alive ranges: `Layout.decode` falls back to the first admissible candidate in
  block-id order, and reviving a block inserts its range at its id's position, so the ordered list
  of alive ranges is not determined by the ranges before the step (docs: what LLVM2Lean takes from
  FVM, "The memory as an instance of the generic layer").
* `init := Mem.empty` (the memory a run starts from, only the null block; `Mem.Wf.empty`).
* `Wf := Mem.Wf`; `GRel`: block count grows, static fields of existing blocks fixed, `escaped`
  and `peak` grow, an existing unowned block stays unowned; otherwise frames, `used`, `hidden` and
  the alive set are free.
* `Op`: `load` and `store` through the access's address space (`Mem.loadVia`, `Mem.storeVia`: the
  space check, then the access; through space 0 without `!noalias.addrspace` the core access),
  `rmw` (a read-modify-write, `Mem.rmw`: `cmpxchg` and `atomicrmw`, rejected
  outside space 0; docs: memory access and addressing operations, "cmpxchg and atomicrmw"),
  `alloca`, `malloc`, `free`, `lifetime`, `memcpy`, and the stack bookkeeping every call uses,
  `charge` (`IR/Memory/Budget.lean`; `allocaB` is `charge` then `alloca`, `pushFrameB` is
  `pushFrame` then `charge`), `pushFrame`, `popFrame`, and the bare allocator `alloc`
  (`allocGlobal`, `allocFunc` are `alloc` at a kind), and `setFrameHidden` (a `tail` call hides the
  caller's frame: a change of `hidden` flags, all global); the bulk intrinsics `memset`, `memmove`;
  `stacksave`, `stackrestore`; the flags `escape` (the request `expose`: `ptrtoint`'s exposure,
  `exposeR`, and a launch's `externInit` global), `setHidden` and `setNoModRef` (the hide LLVM
  exploits, `BlockMeta.noModRef`); the poison writes `poisonRange`, `poisonFrom`, `poisonArg`
  (`dead_on_*`; only `poisonArg` has a call site, the other two are its parts); the compositions
  `allocCopy` (a `byval` copy), `calloc`, `realloc`; `freeCopy`; the observers `check` and
  `byvalBytes`; `cStr`, the read of a C string (`Mem.readCStr`); `readGlob`, the read of the global
  part (for the reads the rely does not settle, `Model.Settled`); the record reads `fixedOf` and
  `liveOf` and the activation mark `actMark` (the block count); and module initialisation's `alloc`
  with the `unnamed`/`label` flags given (`allocGlobal`, `allocFunc`) and `initGlobal`. Which
  semantics accesses these cover, and the class of the rest (the environment step, the access
  policy, `printf`'s `%n` stores), is the table of `IR/Spec/MemModel/Coverage.lean`; the semantics'
  requests map onto these operations by one map (`CReq.toOp`, `IR/Spec/MemModel/ToOp.lean`). The
  oracle answers (`c`, `succeed`) are arguments (docs: what LLVM2Lean takes from FVM, "The memory as
  an instance of the generic layer"); `run` dispatches to the `Mem.*` functions unchanged, except
  that `allocCopy` and `freeCopy` run behind a guard (`allocCopyRun`, `freeCopyRun`): `allocCopy`'s
  holds at the semantics' only call (`run_allocCopy`); `freeCopy`'s, that the block is marked as a
  copy (`Mem.copyAt`), is discharged at every call instruction by `callInst_freeCopy`
  (`IR/CallKept/Steps.lean`): the copies are made marked and the mark is a static field.
* `kind`: the outcome's own classifier (`Outcome.kind`, `IR/Outcome.lean`). Undefined behaviour
  (`ub`) is `ub`. Ill-formedness (`illFormed`) and `unsupported` are `unsupported`: the semantics
  makes no claim there, they are excluded like `ub`, and they are never reported as UB. `oom`,
  `stackOverflow` and `cut` are `exhausted`; `trap` and `exit` are `trap`.
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory

/-! ## The global part -/

/-- A record with its lifecycle state reduced to alive (`.alive`) or not (`.freed`): what of the
record is global. Dead and freed are told apart only by the separable record (`Info`). -/
def normLive (k : BlockMeta) : BlockMeta :=
  { k with live := if k.live = .alive then .alive else .freed }

/-- The global part `Γ`. -/
structure Glob where
  /-- every record, lifecycle reduced by `normLive`: static fields, flags, count, alive set -/
  blocks : Array BlockMeta
  /-- the frame stack (owned blocks, `stacksave` tokens) -/
  frames : List Frame
  /-- stack bytes charged -/
  used : Nat
  /-- high-water mark of `used` -/
  peak : Nat
  /-- the `byval` copies of the pending calls, with their frames' depths (`Mem.copies`) -/
  copies : List (Nat × BlockId)

/-- The global part of a memory. -/
def globOf (m : Mem) : Glob := ⟨m.blocks.map normLive, m.frames, m.used, m.peak, m.copies⟩

/-- The static fields of a record: its `Fixed` record, given at allocation (`Mem.alloc`; module
initialisation gives `unnamed`/`label`, `initModule` in `IR/Sem/Run.lean`; a GPU launch gives a
group's block its `region`, `allocShared`; `allocCopy` marks its block `copy` before anything else
sees it). -/
def stat (k : BlockMeta) : Fixed := k.fixed

/-- The blocks the frames own (`Mem.owned`), read off the global part. -/
def Glob.owned (g : Glob) : List BlockId := g.frames.flatMap (·.blks)

/-- **The rely on the global part.** The block count grows; an existing block keeps its static
fields and stays escaped once escaped; `peak` grows; an existing block that no frame owns stays
unowned (frames register only fresh blocks: `alloca`, `stacksave`). Frames otherwise, `used`,
`hidden` and the alive set move freely. The static fields include the copy mark, so the second
clause carries `freeCopy`'s guard from the copy's creation to its free (`copyAt_of_grel`). -/
protected structure GRel (g g' : Glob) : Prop where
  count : g.blocks.size ≤ g'.blocks.size
  static : ∀ (b : BlockId) k, g.blocks[b]? = some k →
    ∃ k', g'.blocks[b]? = some k' ∧ stat k' = stat k ∧ (k.escaped = true → k'.escaped = true)
  peak : g.peak ≤ g'.peak
  unowned : ∀ b, b < g.blocks.size → b ∉ g.owned → b ∉ g'.owned

theorem GRel.refl (g : Glob) : MemInst.GRel g g :=
  ⟨Nat.le_refl _, fun _ k h => ⟨k, h, rfl, id⟩, Nat.le_refl _, fun _ _ h => h⟩

theorem GRel.trans {g₁ g₂ g₃ : Glob} (h₁ : MemInst.GRel g₁ g₂) (h₂ : MemInst.GRel g₂ g₃) :
    MemInst.GRel g₁ g₃ where
  count := Nat.le_trans h₁.count h₂.count
  static b k h := by
    obtain ⟨k₂, h₂k, hs₂, he₂⟩ := h₁.static b k h
    obtain ⟨k₃, h₃k, hs₃, he₃⟩ := h₂.static b k₂ h₂k
    exact ⟨k₃, h₃k, hs₃.trans hs₂, fun he => he₃ (he₂ he)⟩
  peak := Nat.le_trans h₁.peak h₂.peak
  unowned b hb h := h₂.unowned b (Nat.lt_of_lt_of_le hb h₁.count) (h₁.unowned b hb h)

theorem owned_glob (m : Mem) : (globOf m).owned = m.owned := rfl

/-! ## Cells and records -/

/-- The cell `(b, o)`: present iff block `b` exists and `o < size` (also for a dead or freed block:
CompCert's "allocated" reading of `cell_live`); its content is the stored byte, `none` if never
written. -/
def cellOf (m : Mem) (l : BlockId × Nat) : Option (Option Byte) :=
  match m.meta? l.1 with
  | some k => if l.2 < k.size then some m.contents[l]? else none
  | none => none

/-- The record of block `b`: its lifecycle state. -/
def infoOf (m : Mem) (b : BlockId) : Option Live := (m.meta? b).map (·.live)

/-! ## Operations, handler, footprints -/

/-- The memory operations, oracle answers as arguments (docs: what LLVM2Lean takes from FVM, "The
memory as an instance of the generic layer"): `c` is the allocator's answer (decoded by
`Layout.decode`), `succeed` whether `malloc` returns memory. -/
inductive Op : Type → Type where
  /-- A load through the access's address space `sp`, with its refusal (`Mem.loadViaU`). -/
  | load (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) : Op Val
  /-- A store through the access's address space `sp` (`Mem.storeVia`). -/
  | store (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) : Op Unit
  /-- A read-modify-write (`Mem.rmw`): one operation, so that a binding sees one update. The
  update is a function of the block records (`Mem.fixedOf`, global) and the value read, to the
  result and the value to write if any. -/
  | rmw (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) : Op Val
  | alloca (size align : Nat) (startsDead : Bool) (c : Nat) : Op Ptr
  | malloc (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) : Op Ptr
  | free (fam : Fam) (p : PPtr) : Op Unit
  | lifetime (start : Bool) (p : PPtr) : Op Unit
  | memcpy (dst src : PPtr) (len : Nat) : Op Unit
  | charge (B : Option Nat) (n : Nat) : Op Unit
  | pushFrame : Op Unit
  | popFrame : Op Unit
  | alloc (size align : Nat) (kind : Kind) (live : Live) (c : Nat) (unnamed label : Bool := false)
      (space : AddrSpace := 0) (region : Region := .all) : Op Ptr
  | setFrameHidden (h : Bool) : Op Unit
  | memset (dst : PPtr) (v : PVal 8) (len : Nat) : Op Unit
  | memmove (dst src : PPtr) (len : Nat) : Op Unit
  | stacksave (c : Nat) : Op Ptr
  | stackrestore (tok : PPtr) : Op Unit
  | escape (b : BlockId) : Op Unit
  | setHidden (b : BlockId) (h : Bool) : Op Unit
  | setNoModRef (bs : List BlockId) (v : Bool) : Op Unit
  | poisonRange (b : BlockId) (o n : Nat) : Op Unit
  | poisonFrom (b : BlockId) (o : Nat) : Op Unit
  | poisonArg (n : Option Nat) (v : Val) : Op Unit
  | allocCopy (size align : Nat) (bs : List Byte) (c : Nat) : Op Ptr
  | calloc (k n : Nat) (succeed : Bool) (c : Nat) : Op Ptr
  | realloc (p : PPtr) (n : Nat) (succeed : Bool) (c : Nat) : Op Ptr
  | freeCopy (v : Val) : Op Unit
  | check (p : Ptr) (n a : Nat) (acc : Mem.Access) : Op BlockMeta
  | initGlobal (b : BlockId) (t : Ty) (v : Val) : Op Unit
  | byvalBytes (src : PPtr) (n a : Nat) : Op (List Byte)
  /-- A read of the global part as an operation: the answer is the global part, nothing changes.
  For the reads the rely does not settle (the alive set, the block count:
  `IR/Memory/Model/Settled.lean`), which a scheduler must order with the other threads'
  operations, and for any read that goes on from an undefined value. A settled read needs no
  operation where it is defined: unknown code makes it as `readSettled` (`ViaRunOk.settled`), an
  error where it is undefined. -/
  | readGlob : Op Glob
  /-- The read of a C string (`Mem.readCStr`): one operation, whose length the read finds. -/
  | cStr (p : PPtr) (max : Option Nat) : Op (List UInt8)
  /-- **A record read**: the fixed fields of block `b` (`Mem.fixedOf`, `none` if it does not
  exist; the request `fixedOf`). They are the global part's (`stat`, `fixedOf_glob`): no
  footprint. -/
  | fixedOf (b : BlockId) : Op (Option Fixed)
  /-- **A record read**: the liveness of block `b` (`Mem.livenessOf`; the request `liveOf`): its
  lifecycle state, the separable record, and its `hidden` flag, global. -/
  | liveOf (b : BlockId) : Op Mem.Liveness
  /-- **The activation mark**: the block count (`Mem.blocks.size`; the request `actMark`), read off
  the global part, not settled (`IR/Memory/Model/Settled.lean`). -/
  | actMark : Op Nat

/-- Pair the answer of an observer with the unchanged memory. -/
def withMem {α : Type} (m : Mem) : Except Outcome α → Except Outcome (α × Mem)
  | .ok v => .ok (v, m)
  | .error e => .error e

/-- Pair a new memory with the unit answer. -/
def unitAns : Except Outcome Mem → Except Outcome (Unit × Mem)
  | .ok m => .ok ((), m)
  | .error e => .error e

/-- `allocCopy` with its size guard: the copy's bytes fit its block (`Mem.Wf.allocCopy`). The
semantics' only call (`makeCopies`, `IR/Sem/Step.lean`) copies exactly `size` bytes, so the guard never
fires there (`run_allocCopy`); without it, the bytes past the block would be stray bytes. -/
def allocCopyRun (m : Mem) (size align : Nat) (bs : List Byte) (c : Nat) :
    Except Outcome (Ptr × Mem) :=
  if bs.length ≤ size then m.allocCopy size align bs c
  else .error (.illFormed "byval copy of more bytes than its block")

/-- `freeCopy` with its guard: the block is marked as a `byval` copy (`Mem.copyAt`,
`Fixed.copy`). `Mem.Wf.owned` keeps every marked block unowned (`Mem.Wf.not_owned_of_copy`);
the end of the copy leaves it dead, not freed (`Mem.freeCopy`, `Mem.Wf.freeCopy`). The guard reads
the copy's record and no frame: with a stack per thread, `freeCopy` is a plain operation, and a
thread's `freeCopy` ends no block another thread's frames own, whatever the stacks
(`Model.HeapThread`; docs: what LLVM2Lean takes from FVM, "The joint invariant of the shared part
and a stack"). `Mem.freeCopy` is only called on the copies `allocCopy` made, which it marks
(`Mem.allocCopy_copyAt`); the guard is a check of that: `illFormed`, not UB (docs: what LLVM2Lean
takes from FVM, "The memory as an instance of the generic layer"). The mark is a static field, so a
copy passes the guard wherever the global part has moved within `GRel` since it was made
(`copyAt_of_grel`, `run_freeCopy_of_grel`); every `byval` argument's end is this operation at every
call instruction (`callInst_freeCopy`, `IR/CallKept/Steps.lean`). -/
def freeCopyRun (m : Mem) (v : Val) : Except Outcome (Unit × Mem) :=
  match v with
  | .ptr (.val p) =>
    if m.copyAt p.blk then .ok ((), m.freeCopy v)
    else .error (.illFormed "freeing a block that is not a byval copy")
  | _ => .ok ((), m.freeCopy v)

/-- The handler: the existing `Mem.*` functions (`allocCopy` and `freeCopy` behind their guards,
`allocCopyRun`, `freeCopyRun`). -/
protected def run : {β : Type} → Op β → Mem → Except Outcome (β × Mem)
  | _, .load sp t p a, m => withMem m (m.loadViaU sp t p a)
  | _, .store sp t p v a, m => unitAns (m.storeVia sp t p v a)
  | _, .rmw t p a f, m => m.rmw t p a f
  | _, .alloca size align d c, m => m.alloca size align d c
  | _, .malloc fam size align s c, m => m.malloc fam size align s c
  | _, .free fam p, m => unitAns (m.free fam p)
  | _, .lifetime start p, m => unitAns (m.lifetime start p)
  | _, .memcpy dst src len, m => unitAns (m.memcpy dst src len)
  | _, .charge B n, m => unitAns (m.charge B n)
  | _, .pushFrame, m => .ok ((), m.pushFrame)
  | _, .popFrame, m => unitAns m.popFrame
  | _, .alloc size align kind live c u l s r, m => m.alloc size align kind live c u l s r
  | _, .setFrameHidden h, m => .ok ((), m.setFrameHidden h)
  | _, .memset dst v len, m => unitAns (m.memset dst v len)
  | _, .memmove dst src len, m => unitAns (m.memmove dst src len)
  | _, .stacksave c, m => m.stacksave c
  | _, .stackrestore tok, m => unitAns (m.stackrestore tok)
  | _, .escape b, m => .ok ((), m.escape b)
  | _, .setHidden b h, m => .ok ((), m.setHidden b h)
  | _, .setNoModRef bs v, m => .ok ((), m.setNoModRef bs v)
  | _, .poisonRange b o n, m => .ok ((), m.poisonRange b o n)
  | _, .poisonFrom b o, m => .ok ((), m.poisonFrom b o)
  | _, .poisonArg n v, m => .ok ((), m.poisonArg n v)
  | _, .allocCopy size align bs c, m => allocCopyRun m size align bs c
  | _, .calloc k n s c, m => m.calloc k n s c
  | _, .realloc p n s c, m => m.realloc p n s c
  | _, .freeCopy v, m => freeCopyRun m v
  | _, .check p n a acc, m => withMem m (m.check p n a acc)
  | _, .initGlobal b t v, m => unitAns (m.initGlobal b t v)
  | _, .byvalBytes src n a, m => withMem m (m.byvalBytes src n a)
  | _, .readGlob, m => withMem m (.ok (globOf m))
  | _, .cStr p max, m => withMem m (m.readCStr p max)
  | _, .fixedOf b, m => withMem m (.ok (m.fixedOf b))
  | _, .liveOf b, m => withMem m (.ok (m.livenessOf b))
  | _, .actMark, m => withMem m (.ok m.blocks.size)

/-- The cells `[o, o + n)` of block `b`. -/
abbrev cellsIn (b : BlockId) (o n : Nat) (l : BlockId × Nat) : Prop := l.1 = b ∧ o ≤ l.2 ∧ l.2 < o + n

/-- The footprint of an access through `p`: what `f` says for a pointer with provenance, nothing
otherwise (the access is UB before reading anything). -/
def viaPtr (p : PPtr) (f : Ptr → Footprint BlockId (BlockId × Nat)) :
    Footprint BlockId (BlockId × Nat) :=
  match p with
  | .val q => f q
  | _ => Footprint.empty

/-- The cell `l` exists, read off the global part (the static size of its block). -/
def Glob.inBlock (g : Glob) (l : BlockId × Nat) : Prop := ∃ k, g.blocks[l.1]? = some k ∧ l.2 < k.size

/-- Block `b` exists, read off the global part. -/
def Glob.hasBlock (g : Glob) (b : BlockId) : Prop := (g.blocks[b]?).isSome = true

/-- The footprint of `memcpy dst src len`: the source cells read, the destination cells written,
both records read; nothing for an empty copy; when one operand has no provenance (or is poison),
the other operand's record, which its check reads for the UB it decides first (`Mem.bulkRefusal`). -/
def memcpyFp (dst src : PPtr) (len : Nat) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match dst, src with
  | .val d, .val s =>
    if len = 0 then Footprint.empty else
    ⟨fun l => cellsIn s.blk s.off.toNat len l ∧ g.inBlock l,
      fun l => cellsIn d.blk d.off.toNat len l ∧ g.inBlock l,
      fun b => (b = s.blk ∨ b = d.blk) ∧ g.hasBlock b, fun _ => False⟩
  | .val d, _ =>
    if len = 0 then Footprint.empty else
    ⟨fun _ => False, fun _ => False, fun b => b = d.blk ∧ g.hasBlock b, fun _ => False⟩
  | _, .val s =>
    if len = 0 then Footprint.empty else
    ⟨fun _ => False, fun _ => False, fun b => b = s.blk ∧ g.hasBlock b, fun _ => False⟩
  | _, _ => Footprint.empty

/-- The footprint of `popFrame`: the records of the innermost frame's blocks (read off the global
part), which it frees. It lists them as read too, wider than the effect (a block's new record,
`freed`, does not depend on its old one): `readDet` and `transport` then ask the context to agree on
records it only overwrites. Tightening is possible and not done. -/
def popFp (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match g.frames with
  | [] => Footprint.empty
  | fr :: _ => ⟨fun _ => False, fun _ => False, fun b => b ∈ fr.blks ∧ g.hasBlock b,
      fun b => b ∈ fr.blks ∧ g.hasBlock b⟩

/-- The footprint of `memset dst v len`: the destination cells written, its record read; nothing
for an empty write or a pointer without provenance. -/
def memsetFp (dst : PPtr) (len : Nat) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match dst with
  | .val d =>
    if len = 0 then Footprint.empty else
    ⟨fun _ => False, fun l => cellsIn d.blk d.off.toNat len l ∧ g.inBlock l,
      fun b => b = d.blk ∧ g.hasBlock b, fun _ => False⟩
  | _ => Footprint.empty

/-- The blocks `stackrestore` of a token in block `t` frees: those the innermost frame registered
after it (`Mem.stackrestore`), read off the frames. -/
def restoreBlks (frames : List Frame) (t : BlockId) : List BlockId :=
  match frames with
  | fr :: _ =>
    match fr.blks.idxOf? t with
    | some i => fr.blks.take i
    | none => []
  | [] => []

/-- The footprint of `stackrestore tok`: the records of the blocks it frees (`restoreBlks`), listed
as read too, wider than the effect, as `popFp`. -/
def restoreFp (tok : PPtr) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match tok with
  | .val t => ⟨fun _ => False, fun _ => False, fun b => b ∈ restoreBlks g.frames t.blk ∧ g.hasBlock b,
      fun b => b ∈ restoreBlks g.frames t.blk ∧ g.hasBlock b⟩
  | _ => Footprint.empty

/-- The footprint of a write of poison over the existing cells of `W`: those cells written, nothing
read. -/
def eraseFp (W : BlockId × Nat → Prop) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  ⟨fun _ => False, fun l => W l ∧ g.inBlock l, fun _ => False, fun _ => False⟩

/-- The cells of block `p.blk` that `poisonArg n` poisons, from the static fields only: none of a
read-only block; all of them (`n = none`), or those of the runs of `initializesRuns`. -/
def poisonArgCells (n : Option Nat) (p : Ptr) (g : Glob) (l : BlockId × Nat) : Prop :=
  l.1 = p.blk ∧ g.inBlock l ∧ ∃ k, g.blocks[p.blk]? = some k ∧ k.readOnly = false ∧
    match n with
    | none => True
    | some N => ∃ r ∈ initializesRuns k.size p.off.toNat N, r.1 ≤ l.2 ∧ l.2 < r.1 + r.2

/-- The footprint of `poisonArg n v`: the block's record read (a freed block is left alone, and
freed is told from dead only by the record), and the poisoned cells written **and read**: when the
block is freed nothing is written, so a run that agrees on them must find them unchanged. -/
def poisonArgFp (n : Option Nat) (v : Val) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match v with
  | .ptr (.val p) => ⟨poisonArgCells n p g, poisonArgCells n p g, fun b => b = p.blk ∧ g.hasBlock b,
      fun _ => False⟩
  | _ => Footprint.empty

/-- The footprint of `realloc p n`: for a non-null `p`, the old block's record read and written
(it is freed; at `n = 0` it is only read, for the checks before the size's refusal) and its first
`min size n` cells read (copied to the new block); nothing otherwise (`malloc`, or UB or a refusal
before any read). -/
def reallocFp (p : PPtr) (n : Nat) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match p with
  | .val q =>
    if q = Ptr.null then Footprint.empty else
    ⟨fun l => l.1 = q.blk ∧ l.2 < n ∧ g.inBlock l, fun _ => False,
      fun b => b = q.blk ∧ g.hasBlock b, fun b => b = q.blk ∧ g.hasBlock b⟩
  | _ => Footprint.empty

/-- The footprint of `freeCopy v`: the copy's record, written, and listed as read too, wider than
the effect, as `popFp` (the guard reads the copy mark, a static field, so in `glob`;
`Mem.freeCopy` reads no record). -/
def freeCopyFp (v : Val) (g : Glob) : Footprint BlockId (BlockId × Nat) :=
  match v with
  | .ptr (.val p) => ⟨fun _ => False, fun _ => False, fun b => b = p.blk ∧ g.hasBlock b,
      fun b => b = p.blk ∧ g.hasBlock b⟩
  | _ => Footprint.empty

/-- **Footprints**, a function of the arguments and the global part only, naming only cells and
records that exist (`Covers`: the view has nothing at a missing item). A load reads the accessed
cells that exist and the block's record (liveness: freed is UB, dead reads poison); the pointee
records an integer load consults (`resolveByte`: `addr`, `unnamed`, `label`, existence) are static,
so in `glob`. A store writes the accessed cells and reads the record. A read-modify-write (`rmw`)
reads and writes the accessed cells and reads the record, whether or not it writes: its write
footprint is the store's, its read footprint the load's; the records of the blocks its update
compares pointers into (`cmpxchg`: address, `unnamed`, `label`) are read through `Mem.fixedOf`,
which is global (`fixedOf_glob`), as an integer load's pointee records are. Allocation reads and writes no
existing cell or record: its guard (alive ids, hence occupancy and `floor`; frames) is global, and
the record it creates needs no footprint (`create_covered`; docs: what LLVM2Lean takes from FVM,
"The laws of LLVM's memory"). `free` reads and writes the freed block's record only; `free(null)`
touches nothing. `lifetime` reads and writes the block's record (its guard, occupancy and the frame,
is global); `lifetime.start` also writes every cell of the block (it erases them). `memset` is a
store of `len` bytes, `memmove` reads and writes as `memcpy`. `stacksave` allocates (a zero-size
block: no cell); `stackrestore` frees the records of the blocks after the token (`restoreFp`). The
flags (`escape`, `setHidden`, `setNoModRef`) are global. The poison writes write the cells they
poison (`eraseFp`, `poisonArgFp`). `allocCopy` and `calloc` only create; `realloc` reads the old
block and frees it (`reallocFp`); `freeCopy` writes the copy's record (`freeCopyFp`). The observers
`check` (an access check alone) and `byvalBytes` (the bytes a `byval` copy reads) read as `load`
does. `initGlobal` writes every cell of its block (the initialiser and zeros past it) and reads
nothing: its checks are on the static size. `readGlob` reads only the global part. `cStr` reads the
string's record and every cell of its block: the bytes up to the NUL are found by the read, and the
footprint, a function of the global part, takes all those the read may reach (the read stops at the
block's end). The record reads: `fixedOf` reads only the global part (the fixed fields are `stat`);
`liveOf` reads the block's record (its lifecycle state) and the global part (`hidden`); `actMark`
reads only the global part (the block count). -/
def fpG : {β : Type} → Op β → Glob → Footprint BlockId (BlockId × Nat)
  | _, .load _ t p _, g => viaPtr p fun q =>
      ⟨fun l => cellsIn q.blk q.off.toNat t.storeSize l ∧ g.inBlock l, fun _ => False,
        fun b => b = q.blk ∧ g.hasBlock b, fun _ => False⟩
  | _, .store _ t p _ _, g => viaPtr p fun q =>
      ⟨fun _ => False, fun l => cellsIn q.blk q.off.toNat t.storeSize l ∧ g.inBlock l,
        fun b => b = q.blk ∧ g.hasBlock b, fun _ => False⟩
  | _, .rmw t p _ _, g => viaPtr p fun q =>
      ⟨fun l => cellsIn q.blk q.off.toNat t.storeSize l ∧ g.inBlock l,
        fun l => cellsIn q.blk q.off.toNat t.storeSize l ∧ g.inBlock l,
        fun b => b = q.blk ∧ g.hasBlock b, fun _ => False⟩
  | _, .alloca .., _ => Footprint.empty
  | _, .malloc .., _ => Footprint.empty
  | _, .free _ p, g => viaPtr p fun q =>
      if q = Ptr.null then Footprint.empty else
      ⟨fun _ => False, fun _ => False, fun b => b = q.blk ∧ g.hasBlock b,
        fun b => b = q.blk ∧ g.hasBlock b⟩
  | _, .lifetime start p, g => viaPtr p fun q =>
      ⟨fun _ => False, fun l => start = true ∧ l.1 = q.blk ∧ g.inBlock l,
        fun b => b = q.blk ∧ g.hasBlock b, fun b => b = q.blk ∧ g.hasBlock b⟩
  | _, .memcpy dst src len, g => memcpyFp dst src len g
  | _, .charge .., _ => Footprint.empty
  | _, .pushFrame, _ => Footprint.empty
  | _, .popFrame, g => popFp g
  | _, .alloc .., _ => Footprint.empty
  | _, .setFrameHidden _, _ => Footprint.empty
  | _, .memset dst _ len, g => memsetFp dst len g
  | _, .memmove dst src len, g => memcpyFp dst src len g
  | _, .stacksave _, _ => Footprint.empty
  | _, .stackrestore tok, g => restoreFp tok g
  | _, .escape _, _ => Footprint.empty
  | _, .setHidden .., _ => Footprint.empty
  | _, .setNoModRef .., _ => Footprint.empty
  | _, .poisonRange b o n, g => eraseFp (cellsIn b o n) g
  | _, .poisonFrom b o, g => eraseFp (fun l => l.1 = b ∧ o ≤ l.2) g
  | _, .poisonArg n v, g => poisonArgFp n v g
  | _, .allocCopy .., _ => Footprint.empty
  | _, .calloc .., _ => Footprint.empty
  | _, .realloc p n _ _, g => reallocFp p n g
  | _, .freeCopy v, g => freeCopyFp v g
  | _, .check p .., g => ⟨fun _ => False, fun _ => False, fun b => b = p.blk ∧ g.hasBlock b,
      fun _ => False⟩
  | _, .initGlobal b .., g => ⟨fun _ => False, fun l => l.1 = b ∧ g.inBlock l, fun _ => False,
      fun _ => False⟩
  | _, .byvalBytes src n _, g => viaPtr src fun q =>
      if n = 0 then Footprint.empty else
      ⟨fun l => cellsIn q.blk q.off.toNat n l ∧ g.inBlock l, fun _ => False,
        fun b => b = q.blk ∧ g.hasBlock b, fun _ => False⟩
  | _, .readGlob, _ => Footprint.empty
  | _, .cStr p _, g => viaPtr p fun q =>
      ⟨fun l => l.1 = q.blk ∧ g.inBlock l, fun _ => False, fun b => b = q.blk ∧ g.hasBlock b,
        fun _ => False⟩
  | _, .fixedOf _, _ => Footprint.empty
  | _, .liveOf b, g => ⟨fun _ => False, fun _ => False, fun b' => b' = b ∧ g.hasBlock b',
      fun _ => False⟩
  | _, .actMark, _ => Footprint.empty

/-- The footprint at a memory: `fpG` at its global part. -/
protected def fp {β : Type} (o : Op β) (m : Mem) : Footprint BlockId (BlockId × Nat) := fpG o (globOf m)

/-- Error classes: the outcome's own (`Outcome.kind`, `IR/Outcome.lean`). `ub` is undefined
behaviour of the program: what LangRef specifies as undefined, over-approximated where the
semantics states it (a deviation that adds UB is sound, docs: readings of LangRef, "Deviations that
add undefined behaviour"). An ill-formed program (`illFormed`) and a failure of the model are never
`ub`: they and a construct outside the model (`unsupported`) are `unsupported` (excluded like UB,
never reported as UB); `oom`, `stackOverflow` and `cut` are allowed exhaustion; `trap` and `exit`
are defined ends of the run, of kind `trap` (none of this instance's operations raises them). -/
protected def kind : Outcome → ErrKind := Outcome.kind

/-- **The instance** (data). -/
instance instMemModel : MemModel Mem BlockId (BlockId × Nat) (Option Byte) Live Glob Op Outcome where
  blkOf := Prod.fst
  run := MemInst.run
  init := Mem.empty
  cell? := cellOf
  info? := infoOf
  glob := globOf
  fp := MemInst.fp
  Wf := Mem.Wf
  GRel := MemInst.GRel
  kind := MemInst.kind

/-! ## Observer lemmas -/

theorem normLive_live (k : BlockMeta) : (normLive k).live = .alive ↔ k.live = .alive := by
  unfold normLive; split <;> simp_all

/-- A record is its global part with its lifecycle state put back. -/
theorem eq_normLive_live (k : BlockMeta) : k = { normLive k with live := k.live } := by
  cases k; rfl

/-- `meta?` through the global part, for a field `f` that `normLive` keeps. -/
theorem map_meta?_glob {β : Type} (m : Mem) (b : BlockId) (f : BlockMeta → β)
    (hf : ∀ k, f (normLive k) = f k) :
    (m.meta? b).map f = ((globOf m).blocks[b]?).map f := by
  simp only [globOf, Array.getElem?_map, Mem.meta?, Option.map_map]
  cases m.blocks[b]? <;> simp [hf]

/-- **A record is determined by the global part and the separable record**: equal `glob` and
equal liveness give equal metadata. -/
theorem meta?_eq_of_glob {m₁ m₂ : Mem} {b : BlockId} (hg : globOf m₁ = globOf m₂)
    (hi : infoOf m₁ b = infoOf m₂ b) : m₁.meta? b = m₂.meta? b := by
  have hb : (m₁.blocks.map normLive)[b]? = (m₂.blocks.map normLive)[b]? := by
    rw [show m₁.blocks.map normLive = m₂.blocks.map normLive from congrArg Glob.blocks hg]
  simp only [Array.getElem?_map] at hb
  simp only [infoOf, Mem.meta?] at hi ⊢
  cases h₁ : m₁.blocks[b]? <;> cases h₂ : m₂.blocks[b]? <;> simp_all
  rename_i k₁ k₂
  rw [eq_normLive_live k₁, eq_normLive_live k₂, hb, hi]

theorem size_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    m₁.blocks.size = m₂.blocks.size := by
  have := congrArg (fun g => g.blocks.size) hg
  simpa [globOf] using this

theorem frames_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) : m₁.frames = m₂.frames :=
  congrArg Glob.frames hg

theorem filter_map_normLive (l : List BlockMeta) :
    ((l.map normLive).filter (·.live = .alive)).map (·.range) =
      (l.filter (·.live = .alive)).map (·.range) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases h : k.live = .alive
    · have h' : (normLive k).live = .alive := (normLive_live k).mpr h
      simp only [List.map_cons, List.filter_cons, h, h', decide_true, ite_true, ih]
      rfl
    · have h' : ¬ (normLive k).live = .alive := fun e => h ((normLive_live k).mp e)
      simp only [List.map_cons, List.filter_cons, h, h', decide_false, ite_false, ih,
        Bool.false_eq_true]

/-- Occupancy is global: the alive ranges, in block-id order, read off `glob`. -/
theorem occupied_glob (m : Mem) :
    m.occupied = (((globOf m).blocks.toList.filter (·.live = .alive))).map (·.range) := by
  simp only [Mem.occupied, globOf, Array.toList_map]
  exact (filter_map_normLive _).symm

/-- The bump pointer is global. -/
theorem floor_glob (m : Mem) :
    m.floor = match (globOf m).blocks.back? with
      | some k => k.addr.toNat + max k.size 1
      | none => 1 := by
  simp only [Mem.floor, globOf, Array.back?_map]
  cases m.blocks.back? <;> rfl

/-- Two memories with the same global part have the same alive ranges (`occupied_glob`), which the
reuse rule reads (`Mem.reused`). -/
theorem occupied_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    m₁.occupied = m₂.occupied := by
  simp only [occupied_glob, hg]

theorem rivals_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (l : Live) :
    m₁.rivals l = m₂.rivals l := by
  simp only [Mem.rivals, occupied_glob, hg]

theorem floor_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) : m₁.floor = m₂.floor := by
  rw [floor_glob, floor_glob, hg]

/-- What an integer load reads of a pointee block (`addr`, `unnamed`, `label`) is global. -/
theorem resolveByte_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    m₁.resolveByte = m₂.resolveByte := by
  have hu : ∀ b, m₁.unnamedAt b = m₂.unnamedAt b := fun b => by
    simp only [Mem.unnamedAt, map_meta?_glob _ _ (·.unnamed) (fun _ => rfl), hg]
  have hl : ∀ b, m₁.labelAt b = m₂.labelAt b := fun b => by
    simp only [Mem.labelAt, map_meta?_glob _ _ (·.label) (fun _ => rfl), hg]
  have ha : ∀ p : Ptr, m₁.addrOf p = m₂.addrOf p := fun p => by
    simp only [Mem.addrOf, map_meta?_glob _ _ (fun k => k.addr + p.off) (fun _ => rfl), hg]
  funext x
  cases x with
  | bits | unspec => rfl
  | frag p i => simp only [Mem.resolveByte_frag, hu, hl, ha]

theorem loadBytes_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    m₁.loadBytes = m₂.loadBytes := by
  funext t bs; simp only [Mem.loadBytes, resolveByte_eq_of_glob hg]

/-- A cell exists iff its block exists and the offset is below its size. -/
theorem cellOf_isSome {m : Mem} {l : BlockId × Nat} :
    (cellOf m l).isSome ↔ ∃ k, m.meta? l.1 = some k ∧ l.2 < k.size := by
  unfold cellOf
  cases m.meta? l.1 with
  | none => simp
  | some k => by_cases h : l.2 < k.size <;> simp [h]

/-- Inside a block, the cell determines the byte a load reads. -/
theorem byteAt_eq_of_cellOf {m₁ m₂ : Mem} {b : BlockId} {o : Nat} {k : BlockMeta}
    (h₁ : m₁.meta? b = some k) (h₂ : m₂.meta? b = some k) (ho : o < k.size)
    (hc : cellOf m₁ (b, o) = cellOf m₂ (b, o)) : m₁.byteAt b o = m₂.byteAt b o := by
  simp only [cellOf, h₁, h₂, ho, ite_true, Option.some.injEq] at hc
  simp only [Mem.byteAt, ExtTreeMap.getD_eq_getD_getElem?, hc]

/-- A cell outside every block of a `Wf` memory was never written. -/
theorem getElem?_eq_none_of_meta?_none {m : Mem} (hw : m.HWf) {l : BlockId × Nat}
    (h : m.meta? l.1 = none) : m.contents[l]? = none := by
  apply ExtTreeMap.getElem?_eq_none
  intro hm
  obtain ⟨k, hk, -⟩ := hw.contents l.1 l.2 hm
  rw [h] at hk; cases hk


theorem isSome_meta?_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (b : BlockId) :
    (m₁.meta? b).isSome = (m₂.meta? b).isSome := by
  have := congrArg (fun g : Glob => (g.blocks[b]?).isSome) hg
  simpa [globOf, Mem.meta?] using this

/-- `meta?_eq_of_glob` where only existing records are known to agree: a missing block is
missing on both sides. -/
theorem meta?_eq_of_glob' {m₁ m₂ : Mem} {b : BlockId} (hg : globOf m₁ = globOf m₂)
    (hi : (m₁.meta? b).isSome → infoOf m₁ b = infoOf m₂ b) : m₁.meta? b = m₂.meta? b := by
  have he := isSome_meta?_eq_of_glob hg b
  cases h₁ : m₁.meta? b with
  | some k => rw [← h₁]; exact meta?_eq_of_glob hg (hi (by simp [h₁]))
  | none =>
    cases h₂ : m₂.meta? b with
    | none => rfl
    | some k => rw [h₁, h₂] at he; cases he

theorem hasBlock_glob (m : Mem) (b : BlockId) : (globOf m).hasBlock b ↔ (m.meta? b).isSome := by
  simp [Glob.hasBlock, globOf, Mem.meta?]

/-- **The fixed fields are the global part's** (`Mem.fixedOf`: the record read `fixedOf`, and the
records a read-modify-write's update reads). -/
theorem fixedOf_glob (m : Mem) (b : BlockId) :
    m.fixedOf b = ((globOf m).blocks[b]?).map (·.fixed) := by
  simp only [Mem.fixedOf, globOf, Array.getElem?_map, Mem.meta?, Option.map_map]; rfl

theorem fixedOf_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) : m₁.fixedOf = m₂.fixedOf :=
  funext fun b => by rw [fixedOf_glob, fixedOf_glob, hg]

/-- The copy mark of block `b` (`Mem.copyAt`), read off the global part. -/
def Glob.copyAt (g : Glob) (b : BlockId) : Bool := ((g.blocks[b]?).map (·.copy)).getD false

@[simp] theorem copyAt_glob (m : Mem) (b : BlockId) : (globOf m).copyAt b = m.copyAt b := by
  simp only [Glob.copyAt, globOf, Array.getElem?_map, Mem.copyAt, Mem.meta?]
  cases m.blocks[b]? <;> rfl

/-- **The rely carries the copy mark**: it is a static field (`stat`), so `freeCopy`'s guard holds
wherever the global part has moved within `GRel` since the copy was made. -/
theorem Glob.copyAt_of_grel {g g' : Glob} (hg : MemInst.GRel g g') {b : BlockId}
    (hc : g.copyAt b = true) : g'.copyAt b = true := by
  unfold Glob.copyAt at hc ⊢
  cases hk : g.blocks[b]? with
  | none => rw [hk] at hc; cases hc
  | some k =>
    rw [hk] at hc
    obtain ⟨k', hk', hs, -⟩ := hg.static b k hk
    rw [hk']
    simpa [show k'.copy = k.copy from congrArg Fixed.copy hs] using hc

/-- `Glob.copyAt_of_grel` on memories. -/
theorem copyAt_of_grel {m m' : Mem} (hg : MemInst.GRel (globOf m) (globOf m')) {b : BlockId}
    (hc : m.copyAt b = true) : m'.copyAt b = true := by
  rw [← copyAt_glob] at hc ⊢; exact Glob.copyAt_of_grel hg hc

theorem copyAt_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) : m₁.copyAt = m₂.copyAt :=
  funext fun b => by rw [← copyAt_glob, ← copyAt_glob, hg]

theorem inBlock_glob (m : Mem) (l : BlockId × Nat) : (globOf m).inBlock l ↔ (cellOf m l).isSome := by
  rw [cellOf_isSome]
  simp only [Glob.inBlock, globOf, Array.getElem?_map, Mem.meta?]
  constructor
  · rintro ⟨k, hk, hl⟩
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨k₀, hk₀, hl⟩
  · rintro ⟨k, hk, hl⟩
    exact ⟨normLive k, by rw [hk]; rfl, hl⟩

/-! ## The class's observers are the instance's -/

/-- `MemModel.cell?` at the instance is `cellOf`, by `rfl`: the generic `Res.after_*` lemmas
(`FVM/Core/Memory/Sep.lean`) state the new owned part through it. -/
@[simp] theorem cell?_eq (m : Mem) (l : BlockId × Nat) : MemModel.cell? m l = cellOf m l := rfl

@[simp] theorem info?_eq (m : Mem) (b : BlockId) : MemModel.info? m b = infoOf m b := rfl

@[simp] theorem glob_eq (m : Mem) : MemModel.glob m = globOf m := rfl

end LLVM2Lean.IR.MemInst
