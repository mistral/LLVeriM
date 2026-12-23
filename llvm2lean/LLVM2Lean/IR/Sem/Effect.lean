import LLVM2Lean.IR.Sem.Resolve

/-!
# The effect check (docs: attributes and operand bundles, "Limits on the callee")

`checkEffect`, the check of every access of the module's code against the roots of its pointer and
the activations' limits, and `checkEnvAccess`, the environment's. The effect check makes the
unmarked `initializes` bytes a read reaches part of the read's mask, so the read sees them poison
and memory keeps them (`checkRead`; `poisonInits` writes nothing); it sits above the heap class
(`IR/Sem/HeapClass.lean`); the rest of the access policy is in `IR/Sem/State.lean`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

/-- **The effect check** of an access of `n` bytes (a write when `write`) through `p` (docs:
attributes and operand bundles, "Limits on the callee"): UB if a root of `p` forbids it
(`rootsForbid`: `inrange`, `captures`) or an active activation does (`Act.forbids`: `memory(...)`,
the location kind `argmem` when `p` is based on one of its parameters), then the parameters' shadows
(`Act.accessAll`: `readonly`/`readnone`, `initializes`, `noalias`); a write is recorded by the
activations that track writes (`Act.noteWrite`). The check writes nothing. The result is, for a
read, the offsets of the bytes of `p`'s block it reads as poison: those it reads before an
activation that restricts the read to its own writes wrote them (`memory(write)`, `argmem: write`,
`writeonly`: `unreadBytes`; LangRef `memory`, "Reading the location prior to writing it results in a
poison value"), which memory keeps ("Only writes to the location are observable outside the function
call"), then the unmarked `initializes` bytes (LangRef `initializes`: "If the byte is loaded, return
a poison value"), which memory keeps too. The reader sees both poison (`Mem.maskUnread`). It is `[]`
for a write. With `defer`, a read that only a right `none` forbids (`StG.noneRead`) is judged
without those rights (`StG.relaxNone`: its other UB stays) and passes; the caller answers UB
(`noneReadWhy`, LLVM's reading) after the step's own checks (`checkRead`, `poisonInits`). A poison or provenance-less pointer, or a block that does
not exist, is left to the access itself, which is UB. Every access of the module's code and of the
memory intrinsics is checked (`checkInstEffect`, `Intrinsic.exec`); the built-ins' accesses with
the same function (`Libc.cArea`; the C strings and `printf`'s conversions, `Libc.cStr`,
`Libc.exec`), and so are the caller's accesses at a call (a `byval` copy's read and a `writable`
argument's store-back, `abiCheck`, `storeBackRead`, `checkStoreBacks`); the environment's accesses by `checkEnvAccess`.
The other threads' live activations judge the access first (`checkForeign`: their `noalias`
parameters, docs: threads and GPU launches, "Activations across threads"), unless none limits this
thread's accesses (`StG.accessFree` asks the heap, `HeapReg.quiet`); at `Mem` that step is nothing
(`checkForeign_mem`). -/
def checkEffect (p : PPtr) (n : Nat) (write : Bool) (defer : Bool := false) :
    MG H (List Nat) := do
  let s ← get
  if s.accessFree then return []
  let .val q := p | return []
  checkForeign s q.blk q.off.toNat (s.rootSets q) n write
  match accessVerdict s q n write true with
  | .error why =>
    if defer && !write then
      match accessVerdict s.relaxNone q n false true with
      | .error why' => ub why'
      | .ok none => return []
      | .ok (some (_, acts, pz, ur)) =>
        modify (·.setActs (Act.keepRights s.acts acts))
        return if pz.isEmpty then ur else ur ++ pz
    else ub why
  | .ok none => return []
  | .ok (some (_, acts, pz, ur)) =>
    modify (·.setActs acts)
    return if pz.isEmpty then ur else ur ++ pz

/-- The unmarked `initializes` bytes a read of `n` bytes through `p` reads (LangRef `initializes`):
block `blk`, of `size` bytes, at the offsets `offs`. The read's mask holds them already; the read
sites pass them on to `poisonInits`, which writes nothing. -/
structure InitPz where
  blk : BlockId
  size : Nat
  offs : List Nat
  /-- The read is one only a right `none` forbids (`StG.noneRead`): `poisonInits` answers UB with
  this reason, after the read itself. -/
  noneRead : Option String := none
  deriving Inhabited

/-- **The unmarked `initializes` bytes a read of `n` bytes through `p` reads** in state `s`: the
offsets `checkEffect p n false` from `s` adds to its result for them (the shadows' part of
`accessVerdict`); `none` when there are none, when no activation restricts memory
(`StG.accessFree`), or when the check fails. Pure, so that a read site computes it from the state
its check starts from (`checkRead`). -/
def StG.unmarkedInits (s : StG H) (p : PPtr) (n : Nat) : Option InitPz :=
  if s.accessFree then none else
  match p with
  | .val q =>
    match accessVerdict s q n false true with
    | .ok (some (k, _, pz, _)) =>
      if pz.isEmpty then none else some { blk := q.blk, size := k.size, offs := pz }
    | _ => none
  | _ => none

/-- **What a read of `n` bytes through `p` leaves for after it** in state `s` (`checkRead`): its
unmarked `initializes` bytes (`StG.unmarkedInits`), and, for a read only a right `none` forbids
(`StG.noneRead`), that reason, with the bytes the read finds once those rights read as `read`
(`StG.relaxNone`). -/
def StG.readInits (s : StG H) (p : PPtr) (n : Nat) : Option InitPz :=
  match p with
  | .val q =>
    if s.accessFree then none else
    match s.noneRead q n with
    | none => s.unmarkedInits p n
    | some why =>
      match s.relaxNone.unmarkedInits p n with
      | some z => some { z with noneRead := some why }
      | none =>
        match HeapReg.recsOf s.mem q.blk with
        | some _ => some { blk := q.blk, size := 0, offs := [], noneRead := some why }
        | none => none
  | _ => s.unmarkedInits p n

/-- Some unmarked `initializes` byte is in `z` (`StG.readInits` may hold none, only a deferred
UB, `InitPz.noneRead`). -/
def InitPz.hasBytes : Option InitPz → Bool
  | some z => !z.offs.isEmpty
  | none => false

/-- **After a read, the unmarked `initializes` bytes it found** (`checkRead`): nothing is written;
and a read only a right `none` forbids (`InitPz.noneRead`) is UB here (`noneReadWhy`, LLVM's
reading, docs: readings of LangRef, "Reads under a memory(...) right none"), after the access's own
checks (null, bounds, liveness, alignment) and the step's other checks, which name their UB first.
LangRef: "If the byte is loaded, return a poison value" (`LangRef c46feed:1883`), which the read's
own mask gives (`Mem.maskUnread`); memory keeps the byte, so a later read through another pointer,
not based on the argument, reads what memory holds. A step of every read site, after its access:
nothing for no byte and for unmarked bytes, UB for a read only a right `none` forbids
(`InitPz.noneRead`). -/
def poisonInits : Option InitPz → MG H Unit
  | none => pure ()
  | some z =>
    match z.noneRead with
    | none => pure ()
    | some why => ub why

/-- `z` without the bytes `[q.off, q.off + n)` of `d = .val q`'s block: the unmarked
`initializes` bytes of a copy's source, less the bytes the copy to `d` wrote after the read
(`memmove`). -/
def InitPz.outside : Option InitPz → PPtr → Nat → Option InitPz
  | some z, .val q, n =>
    if q.blk == z.blk then
      let offs := z.offs.filter fun y => !(q.off.toNat ≤ y && y < q.off.toNat + n)
      if offs.isEmpty && z.noneRead.isNone then none else some { z with offs }
    else some z
  | z, _, _ => z

omit [Who] in
@[simp] theorem poisonInits_none : (poisonInits none : MG H Unit) = pure () := rfl

omit [Who] in
@[simp] theorem poisonInits_some {z : InitPz} (h : z.noneRead = none) :
    (poisonInits (some z) : MG H Unit) = pure () := by
  simp [poisonInits, h]

omit [Who] in
theorem poisonInits_noneRead {z : InitPz} {why : String} (h : z.noneRead = some why) :
    (poisonInits (some z) : MG H Unit) = ub why := by
  simp [poisonInits, h]

/-- **The effect check of a read** of `n` bytes through `p` (`checkEffect … false`, deferred): the
read's mask, and the unmarked `initializes` bytes it reads (`StG.readInits`, from the state the
check starts from), also in the mask; the read site passes them to `poisonInits`, which writes
nothing, and answers there UB for a read only a right `none` forbids (`StG.noneRead`,
`noneReadWhy`, LLVM's reading): after the access's own checks and the step's, which name their UB
first. -/
def checkRead (p : PPtr) (n : Nat) : MG H (List Nat × Option InitPz) := do
  let pz := (← get).readInits p n
  let ur ← checkEffect p n false true
  return (ur, pz)

/-- **The effect check of a write** of `n` bytes through `p` (`checkEffect … true`), with a read's
result: no byte masked, nothing to write after. -/
def checkWrite (p : PPtr) (n : Nat) : MG H (List Nat × Option InitPz) := do
  let _ ← checkEffect p n true
  return ([], none)

/-- **The effect check of an atomic write** of `n` bytes through `p`: UB on an unmarked
`initializes` byte (LangRef `initializes`: "If the byte is stored with a volatile or atomic write,
the behavior is undefined", `LangRef c46feed:1879-1882`; `StG.unmarkedInits`, the bytes a read
would find), then the write's check (`checkWrite`). An atomic `store`, the module's and the thread
library's (`syncAcc`), and a volatile one (`checkInstEffect`). -/
def checkAtomicWrite (p : PPtr) (n : Nat) : MG H (List Nat × Option InitPz) := do
  if ((← get).unmarkedInits p n).isSome then
    ub "initializes: an atomic or volatile write to a byte not yet initialized"
  checkWrite p n

/-- **A volatile access of `n` bytes through `p` stays in the module's memory** in state `s`: `p`
is poison (the access is UB, as a plain one), or it points with provenance into a block the heap
records as alive (`HeapReg.recsOf`), not hidden by a `tail` call unless LLVM reads the call as
not accessing it (below), with the `n` bytes within its size, and not the null block (whose record
holds no byte, so that an access of no byte would otherwise reach it). A volatile access elsewhere
(null, an address without provenance, a freed block, a stack block outside its lifetime, another
hidden block, out of bounds) skips the effect check (`checkInstEffect`, `volatileBulk`) and is
`unsupported` after its own decided UB (`Inst.exec`): LangRef lets a volatile operation use
"addresses which do not point to memory", null included, with the target's semantics
(`LangRef c46feed:4059-4063`), and a volatile access to a non-dereferenceable address "may have
defined behavior (according to the target)" (`:4878-4880`).

A block a `tail` call hides where LLVM reads the call as not accessing it (`BlockMeta.noModRef`:
the caller's IR `alloca` under a call with no `byval` argument) is in the module's memory, so a
volatile access to it gets a plain access's check and is UB as the plain one is (a load,
`Mem.tailAllocaMsg`; a store, as to any hidden block). The markers imply "that the callee does not
access any value derived from the caller's stack frame" (`LangRef c46feed:14193`), and LLVM 23.1.6
exploits it for a volatile access too: BasicAA answers `NoModRef` for such a call whatever the
callee's access (`lib/Analysis/BasicAliasAnalysis.cpp:943-947` at `llvmorg-23.1.6`), so DSE deletes
the caller's store a volatile load reads and the program exits 0, not 42
(`corpus/llvm-readings/c71-tail-volatile.ll`, `c71-tail-volatile.dse.ll`), and `-O2` folds the
caller's reload to its own store across a volatile store the callee makes
(`c99-volatile-hidden-store.ll`, entry `plain`). Any other hidden block (the caller's `alloca`
under a call with a `byval` argument, its own `byval` copy, a `va_start` area) is not: BasicAA's
rule leaves it out, no pass acts (`c99`'s `byval`) and llubi ignores `tail`, so the hide gives
no answer there (ledger row R28) and a volatile load or store there is `unsupported` with the cases
above. Pure, so that the access site reads it from its state. -/
def StG.volatileReaches (s : StG H) (p : PPtr) (n : Nat) : Bool :=
  match p with
  | .val q =>
    match HeapReg.recsOf s.mem q.blk with
    | some k => q.blk != 0 && k.live == .alive && (!k.hidden || k.noModRef) &&
        q.off.toNat + n ≤ k.size
    | none => false
  | .noprov _ .. => false
  | .poison => true

/-- **The effect check of a `cmpxchg`** of `n` bytes through `p`, before its comparison: its read
(`checkRead`). Its write is judged after the step's memory operation, and only when it succeeded
(`checkCasWrite`, `IR/Sem/Step.lean`): one that fails writes nothing and is an atomic load
(LangRef `cmpxchg`, `LangRef c46feed:12699-12702`, `:12711-12713`), so under `memory(read)` or
through a `readonly` parameter (`:1830-1831`, `:2334-2336`) it is defined, and the `noalias`
shadows record it as a read. Its mask holds the unmarked `initializes` bytes it reads, so the
`cmpxchg` reading one is `unsupported` in `Inst.exec`, after the access's decided UB (`Mem.deref`,
`checkR`; docs: readings of LangRef, "Failed cmpxchg and cmpxchg on poison"): one that succeeds is
an atomic write, UB there (LangRef `initializes`: "If the byte is stored with a volatile or atomic
write, the behavior is undefined", `LangRef c46feed:1881-1882`), but one that fails is an atomic
load (`:12712-12713`), which reads the byte as poison (`:1883`), and LangRef does not say whether
comparing poison with the expected value succeeds. A read only a right `none` forbids
(`StG.noneRead`) is UB here (`poisonInits`), before the comparison and so before `Inst.exec`'s
`unsupported`: that right forbids the write too, so the `cmpxchg` is UB whether it fails (a read
under `none`, as an atomic `load`'s) or succeeds. An `atomicrmw` always writes
(`checkAtomicRmw`). -/
def checkRmw (p : PPtr) (n : Nat) : MG H (List Nat × Option InitPz) := do
  let (ur, pz) ← checkRead p n
  poisonInits pz
  return (ur, none)

/-- **The effect check of an `atomicrmw`** of `n` bytes through `p`: its read (`checkRead`), UB on
an unmarked `initializes` byte, then its write (`checkEffect … true`). Every `atomicrmw` writes:
the location is "atomically read, modified, and written back" (LangRef `atomicrmw`,
`LangRef c46feed:12805-12807`), so it is an atomic write, UB on such a byte whatever it read
(`initializes`, `:1881-1882`), as an atomic `store` is (`checkAtomicWrite`). -/
def checkAtomicRmw (p : PPtr) (n : Nat) : MG H (List Nat × Option InitPz) := do
  let (ur, pz) ← checkRead p n
  if InitPz.hasBytes pz then
    ub "initializes: an atomic or volatile write to a byte not yet initialized"
  let _ ← checkEffect p n true
  return (ur, none)

/-- **Some live activation's `initializes` parameter on block `b`, with a byte of `[x, x + n)` in its
ranges not yet marked, that one root set of `cands` is based on and another is not**: an
environment write through `cands` marks that byte or not by the pointer it used (`ParamShadow.access`
marks only through pointers based on the parameter), which the semantics does not know, and the
bytes the activation does not mark are written poison at its return (`ParamShadow.finalize`). -/
def envMarkSplit (acts : List Act) (b : BlockId) (x n : Nat) (cands : List (List Root)) : Bool :=
  acts.any fun a => a.params.any fun pr =>
    pr.blk == b && !pr.inits.isEmpty &&
      cands.any (·.any (Root.isArg a.id pr.idx)) && cands.any (!·.any (Root.isArg a.id pr.idx)) &&
      (List.range n).any fun i => inInits pr.inits (x + i) && !ivMem (x + i) pr.marked

/-- The reason an environment access of block `b` is `unsupported` when only root sets of pointers the
environment may or may not hold decide it (`envApproxWhy?`, `checkEnvAccess`). -/
def envApproxMsg (b : BlockId) : String :=
  s!"an external call's access to block {b} breaks a rule, or changes what a live call records of \
    it, only through a pointer the environment may or may not hold (one it kept from an earlier \
    step or call, or produced from one of several)"

/-- **Why an environment access of the bytes `[x, x + n)` of block `b` is `unsupported`**, its
verdict through the root sets it surely may use (`cands`) being `r` in state `s`: the root sets it
may use, `full` (a superset: those of the pointers it may or may not hold, `envCands`), break a rule
the sure ones do not, or change what a live activation of the running thread records of the access
(its `noalias` and `initializes` shadows); or, for a write, the
sure ones mark an `initializes` byte through one pointer and not through another (`envMarkSplit`).
Such an access is `unsupported` once every rule the step breaks through the sure ones has been judged
UB (`checkEnvStep`): the approximation decides it, not LangRef. -/
def envApproxWhy? (s : StG H) (b : BlockId) (x : Nat) (cands full : List (List Root)) (n : Nat)
    (write : Bool) (r : Option (BlockMeta × List Act × List Nat)) : Option String :=
  let rec2 (r : Option (BlockMeta × List Act × List Nat)) := r.map fun (k, as, _) => (k, as)
  if !full.all cands.contains &&
      match accessCheck s b x full n write write with
      | .error _ => true
      | .ok r' => rec2 r' != rec2 r then
    some (envApproxMsg b)
  else if write && envMarkSplit s.acts b x n cands then
    some s!"initializes: an external call writes block {b} through a pointer that may or may not \
      be based on the parameter, so its bytes may or may not be marked initialized"
  else none

/-- **An environment access to block `b`** (judged after its step, `checkEnvStep`): `accessCheck` on
each run `(offset, count)` of its bytes, a write when `write`, through every root set `cands` of a
pointer to `b` the environment surely may use: those of the current call's pointer arguments into
`b` that its declaration and `memory(...)` let it access through, and those of the pointers it holds
that it surely holds (`envCandsExact`). Demonic: if one of them breaks a rule, some environment the
declaration allows breaks it, through that pointer, with the same effect on memory; and one that
holds both a pointer based on a `noalias` parameter and one not based on it may access a byte
through both (`naAccess`). The root sets it may use, `full` (`envCands`, a superset), judge the
access too: where they break a rule the sure ones do not, or change a live activation's shadows
otherwise, the access is noted `unsupported` for the end of the step (`envApproxWhy?`,
`StG.deferNote`; `checkEnvStep` raises it). Without a sure root set (a write through pointers it may
or may not hold only), the write itself rests on them: nothing it breaks is UB, the other threads'
activations included, and it is noted the same way.
An environment write through pointers all based on an `initializes` parameter marks its bytes
(`ParamShadow.access`, `mark`; LangRef: "If the byte is stored with a non-volatile, non-atomic
write, mark it as \"initialized\"", `LangRef c46feed:1879-1880`); through pointers some based and
some not, it is `unsupported` the same way (`envMarkSplit`). An environment read poisons nothing:
the environment's read values are not the module's. The other threads' live activations judge
each run first (`checkForeign`, as for `checkEffect`; an access only the exemption of allocas could
allow is `unsupported` at once, `now`), through the sure root sets for their UB and through `full`
for the rest: a rule broken only through `full` is noted as above, and their `noalias` shadows record
the access through every set of `full` (the heap's update is not compared, so a later access of
theirs is judged as if the environment used any of them); nothing at `Mem`. -/
def checkEnvAccess (b : BlockId) (runs : List (Nat × Nat)) (cands : List (List Root))
    (write : Bool) (full : List (List Root)) : MG H Unit := do
  for (o, n) in runs do
    let s ← get
    unless cands.isEmpty do checkForeign s b o cands n write (now := true)
    unless full.all cands.contains do
      match HeapReg.foreignAccess s.mem b o full n write with
      | .error _ => modify (·.deferNote (envApproxMsg b))
      | .ok none => pure ()
      | .ok (some h) => modify (·.setMem h)
    match accessCheck s b o cands n write write with
    | .error why => if cands.isEmpty then modify (·.deferNote (envApproxMsg b)) else ub why
    | .ok r =>
      if let some why := envApproxWhy? s b o cands full n write r then modify (·.deferNote why)
      match r with
      | none => pure ()
      | some (_, acts, _) => modify (·.setActs acts)

end LLVM2Lean.IR
