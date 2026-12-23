import FVM.Core.Effects.EnvFrame
import LLVM2Lean.IR.Syntax.StdLib
import LLVM2Lean.IR.Sem.Libc.Format
import LLVM2Lean.IR.Sem.Sys.Gate
import FVM.Libraries.OS.Linux.Table

/-!
# The built-ins' shared steps

(docs: library functions, "Attributes on built-in library functions"; library functions, "Built-in C
library functions")

What every family of built-in library functions shares: the call boundary, shared with the C++
runtime and environment frames (`checkArgs`, `MemEffects.covers`); the checks before a built-in
runs (`Libc.prelude`: arguments, attributes, `memory(...)`); and the steps several families run:
a defined integer argument (`natArg`), the allocation choice and the interpreter-only caps
(`allocOk`, `bulkGuard`), a C string read as the caller's access (`cStr`), output that may fail
(`writeOrFail`), and a checked free (`freeChecked`). The families' functions are in the sibling
files (`Stdlib`, `Stdio`, `String`, `StrRead`, `Math`, `Start`, `Ctype`, `Conv`), and `Libc.exec`
(`IR/Sem/Libc.lean`) dispatches to them.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

/-! ## The call boundary, shared with the C++ runtime and environment frames -/

/-- The attributes of parameter `i` (none for a variadic argument). -/
def paramAt (params : List ParamAttrs) (i : Nat) : ParamAttrs :=
  (params[i]?).getD {}

/-- Check a call's arguments against the parameter attributes `params`, each filtered by `f`
(`checkAttrs`, docs: attributes and operand bundles, "Value checks"), and keep the checked values: a
violated `nonnull`/`align`/`range` makes an argument poison, which later checks must see. A variadic
argument has no attribute (`paramAt`). The one argument check of the built-in, C++ runtime and
environment call paths. -/
def checkArgs (what : String) (f : ParamAttrs → ParamAttrs)
    (params : List ParamAttrs) (args : List Val) : MG H (List Val) :=
  args.zipIdx.mapM fun (v, i) => checkAttrs what (f (paramAt params i)) v

/-- Whether an access right covers the accesses `need` asks for (LangRef `memory`). -/
def Access.covers (a need : Access) : Bool :=
  match need with
  | .none => true
  | .read => a == .read || a == .readwrite
  | .write => a == .write || a == .readwrite
  | .readwrite => a == .readwrite

/-- Whether `memory(...)` covers every access of `need`, location kind by location kind (static:
it also judges a `memory(...)` that distinguishes location kinds, which the per-activation
`checkEffect` cannot). -/
def MemEffects.covers (e need : MemEffects) : Bool :=
  e.argmem.covers need.argmem && e.inaccessiblemem.covers need.inaccessiblemem &&
    e.errnomem.covers need.errnomem && e.other.covers need.other

/-- Whether `memory(...)` lets every write of `need` be made (`Access.writes`), location kind by
location kind: the writes a right `none` or `read` excludes. -/
def MemEffects.coversWrites (e need : MemEffects) : Bool :=
  let ok (own n : Access) : Bool := !n.writes || own.writes
  ok e.argmem need.argmem && ok e.inaccessiblemem need.inaccessiblemem &&
    ok e.errnomem need.errnomem && ok e.other need.other

/-- The location kind whose reads among the accesses `need` the rights `e` do not let be made
(`Access.covers`: a right `none` or `write`): argument memory, inaccessible memory, `errno`, then
other memory; `none` if every read is allowed. -/
def MemEffects.readExcluded? (e need : MemEffects) : Option String :=
  let barred (own n : Access) : Bool := n.covers .read && !own.covers .read
  if barred e.argmem need.argmem then some "argument memory"
  else if barred e.inaccessiblemem need.inaccessiblemem then some "inaccessible memory"
  else if barred e.errnomem need.errnomem then some "errno"
  else if barred e.other need.other then some "other memory"
  else none

/-- The location kind whose reads among the accesses `need` the rights `e` give `none`: argument
memory, inaccessible memory, `errno`, then other memory; `none` if there is none. LangRef gives such
a read no consequence (`LangRef c46feed:2341-2342`), but LLVM 23.1.6 reads a call under `none` as
reading nothing (EarlyCSE merges two such calls across a store, `EarlyCSE.cpp:131`): UB, a
recorded reading (docs: readings of LangRef, "Reads under a memory(...) right none"), checked with
the excluded writes (`prelude`). -/
def MemEffects.readNoneExcluded? (e need : MemEffects) : Option String :=
  let barred (own n : Access) : Bool := n.covers .read && own == .none
  if barred e.argmem need.argmem then some "argument memory"
  else if barred e.inaccessiblemem need.inaccessiblemem then some "inaccessible memory"
  else if barred e.errnomem need.errnomem then some "errno"
  else if barred e.other need.other then some "other memory"
  else none

/-- The location kind, among those that no block of the module holds, whose reads among the
accesses `need` a live activation of `acts` does not let be made (`Access.covers`):
`inaccessiblemem`, then `errnomem`; `none` if every activation allows every such read. Under a
right `write` the read returns poison (`LangRef c46feed:2339-2340`), which is no UB; under `none`
the access is UB, decided first (`kindExcluded?`). -/
def kindReadExcluded? (acts : List Act) (need : MemEffects) : Option String :=
  let barred (own n : Access) : Bool := n.covers .read && !own.covers .read
  if acts.any fun a => barred a.inaccmem need.inaccessiblemem then some "inaccessible memory"
  else if acts.any fun a => barred a.errnomem need.errnomem then some "errno"
  else none

omit [Who] in
/-- Under activations that leave those kinds unrestricted, no read of them is excluded. -/
theorem kindReadExcluded?_of_kindsFree {acts : List Act} (h : acts.all (·.kindsFree) = true)
    (need : MemEffects) : kindReadExcluded? acts need = none := by
  have hx : ∀ n : Access, (n.covers .read && !Access.readwrite.covers .read) = false := fun n => by
    cases n <;> rfl
  have hk : ∀ a ∈ acts, a.inaccmem = .readwrite ∧ a.errnomem = .readwrite := fun a ha => by
    have := List.all_eq_true.mp h a ha
    simpa only [Act.kindsFree, Bool.and_eq_true, beq_iff_eq] using this
  have hi : (acts.any fun a => need.inaccessiblemem.covers .read && !a.inaccmem.covers .read) =
      false := List.any_eq_false.mpr fun a ha => by simp [(hk a ha).1, hx]
  have he : (acts.any fun a => need.errnomem.covers .read && !a.errnomem.covers .read) = false :=
    List.any_eq_false.mpr fun a ha => by simp [(hk a ha).2, hx]
  simp [kindReadExcluded?, hi, he]

omit [Who] in
/-- Accesses that read no location kind that no block holds have no read to exclude. -/
theorem kindReadExcluded?_of_reads {need : MemEffects}
    (hi : need.inaccessiblemem.covers .read = false) (he : need.errnomem.covers .read = false)
    (acts : List Act) : kindReadExcluded? acts need = none := by
  simp [kindReadExcluded?, hi, he]

namespace Libc

/-! ## The built-ins as steps -/

/-- A defined integer argument (poison was ruled out for every built-in argument). -/
def natArg (w : Nat) (v : Val) : MG H Nat := do
  match ← v.asInt w with
  | .val x => return x.toNat
  | .poison => ub "poison argument to a library function"

/-- The internal choice of an allocation's success (docs: library functions, "Allocations that may
fail"): answer `1` fails, every other answer succeeds. Both outcomes stay reachable; the zero oracle
succeeds, and so does a seeded pseudo-random answer, but for one value in `2^64` (as `spuriousOf`,
`Atomic.lean`). -/
def allocSucceeds : MG H Bool := do return (← chooseInt) != 1

/-- Whether `size` more heap bytes fit under the interpreter-only cap `cfg.heapLimit` (always, in
the reference semantics), once `freed` bytes are given back (`realloc`'s old block). -/
def heapFits (cfg : SemCfg) (size : Nat) (freed : Nat := 0) : MG H Bool := do
  match cfg.heapLimit with
  | none => return true
  | some lim => return (← LHeap.access ‹Who› .liveHeap) + size ≤ lim + freed

/-- The interpreter-only cap `cfg.bulkLimit`: a step that touches more than it bytes eagerly is
`unsupported` (none in the reference semantics). -/
def bulkGuard (cfg : SemCfg) (what : String) (n : Nat) : MG H Unit := do
  if cfg.bulkLimit.any (· < n) then
    unsupported s!"{what} of {n} bytes: too large for the interpreter"

/-- The internal choice of an allocation's success, then the interpreter-only heap cap: over the
cap the allocation fails, which the choice could have decided anyway. -/
def allocOk (cfg : SemCfg) (size : Nat) (freed : Nat := 0) : MG H Bool := do
  let ok ← allocSucceeds
  return ok && (← heapFits cfg size freed)

/-- **A C string a built-in reads** through `p` (`strlen`, `puts`, `printf`'s format and `%s`), as
an access of the caller's: `readCStr` finds the bytes read
(`cStrBytes`), the effect check judges them as one read (`checkEffect`, as `cArea` does: the roots
of `p`, the activations' `memory(...)`, the parameters' shadows), then the string is read again,
the bytes the check found unwritten under `memory(write)`/`writeonly` and the unmarked
`initializes` bytes read as poison (`Mem.maskUnread`; UB on such a byte). Every byte of the mask is
one the second read reads, so a non-empty mask is UB there. A read of no byte (`%.0s`) needs only the
pointer's validity (`readCStr`). With `defer`, a read only a right `none` forbids passes
(`checkEffect`'s deferred form): LangRef gives it no consequence ("No reads or writes to the
location are observed outside the function", `LangRef c46feed:2341-2342`), LLVM 23.1.6 exploits it
(`noneReadWhy`), and the caller answers UB once the call's other checks have named theirs, with the
reason `cStrNone` reads from the state before the read (`printf`'s format, `__assert_fail`'s
strings). -/
def cStr (p : PPtr) (max : Option Nat := none) (defer : Bool := false) : MG H (List UInt8) := do
  let bs ← LHeap.access ‹Who› (.readCStr p max [])
  let n := cStrBytes bs.length max
  let ur ← if n ≠ 0 then checkEffect p n false defer else pure []
  LHeap.access ‹Who› (.readCStr p max ur)

/-- **The reason a built-in's read of `n` bytes through `p` is UB** (`noneReadWhy`), from the state `s`
before it: the read only a right `none` forbids (`StG.noneRead`), which the read itself let pass
(`checkEffect`'s deferred form); `none` for no byte read or another pointer. -/
def readNone (s : StG H) (p : PPtr) (n : Nat) : Option String :=
  match p with
  | .val q => if n = 0 then none else s.noneRead q n
  | _ => none

/-- `readNone` of a C string of `len` bytes before its NUL read through `p` with bound `max`
(`cStr` with `defer`, `cStrBytes`). -/
def cStrNone (s : StG H) (p : PPtr) (len : Nat) (max : Option Nat := none) : Option String :=
  readNone s p (cStrBytes len max)

/-- **Where the C library's output on a descriptor goes** (`outTarget`): an outside stream, the
trace's `Event.out` with the stream's number; an object without a stream (a file, a pipe), written
with no event; or nowhere, no descriptor being open there for writing. -/
inductive OutTo where
  /-- outside stream `x`: the trace's `Event.out x` -/
  | stream (x : Nat)
  /-- an object without a stream: written, no event -/
  | quiet
  /-- no descriptor open for writing: nothing written -/
  | closed
  deriving DecidableEq, Repr

/-- **Where output on descriptor `fd` goes in OS state `o`**: before the first system call the
start's (R8: descriptor `fd` on outside stream `fd`, `Sys.startOf`); then the descriptor table's,
the stream of the description descriptor `fd` holds, `closed` for a free descriptor or one open
for reading only (Linux's `EBADF`, `fs/read_write.c:735-736`). -/
def OutTo.ofState (o : FVM.OS.State PosixExt) (fd : Nat) : OutTo :=
  if !o.started then .stream fd else
  match o.slotAt fd with
  | .open d _ =>
    match o.descriptionAt d with
    | some e =>
      if e.mode == .read then .closed else
      match e.target with
      | .stream x => .stream x
      | _ => .quiet
    | none => .closed
  | _ => .closed

omit [LHeap H] [Who] in
/-- Before the first system call, output on descriptor `fd` goes to outside stream `fd`. -/
@[simp] theorem OutTo.ofState_unstarted {o : FVM.OS.State PosixExt} (h : o.started = false)
    (fd : Nat) : OutTo.ofState o fd = .stream fd := by
  simp [OutTo.ofState, h]

/-- **Where the C library's output on descriptor `fd` goes** (`OutTo.ofState`), read from the OS
state through the heap's OS request (`LHeap.osReq`) on the main thread (`Sys.mainOnly`). On
another thread the output goes to outside stream `fd` whatever the table says: the OS state is the
main thread's alone (`Sys.onMain`), and gating output there would make every thread's output
`unsupported` (a named assumption, `--assumptions`' `output-off-main-thread`). -/
def outTarget (fd : Nat) : MG H OutTo := do
  if Sys.mainOnly ‹Who› then return OutTo.ofState (← LHeap.osReq ‹Who› .get) fd
  else return .stream fd

/-- The bytes of `out` (Latin-1 characters) written to `to`: one `Event.out x` event with exactly
these bytes for an outside stream `x`, none otherwise. -/
def emitTo (to : OutTo) (out : List UInt8) : MG H Unit :=
  match to with
  | .stream x => SemM.emit (Event.out x out)
  | _ => pure ()

/-- Write `out` (bytes as Latin-1 characters) to `to`, standard output's stream by default: one
`Event.out` event with exactly these bytes (`emitTo`). Writing nothing emits no event, as nothing
is observable (LLVM deletes `printf("")`). -/
def write (out : Array Char) (to : OutTo := .stream 1) : MG H Unit := do
  unless out.isEmpty do emitTo to (out.toList.map (·.toNat.toUInt8))

/-- Write `out`, which may fail (C17 7.21.7.9p3, 7.21.7.8p3, 7.21.6.3p3: a write error is part of
the contract of `puts`, `putchar`, `printf`): one environment answer `k` decides. Even `k`
succeeds, writing all of `out`: `.ok (k / 2)`, the rest of the answer, for the result. Odd `k` is a
write error, when there is anything to write (nothing to write cannot fail: LLVM folds
`printf("")`): `(k / 2) mod (|out| + 1)` bytes are written, a prefix C leaves unspecified, and the
attempt is an `out` event even when that prefix is empty (the call reached the system: an I/O
interaction, which `mustprogress` counts); `.error ((k / 2) / (|out| + 1))`, the rest of the answer,
for the error value. The zero oracle succeeds, as llubi.

The bytes go where descriptor `fd` (standard output's by default) leads (`outTarget`): after a
`close(fd)` nowhere, so a write that succeeds writes nothing, as a buffered stream's does until
its flush fails, and one that fails writes nothing either (POSIX `write`'s `EBADF`). -/
def writeOrFail (out : Array Char) (fd : Nat := 1) : MG H (Except Nat Nat) := do
  let k ← chooseEnv
  let to ← outTarget fd
  if k % 2 = 0 || out.isEmpty then
    write out to
    return .ok (k / 2)
  let j := k / 2
  emitTo to ((out.toList.take (j % (out.size + 1))).map (·.toNat.toUInt8))
  return .error (j / (out.size + 1))

/-- What a write of `out` that may fail writes, given its environment answer `k` (`writeOrFail`'s
rule): all of `out` for an even `k`, its first `(k / 2) mod (|out| + 1)` bytes for an odd one. -/
def writtenPrefix (k : Nat) (out : List UInt8) : List UInt8 :=
  out.take (if k % 2 = 0 then out.length else k / 2 % (out.length + 1))

/-- Whether a pointer argument is null. -/
def isNullArg (p : PPtr) : Bool :=
  match p with
  | .val q => decide (q = Ptr.null)
  | .noprov x .. => decide (x = 0)
  | .poison => false

/-- **A deallocation's argument, null when it compares equal to null** (`free`, `delete`,
`realloc`; docs: library functions, "Heap blocks and allocator families"): a pointer into a block
whose address is 0 (a `getelementptr` without `inbounds` can move a heap pointer there) becomes
`Ptr.null`, so the call does nothing, or is `malloc` for `realloc`, as with null (C17 7.22.3.3p2,
7.22.3.5p3). The address is `icmp`'s: `PPtr.addrF` on the block's fixed fields `k`, which
`PPtr.fixedR` reads, as in `ptrIcmp`; a block's address is fixed when it is allocated
(`Fixed.addr`), so `icmp eq p, null` and the deallocation agree in every run. What settles it, per
callee (at `llvmorg-23.1.6`):
* `free`: C17 7.22.3.3p2, and LLVM relies on it: under `minsize`, InstCombine turns
  `if (p != null) free(p)` into `free(p)` (`tryToMoveFreeBeforeNullTest`,
  `InstructionCombining.cpp:4077`), which is sound only if every `p` equal to null frees nothing.
* `delete` (`_ZdlPv`, `_ZdaPv`): llubi, the rule's step 3 (docs: readings of LangRef, "How a reading
  is chosen"). No pass acts on an address-0 pointer that carries a block: InstCombine erases a
  deallocation only of a constant null (`InstructionCombining.cpp:4172-4173`), and DSE ends a block
  only at a freed pointer that must alias its start (`DeadStoreElimination.cpp:1569-1590`). llubi
  runs `delete` as `free` (`tools/llubi/lib/Library.cpp:356-359`), a no-op on a pointer whose
  address is null whatever its provenance (`:119-121`, `Value.cpp:58-60`):
  `corpus/llvm-readings/c66-delete-addr0.ll` exits 7 on its input, at `-O2` and after InstCombine
  and DSE.
* `realloc`: C17 7.22.3.5p3 (a null pointer makes it `malloc`); no LLVM code decides: llubi has no
  `realloc` (`Library.cpp:345-378`), and SimplifyLibCalls turns only a constant null into `malloc`
  (`optimizeRealloc`, `SimplifyLibCalls.cpp:1728-1732`;
  `corpus/llvm-readings/c67-realloc-addr0.ll`). -/
def deallocArg (k : Option Fixed) (p : PPtr) : PPtr :=
  match p with
  | .val _ => if p.addrF k = some 0 then .val Ptr.null else p
  | _ => p

omit [Who] in
/-- `deallocArg` gives null for a pointer with provenance at the address 0 (`icmp`'s `addrF`), and
leaves every other pointer as it is. -/
@[simp] theorem deallocArg_val (k : Option Fixed) (q : Ptr) :
    deallocArg k (.val q) = if (PPtr.val q).addrF k = some 0 then .val Ptr.null else .val q := rfl
omit [Who] in
@[simp] theorem deallocArg_noprov (k : Option Fixed) (a : BitVec 64) (r : Option Ptr) (s : Bool)
    (st : Option I2PStamp) : deallocArg k (.noprov a r s st) = .noprov a r s st := rfl
omit [Who] in
@[simp] theorem deallocArg_poison (k : Option Fixed) : deallocArg k .poison = .poison := rfl

/-- Whether a built-in's result is the null pointer (an allocation that failed). -/
def isNullVal : Val → Bool
  | .ptr p => isNullArg p
  | _ => false

/-- `ENOMEM`, "Not enough space" (POSIX `<errno.h>`), 12 on Linux **[recalled]**: the `errno` of a
failing allocation (POSIX.1-2024 `malloc()`: "[ENOMEM] Insufficient storage space is available"). -/
def enomem : Nat := 12

/-- **The current thread's `errno` object**, in state `s` (`Addrs.errno`): the initial thread's,
the link's global (`Start.errnoGlobal`); another thread's, its own block, which its first step
allocates (`initStep`, `IR/Concurrency/Thread.lean`); `none` in a module the link has not seen, in
one that may not reach `errno` (`Start.needsErrno`), and in a thread of a GPU launch, which runs
no C library (`Who.place`; `launchChild` leaves it none too). -/
def errnoHere? (s : StG H) : Option Ptr :=
  if ‹Who›.place.isNone then s.addrs.errno else none

/-- **No live `noalias` parameter sees a store into block `b`** in state `s`: no pointer has a
root yet (`StG.tagged`: no shadow exists), or no live activation has a `noalias` parameter whose
block is `b` (`ParamShadow.blk`). Where it fails, the library's store into the `errno` object
updates those parameters' shadows (`errnoStore`). -/
def errnoUnaliased (s : StG H) (b : BlockId) : Bool :=
  !s.tagged || s.acts.all fun a => a.params.all fun pr => !(pr.noalias && pr.blk == b)

/-- **The store of an error number into the current thread's `errno` object** (`errnoHere?`),
when there is one: `code`, or, for `none`, an environment answer `k` that gives `k mod 4095 + 1`,
a value in `[1, 4095]` (C17 7.5p3 and POSIX leave the error number to the library, Linux's are
below 4096 **[recalled]**). A write of the whole object, a global no step ends (`initGlobal`), so
that the step's shape stays reads, then writes (`IR/Concurrency/Bind/LogShape.lean`). Nothing
where there is no object.

The `noalias` parameters judge the store first, as any access to the block, through a pointer
based on no parameter: LangRef's `noalias` lets no pointer not based on the parameter access,
during the call, a location modified through it (C17 6.7.3.1p4 for `restrict`), and the library's
store is such an access. The other threads' calls judge it, live ones and ended ones unordered
with it (`checkForeign`: "This restriction also applies to accesses from other threads",
`LangRef c46feed:1523-1527`; nothing at `Mem`, `checkForeign_mem`), then the running thread's
activations (`Act.accessAll`). So
`f(&errno)` with `f(int *restrict p)` that writes `*p` and then calls a built-in that sets `errno`
is UB, and an access through `p` after such a call is too (`Tests/IR/Sem/Errno.lean`); so is the
store while another thread runs such an `f` on this thread's object
(`Tests/IR/Concurrency/ErrnoThreads.lean`). Nothing else of the activations judges the store:
`errnoSet` has judged the running thread's `errnomem` rights, and the store marks no byte written
(`Act.noteWrite`). -/
def errnoStore (code : Option Nat) : MG H Unit := do
  let s ← get
  if let some p := errnoHere? s then
    let v ← (match code with
      | some c => pure c
      | none => do return (← chooseEnv) % 4095 + 1 : MG H Nat)
    checkForeign s p.blk p.off.toNat [[]] 4 true
    if !errnoUnaliased s p.blk then
      match Act.accessAll p.blk [[]] p.off.toNat 4 true true s.acts with
      | .error why => ub why
      | .ok (acts, _) => modify (·.setActs acts)
    LHeap.access ‹Who› (.initGlobal p.blk (.int 32) (.int 32 (.val (BitVec.ofNat 32 v))))

/-- **`errno` set on a failure path that POSIX requires** (POSIX.1-2024: a failing `malloc`,
`calloc` or `realloc` "shall return a null pointer and set errno to indicate the error"; `fputc`,
`fputs` and `fprintf`, which `putchar`, `puts` and `printf` are, set the stream's error indicator
"and errno shall be set to indicate the error" on an output error): a write to the location kind
`errnomem` (`dc` the declaration, `e` its environment frame). UB where the call's own `memory(...)`
(the declaration's met with the call site's) or a live activation's excludes the write: under
`read`, "Writing to the location is immediate undefined behavior." (`LangRef
c46feed:2334-2335`); under `none` by inference from `read` (`Access.excludes`). Then the value is
stored into the current thread's `errno` object, when there is one (`errnoStore`; `code`, or an
environment answer for `none`), the call's last access, after its reads. On
a module without the object (one the link has not seen) only the check stays: no code can read the
value (`__errno_location` is `unsupported` there). A success path writes no `errno` (C17 7.5p3 and
POSIX XSH 2.3 let it, glibc does not on these paths): a named assumption, `--assumptions`'
`errno-on-failure-only`. `failed` says whether the call failed: one step whatever the outcome, so
the result stays outside it. -/
def errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool := true) (code : Option Nat := some enomem) :
    MG H Unit := do
  let s ← get
  if failed && (e.attrs.mem.errnomem.excludes .write || s.acts.any (·.errnomem.excludes .write))
  then
    ub s!"memory(...): @{dc.name} sets errno on failure (POSIX), which the call or a calling \
      function may not write"
  if failed then errnoStore code

/-- `EOF` on the fixed target (glibc). -/
def eof : Val := .int 32 (.val (BitVec.ofInt 32 (-1)))

/-! ## Attributes on built-ins

(docs: library functions, "Attributes on built-in library functions") -/

/-- A built-in's declared parameter attributes as boundary checks (`checkArgs`): the caller's
obligations (`noundef`, `nonnull`, `align`, `range`, `dereferenceable`) stay, attributes not
modelled are rejected (`ParamAttrs.unchecked`), and the guarantees about the callee are removed:
`captures` and `noalias` are met (a built-in keeps no pointer, except the result of
`memcpy`/`memmove`/`memset`, of the searches, `memchr` …, and of the string writers, `strcpy` …,
and the string `strtok` and `strtok_r` keep for their next call: `Fn.argEffect`), `readonly`/`writeonly`/`readnone` are checked
against the built-in's accesses (`prelude`), `nofree`/`nofreeobj` where it frees (`freeGuard`). -/
def builtinChecks (a : ParamAttrs) : ParamAttrs :=
  { a with captures := .all, noalias := false, readonly := false, writeonly := false,
           readnone := false, nofree := false, nofreeobj := false }

/-- What a built-in may do through one argument: read or write the bytes it points to, or return
it (which captures it); `strtol`'s and `strtod`'s store of the subject's end through `endptr`
captures their string argument the same way. -/
structure ArgEffect where
  reads : Bool := false
  writes : Bool := false
  returned : Bool := false
  /-- The built-in keeps the pointer after the call, outside its result: `strtok` in its saved
  pointer, `strtok_r` in its caller's `*saveptr`, for the next call to start from. -/
  kept : Bool := false

/-- What built-in `f` may do through its argument `i`. Freeing counts as a write. A variadic
`printf` argument has no declared attribute, so it needs no entry. -/
def Fn.argEffect : Fn → Nat → ArgEffect
  | .free, 0 | .delete, 0 | .deleteArr, 0 | .deleteSized, 0 | .deleteArrSized, 0 =>
    { writes := true }
  | .realloc, 0 => { reads := true, writes := true }
  | .memcpy, 0 | .memmove, 0 | .memset, 0 => { writes := true, returned := true }
  | .memcpy, 1 | .memmove, 1 | .puts, 0 | .printf, 0 | .strlen, 0 => { reads := true }
  | .assertFail, 0 | .assertFail, 1 | .assertFail, 3 => { reads := true }
  | .strRead op, i => { reads := op.readsArg i, returned := i == 0 && op.returnsArg }
  | .strWrite op, i =>
    { reads := op.readsArg i, writes := op.writesArg i, returned := i == 0 && op.returnsArg }
  | .env _, 0 => { reads := true }
  | .conv op, 0 => { reads := true, returned := op.hasEnd }
  | .conv op, 1 => { writes := op.hasEnd }
  | .chk op, i =>
    { reads := op.readsArg i, writes := op.writesArg i, returned := i == 0 && op.returnsArg }
  | .libState .strtok, 0 | .libState .strtokR, 0 | .libState .strtokRInternal, 0 =>
    { reads := true, writes := true, returned := true, kept := true }
  | .libState .strtok, 1 | .libState .strtokR, 1 | .libState .strtokRInternal, 1 =>
    { reads := true }
  | .libState .strtokR, 2 | .libState .strtokRInternal, 2 => { reads := true, writes := true }
  | .posix op, i =>
    match op.buffer? with
    | some (j, w, _) => if i == j then { reads := !w, writes := w } else {}
    | none => {}
  | _, _ => {}

/-- The guarantee among the parameter attributes `a` that the effect `e` breaks (LangRef
"Parameter Attributes"): `readonly`/`readnone` if it writes, `writeonly`/`readnone` if it reads,
anything but full capture if it keeps the argument after the call (`kept`) or returns its address
and provenance. -/
def ArgEffect.breaks (e : ArgEffect) (a : ParamAttrs) : Option String :=
  if (a.readonly || a.readnone) && e.writes then some "readonly or readnone"
  else if (a.writeonly || a.readnone) && e.reads then some "writeonly or readnone"
  else if a.captures != .all && e.kept then
    some "captures(…) without full capture, of a pointer it keeps after the call"
  else if a.captures != .all && e.returned then
    some "captures(…) without full capture"
  else none

/-- The location kinds built-in `f` may access, as a `memory(...)` (LangRef `memory`). Allocation
state and I/O are `inaccessiblemem`, as in LLVM's own attributes for `malloc` and for I/O;
`exit` runs the exit handlers, which may do anything. The start built-ins allocate, as `malloc` does,
and so do `strdup` and `strndup`, whose write into the new block is no access of the caller's. `errno` is written only on the failure paths
POSIX requires, judged where they run (`errnoSet`): a static `errnomem: write` here would make
every call UB under a `memory(...)` without it, a failing one or not. `sqrt` writes it only on the
arguments where it is `unsupported` (`execMath`), so the `<math.h>` built-ins access nothing. The
ctype built-ins access nothing either: `__ctype_*_loc` returns an address, and the out-of-line
functions compute from their argument (`execCtype`). The conversions read their string; `strtol`'s
and `strtod`'s families write `*endptr` only when `endptr` is not null, judged where they write
(`convEnd`, `cArea`'s effect check), as `errno` is: a static `argmem: write` would make
`strtol(s, NULL, 10)` UB under `memory(argmem: read)`. Nor does `__errno_location` (`execErrno`):
glibc and musl declare it `const`, which Clang writes `memory(none)`. The environment's searches
(`getenv` …) read `environ`, its array and its strings, which no argument points to: `other`
memory, as LLVM's `memory(read)` for `getenv`. A fortified name (`__memcpy_chk` …) accesses what
its base function does; `__memccpy_chk`'s abort accesses nothing (`execChk`). `strtok` and
`strtok_r` read and write their string through their argument, or, on a call with a null string,
through the pointer saved by the previous one, which no argument is: `other` memory; `strtok`'s
saved pointer is the library's own state, `inaccessiblemem` (`IR/Sem/Libc/LibState.lean`). The
kinds are judged statically, so a `memory(...)` that excludes `other` memory makes every call UB,
the first of a sequence too. The row is an upper bound on the accesses made, and `memory(...)` is
judged on those (LangRef: "writing to the location" is the UB): a call of a length-bounded
built-in with length `0` accesses no argument memory (`Fn.effectsOn`). `strerror` reads and
writes no memory of the program: its message's block and its last result are the library's own,
`inaccessiblemem`. `syscall()` reads and writes the OS state, `inaccessiblemem`, and the caller's
bytes at its address words, which no pointer argument carries: `other` memory, as an access through
`inttoptr`. Which bytes depends on the number, so the kinds are those of the calls that copy
(`Sys.execSyscall`); the copies judge the bytes they move against the live activations
(`Sys.rawCopyIn`, `Sys.rawCopyOut`). -/
def Fn.effects : Fn → MemEffects
  | .malloc | .calloc | .new | .newArr | .abort | .terminate =>
    { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .assertFail =>
    { argmem := .read, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .realloc | .free | .delete | .deleteArr | .deleteSized | .deleteArrSized =>
    { argmem := .readwrite, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .puts | .putchar | .printf =>
    { argmem := .read, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .memcpy | .memmove =>
    { argmem := .readwrite, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .memset => { argmem := .write, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .strlen | .strRead _ | .conv _ =>
    { argmem := .read, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .strWrite .strdup | .strWrite .strndup =>
    { argmem := .read, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .strWrite .bzero =>
    { argmem := .write, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .strWrite _ =>
    { argmem := .readwrite, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .math .. | .ctype _ =>
    { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .start _ =>
    { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .errnoLocation =>
    { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .env _ => { argmem := .read, inaccessiblemem := .none, errnomem := .none, other := .read }
  | .chk .memset =>
    { argmem := .write, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .chk .strlen =>
    { argmem := .read, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .chk _ =>
    { argmem := .readwrite, inaccessiblemem := .none, errnomem := .none, other := .none }
  | .libState .strtok =>
    { argmem := .readwrite, inaccessiblemem := .readwrite, errnomem := .none, other := .readwrite }
  | .libState .strerror =>
    { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .libState _ =>
    { argmem := .readwrite, inaccessiblemem := .none, errnomem := .none, other := .readwrite }
  | .exit => {}
  | .posix op =>
    { argmem := (match op.buffer? with
        | some (_, true, _) => .write
        | some (_, false, _) => .read
        | none => .none),
      inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .syscall =>
    { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .readwrite }

/-- The index of the length argument of the length-bounded built-ins, the ones whose accesses to
argument memory span that many bytes from their pointers: `memcpy`, `memmove`, `memset`, `bzero` and
the fortified forms of the first three. -/
def Fn.lenArg? : Fn → Option Nat
  | .memcpy | .memmove | .memset | .chk .memcpy | .chk .memmove | .chk .memset => some 2
  | .strWrite .bzero => some 1
  | _ => none

/-- **The location kinds a call of built-in `f` on `args` accesses**: `Fn.effects`, the upper bound,
except that a length-bounded built-in (`Fn.lenArg?`) with length `0` accesses no argument memory.
LangRef makes the UB of a `memory(...)` that excludes an access come from the access made ("Writing
to the location", `LangRef c46feed:2286-2288`), and a zero-length copy or fill writes and reads no
byte; the intrinsics are judged so, per access (`Mem.memcpy`), and LLVM's `optimizeMemCpy` turns
the call into one. A length that is not a defined integer leaves the row (`prelude` rules poison
out first). -/
def Fn.effectsOn (f : Fn) (args : List Val) : MemEffects :=
  match f.lenArg?.bind (args[·]?) with
  | some (.int 64 (.val n)) =>
    if n.toNat = 0 then { f.effects with argmem := .none } else f.effects
  | _ => f.effects

/-- What a call of built-in `f` on `args` does through its argument `i`: at a defined 64-bit length
`0` of a length-bounded built-in (`Fn.lenArg?`) it reads and writes no byte, so a `readonly`,
`writeonly` or `readnone` pointer is not broken; the pointer is still returned or kept. -/
def Fn.argEffectOn (f : Fn) (args : List Val) (i : Nat) : ArgEffect :=
  match f.lenArg?.bind (args[·]?) with
  | some (.int 64 (.val n)) =>
    if n.toNat = 0 then { f.argEffect i with reads := false, writes := false } else f.argEffect i
  | _ => f.argEffect i

omit [Who] in
/-- A call breaks no parameter guarantee that the row's effect does not break (`argEffectOn` only
removes reads and writes). -/
theorem Fn.breaks_argEffectOn {f : Fn} {a : ParamAttrs} {i : Nat} (args : List Val)
    (h : ((f.argEffect i).breaks a).isNone = true) :
    ((f.argEffectOn args i).breaks a).isNone = true := by
  unfold Fn.argEffectOn
  split
  · split
    · generalize f.argEffect i = e at h ⊢
      revert h
      simp only [ArgEffect.breaks]
      split <;> split <;> simp_all
    · exact h
  · exact h

omit [Who] in
/-- A `memory(...)` that covers every access of a built-in covers those of a call of it
(`Fn.effectsOn` only removes argument memory). -/
theorem Fn.covers_effectsOn {e : MemEffects} {f : Fn} (args : List Val)
    (h : e.covers f.effects = true) : e.covers (f.effectsOn args) = true := by
  unfold Fn.effectsOn
  split
  · split
    · simp only [MemEffects.covers, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨rfl, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · exact h
  · exact h

/-- The built-ins that never return: they end the program. -/
def Fn.endsRun : Fn → Bool
  | .exit | .abort | .terminate | .assertFail | .posix .exit => true
  | _ => false

/-- **The built-ins that may synchronise with another thread**: the allocation functions (C17
7.22.3p2: the calls that allocate or deallocate a region of memory "shall occur in a single total
order, and each such deallocation call shall synchronize with the next allocation (if any) in this
order"; `strdup` and `strndup` allocate, and `strerror` allocates its message's block and frees
the previous one), the output functions (POSIX
XSH 2.5: a function that references a `FILE` behaves as if it used `flockfile` and
`funlockfile`), `exit` (it flushes the open streams, C17 7.22.4.4p4) and `__assert_fail` (it writes
on standard error), and `syscall()`, whose number may name a call on a descriptor, as the POSIX
entries `read`, `write`, `close`, `lseek` and `fstat` are (the table's lock on a description). The
string, memory and `<math.h>` built-ins, the environment's searches
(`getenv` …: glibc's and musl's take no lock, and POSIX lets `getenv` be unsafe with a concurrent
`setenv`), the library-state functions (`strtok` races with itself, ledger row L17), `abort` and `std::terminate` touch neither the allocator nor a stream. -/
def Fn.maySync : Fn → Bool
  | .malloc | .calloc | .realloc | .free | .new | .newArr | .delete | .deleteArr | .deleteSized
  | .deleteArrSized | .puts | .putchar | .printf | .exit | .assertFail => true
  | .strWrite op => op.allocates
  | .libState .strerror => true
  | .posix .read | .posix .write | .posix .close | .posix .lseek | .posix .fstat | .syscall => true
  | _ => false

/- `Decl.isEnvFrame` and `Module.mayRunThreads` are in `IR/Sem/Step.lean`, whose `nosync` check
(`nosyncLate`) reads them. -/

/-- The `unsupported` answer of a call of built-in `name` that reads the location kind `k`, which
a live activation lets be written but not read (`kindReadExcluded?`, `pending`). -/
def kindReadWhy (name k : String) : String :=
  s!"memory(...): @{name} reads {k}, which a calling function may write but not read (poison in \
    LangRef under write)"

/-- **The `unsupported` answers of a call of the built-in `f`** (declaration `dc`, environment
frame `e`, the caller's live activations `acts`, module `m`): the first of them, or `none`.
`envStep` reads them when the call starts and raises them after the UB the call decides: after
the result's checks (`builtinResult`) when the built-in returns, before exit processing for
`exit`, before the trap for `abort`, `std::terminate` and `__assert_fail` (after its strings'
checks).
* A read the built-in makes (`Fn.effectsOn`) that the call's own `memory(...)` (the declaration's
  met with the call site's) does not let it make, under a right `write`
  (`MemEffects.readExcluded?`): the read returns poison (`:2339-2340`), after which what the
  library does is no standard's. A write such a right excludes is UB, and comes first
  (`prelude`), and so is a read under `none` (`MemEffects.readNoneExcluded?`: LangRef gives it no
  consequence, `LangRef c46feed:2341-2342`, but LLVM's reading does, docs: readings of LangRef,
  "Reads under a memory(...) right none").
* A read the built-in makes of a kind no block holds that a live activation's right does not let
  it make (`kindReadExcluded?`), under `write`: the read returns poison, as above, and what the
  library then does is no standard's (the thread library's `stateReadBarred` is the same answer).
  An activation's right `none` or `read` excludes an access the built-in makes, a write under
  `read`, any access under `none`: UB, first (`prelude`, `kindExcluded?`).
* A built-in that may synchronise (`Fn.maySync`), called under a `nosync` activation (the call's
  own attribute or a live activation's), in a module that may run another thread
  (`Module.mayRunThreads`): a `nosync` function that synchronises "with another thread" is UB
  (`LangRef c46feed:2561-2562`), and whether the built-in does depends on what that thread did
  with the allocator or the stream, which the semantics does not see. -/
def pending (f : Fn) (e : EnvFrame) (dc : Decl) (acts : List Act) (m : Module) : Option String :=
  if let some k := e.attrs.mem.readExcluded? (f.effectsOn e.args) then
    some s!"memory(...): @{dc.name} reads {k}, which the call's memory(...) lets it write but not \
      read (poison in LangRef under write)"
  else if let some k := kindReadExcluded? acts f.effects then some (kindReadWhy dc.name k)
  else if f.maySync && (e.attrs.nosync || acts.any (·.nosync)) && m.mayRunThreads then
    some s!"@{dc.name} called under nosync in a module that may run another thread: whether it \
      synchronises with that thread (its allocator or stream) is not modelled"
  else none

/-- **The `unsupported` answers of a call of the C++ runtime function `f`** (`Eh.Fn`; declaration
`dc`, environment frame `e`, the caller's live activations `acts`, module `m`), judged as a
built-in's (`pending`) against the runtime's effects (`Eh.Fn.effects`, the named target fact
`cxx-runtime-effects`): a read the call's own `memory(...)` does not let it make, under `write`; a
read of a kind no block holds that a live activation lets be written but not read; and a
runtime function that may synchronise (`Eh.Fn.maySync`: the allocator, the exit-handler list, the
unwinder) called under a `nosync` activation in a module that may run another thread (LangRef: a
`nosync` function that synchronises "with another thread" is UB, `LangRef c46feed:2561-2562`, and
whether it does depends on what that thread did). `envStep` reads them when the call starts and
raises them after the UB the call decides: after the result's checks, or, when it unwinds, after
`nounwind`'s. The writes these rights exclude, and a read under the call's own right `none`
(LLVM's reading), are UB, first (`envStep`). -/
def runtimePending (f : Eh.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act) (m : Module) :
    Option String :=
  if let some k := e.attrs.mem.readExcluded? f.effects then
    some s!"memory(...): @{dc.name} reads {k}, which the call's memory(...) lets it write but not \
      read (poison in LangRef under write)"
  else if let some k := kindReadExcluded? acts f.effects then some (kindReadWhy dc.name k)
  else if f.maySync && (e.attrs.nosync || acts.any (·.nosync)) && m.mayRunThreads then
    some s!"@{dc.name} called under nosync in a module that may run another thread: whether the \
      C++ runtime synchronises with that thread (its allocator, its exit handlers, its unwinder) is \
      not modelled"
  else none

/-- The checks of a call of built-in `f` (declaration `dc`, environment frame `e`) before it
runs; the checked arguments (docs: library functions, "Attributes on built-in library functions").
The arguments (`checkArgs` with `builtinChecks`; a poison argument is UB); the effective
`memory(...)` must allow the built-in's writes (`Fn.effectsOn`, `MemEffects.coversWrites`: a write
under `read` is UB, `LangRef c46feed:2334-2335`, and under `none` by inference from `read`; a read
under `none` is UB, LLVM's reading, `MemEffects.readNoneExcluded?`; a read under `write` is
`unsupported` after the call's decided UB, `pending`), and so must every live activation's, on the
location kinds that no block of the module holds (`kindExcluded?`: allocation state and I/O are
`inaccessiblemem`), since an activation's `memory(...)` covers the calls it makes (docs: library
functions, "Attributes on built-in library functions"); its accesses to blocks are judged one by one
(`checkEffect` in `cArea`). `willreturn` excludes a built-in that ends the program; the parameter
guarantees must hold of what it does through each argument (`Fn.argEffectOn`). `e.attrs` are the
effective function attributes: the declaration's, merged with the call site's (`init`). `nofree` is
checked where a block is freed (`freeGuard`), `noreturn` and the return attributes on the result
(`envStep`). A `<math.h>` built-in called from a function whose floating-point environment may not
be the default one (`FnAttrs.fpEnvNonDefault`) is `unsupported`. A `nosync` function that
synchronises "with another thread" is UB (`LangRef c46feed:2561-2562`), and a built-in that may
synchronise (`Fn.maySync`: the allocator, the streams) may do so with a thread an earlier call
started: under a `nosync` activation, in a module that may run another thread, the call is
`unsupported` after its decided UB (`pending`). Their declarations lack `nosync`, so an inferred
`nosync` never covers a call to one. -/
def prelude (f : Fn) (e : EnvFrame) (dc : Decl) : MG H (List Val) := do
  let args ← checkArgs "library call argument" builtinChecks dc.paramAttrs e.args
  if Val.hasPoisonList args then ub "poison argument to a library function"
  -- The writes its `memory(...)` excludes, and the reads under its right `none` (LLVM's reading).
  unless e.attrs.mem.coversWrites (f.effectsOn args) &&
      (e.attrs.mem.readNoneExcluded? (f.effectsOn args)).isNone do
    ub s!"@{dc.name}: its memory(...) excludes what the library function accesses"
  -- A term, not a `do` branch: what follows stays out of its alternatives.
  let s ← get
  let _ ← (match kindExcluded? s.acts f.effects with
    | some k => ub s!"memory(...): @{dc.name} accesses {k}, which the calling function may not"
    | none => pure () : MG H Unit)
  if e.attrs.willreturn && f.endsRun then ub s!"@{dc.name}: willreturn, but it ends the program"
  for (a, i) in dc.paramAttrs.zipIdx do
    if let some what := (f.argEffectOn args i).breaks a then
      ub s!"@{dc.name}: argument {i} is {what}, which the library function breaks"
  -- A `<math.h>` built-in computes in the default floating-point environment: called from a
  -- function that is `strictfp` or whose denormal mode is not IEEE, directly or through a pointer,
  -- it does not run (`FnAttrs.fpEnvNonDefault`).
  if e.attrs.fpEnvNonDefault && (f matches .math ..) then
    unsupported s!"@{dc.name} called from a function whose floating-point environment may not be \
      the default one (strictfp, or a denormal mode other than IEEE)"
  return args

/-- Whether C++ leaves open whether a deallocation of family `fam` may free a live heap block of
another family `b`, so that the answer is `unsupported`: `free` or `realloc` of a block an
`operator new` form made (whether the default `operator new` calls `malloc` and returns its
pointer is unspecified, C++ [new.delete.single]; C17 7.22.3.3p2 asks for a pointer `malloc`,
`calloc`, `realloc` or `aligned_alloc` returned); a deallocation of an exception object (the
Itanium C++ ABI's `__cxa_allocate_exception` says nothing of how it allocates); `operator delete`
of an `operator new[]` block (the default `operator new[](n)` returns `operator new(n)`,
[new.delete.array], which meets `operator delete`'s precondition on one reading of "allocated by
an earlier call" and not on the other), and the same for the aligned forms. Never a block of the C
library's own families (`lib`, a thread's `errno` object; `libRO`, a `strerror` message): no
allocation function returned it, so
every deallocation of it breaks its precondition (C17 7.22.3.3p2, C++ [new.delete.single]). -/
def Fam.cxxOpen : Fam → Fam → Bool
  | _, .lib | _, .libRO => false
  | .malloc, _ | _, .exc | .exc, _ | .new, .newArr | .newAligned, .newArrAligned => true
  | _, _ => false

/-- The rule of the C++ standard (a named target fact of the C++ runtime, `cxx-deallocation`) that
a deallocation of family `fam` (with the size `size` a sized form passes) breaks on the start of
block `k` with liveness `l`: UB by the deallocation functions' preconditions (C++
[new.delete.single], [new.delete.array]: a block "allocated by an earlier call to a (possibly
replaced) `operator new`" of the matching form, with or without an alignment parameter as the
allocation had, and the size the allocation asked for; `malloc` and its kin do not call
`operator new`, [c.malloc]). The pairs C++ leaves open are not here (`Fam.cxxOpen`,
`cxxUnsettled`). -/
def cxxMismatch (dc : Decl) (fam : Fam) (size : Option Nat) (k : Fixed) (l : Mem.Liveness) :
    Option String :=
  if l.live ≠ .alive then none
  else match k.kind with
    | .heap b =>
      if b = fam then match size with
        | some n => if k.size ≠ n then
            some s!"@{dc.name} of a {k.size}-byte block with size {n}: the size is not the one \
              the allocation asked for (C++ [new.delete.single], [new.delete.array])"
          else none
        | none => none
      else if Fam.cxxOpen fam b then none
      else some s!"@{dc.name} of a block another allocation family made (C++ [new.delete.single], \
        [new.delete.array], [c.malloc])"
    | _ => none

/-- A deallocation of family `fam` of the start of a live heap block `k` another family made, where
C++ does not decide whether it may free it (`Fam.cxxOpen`): the reason to answer `unsupported`. -/
def cxxUnsettled (dc : Decl) (fam : Fam) (k : Fixed) (l : Mem.Liveness) : Option String :=
  if l.live ≠ .alive then none
  else match k.kind with
    | .heap b => if b ≠ fam ∧ Fam.cxxOpen fam b then
        some s!"@{dc.name} of a block another allocation family made, which C++ leaves open \
          (whether operator new uses malloc, the default operator new[], an exception object)"
      else none
    | _ => none

/-- Check that the built-in of declaration `dc` may free the block `p` points to (nothing to check
for null, poison or a pointer without provenance, which `Mem.free` handles): `nofree` or
`nofreeobj` on the parameter `pa` makes it UB (LangRef "Parameter Attributes"); then the live
activations judge it (`checkFree`): a parameter's rule is UB. The result is the reason to answer
UB once the free request has run its own checks, when only an active `nofree` function
for which the block existed forbids the free (the declaration's and call site's `nofree` is one,
pushed while the built-in runs, `envStep`; `StG.fnNofreeOnly`, `fnNofreeWhy`), with the
deallocator's family `fam` known; `none` otherwise. That verdict is UB (`fnNofreeWhy`, LLVM's
reading of a function's `nofree`, docs: readings of LangRef, "Frees only a function's nofree
forbids"), raised by the caller after the free request; where C++ leaves the pairing open, that
`unsupported` comes first (a check-order residue, docs: semantics, "Refusals come after decided
UB").

Then, given the family `fam` the deallocator frees (and the size a sized `operator delete` or
`delete[]` passes), C++'s rules (the named target fact `cxx-deallocation`), checked only on the
start of a live block, so that the cases `Mem.free` decides (no block, an interior pointer, a block
already freed) stay first: UB where C++ decides (`cxxMismatch`: `operator delete` of `malloc`'s
memory, `delete[]` of `new`'s, another size than the allocation asked for), `unsupported` where it
leaves the pairing open (`cxxUnsettled`: `free` or `realloc` of `operator new`'s memory, `delete`
of `new[]`'s, an exception object), `noreturn` (the call's effective attribute) making the return
UB before that `unsupported`. `frees` says whether the call frees (`realloc` off its success path
does not: only the family check runs). -/
def freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam := none)
    (size : Option Nat := none) (frees : Bool := true) (noreturn : Bool := false) :
    MG H (Option String) := do
  match p with
  | .val q =>
    if q ≠ Ptr.null then
      if frees && (pa.nofree || pa.nofreeobj) then
        ub s!"@{dc.name}: frees its argument, but it is nofree"
      let s ← get
      if frees then checkFree q.blk (some q) fam
      if let some fam := fam then
        if q.off = 0 then
          if let some k ← LHeap.access ‹Who› (.fixedOf q.blk) then
            let l ← LHeap.access ‹Who› (.liveOf q.blk)
            -- C++'s UB first; where C++ leaves the free open, `noreturn` decides first.
            if let some why := cxxMismatch dc fam size k l then ub why
            if let some why := cxxUnsettled dc fam k l then
              if noreturn then ub s!"@{dc.name} returned, but is noreturn"
              unsupported why
      return (if frees && fam.isSome && s.fnNofreeOnly q.blk (some q) then some fnNofreeWhy
        else none)
    else return none
  | _ => return none

/-- Free `p` with the deallocator of family `fam` (`Mem.free`), after `freeGuard`; then, the free's
own UB decided, the callback cut for a free a live external call's `nofree` forbids
(`StG.extFreeCut?`), then UB for a free that only a function's `nofree` forbids (`fnNofreeWhy`). -/
def freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (noreturn : Bool := false) : MG H Unit := do
  -- A pointer without provenance resolved to its contributor's block (docs: pointers, "Resolving a
  -- pointer made from an integer").
  let p ← p.resolveP 0
  -- A pointer equal to null frees nothing (`deallocArg`).
  let p := deallocArg (← p.fixedR) p
  let why ← freeGuard dc (paramAt dc.paramAttrs 0) p (some fam) none true noreturn
  LHeap.access ‹Who› (.free fam p)
  -- The callback cut (`StG.extFreeCut?`), after the free's own checks. A term, not a `do` branch.
  let _ ← (match p with
    | .val q => if q ≠ Ptr.null then (do
        if let some c := (← get).extFreeCut? q.blk then throw (.cut c)) else pure ()
    | _ => pure () : MG H Unit)
  let _ ← (match why with | some w => ub w | none => pure () : MG H Unit)

/-- **A C++ deallocation** (`operator delete`, `operator delete[]`, their sized forms; `fam` the
family it frees, `size` the size a sized form passes) of `p`: `freeGuard`'s checks, LangRef's
`nofree` first, then C++'s pairing and size (`cxxMismatch`, `cxxUnsettled`), then the free
(`Mem.free`), whose own UB (no block, an interior pointer, a block already freed, a non-heap block)
is the deallocation functions' precondition (C++ [new.delete.single], [new.delete.array]: the named
target fact `cxx-deallocation`); then, as for `freeChecked`, the callback cut, then UB for a free
that only a function's `nofree` forbids. -/
def deleteChecked (dc : Decl) (fam : Fam) (p : PPtr) (size : Option Nat := none)
    (noreturn : Bool := false) : MG H Unit := do
  let p ← p.resolveP 0
  -- A pointer equal to null frees nothing (`deallocArg`).
  let p := deallocArg (← p.fixedR) p
  let why ← freeGuard dc (paramAt dc.paramAttrs 0) p (some fam) size true noreturn
  LHeap.access ‹Who› (.free fam p)
  -- The callback cut (`StG.extFreeCut?`), after the free's own checks. A term, not a `do` branch.
  let _ ← (match p with
    | .val q => if q ≠ Ptr.null then (do
        if let some c := (← get).extFreeCut? q.blk then throw (.cut c)) else pure ()
    | _ => pure () : MG H Unit)
  let _ ← (match why with | some w => ub w | none => pure () : MG H Unit)

/-- How a built-in ends: it returns a value; `exit(c)` begins exit processing (C17
7.22.4.4p2-5), which runs the exit handlers before ending the run (`Sem/Env.lean`); the program
ends with a trap (`abort`, `std::terminate`, `__assert_fail`, an output call the environment
ends, `outEnd?`); or the call never returns (an output call the environment blocks, `outEnd?`),
once the call's `unsupported` answers are raised (`pending`, `envStep`). -/
inductive Res where
  | ret (v : Val)
  | exit (c : BitVec 32)
  | trap
  | hang
  /-- A system call goes on with the section of phase `c` in the frame's next step
  (`EnvFrame.sys`, `IR/Sem/Sys/Posix.lean`): the built-in has not returned yet. -/
  | next (c : FVM.OS.Linux.Call Val)

/-- The built-in ends the run (`exit`, a trap) or never returns: its activation stays open
(`withLimits`), for the exit handlers or as the activation the run ends or stays inside. -/
def Res.endsRun : Res → Bool
  | .ret _ | .next _ => false
  | .exit _ | .trap | .hang => true

/-- **The environment's answer at an output built-in** (`puts`, `putchar`, `printf`), decoded
under the call's effective attributes `a`: the call goes on (`ret`), the process is ended by a
signal (`abort`), or the call never returns (`spin`). Writing is an interaction with the system,
which may block for ever (POSIX `write` on a full pipe) or end the process by a signal's default
action (`SIGPIPE`, `SIGXFSZ`); LLVM infers `willreturn` for none of these functions, so the UB
after such a call is not certain once the call is reached (LLVM's `UndefinedBehavior.rst`: a
target that drops the call before that UB does not refine). `willreturn` removes both answers, as
for an external call (`FnAttrs.envDecode`). The call runs no code of the program, so it neither
exits with a status nor calls back. One answer, read whatever the attributes (the Core's decoder,
`EnvAct.decode`, falling back to `ret`), so that programs that differ only in attributes read the
environment at the same positions (docs: semantics, "Environment answers and their positions"); the
zero oracle goes on, as llubi. -/
def outAct (a : FnAttrs) (k : Nat) : EnvAct :=
  EnvAct.decode (fun | .ret => true | .abort | .spin => !a.willreturn | _ => false) .ret k

/-- The end the environment chooses for an output built-in's call (`outAct`, one answer), read
after the call's checks and reads and before its effects (its stores, its output, `errno`): a trap
(`Res.trap`), a call that never returns (`Res.hang`), or `none` when the call goes on. -/
def outEnd? (e : EnvFrame) : MG H (Option Res) := do
  match outAct e.attrs (← chooseEnv) with
  | .abort => return some .trap
  | .spin => return some .hang
  | _ => return none

/-- **`__errno_location()`**: the address of the current thread's `errno` object (`errnoHere?`),
read from the thread's state, never from memory, and nothing allocated: glibc declares the function
`__attribute_const__` (`glibc-2.35:stdlib/errno.h:37`), musl `__attribute__((const))`
(`musl-v1.2.5:include/errno.h:12-15`), which Clang writes `memory(none)`, so LLVM may merge, hoist
or drop the calls (`Fn.effects`: no access). In a thread other than the initial one, its own
object, allocated by its first step. `unsupported` where there is no such object: in a module the
link has not seen, and in a thread of a GPU launch. -/
def execErrno (args : List Val) : MG H Res := do
  match args with
  | [] =>
    match errnoHere? (← get) with
    | some p => return .ret (.ptr (.val p))
    | none => unsupported "__errno_location: errno outside a linked program (Start.link), or in \
        a thread of a GPU launch, is not modelled"
  | _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
