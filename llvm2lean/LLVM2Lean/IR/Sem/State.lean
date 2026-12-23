import FVM.Core.Effects.Monad
import LLVM2Lean.IR.Memory
import LLVM2Lean.IR.Memory.Split
import FVM.Core.Memory.ProgUnknown
import LLVM2Lean.IR.Syntax.Ast
import FVM.Libraries.SyncObjects.Ops
import FVM.Core.Trace.Step
import FVM.Core.Choice.Partial
import FVM.Libraries.OS.State

/-!
# The semantic state and monad of the LLVM instance

(docs: semantics, "The semantic monad"; memory, "Blocks"; semantics, "The LLVM frame")

```
StG H := { mem : H, ticks : Ticks, addrs : Addrs, active : List FnId, eh : List Ptr,
           acts : List Act, atexit : ExitState, nextAct : Nat, tagged : Bool,
           envHeld : List (BlockId × List Root), envKept : List (BlockId × List Root),
           deferWhy : Option String, spawned : Bool, os : OS.State PosixExt,
           sig : OS.ThreadSignals SigCtx }
St    := StG Mem
M     := SemM Outcome St Event
```

The state is generic in its heap `H` (`StG H`): the concrete memory model (`IR/Memory/Mem.lean`),
whole (`St := StG Mem`), or a heap that guesses what each read returns and logs every access for a
memory model to judge (docs: memory model and atomic orderings, "The heaps the semantics runs
over"). A heap shows the semantics its thread's stack through a lens (`HeapView.stackL`), its block
records and contents through requests (`LHeap.access`). Memory operations are plain
`Mem → … → Except Outcome _` functions; `memRead`, `memWrite` and `liftMem` run them on a heap that
holds a whole memory (`HeapMem`). Stack bytes in use are counted by the stack's `used` (`Stack`),
which an `alloca` and a call's `byval` copies charge against the `SemCfg` budget on the thread's
stack (`Stack.charge` through `stackWrite`, `IR/Memory/Budget.lean`); the copies' charge is given
back when the call ends (`Stack.uncharge`, `releaseCopies`).

`Addrs` records, per module, where each global, function, declaration and block address lives: it
is fixed when the module is initialised (`initModule`, `Sem/Run.lean`) and only read afterwards.
`active` is the call stack of defined functions, innermost first, for `norecurse` (`initFn`).
`eh` is the C++ runtime's caught-exceptions stack (`Sem/Eh.lean`), `atexit` the C runtime's exit
handlers (`ExitState`). The other fields change only through the named helpers `StG.setMem`,
`StG.setTicks`, `StG.setActive`, `StG.setEh`, `StG.setActs`, `StG.setAddrs`, `StG.setAtexit`,
`StG.setEnvHeld`, whose `@[simp]` field lemmas (`St.mem_setMem`, …) keep `vcgen` goals small:
`nextAct` and `tagged` change where roots are made (`bindRoots`, an `inrange` constant), `deferWhy`
where a reason waits for the step's end (`StG.deferNote`, `checkFree`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-- Observable events: what a refinement must preserve and a trace-safety property constrains.
External calls are environment frames (docs: calls, "Environment actions and callbacks"): the return
of one whose `memory(...)` allows a write is observed, with its arguments and its result (an
environment answer). `llvm.sideeffect` and every volatile access the semantics runs are events, so
that an infinite loop around one is productive (LangRef "`llvm.sideeffect`"; docs: termination and
progress, "What counts as progress"). -/
inductive Event where
  /-- A call to the external function `d` with `args`, returning `ret`. -/
  | extCall (d : DeclId) (args : List Val) (ret : Val)
  /-- `llvm.sideeffect`, or a volatile access. -/
  | sideeffect
  /-- A built-in library function or a system call (docs: library functions, "Output as trace
  events") wrote `bytes` to the outside stream numbered `fd` (`1` is standard output). The start
  gives descriptor `k` the stream `k` (R8, `Sys.startOf`), so a write to descriptor 1 is `out 1`
  while the program keeps it. A built-in is modelled, not an opaque call, so it emits this instead
  of `extCall`: two programs that print different bytes have different traces. -/
  | out (fd : Nat) (bytes : List UInt8)
  /-- The environment supplied `bytes` to a read of the outside stream numbered `fd` (`0` is
  standard input, which the start gives descriptor 0; docs: library functions, "Output as trace
  events"). Input is an environment answer, so it is observed where it enters the program: two runs
  that read different bytes have different traces. What is internal to the program, such as a pipe
  between two of its threads, emits no event; its effects show in later behaviour. -/
  | inp (fd : Nat) (bytes : List UInt8)
  /-- The process ended by signal `n`'s default action: death by a signal. The run's outcome,
  `trap`, follows. -/
  | signaled (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What a code pointer designates (docs: calls, "Function pointers and code blocks"): a defined
function, an external declaration, or a block of a function (the target of `indirectbr`). -/
inductive Code where
  | fn (f : FnId)
  | decl (d : DeclId)
  | block (f : FnId) (l : Label)
  deriving DecidableEq, Repr, Inhabited

/-- Where the module's addressable entities live, fixed at initialisation. Each is the base of a
block of the memory: globals of kind `global`/`const`, functions, declarations and block addresses
of kind `func` (zero-size, immutable, docs: calls, "Function pointers and code blocks"). -/
structure Addrs where
  globals : Array Ptr := #[]
  funcs : Array Ptr := #[]
  decls : Array Ptr := #[]
  /-- `blockaddress(@f, %l)`. -/
  blocks : List ((FnId × Label) × Ptr) := []
  /-- **The blocks the environment can name** (docs: calls, "Blocks the environment can name"):
  those of the declarations, and of the globals and functions that are not local to the module
  (`Module.localGlobals`, `Module.localFns`: `internal` or `private` linkage, and no alias, ifunc
  or `@llvm.used` names them), and the null block (`Module.namedBlocks`). They escape at every
  environment step (`Mem.envEscape`), and the environment holds them through pointers without a
  root (`heldAdd`). -/
  named : List BlockId := []
  /-- **Every definition of the module is `optnone`** (`Module.allOptnone`), so no pass moves an
  `inttoptr` or a `ptrtoint`: where it is false, exposure's answer into a stack or heap block is
  `unsupported` (`StG.exposedRes`). -/
  allOptnone : Bool := false
  /-- **The running thread's `errno` object** (C17 7.5p2, one per thread): in the initial thread,
  the block of the global the start link adds (`Start.errnoGlobal`, `Start.errnoAddr`); in another
  thread, its own block of family `lib`, which its first step allocates (`initStep`) and its end
  releases (`StG.errnoOwn`); `none` in a module without it, one the link has not seen included, in
  a spawned thread before its first step (`StG.child`), and in a GPU launch's thread. The built-ins
  read it (`Libc.errnoHere?`); an access of the module's code or of the environment to its block is
  judged under the `errnomem` rights, and the `argmem` ones through a parameter (`StG.errnoAt`,
  `Act.errnoView`, `accessCheck`). -/
  errno : Option Ptr := none
  deriving Inhabited

namespace Addrs

/-- What a pointer designates as code, if anything: a pointer equal to the base of a function,
declaration or block-address block. Any other pointer (a data block, a nonzero offset) is not
code: calling through it is `unsupported` (`Callee.resolve`), `indirectbr`-ing through it UB
(docs: calls, "Function pointers and code blocks"). -/
def codeAt (L : Addrs) (p : Ptr) : Option Code :=
  match L.funcs.findIdx? (· == p.untagged) with
  | some f => some (.fn f)
  | none =>
    match L.decls.findIdx? (· == p.untagged) with
    | some d => some (.decl d)
    | none => (L.blocks.find? (·.2 == p.untagged)).map fun ((f, l), _) => .block f l

/-- **Every block that is code**, with the code it is: the functions', the declarations' and the
label addresses' blocks (`codeAt`'s three tables), by their pointers (`StG.codePtrsAt`). -/
def codeList (L : Addrs) : List (Code × Ptr) :=
  (L.funcs.toList.mapIdx fun f p => (Code.fn f, p)) ++
    (L.decls.toList.mapIdx fun d p => (Code.decl d, p)) ++
    L.blocks.map fun ((f, l), p) => (Code.block f l, p)

end Addrs

/-- The `noalias` shadow of one byte of a parameter's block: accessed through a pointer based on the
parameter (`viaR`), through one not based on it (`viaO`), modified by any means (`mod`). -/
structure NoAliasBits where
  viaR : Bool := false
  viaO : Bool := false
  mod : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The "based on" shadow of pointer parameter `idx` of an activation, made at entry (`bindRoots`)
for a parameter whose argument has provenance and which got a root. Every pointer based on the
parameter lies in `blk`, the argument's block at entry (GEP, casts and memory keep the block;
`noprov` carries no root), so the shadows are keyed by offset in `blk`.
* `readonly`: a store based on the parameter is UB; `readnone`: any access based on it is UB
  (`ParamShadow.access`). `writeonly`: a load based on it reads the bytes the activation has not
  written yet as poison (`Act.restrictsRead`, `Act.unreadAt`, `Mem.maskUnread`), not UB.
* `nofree`: freeing `blk` through a pointer based on the parameter while the activation runs is
  UB; `nofreeobj`: freeing `blk` through any pointer is (`Act.forbidsFree`).
* `inits`: the `initializes` ranges as `(start, len)`, `start` a block offset modulo `2^64`;
  `marked`: the offsets a store based on the parameter initialized, as sorted, disjoint,
  non-adjacent half-open intervals (`ivInsert`).
* `dead`: the parameter is `dead_on_return` or `dead_on_unwind`; `wrote`: the offsets written
  through a pointer based on it while the activation runs, its callees' writes included (LangRef:
  "any memory written through the pointer during the execution of the function",
  `LangRef c46feed:1913-1916, 1929-1934`), as `marked` is kept, from the implicit store `writable`
  makes at entry (`rootArgs`); its exit poisons them (`IR.poisonRecorded`); `split`: a write that may be
  based on it or not (a pointer the environment produced) touched its block, so which bytes it
  wrote through the pointer is not known (the exit answers `unsupported`).
* `noalias` (only under `SemCfg.noaliasExact`), `na`: the per-byte `noalias` shadow; `derefRead`:
  the parameter is also `dereferenceable` (or `dereferenceable_or_null`, its argument not null), so
  the call accesses the object through it from its entry, by the attribute's implied read (LangRef
  `c46feed:1613-1616`), which a free not based on it then breaks (`Act.paramForbidsFree`).
* `addr`: the address capture the parameter's `captures` allows (LangRef "Address capture",
  `LangRef c46feed:3956-3957`): a step that reads some of the address of a pointer based on it
  while the activation runs, where the clause allows none of it, is `unsupported`
  (`StG.addrCaptureBarredAt`, `CaptureAddress.barsRead`, `capBreach`): a `ptrtoint` or `ptrtoaddr`
  reads all of it (`StG.addrCaptureBarred`, `castVal`), as do a bit extraction of a stored
  pointer's bits (`StG.bytesAddrBarred`) and an integer load of them (`StG.addrBarSet`,
  `Mem.loadUB`); a comparison possibly less (`StG.cmpCaptureBarred`). -/
structure ParamShadow where
  idx : Nat
  blk : BlockId
  readonly : Bool := false
  writeonly : Bool := false
  readnone : Bool := false
  nofree : Bool := false
  noalias : Bool := false
  inits : List (Nat × Nat) := []
  marked : List (Nat × Nat) := []
  dead : Bool := false
  wrote : List (Nat × Nat) := []
  split : Bool := false
  na : List (Nat × NoAliasBits) := []
  nofreeobj : Bool := false
  derefRead : Bool := false
  addr : CaptureAddress := .all
  /-- The address capture the parameter's `captures` allows through the return (`ret:`, LangRef
  `c46feed:1556-1560`), which `StG.retCaptured` reads: `addr` unless a `captures(…, ret: r)` on a
  definition lets the return carry more (`ParamAttrs.capturesRetAddr`); `none`: as `addr`. -/
  retAddr : Option CaptureAddress := none
  deriving DecidableEq, Repr, Inhabited

/-- The area of a variable argument (`Sem/VaList.lean`): the register save area, 176 bytes holding
the six general-purpose registers then the eight SSE registers, or the overflow area, the
arguments passed in memory (System V x86-64 psABI §3.5.7). -/
inductive VaArea where
  | save | over
  deriving DecidableEq, Repr, Inhabited

/-- **Where a variable argument lies, and its type** (the types recorded next to
the areas, for the checks of a later `v*printf`; docs: calls, "Variable arguments"): the `idx`-th
extra argument, of IR type `ty` (for a `byval` one, the pointer type; `byval` gives its size
`bytes`), at offset `off` of its area (for an `i128` in registers, one slot over its two registers'
eightbytes). -/
structure VaSlot where
  idx : Nat
  ty : Ty
  byval : Option Nat := none
  area : VaArea
  off : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **What a call to a variadic definition lays out** (`Sem/VaList.lean`, `vaPrep`), recorded on the
activation at its entry: the offsets `va_start` puts in the tag (`gp`: eight bytes per
general-purpose register the fixed parameters take; `fp`: 48 plus sixteen per SSE register),
where each extra argument lies, with its type (`slots`), the two areas' images and the overflow
area's alignment; or, with `bad = some why`, the layout refused (`VaPrep.refused`): the activation
runs, and its first `va_start` answers `unsupported` with `why`, after that step's UB checks. -/
structure VaPrep where
  gp : Nat
  fp : Nat
  slots : List VaSlot
  save : List Byte
  over : List Byte
  overAlign : Nat
  bad : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- A layout refused for the reason `why` (`VaPrep.bad`). -/
def VaPrep.refused (why : String) : VaPrep :=
  { gp := 0, fp := 0, slots := [], save := [], over := [], overAlign := 16, bad := some why }

/-- **The variable arguments of an activation of a variadic definition** (`Sem/VaList.lean`), made
by its first `va_start`: its register save area `save` and overflow area `over`, blocks of its
frame (freed when the frame is popped, so a `va_list` that outlives the function reads freed
memory: `LangRef c46feed:14726-14727`), the tag's offsets, and where each extra argument lies,
with its type (`slots`). -/
structure VaRec where
  gp : Nat
  fp : Nat
  save : Ptr
  over : Ptr
  slots : List VaSlot
  deriving DecidableEq, Repr, Inhabited

/-- **What an external call restricts while its callbacks run** (the callback cut; docs: calls,
"Environment actions and callbacks"): its effective attributes `attrs` (the declaration's met with
the call site's) and its declaration `decl`. An environment frame's activation keeps them while it
runs (`Act.ext`): a callback is part of the call, which respects its declared attributes (docs:
calls, "Callbacks within the declared attributes"), so a run in which a callback breaks one that the
semantics judges at the callback's steps is cut (`Outcome.cut`): `norecurse`, by a second call of
the external (`IR.StG.extReentryCut?`); under `nofree`, by a free of a block that existed when the
call began (`IR.StG.extFreeCut?`, against `mark`, the heap's activation mark at the call's first
step, `CReq.actMark`); by a free of the object of a `nofreeobj` argument, the blocks `objs`; under
`nosync`, in a module that may run another thread, by an atomic access or fence that may synchronise
(`IR.StG.extSyncCut?`). -/
structure ExtLimits where
  attrs : FnAttrs := {}
  decl : Nat := 0
  mark : Nat := 0
  objs : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

/-- **A callee's claims about its result that LangRef gives no consequence** (docs: attributes and
operand bundles, "Attributes the semantics does not judge"; readings of LangRef, "A result other
than the returned argument"), kept in its caller's frame while the call runs (`FnFrame.calleeLate`,
set by `CalleeLate.of` when the call suspends) and judged when it returns, after the caller's own
checks of the result (`fnResume`, after `callResult`): the step that leaves the callee and the
caller's resumption judge "the operand of a ret instruction" (`LangRef c46feed:5565-5566`) together,
so the caller's decided UB comes first. At a call in the module, a broken `returned` is UB
(`callResult`: `CalleeLate.retdBad`); any other broken claim, a non-null `noalias` result among
them, is `unsupported` (`CalleeLate.why?`). For a callee the environment calls
back, the claims sit on the activation the callback starts from (`Act.cbLate`), judged when the
callback returns (`EnvFrame.resume`): a broken one is `unsupported`.
* `returned`: "it is not checked or enforced when generating the callee" (`LangRef
  c46feed:1629-1630`), no consequence stated; the parameters' types and the arguments the callee
  received, and its return type (`isReturned`).
* `noalias` on a definition's result: "the function acts like a system memory allocation function,
  returning a pointer to allocated storage disjoint from the storage for any other object accessible
  to the caller" (`LangRef c46feed:1535-1538`), no consequence stated; judged on a non-null result
  (`Val.nonNullPtr`). -/
structure CalleeLate where
  /-- The types and arguments of the parameters the callee marks `returned`. -/
  retd : List (Option Ty × Option Val) := []
  /-- The callee's return type. -/
  ret : Ty := default
  /-- The call's result is `noalias`: a definition's, on it or at the call site, or a call site's
  on a declaration the semantics runs itself that makes no new block (`site`). -/
  noalias : Bool := false
  /-- The `noalias` is a call site's on a built-in or C++ runtime function (`CalleeLate.of`). -/
  site : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What an activation of a defined function forbids while it runs, its callees included (docs:
attributes and operand bundles, "Limits on the callee"): the definition's function attributes met
with the call site's (`FnAttrs.meet`), and its parameters' "based on" shadows; and its variable
arguments (`vaCall`, `va`, `vaLive`, `Sem/VaList.lean`).

* `mem`, `argmem`: the `memory(...)` rights on accesses not based on, and based on, a parameter of
  this activation (LangRef `argmem`: "accesses that are based on pointer arguments to the
  function", `LangRef c46feed:2348-2349`); both are the uniform right when `memory(...)` is uniform.
  An access the right does not allow (`none`: any; `read`: a write) to memory visible to the caller
  is UB (`Act.forbids`); under `write` a read is allowed and reads poison until the activation
  writes the byte (`Act.unreadAt`), the read alone: memory keeps the byte (`checkEffect`). The
  kinds other than `argmem` are `other`'s right for the module's own loads and stores, which reach
  no inaccessible memory; a volatile access may also read and write it, as the target decides, so
  under an `inaccmem` that excludes that it is `unsupported` (`kindExcluded?`, `volatileEffects`,
  `Inst.exec`).
* `nofree`: freeing a block that existed when the activation began is UB, after the free's own
  checks (`Act.forbidsFree`, `StG.fnNofreeOnly`, `fnNofreeWhy`): no sentence of LangRef gives a
  consequence to breaking a function's `nofree`, but LLVM 23.1.6 exploits it (`fnNofreeWhy`).
* `nocallback`: recorded, but it forbids nothing: on a defined function the attribute "has no
  effect" (LangRef `nocallback`, `LangRef c46feed:2408-2414`). What removes the environment's
  callbacks is the external call's own `nocallback`, its declaration's met with its call site's
  (`FnAttrs.envAllowed`, `beginExit`).
* `mark`: the heap's activation mark at entry (`CReq.actMark`; at `Mem` the number of blocks,
  `Mem.blocks.size`). Whether a block was made since the entry is the heap's answer, which the
  tests take as an argument: by the activation's thread for `memory(...)`'s exemption
  (`HeapReg.since`), by any thread for `nofree` (`HeapReg.newer`, `CReq.since`); at `Mem`, whose
  block ids are never reused (`Mem.newBlock`) and count the blocks, both are `mark ≤ b`.
* `id`, `params`: the activation's identity in roots (`Root.arg`, `0` when it made none) and the
  shadows of its rooted parameters (`bindRoots`).
* `written`: kept only by an activation some of whose reads are poison before its write
  (`Act.tracksWrites`: `memory(write)`, `argmem: write`, a `writeonly` parameter; LangRef `memory`,
  `LangRef c46feed:2337-2340`): the bytes written while it runs, per block, as sorted, disjoint,
  non-adjacent half-open intervals (`ivInsert`).
* `inaccmem`, `errnomem`: the `memory(...)` rights on the two location kinds no block of the
  module holds, which the environment and the built-ins reach, and, for `inaccmem`, the module's
  volatile accesses may (`kindExcluded?`).
* `nosync`: the activation, its callees included, never synchronizes with another thread (LangRef
  `nosync`, `LangRef c46feed:2548-2562`). What may synchronise while it is live is judged: an
  external call that may, UB (`checkEnvStep`, `envStepForbids`); `pthread_create` when it succeeds
  and `pthread_join` when it returns, UB, and `pthread_exit`, `unsupported` (`createChecks`,
  `joinedChecks`, `threadExitWhy`, `IR/Concurrency/ThreadLib.lean`); in a module that may run
  another thread (`Module.mayRunThreads`), `unsupported`: an atomic access or fence whose ordering
  may (`nosyncLate`, `IR/Sem/Step.lean`, a cut in a callback of a `nosync` external call; a
  `cmpxchg` at both its orderings), a built-in or C++
  runtime function that may (`Libc.pending`, `Libc.runtimePending`), and a mutex, condition or
  guard call that may (`syncPending`).
* `vaCall`: set by a call this activation makes to a variadic definition, until the callee's entry
  takes it (`vaNoteCall`, `vaTakeCall`): each extra argument's type and, for a `byval` one, its
  size and alignment, which the callee's areas need and its frame does not carry.
* `vaPrep`: the layout of the activation's variable arguments (`VaPrep`), recorded at the entry of
  a variadic definition (refused, `VaPrep.bad`, for one entered without a call instruction or with
  an argument this semantics does not lay out); `none` for a function that is not variadic.
* `va`: the areas the activation's first `va_start` made (`VaRec`).
* `vaLive`: the `va_list` tags this activation started or copied and has not ended, by block and
  offset, a multiset: a `va_end` must find its tag here, and the activation may not end while one
  is left (C17 7.16.1p1, 7.16.1.3p2; `LangRef c46feed:14814-14822`). -/
structure Act where
  mem : Access := .readwrite
  argmem : Access := .readwrite
  nofree : Bool := false
  nocallback : Bool := false
  mark : Nat := 0
  id : Nat := 0
  params : List ParamShadow := []
  written : List (BlockId × List (Nat × Nat)) := []
  inaccmem : Access := .readwrite
  errnomem : Access := .readwrite
  nosync : Bool := false
  vaCall : Option (List (Ty × Option (Nat × Nat))) := none
  vaPrep : Option VaPrep := none
  va : Option VaRec := none
  vaLive : List (BlockId × Nat) := []
  /-- The limits of the external call whose environment frame this activation is (`ExtLimits`,
  `IR.Act.pushExt`): `none` for every activation of a defined function. They judge nothing of the
  module's own (the activation's rights stay `readwrite`); a callback's step that breaks one is
  cut (`IR.StG.extReentryCut?`). -/
  ext : Option ExtLimits := none
  /-- The claims about its result of the defined function the environment calls back from this
  activation, the innermost one when the callback starts (`CalleeLate`, set by `EnvFrame.step`),
  judged and cleared when the callback returns (`EnvFrame.resume`); `{}` otherwise. -/
  cbLate : CalleeLate := {}
  /-- The activation holds the `initializes` shadows of an external call's environment frame
  (`IR.envHold`): pushed at the frame's first step, below the activation that holds its
  arguments, and ended at its normal return, which poisons the bytes no store based on the
  argument marked (`IR.envRelease`). `false` for every other activation. -/
  envInit : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The innermost activation with the claims `l` of the function the environment calls back
(`Act.cbLate`); nothing when there is none. -/
def Act.setCbLate (l : CalleeLate) : List Act → List Act
  | a :: rest => { a with cbLate := l } :: rest
  | [] => []

/-- **How a handler was reached** (`SigCtx.kind`): `sync` when the signal was generated by the
thread's own call (`raise`, `kill`, `pthread_kill`, `sigqueue`, `abort`) or delivered at the call
that unblocked it, and the process has one thread; `async` for every other delivery. -/
inductive SigKind where
  | sync
  | async
  deriving DecidableEq, Repr, Inhabited

/-- **A handler's context**, the element of the thread's stack of handlers (`StG.sig`,
`FVM.OS.ThreadSignals`), innermost first. It holds what a delivery saves at its entry and the
return restores:
* `kind`, `signal`, `info`: how the handler was reached, the signal's number and what the kernel
  records of its sending (`FVM.OS.Siginfo`, which carries the cause);
* `saved`: the thread's mask at the entry, restored when the handler returns;
* `hiddenActive`, `hiddenActs`: the thread's live activations at the entry (`StG.active`,
  `StG.acts`), which the handler's own activations do not see, so that the checks judge the handler
  by its own activations only;
* `blocks`: the delivery's blocks (`siginfo_t`, `ucontext_t`), freed when the handler returns;
* `errnoAtEntry`: the value of the thread's `errno` object at the entry, `none` when the thread has
  none. -/
structure SigCtx where
  kind : SigKind
  signal : Nat
  info : FVM.OS.Siginfo
  saved : FVM.OS.Sigset
  hiddenActive : List FnId := []
  hiddenActs : List Act := []
  blocks : List BlockId := []
  errnoAtEntry : Option Val := none
  deriving DecidableEq, Repr

/-- The C runtime's exit state (C17 7.22.4.4p2-3, Itanium C++ ABI §3.3.6): the exit handlers
registered by `__cxa_atexit`, latest first, as their function pointer and argument; and whether
exit processing has begun (`exit` called, or the entry function returned, which C17 5.1.2.2.3
makes a call of `exit`). Handlers run when it begins (`Sem/Callback.lean`, `exitStep`). -/
structure ExitState where
  handlers : List (Val × Val) := []
  exiting : Bool := false
  deriving DecidableEq, Inhabited

/-- **What the semantics keeps in the OS state beside the library's fields** (`FVM.OS.State`'s
extension): the cursors of a run whose answers come from a file (`--os-replay`, `--stdin`). The
library's fields hold the descriptor table, the descriptions, the clocks' readings and the signal
state that the OS entries read and write. Both cursors stay `0` when the environment oracle
answers. -/
structure PosixExt where
  /-- Under `--os-replay`: how many of the record's calls the main thread has started. -/
  replayNext : Nat := 0
  /-- Under `--stdin`: how many of the file's bytes standard input has given. -/
  stdinTaken : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- **The semantic state over a heap `H`**: the heap, and what the semantics keeps beside it. At
`H = Mem` (`St`) the heap is the whole memory; a heap shows its thread's stack through a lens
(`HeapView`) and its block records and contents through requests (`LHeap`,
`IR/Sem/HeapClass.lean`), so that the same semantics runs over a heap that guesses what a read
returns. -/
structure StG (H : Type) where
  /-- The heap. -/
  mem : H
  /-- The oracle counters (docs: semantics, "Oracles"). -/
  ticks : Ticks := {}
  /-- Where the module's entities live (`Addrs`). -/
  addrs : Addrs := {}
  /-- The defined functions with a live activation, innermost first (pushed by `initFn`, popped
  by `popFrame`): the current stack of the dynamic call graph, for `norecurse`. -/
  active : List FnId := []
  /-- The C++ runtime's caught exceptions (the ABI's `__cxa_eh_globals.caughtExceptions`), innermost
  first, as their thrown values: pushed by `__cxa_begin_catch`, popped by `__cxa_end_catch`, which
  takes no argument (`Sem/Eh.lean`). -/
  eh : List Ptr := []
  /-- One `Act` per entry of `active`, in the same order (pushed by `initFn`, popped by
  `popFrame`). -/
  acts : List Act := []
  /-- The C runtime's exit handlers and exit flag (`ExitState`). -/
  atexit : ExitState := {}
  /-- The id of the next activation that makes roots (`bindRoots`); ids start at `1`. -/
  nextAct : Nat := 1
  /-- Whether a pointer may carry a root: set when one is first made (`bindRoots`, an `inrange`
  constant). Until then every access takes the fast path (`StG.accessFree`). -/
  tagged : Bool := false
  /-- **The pointers the environment may hold** (docs: calls, "Pointers the environment holds"), as
  their blocks and the parameter roots they carry (`Root.arg`), gathered whenever a pointer reaches
  it: an argument it may capture, a fragment in memory it reaches at a step, a callback's result, a
  `ptrtoint` (`StG.noteHeld`). A block without entries that has escaped is held through pointers
  with no parameter root only, which is what every pointer was before roots: entries are kept only
  for a block a rooted pointer reached, and then `[]` among them stands for a pointer without such a
  root. Sticky, since the environment may keep what it got; roots of ended activations that
  restrict nothing any more are pruned (`StG.pruneHeld`). An environment access is judged through
  every root set it may use (`checkEnvAccess`): UB only through those it surely holds
  (`envCandsExact`, `heldExact`), `unsupported` through the others. An entry whose roots begin with `Root.env` is held
  for the current environment step only, by an external call that may not keep it
  (`markStepOnly`, `StG.settleHeld`); `heldIn` reads it without the mark. -/
  envHeld : List (BlockId × List Root) := []
  /-- **The entries of `envHeld` the environment may have kept in its own memory** (docs: calls,
  "The environment's approximate root sets"): those a step that may write `inaccessiblemem`
  surely held, which it could store where no module write reaches (`StG.keepGot`). A later step
  that may read `inaccessiblemem` surely may use them (`heldExact`). Pruned as `envHeld` is
  (`StG.pruneKept`). -/
  envKept : List (BlockId × List Root) := []
  /-- **Why the current thread step is `unsupported`, once every UB it decides is judged**: noted
  by a check whose question the semantics cannot settle and after which the step goes on as the
  reading that allows it has it (`checkForeign`: an access only `memory(...)`'s exemption of allocas
  could allow, to another thread's stack block), raised at the step's end (`raiseDeferred`, by the
  thread steps `tstep` and `rstep`, after the registry's verdicts). The first noted reason is kept.
  Never noted at `Mem`, nor by a step of a module that does not spawn. -/
  deferWhy : Option String := none
  /-- **Whether the thread has started another** (a `pthread_create` that succeeded, `threadCall`),
  copied to the threads it starts (`StG.child`). Read by the refusal of a `tail` call of a
  declaration over the guessing heap (`tailDeclHides`): the main thread before its first start is
  the only thread, since only `pthread_create` starts one. -/
  spawned : Bool := false
  /-- **The process's OS state** (`FVM.OS.State`): the descriptor table, the open file
  descriptions, the clocks' last readings, the signal state and the rest of what the kernel keeps
  for the process, from the start state drawn at the first OS entry on. The semantics reaches it
  only through the heap's OS requests (`LHeap.osReq`), and only on the main thread outside any
  launch (`Sys.onMain`): so the main thread's copy is the process's, and the copy a thread it
  starts gets (`StG.child`) is never read. -/
  os : FVM.OS.State PosixExt := .init {}
  /-- **The thread's own signal state** (`FVM.OS.ThreadSignals`): its mask, the contexts of the
  handlers it is running (`SigCtx`), whether a delivery is forced, the mask a call that waits for a
  signal saves, and its alternate signal stack. It holds what only its own thread writes: a pool
  step writes only its own thread's state and the shared memory, so a part another thread's step
  writes (the dispositions, the pending sets) lives in the OS state. A thread keeps its creator's
  mask and nothing else (`StG.child`). -/
  sig : FVM.OS.ThreadSignals SigCtx := {}

/-- **The semantic state** of the LLVM instance: the state over the whole memory. -/
abbrev St := StG Mem

namespace StG

variable {H : Type}

/-- Replace the heap. -/
def setMem (s : StG H) (m : H) : StG H := { s with mem := m }
/-- Replace the oracle counters. -/
def setTicks (s : StG H) (t : Ticks) : StG H := { s with ticks := t }
/-- Replace the active functions. -/
def setActive (s : StG H) (a : List FnId) : StG H := { s with active := a }
/-- Replace the caught exceptions. -/
def setEh (s : StG H) (e : List Ptr) : StG H := { s with eh := e }
/-- Replace the activations' limits. -/
def setActs (s : StG H) (a : List Act) : StG H := { s with acts := a }
/-- Replace the address table (set once, by `initModule`). -/
def setAddrs (s : StG H) (a : Addrs) : StG H := { s with addrs := a }
/-- Replace the exit state. -/
def setAtexit (s : StG H) (x : ExitState) : StG H := { s with atexit := x }
/-- Replace the pointers the environment may hold. -/
def setEnvHeld (s : StG H) (h : List (BlockId × List Root)) : StG H := { s with envHeld := h }
/-- Replace the pointers the environment may have kept in its own memory. -/
def setEnvKept (s : StG H) (k : List (BlockId × List Root)) : StG H := { s with envKept := k }
/-- Replace the OS state. -/
def setOs (s : StG H) (o : FVM.OS.State PosixExt) : StG H := { s with os := o }

@[simp] theorem os_setOs (s : StG H) (o : FVM.OS.State PosixExt) : (s.setOs o).os = o := rfl
@[simp] theorem mem_setOs (s : StG H) (o : FVM.OS.State PosixExt) : (s.setOs o).mem = s.mem := rfl
@[simp] theorem ticks_setOs (s : StG H) (o : FVM.OS.State PosixExt) :
    (s.setOs o).ticks = s.ticks := rfl
/-- Replace the thread's signal state. -/
def setSig (s : StG H) (g : FVM.OS.ThreadSignals SigCtx) : StG H := { s with sig := g }

@[simp] theorem sig_setSig (s : StG H) (g : FVM.OS.ThreadSignals SigCtx) : (s.setSig g).sig = g :=
  rfl
@[simp] theorem mem_setSig (s : StG H) (g : FVM.OS.ThreadSignals SigCtx) :
    (s.setSig g).mem = s.mem := rfl
@[simp] theorem ticks_setSig (s : StG H) (g : FVM.OS.ThreadSignals SigCtx) :
    (s.setSig g).ticks = s.ticks := rfl

end StG

namespace St

@[simp] theorem mem_setMem (s : St) (m : Mem) : (s.setMem m).mem = m := rfl
@[simp] theorem ticks_setMem (s : St) (m : Mem) : (s.setMem m).ticks = s.ticks := rfl
@[simp] theorem addrs_setMem (s : St) (m : Mem) : (s.setMem m).addrs = s.addrs := rfl
@[simp] theorem mem_setTicks (s : St) (t : Ticks) : (s.setTicks t).mem = s.mem := rfl
@[simp] theorem ticks_setTicks (s : St) (t : Ticks) : (s.setTicks t).ticks = t := rfl
@[simp] theorem addrs_setTicks (s : St) (t : Ticks) : (s.setTicks t).addrs = s.addrs := rfl
@[simp] theorem active_setMem (s : St) (m : Mem) : (s.setMem m).active = s.active := rfl
@[simp] theorem active_setTicks (s : St) (t : Ticks) : (s.setTicks t).active = s.active := rfl
@[simp] theorem mem_setActive (s : St) (a : List FnId) : (s.setActive a).mem = s.mem := rfl
@[simp] theorem ticks_setActive (s : St) (a : List FnId) : (s.setActive a).ticks = s.ticks := rfl
@[simp] theorem addrs_setActive (s : St) (a : List FnId) : (s.setActive a).addrs = s.addrs := rfl
@[simp] theorem active_setActive (s : St) (a : List FnId) : (s.setActive a).active = a := rfl
@[simp] theorem eh_setMem (s : St) (m : Mem) : (s.setMem m).eh = s.eh := rfl
@[simp] theorem eh_setTicks (s : St) (t : Ticks) : (s.setTicks t).eh = s.eh := rfl
@[simp] theorem eh_setActive (s : St) (a : List FnId) : (s.setActive a).eh = s.eh := rfl
@[simp] theorem mem_setEh (s : St) (e : List Ptr) : (s.setEh e).mem = s.mem := rfl
@[simp] theorem ticks_setEh (s : St) (e : List Ptr) : (s.setEh e).ticks = s.ticks := rfl
@[simp] theorem addrs_setEh (s : St) (e : List Ptr) : (s.setEh e).addrs = s.addrs := rfl
@[simp] theorem active_setEh (s : St) (e : List Ptr) : (s.setEh e).active = s.active := rfl
@[simp] theorem eh_setEh (s : St) (e : List Ptr) : (s.setEh e).eh = e := rfl
@[simp] theorem acts_setMem (s : St) (m : Mem) : (s.setMem m).acts = s.acts := rfl
@[simp] theorem acts_setTicks (s : St) (t : Ticks) : (s.setTicks t).acts = s.acts := rfl
@[simp] theorem acts_setActive (s : St) (a : List FnId) : (s.setActive a).acts = s.acts := rfl
@[simp] theorem acts_setEh (s : St) (e : List Ptr) : (s.setEh e).acts = s.acts := rfl
@[simp] theorem mem_setActs (s : St) (a : List Act) : (s.setActs a).mem = s.mem := rfl
@[simp] theorem ticks_setActs (s : St) (a : List Act) : (s.setActs a).ticks = s.ticks := rfl
@[simp] theorem addrs_setActs (s : St) (a : List Act) : (s.setActs a).addrs = s.addrs := rfl
@[simp] theorem active_setActs (s : St) (a : List Act) : (s.setActs a).active = s.active := rfl
@[simp] theorem eh_setActs (s : St) (a : List Act) : (s.setActs a).eh = s.eh := rfl
@[simp] theorem acts_setActs (s : St) (a : List Act) : (s.setActs a).acts = a := rfl
@[simp] theorem mem_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).mem = s.mem := rfl
@[simp] theorem ticks_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).ticks = s.ticks := rfl
@[simp] theorem addrs_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).addrs = a := rfl
@[simp] theorem active_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).active = s.active := rfl
@[simp] theorem eh_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).eh = s.eh := rfl
@[simp] theorem acts_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).acts = s.acts := rfl
@[simp] theorem atexit_setMem (s : St) (m : Mem) : (s.setMem m).atexit = s.atexit := rfl
@[simp] theorem atexit_setTicks (s : St) (t : Ticks) : (s.setTicks t).atexit = s.atexit := rfl
@[simp] theorem atexit_setActive (s : St) (a : List FnId) : (s.setActive a).atexit = s.atexit := rfl
@[simp] theorem atexit_setEh (s : St) (e : List Ptr) : (s.setEh e).atexit = s.atexit := rfl
@[simp] theorem atexit_setActs (s : St) (a : List Act) : (s.setActs a).atexit = s.atexit := rfl
@[simp] theorem atexit_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).atexit = s.atexit := rfl
@[simp] theorem mem_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).mem = s.mem := rfl
@[simp] theorem ticks_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).ticks = s.ticks := rfl
@[simp] theorem addrs_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).addrs = s.addrs := rfl
@[simp] theorem active_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).active = s.active :=
  rfl
@[simp] theorem eh_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).eh = s.eh := rfl
@[simp] theorem acts_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).acts = s.acts := rfl
@[simp] theorem atexit_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).atexit = x := rfl
@[simp] theorem nextAct_setMem (s : St) (m : Mem) : (s.setMem m).nextAct = s.nextAct := rfl
@[simp] theorem nextAct_setTicks (s : St) (t : Ticks) : (s.setTicks t).nextAct = s.nextAct := rfl
@[simp] theorem nextAct_setActive (s : St) (a : List FnId) :
    (s.setActive a).nextAct = s.nextAct := rfl
@[simp] theorem nextAct_setEh (s : St) (e : List Ptr) : (s.setEh e).nextAct = s.nextAct := rfl
@[simp] theorem nextAct_setActs (s : St) (a : List Act) : (s.setActs a).nextAct = s.nextAct := rfl
@[simp] theorem nextAct_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).nextAct = s.nextAct := rfl
@[simp] theorem nextAct_setAtexit (s : St) (x : ExitState) :
    (s.setAtexit x).nextAct = s.nextAct := rfl
@[simp] theorem tagged_setMem (s : St) (m : Mem) : (s.setMem m).tagged = s.tagged := rfl
@[simp] theorem tagged_setTicks (s : St) (t : Ticks) : (s.setTicks t).tagged = s.tagged := rfl
@[simp] theorem tagged_setActive (s : St) (a : List FnId) : (s.setActive a).tagged = s.tagged := rfl
@[simp] theorem tagged_setEh (s : St) (e : List Ptr) : (s.setEh e).tagged = s.tagged := rfl
@[simp] theorem tagged_setActs (s : St) (a : List Act) : (s.setActs a).tagged = s.tagged := rfl
@[simp] theorem tagged_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).tagged = s.tagged := rfl
@[simp] theorem tagged_setAtexit (s : St) (x : ExitState) : (s.setAtexit x).tagged = s.tagged := rfl
@[simp] theorem envHeld_setMem (s : St) (m : Mem) : (s.setMem m).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setTicks (s : St) (t : Ticks) : (s.setTicks t).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setActive (s : St) (a : List FnId) :
    (s.setActive a).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setEh (s : St) (e : List Ptr) : (s.setEh e).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setActs (s : St) (a : List Act) : (s.setActs a).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setAddrs (s : St) (a : Addrs) : (s.setAddrs a).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setAtexit (s : St) (x : ExitState) :
    (s.setAtexit x).envHeld = s.envHeld := rfl
@[simp] theorem envHeld_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).envHeld = h := rfl
@[simp] theorem mem_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).mem = s.mem := rfl
@[simp] theorem ticks_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).ticks = s.ticks := rfl
@[simp] theorem addrs_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).addrs = s.addrs := rfl
@[simp] theorem active_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).active = s.active := rfl
@[simp] theorem eh_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).eh = s.eh := rfl
@[simp] theorem acts_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).acts = s.acts := rfl
@[simp] theorem atexit_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).atexit = s.atexit := rfl
@[simp] theorem nextAct_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).nextAct = s.nextAct := rfl
@[simp] theorem tagged_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).tagged = s.tagged := rfl

end St

/-- The oracle counters of the state (docs: semantics, "Oracles"). -/
instance {H : Type} : HasTicks (StG H) where
  ticks := StG.ticks
  setTicks := StG.setTicks
  ticks_setTicks _ _ := rfl
  setTicks_ticks s := by cases s; rfl
  setTicks_setTicks _ _ _ := rfl

@[simp] theorem St.hasTicks_ticks (s : St) : HasTicks.ticks s = s.ticks := rfl
@[simp] theorem St.hasTicks_setTicks (s : St) (t : Ticks) : HasTicks.setTicks s t = s.setTicks t :=
  rfl

/-! ## The heap's stack lens, the registry hooks and the whole memory -/

/-- **The thread's stack in a heap**, as a lens (FVM's `Lens`; here `Lens`,
`FVM/Core/Memory/ProgUnknown.lean`): the frames, the stack bytes in use and their peak (`Stack`,
`IR/Memory/Split.lean`), the running thread's own. It is all a heap shows the semantics outside
its requests: the block records and the contents are read and written through the
requests (`LHeap.access`), the whole memory only through the optional capability `LHeap.wholeL`.
At `Mem` it is `Mem.stackL`. The other threads' activations are a sub-class's (`HeapReg`). -/
class HeapView (H : Type) where
  /-- The thread's stack. -/
  stackL : FVM.Memory.Lens H Stack

/-- **Block `b` is on the running thread's stack**: owned by its frames or a `byval` copy of one
of its pending calls (`HeapView.ownSince`). -/
def HeapView.ownStack {H : Type} [HeapView H] (h : H) (b : BlockId) : Bool :=
  (HeapView.stackL.get h).owned.contains b || (HeapView.stackL.get h).copyBlks.contains b

/-- **Block `b` made since the mark `mark` by the running thread, told by its stack**
(`HeapReg.sinceShared` at `Mem` and the poisoning heap's thread part, docs: threads and GPU
launches, "A call's own allocas across threads"): `mark ≤ b`, and `b` one of the blocks the running
thread's frames own (`Stack.owned`: its `alloca`s and `stacksave` tokens) or one of the `byval`
copies of its pending calls (`Stack.copyBlks`, noted with the frame that made it, `Stack.noteCopy`).
A thread's stack is its own, so another thread's `alloca` or copy is never one: exact for a live
`alloca` and a live copy. A popped `alloca` and an ended copy are on the stack no more: both answer
`false`. A store to them is UB either way; a load reads a dead block, and a right `none` that the
exemption would have lifted then defers its answer to `unsupported` (`checkRead`) where the exact
one is the load's: the exemption of a dead block would need its owner, which no heap keeps once the
frame is popped. -/
def HeapView.ownSince {H : Type} [HeapView H] (h : H) (mark : Nat) (b : BlockId) : Bool :=
  decide (mark ≤ b) &&
    ((HeapView.stackL.get h).owned.contains b || (HeapView.stackL.get h).copyBlks.contains b)

/-- **The registry hooks and the access policy's record reader** (docs: threads and GPU launches,
"Activations across threads"): `noalias`, `nofreeobj` and a parameter's `nofree` bind every thread
while their activation runs, and a `captures` root stays usable while its activation runs on any
thread (`IR/Concurrency/Registry.lean`). A heap the threads share may carry the live activations of
the threads other than the running one (`WithReg`, `IR/Concurrency/WithReg.lean`, the one instance
that sets them); the checks consult them through hooks, whose defaults are a heap no other thread's
activation reaches, as every heap of one thread: there, and so at `Mem`, each reduces by `rfl` to
what the checks did before (`HeapReg.liveActs_mem`, …).

**`recsOf`, interim**: the block records the access policy reads (`accessCheck`, `StG.rootSets`,
`StG.noteHeld`: existence, kind, escape), read-only and without the contents; at `Mem` the
memory's `meta?`. It is retired when the policy is revised, its reads then the policy step's
observers through the record requests.

**`unseenActs`**: the activations named by `arg` roots that the running thread's step does not
see, given its next activation id: on a heap that holds the running thread's activations alone in a
module that spawns (the guessing heap's thread part, `instHeapRegGThread`), the other threads'. The
step counts them live (`StG.liveActsFor`): it neither drops their roots from a pointer it passes to
a rooted call (`Ptr.pruneRoots`) nor reports an access through a `captures` root of theirs as after
the call (`rootsForbid`); their liveness is judged on the graph of the whole run
(`IR/Concurrency/Bind/XThread.lean`). With `all`, which `bindRoots` passes under
`SemCfg.noaliasExact`, the running thread's ended activations as well: no root of an ended call is
then dropped from a pointer, so a pointer another thread may still use unordered with the call's exit
stays based on its parameter on the graph (`Based`, `NoaliasViol`). On the registry's heap, the
ended calls of other threads whose exit the running thread's clock has not seen (`Reg.unseenGone`,
`WithReg`), with `all` or while an access through a `captures` root unordered with the return is not
read as after it (`Reg.goneCapturesAfter` off, the decided reading): kept on a pointer a rooted call
prunes and counted live by the access check, as placeholders read for their ids; what their
parameters keep of an address is `unseenBar`'s, from their kept `Act`s (`Reg.unseenGoneBar`). None by default, and so at `Mem`.

**`since`**: block `b` made by the running thread at or after the activation mark `mark`
(`CReq.actMark`): the test of `memory(...)`'s exemption (`Act.exempt`), asked of stack blocks only.
At `Mem` it is `mark ≤ b`. No default: a heap whose ids count every thread's blocks would exempt the
other threads' blocks. **`sinceShared`**: the test once other threads share the heap's blocks,
which a heap that knows it takes for its `since` in a module that spawns, for the whole run (a
logging or poisoning heap, `LogHeap.ownFrames`; the heap with the registry, `WithReg.ownFrames`):
at `Mem` and the poisoning heap's thread part, `mark ≤ b` and `b` owned by the running thread's
frames and the copies of its pending calls (`HeapView.ownSince`), which is `since`'s contract for
the running thread's live stack blocks. By
default `since`, which a heap whose ids count each thread's blocks apart answers exactly (the
guessing heap). **`newer`**: block `b` made at or after the mark by any thread, the test of
`nofree` (`Act.forbidsFree`, `Act.pendWhy`: LangRef's "existed before the call", read by the
interleaving's global time); at `Mem` `mark ≤ b`; by default `since`, by which a heap whose ids
count each thread's blocks apart counts another thread's block as older.

**`othersBlock`**: the blocks that may be another thread's than the activation with mark `mark`,
which the activation-mark tests (`since`, `newer`) cannot place: whether such a block existed before
the call in happens-before, which a function's `nofree` asks (LangRef `c46feed:2436-2437`), and
whether `memory(...)`'s exemption of allocas covers such a stack block (`:2341-2344` exempts
"allocas", "as these effects are not externally observable"; the semantics reads them as the
function's own) are not settled. Where nothing else decides the free or the access, the step's
verdict is `unsupported` instead of UB (`StG.freeAgeUnknown`, `StG.exemptUnknown`): an exact rule's
UB comes first. `none`, every
block placed, by default and so at `Mem`. **`othersBlockShared`**: the same once other threads share
the heap's blocks, which a heap that knows it takes in a module that spawns (as `sinceShared`): at
`Mem`, every block off the running thread's stack (`HeapView.ownStack`), whose maker it cannot
tell. By default `othersBlock`; at the guessing heap's thread part, whose ids count each thread's
blocks apart, a block of another thread than the mark's (`instHeapRegGThread`).

**`syncNote`**: the registry of initialised synchronisation objects (`SyncObjects/Registry.lean`)
that a mutex or condition-variable call consults at its first step (`syncNote`,
`IR/Concurrency/ThreadLib.lean`). The heap with the registry keeps it in the part the threads share
(`Reg.objs`, `WithReg`); the guessing heap's thread part, which holds one thread's part alone,
cannot tell (`Seen.unknown`); a heap without one (`Mem`, the poisoning heap) answers `none`, and the
protocols take the objects' words at face value.

**`recsAll`, `actsAll`**: whether the state sees every thread: its records (`recsOf`) every
thread's `free` and end of a block, its live activations (`liveActs`) every thread's. Only the
resolution of a pointer without provenance at its use reads them (`PPtr.resolveR`, docs: pointers,
"Resolving a pointer made from an integer"): it reads the block's record and the live parameter
shadows from the state, and answers `unsupported` where either is `false`, since another thread's
`free` or parameter shadow it does not see would make the access's readings differ. Both `true` by
default: at `Mem`, run alone or under the registry (`WithReg`) in a module that spawns; its pool
without the registry (`tprog`) sees no other thread's activation for any rule (docs: threads and GPU
launches, "What cross-thread checks miss"). The guessing heap's thread part answers `false` to both
(its records hold the running thread's own actions, another thread's `free` is read from the log);
the poisoning heap's thread part `false` to `actsAll` (its records are the shared heap's); a logging
heap its thread part's in a module that spawns, `true` otherwise; the heap with the registry its
base's records and `true` for the activations; a launch's heap (`Regioned`) `false` to `actsAll`
(the other threads' activations are in no registry). -/
class HeapReg (H : Type) extends HeapView H where
  /-- **Interim**: the block records the access policy reads (class docstring). -/
  recsOf : H → BlockId → Option BlockMeta
  /-- **The activation-mark test** (class docstring): block `b` made by the running thread at or
  after the mark `mark`; what `Act.exempt` takes. -/
  since : H → (mark : Nat) → (b : BlockId) → Bool
  /-- **The activation-mark test once other threads share the heap's blocks** (class docstring):
  what a heap that knows it takes for `since` in a module that spawns. By default `since`. -/
  sinceShared : H → (mark : Nat) → (b : BlockId) → Bool := since
  /-- **The age test** (class docstring): block `b` made at or after the mark `mark`, by any
  thread; what `Act.forbidsFree` and `Act.pendWhy` take. By default `since`. -/
  newer : H → (mark : Nat) → (b : BlockId) → Bool := since
  /-- **The blocks that may be another thread's** than the activation with mark `mark` (class
  docstring): `none` when the heap places every block. -/
  othersBlock : H → Option ((mark : Nat) → (b : BlockId) → Bool) := fun _ => none
  /-- **The same once other threads share the heap's blocks** (class docstring). By default
  `othersBlock`. -/
  othersBlockShared : H → Option ((mark : Nat) → (b : BlockId) → Bool) := othersBlock
  /-- **The live activations**, the running thread's `acts` and those of the other threads: what
  `captures` asks of a root's activation (`rootsForbid`, `Root.envKeeps`, `StG.revokedIn`). By
  default the running thread's alone. -/
  liveActs : H → List Act → List Act := fun _ acts => acts
  /-- **The records see every thread's `free` and end of a block** (class docstring). By default
  `true`. -/
  recsAll : H → Bool := fun _ => true
  /-- **Every block's record with its id**, where the heap can list them: what a use through a
  pointer without provenance reads to find the blocks at its address (`StG.blocksAt`). `none` by
  default: such a use is then not judged by those blocks. -/
  recsList : H → Option (List (BlockId × BlockMeta)) := fun _ => none
  /-- **Every stack block of the heap is the running thread's**: a dead `alloca` off its frames
  (`Mem.endedStack`) was then left dead by one of its own stack ends, and is not another thread's
  outside its lifetime, which still holds its address (`StG.holds`). By default `true`. -/
  oneStack : H → Bool := fun _ => true
  /-- **The live activations are every thread's** (`liveActs`, class docstring). By default
  `true`. -/
  actsAll : H → Bool := fun _ => true
  /-- **The activations the roots `rs` name that the running thread's step does not see** (class
  docstring), `next` its next activation id, and with `all` the running thread's ended ones too:
  counted live (`StG.liveActsFor`). None by default. -/
  unseenActs : H → (next : Nat) → (all : Bool) → (rs : List Root) → List Act := fun _ _ _ _ => []
  /-- **The (activation, parameter) pairs whose address an activation the running thread's step
  does not see may keep private**, `next` its next activation id: what a step that reads an address
  checks beside the live activations' (`StG.addrUnseen`, `StG.addrBarSet`, `Ptr.barredBy`). On the
  registry's heap, the parameters whose `captures` keeps the address private of the ended calls of
  other threads whose exit the running thread's clock has not seen (`Reg.unseenGoneBar`). On a heap
  that holds the running thread's activations alone, in a module that spawns, a pair `(0, m)` (no
  activation has id `0`): every parameter of every activation whose id is not an odd multiple of
  `m`, another thread's, whose clause the heap does not know. None by default, and so at `Mem`. -/
  unseenBar : H → (next : Nat) → List (Nat × Nat) := fun _ _ => []
  /-- **No other thread's activation limits the running thread's accesses and frees**: the fast
  paths (`StG.accessFree`, `StG.envFree`) may skip `foreignAccess` and `foreignFree`. -/
  quiet : H → Bool := fun _ => true
  /-- **The other threads' activations judge an access** of the running thread to the bytes
  `[x, x + n)` of block `b` (a write when `write`) through a pointer carrying one of the root sets
  `cands`: the violated rule, or the heap with their `noalias` shadows updated (`none`: the heap
  unchanged). -/
  foreignAccess : H → (b : BlockId) → (x : Nat) → (cands : List (List Root)) → (n : Nat) →
    (write : Bool) → Except String (Option H) := fun _ _ _ _ _ _ => .ok none
  /-- **Another thread's activation forbids a free** by the running thread of block `b` through one
  of the pointers `vias` (`none`: not known). -/
  foreignFree : H → (b : BlockId) → (vias : List (Option Ptr)) → Bool := fun _ _ _ => false
  /-- **Note the frees** the running thread is about to make, each block with the pointers it may
  be freed through (`none`: not known), once the checks allowed them: what the other threads'
  activations judge later, at their entry or exit (`Reg.noteFree`). Nothing by default. -/
  freeNote : (fs : List (BlockId × List (Option Ptr))) → SemM Outcome (StG H) Event Unit :=
    fun _ => pure ()
  /-- **Note an environment step** of the running thread, the memory `before` and `after` it, that
  may synchronise with another thread when `sync` (`FnAttrs.maySync`): what a heap that keeps
  happens-before does not see of it (`Reg.envStep`). Nothing by default. -/
  envNote : (sync : Bool) → (before after : Mem) → SemM Outcome (StG H) Event Unit :=
    fun _ _ _ => pure ()
  /-- **Note what a call does to a synchronisation object** (class docstring): the call `name` does
  `n` to the object of kind `k` at `q`, whose words are all zero when `zero`. The heap's registry
  answers its undefined behaviour (`.error`), or what it saw and the heap after the note (`none`:
  unchanged); `none` when the heap keeps no registry. None by default. -/
  syncNote : H → (name : String) → (n : FVM.SyncObjects.Note) → (k : FVM.SyncObjects.ObjKind) → (q : Ptr) →
    (zero : Bool) → Option (Except String (FVM.SyncObjects.Seen × Option H)) :=
    fun _ _ _ _ _ _ => none

/-- **A heap that holds a whole memory**, on which its own requests run (`memAccess`, at `Mem`,
the logging and poisoning heaps; the guessing heap's is its thread part's, whose records are unused:
its records are the thread's reader `GThread.rd`, read through `HeapReg.recsOf` and the
requests, and the log's liveness bytes). Not a parent of `LHeap`:
the semantics reads records and contents only through the requests, the whole memory only through
`LHeap.wholeL`. `getMem`, `setMem`, `memRead`, `memWrite` and `liftMem` run on it. -/
class HeapMem (H : Type) where
  /-- The whole memory. -/
  memL : FVM.Memory.Lens H Mem

/-- **The stack of a memory**, as a lens: the frames, `used` and `peak` (`Mem.stack`), put back on
the memory's heap (`Heap.toMem`). It is the thread part's lens of the split `Mem.split`. -/
def Mem.stackL : FVM.Memory.Lens Mem Stack := Mem.split.threadL

/-- The whole memory's stack lens is its stack. It is the default heap: a statement whose heap
nothing fixes (an equation between two programs, say) is about the whole memory. -/
@[default_instance, reducible] instance instHeapViewMem : HeapView Mem where
  stackL := Mem.stackL

/-- **The activation-mark test at `Mem`** (`HeapReg.since`, `HeapReg.newer`): its block ids count
the blocks of its one thread, so block `b` was made at or after the mark `mark` (`CReq.actMark`, the
block count) exactly when `mark ≤ b`. -/
def Mem.since (mark : Nat) (b : BlockId) : Bool := decide (mark ≤ b)

/-- No other thread's activation reaches the whole memory: every hook is its default; the policy
reads the memory's records, and a block id against a mark (`Mem.since`). Its test for shared blocks
(`sinceShared`) is the running thread's stack's (`HeapView.ownSince`), which only a wrapper that
knows the threads share the blocks reads (`WithReg`, `LogHeap`, in a module that spawns); the pool
over the whole memory without the registry (`tprog`) keeps `mark ≤ b`, so there another thread's
`alloca` made during a call is exempt (the fourth gap; docs: threads and GPU launches, "What
cross-thread checks miss"). -/
@[default_instance, reducible] instance instHeapRegMem : HeapReg Mem where
  recsOf m := m.meta?
  recsList m := some (m.blocks.toList.mapIdx fun b k => (b, k))
  since _ := Mem.since
  sinceShared := HeapView.ownSince
  othersBlockShared m := some fun _ b => !HeapView.ownStack m b

/-- The whole memory holds itself. -/
@[default_instance, reducible] instance instHeapMemMem : HeapMem Mem where
  memL := FVM.Memory.Lens.self Mem

@[simp] theorem HeapView.stackL_mem : HeapView.stackL (H := Mem) = Mem.stackL := rfl
@[simp] theorem HeapMem.memL_get_mem (m : Mem) : HeapMem.memL.get m = m := rfl
@[simp] theorem HeapMem.memL_set_mem (h m : Mem) : HeapMem.memL.set m h = m := rfl
@[simp] theorem HeapReg.recsOf_mem (m : Mem) : HeapReg.recsOf m = m.meta? := rfl
@[simp] theorem HeapReg.recsList_mem (m : Mem) :
    HeapReg.recsList m = some (m.blocks.toList.mapIdx fun b k => (b, k)) := rfl
@[simp] theorem HeapReg.since_mem (m : Mem) : HeapReg.since m = Mem.since := rfl
@[simp] theorem HeapReg.newer_mem (m : Mem) : HeapReg.newer m = Mem.since := rfl
@[simp] theorem HeapReg.sinceShared_mem (m : Mem) : HeapReg.sinceShared m = HeapView.ownSince m :=
  rfl
@[simp] theorem Mem.since_eq (mark : Nat) (b : BlockId) : Mem.since mark b = decide (mark ≤ b) :=
  rfl
@[simp] theorem HeapReg.liveActs_mem (m : Mem) (acts : List Act) :
    HeapReg.liveActs m acts = acts := rfl
@[simp] theorem HeapReg.unseenActs_mem (m : Mem) (next : Nat) (all : Bool) (rs : List Root) :
    HeapReg.unseenActs m next all rs = [] := rfl
@[simp] theorem HeapReg.unseenBar_mem (m : Mem) (next : Nat) : HeapReg.unseenBar m next = [] :=
  rfl
@[simp] theorem HeapReg.othersBlock_mem (m : Mem) : HeapReg.othersBlock m = none := rfl
@[simp] theorem HeapReg.quiet_mem (m : Mem) : HeapReg.quiet m = true := rfl
@[simp] theorem HeapReg.foreignAccess_mem (m : Mem) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w : Bool) :
    HeapReg.foreignAccess m b x cands n w = .ok none := rfl
@[simp] theorem HeapReg.foreignFree_mem (m : Mem) (b : BlockId) (vias : List (Option Ptr)) :
    HeapReg.foreignFree m b vias = false := rfl
@[simp] theorem HeapReg.freeNote_mem (fs : List (BlockId × List (Option Ptr))) :
    HeapReg.freeNote (H := Mem) fs = pure () := rfl
@[simp] theorem HeapReg.envNote_mem (sync : Bool) (before after : Mem) :
    HeapReg.envNote (H := Mem) sync before after = pure () := rfl
@[simp] theorem HeapReg.syncNote_mem (m : Mem) (name : String) (n : FVM.SyncObjects.Note)
    (k : FVM.SyncObjects.ObjKind) (q : Ptr) (zero : Bool) :
    HeapReg.syncNote m name n k q zero = none := rfl

namespace StG

variable {H : Type} [HeapMem H]

/-- The whole memory of a heap that holds one (`HeapMem`; at `Mem`, its memory). Reducible, so
that at `Mem` a fact about `s.mem` applies to `s.view` as it stands. -/
abbrev view (s : StG H) : Mem := HeapMem.memL.get s.mem

/-- Replace the whole memory of a heap that holds one (reducible, as `view`). -/
abbrev setView (s : StG H) (m : Mem) : StG H := s.setMem (HeapMem.memL.set m s.mem)

end StG

namespace StG

variable {H : Type} [HeapView H]

/-- The thread's stack (`HeapView.stackL`; at `Mem`, `Mem.stack`). -/
abbrev stack (s : StG H) : Stack := HeapView.stackL.get s.mem

/-- Replace the thread's stack. -/
abbrev setStack (s : StG H) (k : Stack) : StG H := s.setMem (HeapView.stackL.set k s.mem)

end StG

/-- **The live activations** seen from the running thread: its own (`acts`) and, on a heap the
threads share, the other threads' (`HeapReg.liveActs`). At `Mem` its own (`St.liveActs_eq`). -/
def StG.liveActs {H : Type} [HeapReg H] (s : StG H) : List Act := HeapReg.liveActs s.mem s.acts

/-- **The live activations a pointer's roots `rs` are judged against**: those the running thread
sees (`StG.liveActs`) and, counted live, those of `rs`'s roots it does not see
(`HeapReg.unseenActs`: over the guessing heap in a module that spawns, the other threads'), whose
liveness the graph of the whole run judges. At `Mem` its own (`St.liveActsFor_eq`). -/
def StG.liveActsFor {H : Type} [HeapReg H] (s : StG H) (rs : List Root) (all : Bool := false) :
    List Act :=
  match HeapReg.unseenActs s.mem s.nextAct all rs with
  | [] => s.liveActs
  | us => s.liveActs ++ us

@[simp] theorem St.view_eq (s : St) : s.view = s.mem := rfl
@[simp] theorem St.setView_eq (s : St) (m : Mem) : s.setView m = s.setMem m := rfl
@[simp] theorem St.liveActs_eq (s : St) : s.liveActs = s.acts := rfl
@[simp] theorem St.liveActsFor_eq (s : St) (rs : List Root) (all : Bool) :
    s.liveActsFor rs all = s.acts := rfl

/-! ## The monad -/

/-- The semantic monad over a heap `H` (docs: semantics, "The semantic monad"). It asks for the
heap's stack lens, which it does not use: so every program over a heap names the class, and a
statement whose heap nothing fixes takes the default instance, the whole memory (`instHeapViewMem`),
as it did before the state was generic. -/
abbrev MG (H : Type) [HeapView H] := SemM Outcome (StG H) Event

/-- The semantic monad of the LLVM instance, over the whole memory (docs: semantics, "The semantic
monad"): `MG Mem`, written with `St`, so that its state reads as `St` (`get`), on which the `St.*`
names work. -/
abbrev M := SemM Outcome St Event

section
variable {H : Type} [HeapView H] {α : Type}

/-- Immediate undefined behaviour; `why` names the violated rule. -/
def ub (why : String) : MG H α := throw (.ub why)

/-- A construct outside the modelled fragment: never conflated with UB (docs: semantics, "Runs and
outcomes"). -/
def unsupported (what : String) : MG H α := throw (.unsupported what)

/-- An `Except Outcome` result in the monad: the value, or the outcome thrown. -/
def liftExcept : Except Outcome α → MG H α
  | .ok a => pure a
  | .error e => throw e

@[simp] theorem liftExcept_ok (a : α) : (liftExcept (.ok a) : MG H α) = pure a := rfl
@[simp] theorem liftExcept_error (e : Outcome) : (liftExcept (.error e) : MG H α) = throw e := rfl

/-- Where the module's entities live. -/
def getAddrs : MG H Addrs := do return (← get).addrs

/-- The current memory of a heap that holds one (`HeapMem`; at `Mem`, the memory itself). -/
def getMem [HeapMem H] : MG H Mem := do return (← get).view

/-- Replace the memory of a heap that holds one. -/
def setMem [HeapMem H] (m : Mem) : MG H Unit := modify (·.setView m)

/-- At `Mem` the current memory is the state's memory (the lens is the identity): the form the
proofs at `Mem` unfold `getMem` to. -/
theorem getMem_mem : (getMem : M Mem) = do return (← get).mem := rfl

/-- At `Mem` replacing the memory replaces the state's memory (`getMem_mem`). -/
theorem setMem_mem (m : Mem) : (setMem m : M Unit) = modify (·.setMem m) := rfl

/-- Run a memory operation that only reads the memory's records (`check`, `blockSize?`). -/
def memRead [HeapMem H] (f : Mem → Except Outcome α) : MG H α := do liftExcept (f (← getMem))

/-- Run a memory operation that updates the memory's records (`free`, `popFrame`, `escape`). -/
def memWrite [HeapMem H] (f : Mem → Except Outcome Mem) : MG H Unit := do
  setMem (← liftExcept (f (← getMem)))

/-- Run a memory operation that returns a result and updates the records (`alloca`). -/
def liftMem [HeapMem H] (f : Mem → Except Outcome (α × Mem)) : MG H α := do
  let (a, m) ← liftExcept (f (← getMem))
  setMem m
  return a

/-- Run an operation on the thread's stack (`HeapView.stackL`): an `alloca`'s or a call's copies'
charge (`Stack.charge`, `allocaStep`, `chargeCopies`), the copies' release (`Stack.uncharge`,
`releaseCopies`). At `Mem` it is the operation on the memory's stack (`stackWrite_charge`,
`stackWrite_uncharge`). -/
def stackWrite (f : Stack → Except Outcome Stack) : MG H Unit := do
  let s ← get
  let k ← liftExcept (f s.stack)
  modify (·.setStack k)

/-- At `Mem` a stack write is the memory's write of its stack (`Heap.toMem` of the heap and the
new stack). -/
theorem stackWrite_mem (f : Stack → Except Outcome Stack) :
    (stackWrite f : M Unit) = memWrite fun m => (f m.stack).map m.heap.toMem := by
  refine SemM.ext fun o s => ?_
  have hget : (get : M St).run o s = T.ret [] (.ok s, s) := rfl
  have hgm : (getMem : M Mem).run o s = T.ret [] (.ok s.mem, s) := rfl
  unfold stackWrite memWrite
  rw [SemM.run_bind, SemM.run_bind, hget, hgm, T.ret_bind, T.ret_bind, T.prepend_nil,
    T.prepend_nil]
  dsimp only
  show ((liftExcept (f s.mem.stack) : M Stack) >>= fun k => modify (·.setStack k)).run
      o s = ((liftExcept ((f s.mem.stack).map s.mem.heap.toMem) : M Mem) >>= fun m =>
      setMem m).run o s
  cases f s.mem.stack <;> rfl

/-- At `Mem` noting a `byval` copy writes the memory's list of copies alone. -/
theorem stackWrite_noteCopy (b : BlockId) :
    (stackWrite (Stack.noteCopy b) : M Unit) =
      memWrite fun mm => .ok { mm with copies := (mm.frames.length, b) :: mm.copies } := by
  rw [stackWrite_mem]; rfl

/-- At `Mem` forgetting a `byval` copy writes the memory's list of copies alone. -/
theorem stackWrite_dropCopy (v : Val) :
    (stackWrite (Stack.dropCopy v) : M Unit) =
      memWrite fun mm => .ok { mm with copies := mm.copies.filter fun c => v.copyBlk? != some c.2 } := by
  rw [stackWrite_mem]; rfl

/-- At `Mem` the stack charge is the memory's (`Mem.charge`, which reads and writes the stack
alone: `Mem.charge_stack`), so `allocaStep`'s charge is `memWrite (·.charge ..)` there. -/
theorem stackWrite_charge (B : Option Nat) (n : Nat) :
    (stackWrite (Stack.charge B n) : M Unit) = memWrite (·.charge B n) := by
  refine SemM.ext fun o s => ?_
  have hget : (get : M St).run o s = T.ret [] (.ok s, s) := rfl
  have hgm : (getMem : M Mem).run o s = T.ret [] (.ok s.mem, s) := rfl
  unfold stackWrite memWrite
  rw [SemM.run_bind, SemM.run_bind, hget, hgm, T.ret_bind, T.ret_bind, T.prepend_nil,
    T.prepend_nil]
  dsimp only
  rw [Mem.charge_stack]
  show ((liftExcept (Stack.charge B n s.mem.stack) : M Stack) >>= fun k => modify (·.setStack k)).run
      o s = ((liftExcept ((Stack.charge B n s.mem.stack).map s.mem.heap.toMem) : M Mem) >>= fun m =>
      setMem m).run o s
  cases Stack.charge B n s.mem.stack <;> rfl

/-! ## In-place memory updates (compiled code only)

`memWrite` and `liftMem` hand the operation the memory the state still holds (`getMem`), so in
compiled code the operation updates a memory held twice and its write copies the block records
(and one path of the contents' tree map), at a cost that grows with the memory. An operation split
into checks `c`, which only read the memory, and a write `w`, which cannot fail (`Mem.store_split`,
…, `IR/Memory/Mem.lean`), runs here as its checks on the state's memory, then its write on the
memory taken out of the state (the empty memory put in its place). That memory is held once, hence
updated in place, only if nothing else holds it: the state held it once and no earlier `getMem`
result is still live. The logging and poisoning heaps keep such a result across the request
(`instLogAccessMem.run`, `pLogged`, …), so there the write still copies. On a failed check the
state is the one before the operation, as with `memWrite` (`SemM` keeps the state with an
outcome). The equations `memWrite_ok`, `memWrite_split` and
`liftMem_split` let the `@[csimp]` lemma of the requests (`memAccess_eq_fast`,
`IR/Sem/Access.lean`) install these forms in compiled code; the kernel and every proof keep
`memAccess` and the operations as they are. -/

omit [HeapView H] in
/-- Replacing the memory twice is replacing it once (the lens's `set_set`). -/
theorem StG.setView_setView' [HeapMem H] (s : StG H) (m m' : Mem) :
    (s.setView m).setView m' = s.setView m' := by
  show (s.setMem _).setMem (HeapMem.memL.set m' (HeapMem.memL.set m s.mem)) =
    s.setMem (HeapMem.memL.set m' s.mem)
  rw [(HeapMem.memL (H := H)).set_set]
  rfl

/-- A run whose first step ends with `a`, no event, in state `s₁` goes on from there. -/
private theorem run_bind_retG {β γ : Type} {x : MG H β} {f : β → MG H γ} {o : Orc} {s s₁ : StG H}
    {a : β} (hx : x.run o s = .ret [] (Except.ok a, s₁)) : (x >>= f).run o s = (f a).run o s₁ := by
  rw [SemM.run_bind, hx]
  exact T.prepend_nil _

private theorem run_getMemG [HeapMem H] (o : Orc) (s : StG H) :
    (getMem : MG H Mem).run o s = .ret [] (Except.ok s.view, s) := rfl

omit [HeapView H] in
/-- **The state's memory, and the state with the empty memory in its place**: in compiled code the
memory is then held once if the state was. Not inlined, so that the compiler cannot merge the
empty memory's placement with the update that later replaces it, which would keep the old memory
in the state during the update. -/
@[noinline] def StG.takeView [HeapMem H] (s : StG H) : Mem × StG H :=
  (s.view, s.setView Mem.empty)

/-- **Update the memory in place** with `g`: the memory taken out of the state, updated, put back
(`memWrite_ok`). -/
def memModify [HeapMem H] (g : Mem → Mem) : MG H Unit :=
  modify fun s =>
    match s.takeView with
    | (m, s) => s.setView (g m)

/-- **`memWrite` of an operation split** into checks `c` and write `w` (`memWrite_split`): the
checks on the state's memory, then the write in place. -/
def memWriteCW [HeapMem H] {β : Type} (c : Mem → Except Outcome β) (w : Mem → β → Mem) :
    MG H Unit := do
  let b ← memRead c
  memModify (w · b)

/-- **`liftMem` of an operation split** into checks `c` and write `w` (`liftMem_split`). -/
def liftMemCW [HeapMem H] {β : Type} (c : Mem → Except Outcome β) (w : Mem → β → α × Mem) :
    MG H α := do
  let b ← memRead c
  modifyGet fun s =>
    match s.takeView with
    | (m, s) =>
      let r := w m b
      (r.1, s.setView r.2)

/-- `memWrite` of an update that cannot fail is `memModify`. -/
theorem memWrite_ok [HeapMem H] (g : Mem → Mem) :
    (memWrite (H := H) fun m => .ok (g m)) = memModify g := by
  apply SemM.ext; intro o s
  rw [show (memWrite (H := H) fun m => .ok (g m)) =
    (getMem >>= fun m => liftExcept (.ok (g m)) >>= fun m' => setMem m') from rfl,
    run_bind_retG (run_getMemG o s)]
  show T.ret [] (Except.ok (), s.setView (g s.view)) =
    T.ret [] (Except.ok (), (s.setView Mem.empty).setView (g s.view))
  rw [StG.setView_setView']

/-- `memWrite` of an operation that is its checks `c` followed by its write `w` is `memWriteCW`. -/
theorem memWrite_split [HeapMem H] {β : Type} {f : Mem → Except Outcome Mem}
    {c : Mem → Except Outcome β} {w : Mem → β → Mem} (h : ∀ m, f m = w m <$> c m) :
    memWrite (H := H) f = memWriteCW c w := by
  apply SemM.ext; intro o s
  have hl : (memWrite (H := H) f).run o s = match f s.view with
      | .ok m => .ret [] (Except.ok (), s.setView m)
      | .error e => .ret [] (Except.error e, s) := by
    show ((getMem : MG H Mem) >>= _).run o s = _
    rw [run_bind_retG (run_getMemG o s)]
    cases f s.view <;> rfl
  have hr : (memWriteCW (H := H) c w).run o s = match c s.view with
      | .ok b => .ret [] (Except.ok (), (s.setView Mem.empty).setView (w s.view b))
      | .error e => .ret [] (Except.error e, s) := by
    show (((getMem : MG H Mem) >>= _) >>= _).run o s = _
    rw [bind_assoc, run_bind_retG (run_getMemG o s)]
    cases c s.view <;> rfl
  rw [hl, hr, h]
  cases c s.view with
  | error e => rfl
  | ok b =>
    show T.ret [] (Except.ok (), s.setView (w s.view b)) =
      T.ret [] (Except.ok (), (s.setView Mem.empty).setView (w s.view b))
    rw [StG.setView_setView']

/-- `liftMem` of an operation that is its checks `c` followed by its write `w` is `liftMemCW`. -/
theorem liftMem_split [HeapMem H] {β : Type} {f : Mem → Except Outcome (α × Mem)}
    {c : Mem → Except Outcome β} {w : Mem → β → α × Mem} (h : ∀ m, f m = w m <$> c m) :
    liftMem (H := H) f = liftMemCW c w := by
  apply SemM.ext; intro o s
  have hl : (liftMem (H := H) f).run o s = match f s.view with
      | .ok r => .ret [] (Except.ok r.1, s.setView r.2)
      | .error e => .ret [] (Except.error e, s) := by
    show ((getMem : MG H Mem) >>= _).run o s = _
    rw [run_bind_retG (run_getMemG o s)]
    cases f s.view with
    | error e => rfl
    | ok r => obtain ⟨a, m⟩ := r; rfl
  have hr : (liftMemCW (H := H) c w).run o s = match c s.view with
      | .ok b => .ret [] (Except.ok (w s.view b).1, (s.setView Mem.empty).setView (w s.view b).2)
      | .error e => .ret [] (Except.error e, s) := by
    show (((getMem : MG H Mem) >>= _) >>= _).run o s = _
    rw [bind_assoc, run_bind_retG (run_getMemG o s)]
    cases c s.view <;> rfl
  rw [hl, hr, h]
  cases c s.view with
  | error e => rfl
  | ok b =>
    show T.ret [] (Except.ok (w s.view b).1, s.setView (w s.view b).2) =
      T.ret [] (Except.ok (w s.view b).1, (s.setView Mem.empty).setView (w s.view b).2)
    rw [StG.setView_setView']

/-! ## Activation limits (docs: attributes and operand bundles, "Limits on the callee") -/

/-- Whether an access right of `memory(...)` allows writes. -/
def Access.writes : Access → Bool
  | .write | .readwrite => true
  | .none | .read => false

/-- The right `own` excludes the accesses `need` to a location kind that no block of the module
holds (`inaccessiblemem`, `errnomem`; LangRef `memory`, `LangRef c46feed:2331-2344`): any access
under `none`, a write under `read` ("immediate undefined behavior"); under `write` a read only
reads poison. -/
def Access.excludes (own need : Access) : Bool :=
  (own == .none && need != .none) || (own == .read && need.writes)

/-- The location kind, among those that no block of the module holds, whose right in a live
activation of `acts` excludes the accesses `need` (`Access.excludes`): `inaccessiblemem`, then
`errnomem`. An activation's `memory(...)` covers the calls it makes (docs: attributes and operand
bundles, "Limits on the callee"): LangRef gives "the possible memory effects of the call-site or
function" (`LangRef c46feed:2310-2311`) and `memory(none)` "Does not access any memory"
(`:2316`). -/
def kindExcluded? (acts : List Act) (need : MemEffects) : Option String :=
  if acts.any (·.inaccmem.excludes need.inaccessiblemem) then some "inaccessible memory"
  else if acts.any (·.errnomem.excludes need.errnomem) then some "errno"
  else none

/-- Activation `a` leaves the location kinds that no block holds unrestricted. -/
def Act.kindsFree (a : Act) : Bool := a.inaccmem == .readwrite && a.errnomem == .readwrite

/-- Under activations that leave those kinds unrestricted, no access to them is excluded. -/
theorem kindExcluded?_of_kindsFree {acts : List Act} (h : acts.all (·.kindsFree) = true)
    (need : MemEffects) : kindExcluded? acts need = none := by
  have hx : ∀ n : Access, Access.excludes .readwrite n = false := fun n => by
    cases n <;> rfl
  have hi : (acts.any fun a => a.inaccmem.excludes need.inaccessiblemem) = false :=
    List.any_eq_false.mpr fun a ha => by
      have := List.all_eq_true.mp h a ha
      simp only [Act.kindsFree, Bool.and_eq_true, beq_iff_eq] at this
      simp [this.1, hx]
  have he : (acts.any fun a => a.errnomem.excludes need.errnomem) = false :=
    List.any_eq_false.mpr fun a ha => by
      have := List.all_eq_true.mp h a ha
      simp only [Act.kindsFree, Bool.and_eq_true, beq_iff_eq] at this
      simp [this.2, hx]
  simp [kindExcluded?, hi, he]

/-- The access right allows a write (`write`) or a read. -/
def Access.allows (a : Access) (write : Bool) : Bool :=
  match a with
  | .readwrite => true
  | .read => !write
  | .write => write
  | .none => false

/-- The `memory(...)` right of activation `a` on an access based on one of its parameters
(`based`, location kind `argmem`) or not. -/
def Act.right (a : Act) (based : Bool) : Access := if based then a.argmem else a.mem

/-- An access (a write when `write`) to block `b` with metadata `k` that no right of activation `a`
restricts: LangRef `memory`, "It is always valid to read and write allocas, and to read global
constants, even if `memory(none)` is used, as these effects are not externally observable"
(`LangRef c46feed:2341-2344`): a stack block made during the activation by its thread (`since`, the
heap's test against the activation's mark, `HeapReg.since`; at `Mem` id `≥ mark`; at a heap that
knows the threads share its blocks, in a module that spawns, also owned by the thread's frames,
`HeapReg.sinceShared`: `LogHeap.ownFrames`, `WithReg.ownFrames`), and for a read a constant or
code block. -/
def Act.exempt (a : Act) (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta)
    (write : Bool) : Bool :=
  (since a.mark b && k.kind == .stack) || (!write && (k.kind == .const || k.kind == .func))

/-- Activation `a` forbids an access (a write when `write`) to block `b` with metadata `k`, based
on one of `a`'s parameters (`based`) or not: the right of that kind does not allow it
(`Access.allows`), and the access is not exempt (`Act.exempt`). A read under the right `write` is
not forbidden: LangRef `memory`, "Reading the location prior to writing it results in a poison
value" (`LangRef c46feed:2337-2340`), which `Act.unreadAt` models. -/
def Act.forbids (a : Act) (since : Nat → BlockId → Bool) (based : Bool) (b : BlockId)
    (k : BlockMeta) (write : Bool) : Bool :=
  !((a.right based).allows write || a.right based == .write) && !a.exempt since b k write

/-- A right `none` read as `read`, the others unchanged: what is left of `memory(...)` once a read
under `none` is set aside (`StG.relaxNone`). -/
def Access.relaxNone : Access → Access
  | .none => .read
  | a => a

/-- Activation `a` with the rights `none` of its block location kinds (`argmem`, the others, and
`errnomem`, which judges the `errno` object's block, `Act.errnoView`) read as `read`
(`Access.relaxNone`): its `memory(...)` then forbids no read, and judges the rest as
before (writes, the reads before its own write under `write`, its parameters' shadows). -/
def Act.relaxNone (a : Act) : Act :=
  { a with mem := a.mem.relaxNone, argmem := a.argmem.relaxNone, errnomem := a.errnomem.relaxNone }

/-- The activations `acts` with the parameter shadows of `acts'`, position by position (`acts'`
the result of a read's check on `acts.map Act.relaxNone`, which changes only the shadows): the
rights stay `acts`'s. -/
def Act.keepRights : List Act → List Act → List Act
  | a :: as, a' :: as' => { a with params := a'.params } :: Act.keepRights as as'
  | as, _ => as

/-- **Activation `a` as the exit write of a callee's `initializes` sees it** (`IR.checkFinalize`):
its `memory(...)` rights `readwrite` (`errnomem`'s included), and its parameters neither `readonly`,
`readnone` nor
`writeonly`. The write is the attribute's effect at the callee's return, not an access of `a`.
LLVM 23.1.6's FunctionAttrs takes a call's effect on its arguments from the callee's
`memory(...)` alone and never reads `initializes` there (`Transforms/IPO/FunctionAttrs.cpp:225-243,
934-956`), so it makes a caller `readonly`, `readnone` or `memory(argmem: read)` whose callee only
writes the exit poison; where such a limit forbids the write, the return is `unsupported`
(`IR.StG.exitAt`: LLVM's passes read that write two ways), so the view only judges a write no
limit forbids. What stays judged: the parameters' other
shadows (`noalias`, `initializes`, `dead_on_*`) and the pointer's roots. -/
def Act.exitView (a : Act) : Act :=
  { a with mem := .readwrite, argmem := .readwrite, errnomem := .readwrite,
           params := a.params.map fun pr =>
             { pr with readonly := false, readnone := false, writeonly := false } }

/-- **The activations `acts` after an exit write judged under `Act.exitView`** (`acts'`, in the
same order): each one's updated shadows, with the rights and the parameters' `readonly`,
`readnone` and `writeonly` the view set aside. -/
def Act.unexit : List Act → List Act → List Act
  | a :: as, a' :: as' =>
    { a' with mem := a.mem, argmem := a.argmem, errnomem := a.errnomem,
              params := List.zipWith (fun pr pr' =>
                { pr' with readonly := pr.readonly, readnone := pr.readnone,
                           writeonly := pr.writeonly }) a.params a'.params } :: Act.unexit as as'
  | _, as' => as'

/-- No pointer carries a root, no active activation restricts memory accesses, the `errno`
object's included (each activation's `errnomem` is `readwrite`, or there is no such object,
`StG.errnoAt`), and no other thread's activation limits this thread's (`HeapReg.quiet`, always so at
`Mem`): the common case, checked first. -/
def StG.accessFree {H : Type} [HeapReg H] (s : StG H) : Bool :=
  HeapReg.quiet s.mem && (!s.tagged && s.acts.all (·.mem == .readwrite) &&
    (s.addrs.errno.isNone || s.acts.all (·.errnomem == .readwrite)))

@[simp] theorem St.accessFree_setMem (s : St) (m : Mem) : (s.setMem m).accessFree = s.accessFree :=
  rfl
@[simp] theorem St.accessFree_setTicks (s : St) (t : Ticks) :
    (s.setTicks t).accessFree = s.accessFree := rfl
@[simp] theorem St.accessFree_setActive (s : St) (a : List FnId) :
    (s.setActive a).accessFree = s.accessFree := rfl
@[simp] theorem St.accessFree_setEh (s : St) (e : List Ptr) :
    (s.setEh e).accessFree = s.accessFree := rfl
@[simp] theorem St.accessFree_setAddrs (s : St) (a : Addrs) :
    (s.setAddrs a).accessFree = (!s.tagged && s.acts.all (·.mem == .readwrite) &&
      (a.errno.isNone || s.acts.all (·.errnomem == .readwrite))) := rfl
@[simp] theorem St.accessFree_setAtexit (s : St) (x : ExitState) :
    (s.setAtexit x).accessFree = s.accessFree := rfl
@[simp] theorem St.accessFree_setActs (s : St) (a : List Act) :
    (s.setActs a).accessFree = (!s.tagged && a.all (·.mem == .readwrite) &&
      (s.addrs.errno.isNone || a.all (·.errnomem == .readwrite))) := rfl
@[simp] theorem St.accessFree_setEnvHeld (s : St) (h : List (BlockId × List Root)) :
    (s.setEnvHeld h).accessFree = s.accessFree := rfl

/-- The static blocks: globals, constants and code — the module's own, and the environment's
static blocks (`freshEnvBlock` kinds 0 and 1, which `allocGlobal` makes), an allocator's included
before the module passes it on. Which of the module's the environment can name is
`Addrs.named` (docs: calls, "Blocks the environment can name"). -/
def BlockMeta.moduleLevel (k : BlockMeta) : Bool :=
  match k.kind with
  | .global | .const | .func => true
  | .stack | .heap _ => false

/-- Whether block `b` exists and has escaped (docs: calls, "Escape: what the environment can
reach"). -/
def Mem.isEscaped (m : Mem) (b : BlockId) : Bool := ((m.meta? b).map (·.escaped)).getD false

/-! ## "Based on" roots -/

mutual
/-- `v` with the "based on" roots of its pointers dropped, those of the pointer fragments of a byte
value included. -/
def Val.untag : Val → Val
  | .ptr (.val q) => .ptr (.val { q with tags := [] })
  | .byte bs => .byte (bs.map fun
    | .frag q i as => .frag { q with tags := [] } i as
    | b => b)
  | .vec vs => .vec (Val.untagList vs)
  | .agg vs => .agg (Val.untagList vs)
  | v => v
/-- `Val.untag` on each element. -/
def Val.untagList : List Val → List Val
  | [] => []
  | v :: vs => v.untag :: Val.untagList vs
end

/-- Root `r` is the root of parameter `i` of activation `act`. -/
def Root.isArg (act i : Nat) : Root → Bool
  | .arg a j _ => a == act && j == i
  | .inr .. | .env | .mask .. => false

/-- Root `r` is the root of some parameter of activation `act`. -/
def Root.ofAct (act : Nat) : Root → Bool
  | .arg a _ _ => a == act
  | .inr .. | .env | .mask .. => false

/-- A pointer carrying the roots `tags` is based on a parameter of activation `a` (location kind
`argmem`). -/
def Act.basedOn (a : Act) (tags : List Root) : Bool := a.id != 0 && tags.any (Root.ofAct a.id)

/-- Pointer `q` is based on a parameter of activation `a` (location kind `argmem`). -/
def Act.argOf (a : Act) (q : Ptr) : Bool := a.basedOn q.tags

/-- **The parameters of activation `a` forbid freeing block `b` through the pointer `via`**
(`none`: not known): a `nofreeobj` parameter on `b`; a `nofree` one, the free based on it; an exact
`noalias` one the call accessed `b` through, the free not based on it (`Act.forbidsFree`). -/
def Act.paramForbidsFree (a : Act) (b : BlockId) (via : Option Ptr) : Bool :=
  a.params.any fun pr => pr.blk == b &&
    (pr.nofreeobj || pr.nofree && via.all (fun q => q.tags.any (Root.isArg a.id pr.idx)) ||
      pr.noalias && (pr.derefRead || pr.na.any (·.2.viaR)) &&
        via.all fun q => !q.tags.any (Root.isArg a.id pr.idx))

/-- **The rule activation `a` breaks by freeing block `b` through `via`**, for the free check's
message (`StG.freeWhy`): a parameter's `nofreeobj`, `nofree` or `noalias`, whose breach LangRef
makes UB, before the function's `nofree` (block older than the mark by `since`), whose breach it
gives no consequence (`Act.forbidsFree`'s clauses). -/
def Act.freeRule (a : Act) (since : Nat → BlockId → Bool) (b : BlockId) (via : Option Ptr) :
    Option String :=
  match a.params.findSome? fun pr =>
    if pr.blk != b then none
    else if pr.nofreeobj then some "nofreeobj: a free of a nofreeobj parameter's object during the call"
    else if pr.nofree && via.all (fun q => q.tags.any (Root.isArg a.id pr.idx)) then
      some "nofree: a free through a pointer based on a nofree parameter during the call"
    else if pr.noalias && (pr.derefRead || pr.na.any (·.2.viaR)) &&
        via.all (fun q => !q.tags.any (Root.isArg a.id pr.idx)) then
      some "noalias: a free, not through the parameter, of an object the call accessed through it"
    else none with
  | some why => some why
  | none =>
    if a.nofree && !since a.mark b then
      some "nofree: a function frees memory that existed when it was called"
    else none

/-- **The rule a forbidden free breaks**, among the running thread's activations `acts`, the age test
`since`, through one of the pointers `vias` (`StG.freeWhy`; the policy's `free`, `pol`): a
parameter's rule of any activation, whose breach LangRef makes UB, before a function's `nofree`
of any activation. -/
def freeWhyAt (acts : List Act) (since : Nat → BlockId → Bool) (b : BlockId)
    (vias : List (Option Ptr)) : String :=
  let byRule (keepFn : Bool) := acts.findSome? fun a => vias.findSome? fun v =>
    match a.freeRule since b v with
    | some why =>
      if keepFn || why != "nofree: a function frees memory that existed when it was called" then
        some why
      else none
    | none => none
  ((byRule false).orElse fun _ => byRule true).getD
    "nofree: a function frees memory that existed when it was called"

/-- Activation `a` forbids freeing block `b` through the pointer `via` (`none`: not known, the
environment's): `nofree` (LangRef "Function Attributes": it "does not free any memory allocation
which existed before the call"); a `nofree` parameter whose argument points into `b`, when `via`
is based on it (LangRef `nofree`, `LangRef c46feed:1578-1590`: "a pointer based on this argument
cannot be freed during the execution of the function … it is still possible to free the underlying
object through a pointer that is not based on the argument"), or
whatever the pointer when it is not known; a `nofreeobj` parameter whose argument points into `b`,
whatever the pointer (the object itself is not freed); an exact `noalias` parameter whose argument
points into `b` and through which the activation accessed `b` (a byte's `viaR`, or the implied read
of `dereferenceable`, `ParamShadow.derefRead`), when `via` is not based on it or not known (LangRef
`noalias`, `LangRef c46feed:1608-1616`: `nofree` and `noalias` do not imply `nofreeobj` "as long as
the object is never accessed through the `noalias` pointer", and do "if such an access exists, for
example in the form of the implied read of a `dereferenceable` attribute"; an access through it
after the free is UB already) (`Act.paramForbidsFree`). A block not made since its mark (`since`,
the heap's age test, `HeapReg.newer`; at `Mem` id `< mark`) counts as older: by the interleaving's
global time at a heap whose ids count every thread's blocks. Read in happens-before, "existed
before the call" may count fewer blocks as older (a block another thread made
before the entry in global time but not ordered before it): where a block may be another thread's,
the free check answers `unsupported` rather than UB (`StG.freeAgeUnknown`). -/
def Act.forbidsFree (a : Act) (since : Nat → BlockId → Bool) (b : BlockId) (via : Option Ptr) :
    Bool :=
  a.nofree && !since a.mark b || a.paramForbidsFree b via

/-- Insert `[lo, hi)` into sorted, disjoint, non-adjacent half-open intervals, merging. -/
def ivInsert (lo hi : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(lo, hi)]
  | (a, b) :: rest =>
    if b < lo then (a, b) :: ivInsert lo hi rest
    else if hi < a then (lo, hi) :: (a, b) :: rest
    else ivInsert (min a lo) (max b hi) rest

/-- Offset `y` lies in one of the intervals. -/
def ivMem (y : Nat) (l : List (Nat × Nat)) : Bool := l.any fun (a, b) => a ≤ y && y < b

/-- Block offset `y` lies in one of the `initializes` ranges `(start, len)` (modulo `2^64`). -/
def inInits (inits : List (Nat × Nat)) (y : Nat) : Bool :=
  inits.any fun (st, len) => (y + 2 ^ 64 - st) % 2 ^ 64 < len

/-- The `noalias` shadow after an access of the bytes `[x, x + n)`, possibly through a pointer
based on the parameter (`r`) and possibly through one not based on it (`o`), a store when
`write`; `none` once a byte is modified and accessed both through and not through the parameter.
The module's access is one or the other, unless its pointer is one the environment produced
(`rootSetsIn`); the environment's may be both (`checkEnvAccess`), which counts as both: it may
access a byte as often, and through as many of the pointers it holds, as it likes. -/
def naAccess (r o write : Bool) (x : Nat) :
    Nat → List (Nat × NoAliasBits) → Option (List (Nat × NoAliasBits))
  | 0, na => some na
  | n + 1, na =>
    let y := x + n
    let old := ((na.find? (·.1 == y)).map (·.2)).getD {}
    let nw : NoAliasBits := ⟨old.viaR || r, old.viaO || o, old.mod || write⟩
    if nw.viaR && nw.viaO && nw.mod then none
    else naAccess r o write x n ((y, nw) :: na.filter (·.1 != y))

/-! ## Reads before the write (`memory(write)`, `writeonly`) -/

/-- Activation `a` makes some reads poison until it writes the bytes (LangRef `memory`, the access
kind `write`: "Reading the location prior to writing it results in a poison value",
`LangRef c46feed:2337-2340`; `writeonly`: "understood in the same way as the `memory(write)`
attribute", `LangRef c46feed:1833-1841`): its right of either block kind or of `errnomem` (the `errno` object's
block, `Act.errnoView`) is `write`, or a parameter is `writeonly`. Only such an activation records
the bytes written while it runs (`Act.written`). -/
def Act.tracksWrites (a : Act) : Bool :=
  a.mem == .write || a.argmem == .write || a.errnomem == .write || a.params.any (·.writeonly)

/-- Byte `y` of block `b` was written while activation `a` ran. -/
def Act.wrote (a : Act) (b : BlockId) (y : Nat) : Bool :=
  a.written.any fun (b', iv) => b' == b && ivMem y iv

/-- Activation `a` restricts a read through `q` of block `q.blk` (metadata `k`) to the bytes it
wrote: the read is not exempt (`Act.exempt`), and either the right of its kind is `write`, or `q`
is based on a `writeonly` parameter of `a` (`Root.isArg`). -/
def Act.restrictsRead (a : Act) (since : Nat → BlockId → Bool) (q : Ptr) (k : BlockMeta) : Bool :=
  !a.exempt since q.blk k false &&
    (a.right (a.argOf q) == .write ||
      a.params.any fun pr => pr.writeonly && q.tags.any (Root.isArg a.id pr.idx))

/-- **A read of byte `y` through `q` before activation `a` wrote it**, under a right that restricts
the read to the bytes it wrote (`Act.restrictsRead`): the byte reads poison (LangRef `memory`,
`LangRef c46feed:2337-2340`). A write counts whoever makes it while the activation runs, its callees
and the environment included (`Act.noteWrite`). -/
def Act.unreadAt (a : Act) (since : Nat → BlockId → Bool) (q : Ptr) (k : BlockMeta) (y : Nat) :
    Bool :=
  a.restrictsRead since q k && !a.wrote q.blk y

/-- `[lo, hi)` added to block `b`'s intervals. -/
def ivAddAt (b : BlockId) (lo hi : Nat) :
    List (BlockId × List (Nat × Nat)) → List (BlockId × List (Nat × Nat))
  | [] => [(b, [(lo, hi)])]
  | (b', iv) :: rest =>
    if b' == b then (b', ivInsert lo hi iv) :: rest else (b', iv) :: ivAddAt b lo hi rest

/-- **A write of the bytes `[x, x + n)` of block `b`** (metadata `k`) while activation `a` runs: an
activation that tracks writes (`Act.tracksWrites`) marks them written, so that its later reads see
them. A block exempt for it (its own allocas) is never restricted, so it is not tracked: the heap's
test is fixed for the whole run (`HeapReg.since`; at the heaps the threads share, by the module,
docs: threads and GPU launches, "A call's own allocas across threads"), so a block exempt at the
write stays exempt for the activation while it lives. -/
def Act.noteWrite (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat)
    (a : Act) : Act :=
  if a.tracksWrites && n != 0 && !a.exempt since b k true then
    { a with written := ivAddAt b x (x + n) a.written }
  else a

/-- **The bytes of `[x, x + n)` of block `q.blk`** (metadata `k`) **that a read through `q` finds
unwritten** under some live activation of `as` (`Act.unreadAt`): they read poison for this read
only. The effect check returns them (`checkEffect`) and the reader masks what it reads with them
(`Mem.maskUnread`); memory keeps the bytes, as LangRef does ("Only writes to the location are
observable outside the function call"). -/
def unreadBytes (since : Nat → BlockId → Bool) (q : Ptr) (k : BlockMeta) (x n : Nat)
    (as : List Act) : List Nat :=
  (List.range n).filterMap fun i =>
    if as.any (·.unreadAt since q k (x + i)) then some (x + i) else none

/-- **Memory as a read through `p` sees it**: `mm` with the bytes at the offsets `ur` of `p`'s
block poison, the bytes the read found unwritten (`checkEffect`, `unreadBytes`) and the unmarked
`initializes` bytes it reads (`ParamShadow.access`). A view for that read alone: the reader
applies it to what it reads (a `load`, a `byval` copy, a C string), memory keeps both kinds of
bytes. A reader that stores what it read (the store-back of a `writable` argument) writes the poison: the write is real. -/
def Mem.maskUnread (mm : Mem) (p : PPtr) : List Nat → Mem
  | [] => mm
  | ur => match p with
    | .val q => ur.foldl (fun mm y => mm.writeBytes q.blk y [Byte.poison]) mm
    | _ => mm

@[simp] theorem Mem.maskUnread_nil (mm : Mem) (p : PPtr) : mm.maskUnread p [] = mm := rfl

/-- **A copy of `n` bytes from `s` to `d`** (`memcpy`, `memmove`, the intrinsics and the
built-ins) whose read of the source found the bytes at the offsets `ur` of `s`'s block unwritten
(`checkEffect`): they are copied as poison, so the destination bytes they land on are poison. The
copy is a write, so that poison is real. -/
def Mem.maskCopied (mm : Mem) (d s : PPtr) (ur : List Nat) : Mem :=
  match d, s with
  | .val d', .val s' =>
    mm.maskUnread (.val d') (ur.map fun y => d'.off.toNat + (y - s'.off.toNat))
  | _, _ => mm

/-! ## What a function's exit leaves in memory (moved here for the content requests,
`IR/Sem/Access.lean`) -/

/-- The offsets of the run `[o, o + n)` outside the intervals `l` (sorted, disjoint), as runs. -/
def ivGaps (o n : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  let (cur, acc) := l.foldl (init := (o, ([] : List (Nat × Nat)))) fun (cur, acc) (a, b) =>
    if b ≤ cur || o + n ≤ a then (cur, acc)
    else (max cur b, if cur < a then (cur, a - cur) :: acc else acc)
  (if cur < o + n then (cur, o + n - cur) :: acc else acc).reverse

/-- The parts of the intervals `l` (half-open, sorted, disjoint) inside the run `[o, o + n)`, as
runs `(start, count)`. -/
def ivWithin (o n : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.filterMap fun (a, b) =>
    if max a o < min b (o + n) then some (max a o, min b (o + n) - max a o) else none

/-- **The bytes a `dead_on_*` exit poisons** (`IR.poisonRecorded`, through `IR.deadRunsAt`): of the
offsets `wrote` (half-open intervals of the argument's block, as `ParamShadow.wrote` keeps them),
those in the extent `n` (`ParamAttrs.deadExtent`): all of them (`none`), or those in
`[off, off + N)`, `off` the argument's offset, modulo `2^64` as `initializesRuns` (`some N`;
LangRef: "only writes within the specified range are overwritten", `LangRef c46feed:1933-1934`), as
runs `(start, count)`. -/
def deadRunsOf (off : Nat) (n : Option Nat) (wrote : List (Nat × Nat)) : List (Nat × Nat) :=
  match n with
  | none => wrote.filterMap fun (a, b) => if a < b then some (a, b - a) else none
  | some n =>
    if 2 ^ 64 ≤ n then wrote.filterMap fun (a, b) => if a < b then some (a, b - a) else none
    else ivWithin off n wrote ++ (if 2 ^ 64 < off + n then ivWithin 0 (off + n - 2 ^ 64) wrote else [])

/-- **`initializes` at a normal return** (LangRef "Parameter Attributes", `initializes`: "the
bytes of the range not marked as initialized get the value undef"; poison here; docs: readings of
LangRef, "undef read as poison") of shadow `pr`: the bytes of its ranges that no store based on the
parameter marked become poison. A freed block is left alone. -/
def ParamShadow.finalize (pr : ParamShadow) (mm : Mem) : Mem :=
  match mm.meta? pr.blk with
  | some k =>
    if k.live == .freed then mm else
    pr.inits.foldl (fun mm (st, len) =>
      (initializesRuns k.size st len).foldl (fun mm (o, n) =>
        (ivGaps o n pr.marked).foldl (fun mm (g, c) =>
          mm.writeBytes pr.blk g (List.replicate c Byte.poison)) mm) mm) mm
  | none => mm

/-- **The memory a parameter with attributes `a` leaves dead** when its function ends (`unwind`: by
unwinding), as `Mem.poisonArg`'s extent; `none` when it leaves none:
* unwinding, under `dead_on_unwind`: the whole block;
* under `dead_on_return`, on return and on unwind (it "always implies `dead_on_unwind`", "only for
  that range" with a byte count): the whole block without a byte count, else the first `N`
  bytes. -/
def ParamAttrs.deadExtent (a : ParamAttrs) (unwind : Bool) : Option (Option Nat) :=
  if unwind && a.deadOnUnwind then some none
  else if a.deadOnReturn then some a.deadOnReturnBytes
  else none

/-- The memory after a parameter `x` (absent: nothing) with attributes `a` ends at the callee's
exit (`unwind`: by unwinding): `Mem.poisonArg` at its `deadExtent`. The pointer of a `byval`
parameter is the callee's copy, which the caller leaves dead, not freed (`freeCopy`). -/
def ParamAttrs.poisonMem (a : ParamAttrs) (unwind : Bool) (x : Option Val) (m : Mem) : Mem :=
  match a.byval, x, a.deadExtent unwind with
  | none, some v, some n => m.poisonArg n v
  | _, _, _ => m

/-- **A `dead_on_*` shadow after a store of the bytes `[x, x + n)`** (`same`: of its block),
through a pointer based on its parameter (`r`) or not (`o`), noted when `mark`: the bytes join
`wrote` when the pointer is based on the parameter, `split` is set when it may be either (the
exit's answer is then `unsupported`); a read, another block or another shadow change nothing. -/
def ParamShadow.deadMark (pr : ParamShadow) (r o same write mark : Bool) (x n : Nat) :
    ParamShadow :=
  if pr.dead && r && same && write && mark then
    if o then { pr with split := true } else { pr with wrote := ivInsert x (x + n) pr.wrote }
  else pr

/-- One parameter's checks for an access of the bytes `[x, x + n)` of block `blk`, possibly
through a pointer based on the parameter (`r`) and possibly through one not based on it (`o`): the
module's access is one or the other unless its pointer is one the environment produced
(`rootSetsIn`), the environment's may be both (`checkEnvAccess`); a store when `write` (LangRef
"Parameter Attributes"):
* `readnone`/`readonly`: "does not dereference" / "does not write through" this pointer argument,
  and "If a function reads from or writes to a readnone pointer argument" / "writes to a readonly
  pointer argument, the behavior is undefined" (`LangRef c46feed:1817-1831`): such an access based on
  it is UB. A read based on a `writeonly` parameter is not: "understood in the same way as the
  `memory(write)` attribute" (`LangRef c46feed:1833-1841`), it reads poison before the activation's
  write (`Act.unreadAt`);
* `initializes` (`LangRef c46feed:1867-1904`): a store based on it marks the bytes; a load based on
  it reads an unmarked byte of a range as poison: the offsets returned, part of the read's mask;
  memory keeps the byte, so a later read not based on it reads what memory holds (`poisonInits`
  writes nothing). Accesses not based on it touch neither; one that may be either poisons but marks nothing
  (fewer marks, more poison at return);
* `dead_on_*` (`dead`): a store based on it adds the bytes to `wrote`, whatever it stores (an
  atomic or volatile store writes too); one that may be either marks `split` (the exit answers
  `unsupported`). A read changes nothing;
* `noalias` (exact check only, `SemCfg.noaliasExact`): every access to the block updates the
  shadow (`naAccess`).
The new shadow and the offsets to poison, or the violated rule. `mark = false` marks nothing; an
environment write passes `mark = true` (`checkEnvAccess`): its root sets may be both based and not
based, which marks nothing here, and its caller answers `unsupported` for that case (`envMarkSplit`). -/
def ParamShadow.access (pr : ParamShadow) (r o : Bool) (blk x n : Nat) (write mark : Bool) :
    Except String (ParamShadow × List Nat) := do
  if r then
    if pr.readnone then throw "readnone: an access through the parameter"
    if pr.readonly && write then throw "readonly: a store through the parameter"
  let same := blk == pr.blk
  let (pr, pz) :=
    if r && same && !pr.inits.isEmpty then
      if write then
        (if mark && !o then { pr with marked := ivInsert x (x + n) pr.marked } else pr, [])
      else (pr, (List.range n).filterMap fun i =>
        if inInits pr.inits (x + i) && !ivMem (x + i) pr.marked then some (x + i) else none)
    else (pr, [])
  if pr.noalias && same then
    match naAccess r o write x n pr.na with
    | some na => return ({ pr with na }.deadMark r o same write mark x n, pz)
    | none => throw "noalias: a byte modified and accessed both through the parameter and not"
  return (pr.deadMark r o same write mark x n, pz)

/-- `ParamShadow.access` on each shadow of activation `aid`, for an access to block `blk` through
a pointer carrying one of the root sets `cands`: possibly based on the shadow's parameter if some
set has its root, possibly not if some set lacks it. The module's access has its pointer's sets
(`StG.rootSets`: one, or for a pointer the environment produced those it may stand for); the
environment's has every set it may use (`checkEnvAccess`). -/
def ParamShadow.accessAll (aid : Nat) (blk : BlockId) (cands : List (List Root)) (x n : Nat)
    (write mark : Bool) : List ParamShadow → Except String (List ParamShadow × List Nat)
  | [] => .ok ([], [])
  | pr :: prs => do
    let (pr', p1) ← pr.access (cands.any (·.any (Root.isArg aid pr.idx)))
      (cands.any (!·.any (Root.isArg aid pr.idx))) blk x n write mark
    let (prs', p2) ← ParamShadow.accessAll aid blk cands x n write mark prs
    return (pr' :: prs', p1 ++ p2)

/-- `ParamShadow.accessAll` on every live activation (an access counts for each activation it
happens during, LangRef: "during the execution of the function"). -/
def Act.accessAll (blk : BlockId) (cands : List (List Root)) (x n : Nat) (write mark : Bool) :
    List Act → Except String (List Act × List Nat)
  | [] => .ok ([], [])
  | a :: as => do
    let (ps, p1) ← if a.params.isEmpty then pure ([], []) else
      ParamShadow.accessAll a.id blk cands x n write mark a.params
    let (as', p2) ← Act.accessAll blk cands x n write mark as
    return ({ a with params := ps } :: as', p1 ++ p2)

/-- The roots `tags` of a pointer forbid an access of the bytes `[x, x + n)` of its block (a store
when `write`), given the live activations `acts`: the violated rule.
* `inr lo hi` (LangRef `inrange`, `LangRef c46feed:13020-13029`: "loading from or storing to any
  pointer derived from the `getelementptr` has undefined behavior if the load or store would access
  memory outside the half-open range"): unless the window holds `[x, x + n)` (`Root.inrHas`, modulo
  `2^64`);
* `arg a i keep` of an activation `a` that has ended (LangRef `captures`: "accesses that are based
  on the argument and are performed after the function returns (or unwinds) cause undefined
  behavior"): any access under `keep = none`, a store under `read`.
`env` forbids nothing by itself: the roots it stands for are judged instead (`StG.rootSets`). -/
def rootsForbid (acts : List Act) (tags : List Root) (x n : Nat) (write : Bool) : Option String :=
  tags.findSome? fun
    | .inr lo hi =>
      if Root.inrHas lo hi x n then none
      else some "inrange: an access outside the getelementptr's range"
    | .arg a _ keep =>
      match keep with
      | .all => none
      | .read =>
        if write && !acts.any (·.id == a) then
          some "captures(read_provenance): a store through the argument after the call ended"
        else none
      | .none =>
        if acts.any (·.id == a) then none
        else some "captures: an access through the argument after the call ended"
    | .env | .mask .. => none

/-- An activation with nothing to update on an access: no "based on" shadow, no write tracked. -/
def Act.quiet (a : Act) : Bool := a.params.isEmpty && !a.tracksWrites

/-! ## The pointers the environment holds (`St.envHeld`) -/

/-- Root `r`, carried by a pointer the environment holds, may still make one of its accesses UB,
given the live activations `acts`: the root of a parameter of a live activation (its shadow and
its `argmem` right judge the access), or of an ended one whose `captures` withdrew a right
(`rootsForbid`); an `inrange` window: a pointer the environment derives from one it was handed
is still derived from the `getelementptr` (the provenance reading of "based on" through calls and
memory, docs: pointers, "Roots: what a pointer is based on"), so the module's access through a
pointer the environment hands back is judged against it (`LangRef c46feed:13020-13023`), and so is
the environment's write through it (`envCands`); its reads are not (`envCands`: the environment,
which has no UB of its own, stays inside the window of a pointer it may read through; docs: calls,
"Pointers the environment holds"). `env` stands for roots the environment holds already. -/
def Root.envKeeps (acts : List Act) : Root → Bool
  | .arg a _ keep => keep != .all || acts.any (·.id == a)
  | .inr .. => true
  | .env | .mask .. => false

/-- Block `b` exists and has escaped, by the block records `rd` (`HeapReg.recsOf`; at `Mem`,
`Mem.isEscaped`). -/
def recEscaped (rd : BlockId → Option BlockMeta) (b : BlockId) : Bool :=
  ((rd b).map (·.escaped)).getD false

@[simp] theorem recEscaped_meta (mm : Mem) (b : BlockId) : recEscaped mm.meta? b = mm.isEscaped b :=
  rfl

/-- The root sets of the pointers to block `b` that the environment may hold, `held` being
`St.envHeld`: the block's entries (without the mark `Root.env` of an entry held for the current
step only), or, for a block escaped by the records `rd` without any, a pointer with no parameter
root. -/
def heldIn (held : List (BlockId × List Root)) (rd : BlockId → Option BlockMeta) (b : BlockId) :
    List (List Root) :=
  match held.filter (·.1 == b) with
  | [] => if recEscaped rd b then [[]] else []
  | es => es.map (·.2.filter (· != .env))

/-- **The root sets pointer `q` may carry**, the environment holding `held`: its own; for a pointer
the environment produced (`Root.env`), its other roots with those of each pointer the environment
may have derived it from (`heldIn`), since it can derive a pointer to a block only from one it
holds. -/
def rootSetsIn (held : List (BlockId × List Root)) (rd : BlockId → Option BlockMeta) (q : Ptr) :
    List (List Root) :=
  if q.tags.contains .env then
    let base := q.tags.filter (· != .env)
    match heldIn held rd q.blk with
    | [] => [base]
    | hs => hs.map (base ++ ·)
  else [q.tags]

/-- The pointers the environment holds, `held`, after a pointer into block `b` with the roots
`tags` reaches it, `rd` being the block records before it does (`HeapReg.recsOf`) and `acts` the
live activations: the roots that still restrict anything (`Root.envKeeps`) join the entries of
`b`. Nothing changes for a pointer without such a root into a block without entries, which an
escaped block without entries stands for (`heldIn`). The first entry of a block the environment
held already (escaped in `rd`, or one it can name, `named`: `Addrs.named`) comes with `[]`, for
the pointers without a root it held; an entry held for the current step only (`Root.env` first,
`St.envHeld`) does not make the block's entries begin. A static block the environment cannot name
(an `internal` global nothing names) gets no `[]`: it holds no pointer to it without a root. -/
def heldAdd (named : List BlockId) (acts : List Act) (rd : BlockId → Option BlockMeta)
    (held : List (BlockId × List Root)) (b : BlockId) (tags : List Root) :
    List (BlockId × List Root) :=
  let tags := tags.filter (Root.envKeeps acts)
  let tracked := held.any fun e => e.1 == b && e.2.head? != some .env
  if tags.isEmpty && !tracked then held else
  let held :=
    if tracked || !(recEscaped rd b || named.contains b)
    then held else (b, []) :: held
  if held.contains (b, tags) then held else (b, tags) :: held

end

/-! The rest asks for the other threads' activations (`HeapReg`). -/

variable {H : Type} [HeapReg H] {α : Type}

namespace StG

/-- The root sets of the pointers to block `b` that the environment may hold (`heldIn`). -/
def heldOf (s : StG H) (rd : BlockId → Option BlockMeta) (b : BlockId) : List (List Root) :=
  heldIn s.envHeld rd b

/-- The root sets pointer `q` may carry in state `s` (`rootSetsIn`), by the heap's block records
(`HeapReg.recsOf`, interim). -/
def rootSets (s : StG H) (q : Ptr) : List (List Root) :=
  rootSetsIn s.envHeld (HeapReg.recsOf s.mem) q

/-- **The pointers `qs` reach the environment** (arguments it may capture, fragments it can load,
a callback's result, a `ptrtoint`), `rd` being the block records before they do: `St.envHeld` grows by
`heldAdd` with each root set it may carry (`rootSetsIn`: a pointer the environment produced adds
nothing it did not hold), the pointers with a root first, so that a pointer without one into a
block that only now gets entries is recorded too. Nothing changes while no pointer may carry a root
(`StG.tagged`: no parameter root, no `inrange` window was ever made): every pointer then has none.
The blocks the environment can name are the module's (`Addrs.named`). -/
def noteHeld (s : StG H) (rd : BlockId → Option BlockMeta) (qs : List Ptr) : StG H :=
  s.setEnvHeld <| if !s.tagged then s.envHeld else
    let (rooted, plain) := qs.partition (·.tags.any (Root.envKeeps s.liveActs))
    (rooted ++ plain).foldl (init := s.envHeld) fun held q =>
      (rootSetsIn held rd q).foldl (fun held T => heldAdd s.addrs.named s.liveActs rd held q.blk T)
        held

/-- Drop from `St.envHeld` the roots that restrict nothing any more (`Root.envKeeps`), and the
entries of blocks no longer live by the records `rd`; a block whose entries are then all `[]`
needs none (`heldOf`). -/
def pruneHeld (s : StG H) (rd : BlockId → Option BlockMeta) : StG H :=
  let es := (s.envHeld.filter fun e => ((rd e.1).map (·.live)).getD .freed == .alive).foldl
      (init := [])
    fun (acc : List (BlockId × List Root)) (b, T) =>
      let e := (b, T.filter (Root.envKeeps s.liveActs))
      if acc.contains e then acc else e :: acc
  s.setEnvHeld (es.filter fun (b, _) => es.any fun (b', T) => b' == b && !T.isEmpty)

/-- **`ptrtoint` of `q`** (`castVal`): it "always captures address and provenance"
(`LangRef c46feed:13518`), so the environment, given the integer, may access the block: it escapes
(docs: calls, "Escape: what the environment can reach"), and the environment holds a pointer based
on `q`, with `q`'s roots ("A pointer value formed by an `inttoptr` is *based* on all pointer values
that contribute (directly or indirectly) to the computation of the pointer's value",
`LangRef c46feed:3869-3871`). -/
def expose [HeapMem H] (s : StG H) (q : Ptr) : StG H :=
  (s.noteHeld (HeapReg.recsOf s.mem) [q]).setView (s.view.escape q.blk)

end StG

namespace St

@[simp] theorem mem_noteHeld (s : St) (rd : BlockId → Option BlockMeta) (qs : List Ptr) :
    (s.noteHeld rd qs).mem = s.mem := rfl
@[simp] theorem mem_expose (s : St) (q : Ptr) : (s.expose q).mem = s.mem.escape q.blk := rfl

end St

/-- **Activation `a` as an access to the `errno` object judges it**: an access based on one of its
parameters under the union of its `argmem` and `errnomem` rights (`Access.join`), any other under
`errnomem` alone. LangRef's `errnomem` covers "accesses to the `errno` variable"
(`LangRef c46feed:2355`) and `argmem` the accesses "based on pointer arguments", without making the
two kinds disjoint; LLVM's alias analysis adds the right of each kind a location may belong to
(`Analysis/BasicAliasAnalysis.cpp`, `getModRefInfo` of a call). So a function at
`memory(argmem: write)` may store to `errno` through its argument (`clear(&errno)`), and one at
`memory(readwrite, errnomem: none)` may not through any other pointer: `other` never covers the
object. The object's block is the semantics' choice (docs: library functions). -/
def Act.errnoView (a : Act) : Act :=
  { a with mem := a.errnomem, argmem := a.argmem.join a.errnomem }

/-- **The activations `acts` after an access judged under `Act.errnoView`** (`acts'`, in the same
order): each new activation, its shadows and tracked writes, with the rights the view set aside. -/
def Act.unerrno : List Act → List Act → List Act
  | a :: as, a' :: as' => { a' with mem := a.mem, argmem := a.argmem } :: Act.unerrno as as'
  | _, as' => as'

/-- **A kind the `errno` object's block has**: a mutable global, the initial thread's object (the
start link's global), or a block of the C library's family (`Fam.lib`), another thread's object,
which its first step allocates (`initStep`, `IR/Concurrency/Thread.lean`). -/
def Kind.errnoKind : Kind → Bool
  | .global | .heap .lib => true
  | _ => false

/-- **Block `b` holds the running thread's `errno` object** in state `s` (`Addrs.errno`): in the
initial thread, the start link's global; in another thread, its own block, from its first step
(`initStep`); the initial thread's global and the other threads' blocks are another thread's object
to it (C17 6.2.4p4), judged as `other`. The block's kind by the heap's records is one the object
has (`Kind.errnoKind`): a block of another kind is never the object (`St.errnoAt_of_meta`). -/
def StG.errnoAt (s : StG H) (b : BlockId) : Bool :=
  (match s.addrs.errno with
    | some p => p.blk == b
    | none => false) && (HeapReg.recsOf s.mem b).any (·.kind.errnoKind)

/-- With no `errno` object, no block is it. -/
theorem StG.errnoAt_of_none {s : StG H} (h : s.addrs.errno = none) {b : BlockId} :
    s.errnoAt b = false := by
  simp [StG.errnoAt, h]

/-- A block of a kind the `errno` object never has (`Kind.errnoKind`) is never the object. -/
theorem St.errnoAt_of_meta {s : St} {b : BlockId} {k : BlockMeta} (hk : s.mem.meta? b = some k)
    (hg : k.kind.errnoKind = false) : s.errnoAt b = false := by
  simp [StG.errnoAt, HeapReg.recsOf_mem, hk, hg]

/-- A stack block is never the `errno` object. -/
theorem St.errnoAt_of_stack {s : St} {b : BlockId} {k : BlockMeta} (hk : s.mem.meta? b = some k)
    (hst : k.kind = .stack) : s.errnoAt b = false :=
  St.errnoAt_of_meta hk (by rw [hst]; rfl)

/-- State `s` with every activation's rights read as an access to the `errno` object reads them
(`Act.errnoView`). -/
def StG.errnoView {H : Type} (s : StG H) : StG H := s.setActs (s.acts.map Act.errnoView)

/-- **The verdict on an access of the bytes `[x, x + n)` of block `b`** (a write when `write`) in
state `s`, each activation's rights as they stand (`accessCheck` reads them for the access), through
a pointer carrying one of the root sets `cands` (one set, the pointer's, for the
module's access; for the environment's, every set it may use, judged demonically: one that breaks a
rule is enough, `checkEnvAccess`): the violated rule (`rootsForbid` on each set, then
`Act.forbids` per activation and set, then the shadows, `Act.accessAll`), or nothing to update (no
such block, every activation `Act.quiet`), or the block's metadata, the activations with their new
shadows (and, for a write, the bytes it marks written, `Act.noteWrite`), and the offsets of the
unmarked `initializes` bytes a load reads as poison. -/
def accessCheckIn (s : StG H) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (write mark : Bool) : Except String (Option (BlockMeta × List Act × List Nat)) := do
  if let some why := cands.findSome? (rootsForbid (s.liveActsFor cands.flatten) · x n write) then
    throw why
  let some k := HeapReg.recsOf s.mem b | return none
  if s.acts.any (fun a => cands.any fun T =>
      a.forbids (HeapReg.since s.mem) (a.basedOn T) b k write) then
    throw s!"memory(...): the function {if write then "writes" else "reads"} memory it may not \
      access"
  if s.acts.all (·.quiet) then return none
  let (acts, pz) ← Act.accessAll b cands x n write mark s.acts
  return some (k, if write then acts.map (Act.noteWrite (HeapReg.since s.mem) b k x n) else acts,
    pz)

/-- **The verdict on an access of the bytes `[x, x + n)` of block `b`** (a write when `write`) in
state `s` (`accessCheckIn`). An access to the running thread's `errno` object (`StG.errnoAt`) counts
under `errnomem`, and also under `argmem` when based on a parameter, never under `other`: it is
judged with each activation's rights read as `Act.errnoView` reads them (`StG.errnoView`), the
rights then set back (`Act.unerrno`), so that a store to `errno` from a function marked
`memory(readwrite, errnomem: none)` is UB, one under `memory(errnomem: write)` alone is defined, as
is one through an argument under `memory(argmem: write)`, and a read before the function's own
write under `errnomem: write` is poison
(`unreadBytes`, through `accessVerdictIn`). The module's code, the built-ins' areas and the
environment's accesses are all judged here (`checkEffect`, `checkEnvAccess`). -/
def accessCheck (s : StG H) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (write mark : Bool) : Except String (Option (BlockMeta × List Act × List Nat)) :=
  if s.errnoAt b then
    (·.map fun (k, acts, pz) => (k, Act.unerrno s.acts acts, pz)) <$>
      accessCheckIn s.errnoView b x cands n write mark
  else accessCheckIn s b x cands n write mark

/-- **What `accessCheck` answers, `accessCheckIn` answers** in the state it judges in, which has
the same heap, up to the activations' rights. -/
theorem accessCheck_some {s : StG H} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheck s b x cands n w mk = .ok (some r)) :
    ∃ s' : StG H, s'.mem = s.mem ∧
      ∃ acts, accessCheckIn s' b x cands n w mk = .ok (some (r.1, acts, r.2.2)) := by
  unfold accessCheck at h
  split at h
  · cases hc : accessCheckIn s.errnoView b x cands n w mk with
    | error e => rw [hc] at h; cases h
    | ok v =>
      rw [hc] at h
      cases v with
      | none => cases h
      | some v =>
        obtain ⟨k, acts, pz⟩ := v
        cases h
        exact ⟨s.errnoView, rfl, acts, hc⟩
  · exact ⟨s, rfl, r.2.1, h⟩

/-- Outside the `errno` object, `accessCheck` is `accessCheckIn`. -/
theorem accessCheck_of_not_errno {s : StG H} {b : BlockId} (h : s.errnoAt b = false) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w mk : Bool) :
    accessCheck s b x cands n w mk = accessCheckIn s b x cands n w mk := by
  simp [accessCheck, h]

/-- Relaxing the rights `none` changes no root's verdict (`rootsForbid` reads the activations'
ids only). -/
theorem rootsForbid_relaxNone (acts : List Act) (T : List Root) (x n : Nat) (w : Bool) :
    rootsForbid (acts.map Act.relaxNone) T x n w = rootsForbid acts T x n w := by
  have h : ∀ a : Nat, (acts.map Act.relaxNone).any (·.id == a) = acts.any (·.id == a) := by
    intro a; simp [List.any_map, Function.comp_def, Act.relaxNone]
  unfold rootsForbid
  simp only [h]

/-- **State `s` with the activations to which block `b` may be another thread's** (`f`, the heap's
`HeapReg.othersBlock`) **reading every location `readwrite` and no parameter `writeonly`**: the
reading under which `memory(...)`'s exemption of allocas covers another thread's stack block, so that
neither those activations' rights nor a read before their own write judge an access to it
(`StG.exemptUnknown`, `accessVerdict`). -/
def StG.exemptRelax (s : StG H) (f : Nat → BlockId → Bool) (b : BlockId) : StG H :=
  s.setActs (s.acts.map fun a =>
    if f a.mark b then
      { a with mem := .readwrite, argmem := .readwrite,
               params := a.params.map (fun pr => { pr with writeonly := false }) }
    else a)

omit [HeapReg H] in
/-- The relaxation keeps quiet activations quiet: no parameter is added, and none of the relaxed
ones tracks a write. -/
theorem StG.exemptRelax_quiet {s : StG H} (h : s.acts.all (·.quiet) = true)
    (f : Nat → BlockId → Bool) (b : BlockId) : (s.exemptRelax f b).acts.all (·.quiet) = true := by
  simp only [StG.exemptRelax, StG.setActs, List.all_map, List.all_eq_true, Function.comp_def] at h ⊢
  intro a ha
  have ha' := h a ha
  split <;> simp_all [Act.quiet, Act.tracksWrites]

/-- **An access only `memory(...)`'s exemption of allocas could allow, to a stack block of another
thread** (`HeapReg.othersBlock`): some live activation, to which the block may be another thread's,
forbids the access through one of the root sets `cands` by its right, the block not exempt
(`Act.forbids`), or, for a read, would read it as poison before its own write (`Act.restrictsRead`).
LangRef exempts "allocas", "as these effects are not externally observable" (`LangRef
c46feed:2341-2344`): the semantics reads it as the function's own `alloca`s (and its callees'), so
a caller's `alloca` on the same thread is not exempt (exact UB at `St`); whether "allocas" also
covers another thread's, which the letter does not exclude, is not settled. The access is then
judged under the reading that exempts the block (`StG.exemptRelax`, `accessVerdict`), and the step
is `unsupported` once every UB it decides is judged (`checkForeign`, `StG.deferWhy`): the access's
own alignment and liveness, read by the access after the check, come first. Only where nothing else
decides the access: the block alive, not hidden, the bytes `[x, x + n)` in it, and the access check
passing with those activations' rights relaxed (`accessCheck`: roots, the other activations' rights
and `noalias` shadows); an access that breaks one of those keeps its UB. Never at a heap that places
every block (`othersBlock` is `none`; at `Mem`, `checkForeign_mem`). -/
def StG.exemptUnknown (s : StG H) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (write : Bool) : Bool :=
  match HeapReg.othersBlock s.mem with
  | none => false
  | some f =>
    match HeapReg.recsOf s.mem b with
    | some k =>
      k.kind == .stack && k.live == .alive && !k.hidden && decide (x + n ≤ k.size) &&
        (s.acts.any fun a => f a.mark b && cands.any fun T =>
          a.forbids (HeapReg.since s.mem) (a.basedOn T) b k write ||
            !write && a.restrictsRead (HeapReg.since s.mem) ⟨b, 0, T⟩ k) &&
        (match accessCheck (s.exemptRelax f b) b x cands n write false with
          | .ok _ => true
          | .error _ => false)
    | none => false

/-- **The activations `acts` after an access judged in `StG.exemptRelax`** (`acts'`, in the same
order): each new activation, its shadows and tracked writes, with the rights and the parameters'
`writeonly` the relaxation set aside. -/
def Act.unrelax : List Act → List Act → List Act
  | a :: as, a' :: as' =>
    { a' with mem := a.mem, argmem := a.argmem,
              params := List.zipWith (fun pr pr' => { pr' with writeonly := pr.writeonly })
                a.params a'.params } :: Act.unrelax as as'
  | _, as' => as'

/-- `accessVerdict`'s judgement in state `s`: `accessCheck` through the root sets `q` may carry
(`StG.rootSets`: its own; for a pointer the environment produced, those it may stand for, judged
demonically), and for a read the bytes it reads before the write of an activation that restricts
the read to its own writes (`unreadBytes`, through any of the root sets), which only the read sees
poison (`Mem.maskUnread`), beside the unmarked `initializes` bytes, also part of the read's mask and
also kept by memory. A read of the `errno` object (`StG.errnoAt`) restricts by the activations'
`errnomem` rights (`Act.errnoView`): under `errnomem: write` the bytes the function has not written
read poison (LangRef `memory`, "Reading the location prior to writing it results in a poison
value"). -/
def accessVerdictIn (s : StG H) (q : Ptr) (n : Nat) (write mark : Bool) :
    Except String (Option (BlockMeta × List Act × List Nat × List Nat)) := do
  let cands := s.rootSets q
  match ← accessCheck s q.blk q.off.toNat cands n write mark with
  | none => return none
  | some (k, acts, pz) =>
    return some (k, acts, pz, if write then [] else
      cands.flatMap fun T =>
        unreadBytes (HeapReg.since s.mem) { q with tags := T } k q.off.toNat n
          (if s.errnoAt q.blk then acts.map Act.errnoView else acts))

/-- The verdict on an access of `n` bytes at `q` (a write when `write`) in state `s`
(`accessVerdictIn`). An access only `memory(...)`'s exemption of allocas could allow, to another
thread's stack block (`StG.exemptUnknown`), is judged under the reading that exempts it
(`StG.exemptRelax`), the activations' rights then set back (`Act.unrelax`): the step goes on to the
access's own checks, and `checkForeign` notes it `unsupported` for the step's end. At `Mem`,
`accessVerdictIn` (`St.accessVerdict_eq`). -/
def accessVerdict (s : StG H) (q : Ptr) (n : Nat) (write mark : Bool) :
    Except String (Option (BlockMeta × List Act × List Nat × List Nat)) :=
  match HeapReg.othersBlock s.mem with
  | some f =>
    if s.exemptUnknown q.blk q.off.toNat (s.rootSets q) n write then
      (·.map fun (k, acts, pz, ur) => (k, Act.unrelax s.acts acts, pz, ur)) <$>
        accessVerdictIn (s.exemptRelax f q.blk) q n write mark
    else accessVerdictIn s q n write mark
  | none => accessVerdictIn s q n write mark

/-- At `Mem` every block is placed (`HeapReg.othersBlock_mem`): the verdict is `accessVerdictIn`'s. -/
@[simp] theorem St.accessVerdict_eq (s : St) (q : Ptr) (n : Nat) (w mk : Bool) :
    accessVerdict s q n w mk = accessVerdictIn s q n w mk := rfl

/-- The reason a read only a right `none` forbids is UB (`StG.noneRead`): LangRef gives such a read
no consequence, but LLVM 23.1.6 reads a `memory(none)` function as reading nothing (EarlyCSE merges
two calls across a store, `EarlyCSE.cpp:131`; GVN), a recorded reading (docs: readings of LangRef,
"Reads under a memory(...) right none"). -/
def noneReadWhy : String :=
  "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such \
    a function as reading nothing)"

/-- State `s` with its activations' rights `none` read as `read` (`Act.relaxNone`): the state a
read only a right `none` forbids is judged in (`StG.noneRead`, `checkEffect`'s deferred form). -/
def StG.relaxNone {H : Type} (s : StG H) : StG H := s.setActs (s.acts.map Act.relaxNone)

/-- Relaxing the rights `none` keeps an activation quiet (`Act.quiet`: no shadow, no tracked
write; a right `write` stays `write`). -/
theorem Act.quiet_relaxNone (a : Act) : a.relaxNone.quiet = a.quiet := by
  have hw : ∀ x : Access, (x.relaxNone == .write) = (x == .write) := fun x => by cases x <;> rfl
  simp only [Act.quiet, Act.tracksWrites, Act.relaxNone, hw]

/-- Relaxing the rights `none` keeps the activations quiet. -/
theorem StG.relaxNone_quiet {H : Type} {s : StG H} (h : s.acts.all (·.quiet) = true) :
    s.relaxNone.acts.all (·.quiet) = true := by
  simp only [StG.relaxNone, StG.setActs, List.all_map, Function.comp_def, Act.quiet_relaxNone]
  exact h

/-- **A read of `n` bytes at `q` that only a right `none` forbids** in state `s`: the check fails
(`accessVerdict`) and passes once those rights read as `read` (`StG.relaxNone`): no root, no
parameter shadow, no other right forbids it. LangRef's `none`: "No reads or writes to the location
are observed outside the function" (`LangRef c46feed:2341-2342`) gives such a read no consequence,
unlike `read`'s "Writing to the location is immediate undefined behavior" (`:2334-2335`) and
`write`'s poison (`:2339-2340`); LLVM 23.1.6 exploits it (`noneReadWhy`), so the read is UB, after
the step's own checks (`checkRead`, `poisonInits`), which name their reason first: a recorded
reading (docs: readings of LangRef, "Reads under a memory(...) right none"). The reason, or
`none`. -/
def StG.noneRead {H : Type} [HeapReg H] (s : StG H) (q : Ptr) (n : Nat) : Option String :=
  match accessVerdict s q n false true with
  | .error _ =>
    match accessVerdict s.relaxNone q n false true with
    | .ok _ => some noneReadWhy
    | .error _ => none
  | .ok _ => none

/-- No live activation restricts an access through a pointer based on none of their parameters:
each grants `memory(...)`'s `readwrite` to the kinds other than `argmem`, `errnomem` included (the
`errno` object's block, `Act.errnoView`), and keeps no exact
`noalias` shadow (always so with `SemCfg.noaliasExact` off). Unlike `StG.accessFree`, it does not
depend on whether a root exists anywhere in the run (`St.tagged`):
an access through an untagged pointer is then free (`accessVerdict_untagged`). Nor does any track
its writes (`Act.tracksWrites`: no right `write`, no `writeonly` parameter), which every write would
update. -/
def StG.untaggedFree {H : Type} (s : StG H) : Bool :=
  s.acts.all fun a => a.mem == .readwrite && a.errnomem == .readwrite && !a.tracksWrites &&
    a.params.all (!·.noalias)

theorem ParamShadow.access_unbased (pr : ParamShadow) (blk x n : Nat) (w mk : Bool)
    (h : pr.noalias = false) : pr.access false true blk x n w mk = .ok (pr, []) := by
  simp [ParamShadow.access, ParamShadow.deadMark, h]; rfl

theorem ParamShadow.accessAll_unrooted (aid : Nat) (blk : BlockId) (x n : Nat) (w mk : Bool) :
    ∀ prs : List ParamShadow, prs.all (!·.noalias) = true →
      ParamShadow.accessAll aid blk [[]] x n w mk prs = .ok (prs, [])
  | [], _ => rfl
  | pr :: prs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := ParamShadow.accessAll_unrooted aid blk x n w mk prs h.2
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, Bool.not_false,
      ParamShadow.access_unbased pr _ _ _ _ _ h.1, ih]
    rfl

theorem Act.accessAll_unrooted (blk : BlockId) (x n : Nat) (w mk : Bool) :
    ∀ as : List Act, as.all (fun a => a.params.all (!·.noalias)) = true →
      Act.accessAll blk [[]] x n w mk as = .ok (as, [])
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := Act.accessAll_unrooted blk x n w mk as h.2
    have hp := ParamShadow.accessAll_unrooted a.id blk x n w mk a.params h.1
    rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
    simp only [Act.accessAll, ih] at hp ⊢
    cases params with
    | nil => rfl
    | cons pr prs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hp]; rfl

/-- A write leaves an activation that tracks no write as it is. -/
theorem Act.noteWrite_of_not_tracks {a : Act} (h : a.tracksWrites = false)
    (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat) :
    a.noteWrite since b k x n = a := by
  simp [Act.noteWrite, h]

/-- A read that no activation restricts reads no byte as poison. -/
theorem unreadBytes_of_none (since : Nat → BlockId → Bool) (q : Ptr) (k : BlockMeta) (x n : Nat)
    {as : List Act} (h : ∀ a ∈ as, a.restrictsRead since q k = false) :
    unreadBytes since q k x n as = [] := by
  simp [unreadBytes, Act.unreadAt, List.filterMap_eq_nil_iff]
  intro _ _ a ha; simp [h a ha]

/-- `accessCheckIn` on an access through a pointer with no root under activations that restrict
nothing (`StG.untaggedFree`): no rule forbids it and no shadow changes. -/
theorem accessCheckIn_unrooted {s : St} (b : BlockId) (x n : Nat) (w mk : Bool)
    (h : s.untaggedFree = true) :
    accessCheckIn s b x [[]] n w mk = .ok none ∨
      ∃ k, accessCheckIn s b x [[]] n w mk = .ok (some (k, s.acts, [])) := by
  simp only [StG.untaggedFree, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  have hroots : [([] : List Root)].findSome? (rootsForbid s.acts · x n w) = none := by
    simp [rootsForbid]
  have hna : s.acts.all (fun a => a.params.all (!·.noalias)) = true :=
    List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun x hx => by simp [(h a ha).2 x hx]
  unfold accessCheckIn
  simp only [St.liveActsFor_eq, hroots, HeapReg.recsOf_mem, HeapReg.since_mem]
  cases hk : s.mem.meta? b with
  | none => left; rfl
  | some k =>
    have hf : (s.acts.any fun a => [([] : List Root)].any fun T =>
        a.forbids Mem.since (a.basedOn T) b k w) = false :=
      List.any_eq_false.mpr fun a ha => by
        simp [Act.forbids, Act.right, Act.basedOn, (h a ha).1.1.1, Access.allows]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hall : s.acts.all (·.quiet) = true
    · left; simp [hall]; rfl
    · right
      refine ⟨k, ?_⟩
      have hw : s.acts.map (Act.noteWrite Mem.since b k x n) = s.acts :=
        (List.map_congr_left fun a ha => Act.noteWrite_of_not_tracks (h a ha).1.2 _ _ _ _ _).trans
          (List.map_id _)
      simp only [hall, Bool.false_eq_true, ↓reduceIte,
        Act.accessAll_unrooted b x n w mk s.acts hna]
      cases w with
      | true => simp [hw, bind, Except.bind, pure, Except.pure]
      | false => simp [bind, Except.bind, pure, Except.pure]

/-- The `errno` view sets back to the rights it read. -/
theorem Act.unerrno_errnoView : ∀ as : List Act, Act.unerrno as (as.map Act.errnoView) = as
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, Act.unerrno, Act.unerrno_errnoView as]
    rfl

/-- Activations that restrict nothing (`StG.untaggedFree`) restrict nothing under the `errno` view.
-/
theorem StG.untaggedFree_errnoView {s : St} (h : s.untaggedFree = true) :
    s.errnoView.untaggedFree = true := by
  simp only [StG.untaggedFree, StG.errnoView, StG.setActs, List.all_map, List.all_eq_true,
    Function.comp_def, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h ⊢
  intro a ha
  have := h a ha
  simp_all [Act.errnoView, Act.tracksWrites]

/-- **An access through a pointer with no root** under activations that restrict nothing
(`StG.untaggedFree`): no rule forbids it and no shadow changes, whatever roots exist elsewhere in
the run, the `errno` object's block included. -/
theorem accessCheck_unrooted {s : St} (b : BlockId) (x n : Nat) (w mk : Bool)
    (h : s.untaggedFree = true) :
    accessCheck s b x [[]] n w mk = .ok none ∨
      ∃ k, accessCheck s b x [[]] n w mk = .ok (some (k, s.acts, [])) := by
  unfold accessCheck
  split
  · rcases accessCheckIn_unrooted (s := s.errnoView) b x n w mk (StG.untaggedFree_errnoView h)
      with hk | ⟨k, hk⟩
    · left; rw [hk]; rfl
    · right; refine ⟨k, ?_⟩; rw [hk]
      simp only [StG.errnoView, StG.setActs, Functor.map, Except.map, Option.map,
        Act.unerrno_errnoView]
  · exact accessCheckIn_unrooted b x n w mk h

/-- **An access through an untagged pointer** under activations that restrict nothing
(`StG.untaggedFree`): no rule forbids it, no shadow changes, no byte reads poison, whatever roots
exist elsewhere in the run. The local fact behind `checkEffect` being the identity on such an
access (`wp_checkEffect_untagged`, `Spec/Block.lean`). -/
theorem accessVerdict_untagged {s : St} {q : Ptr} (hq : q.tags = []) (n : Nat) (w mk : Bool)
    (h : s.untaggedFree = true) :
    accessVerdict s q n w mk = .ok none ∨
      ∃ k, accessVerdict s q n w mk = .ok (some (k, s.acts, [], [])) := by
  have hr : ∀ k, ∀ a ∈ (if s.errnoAt q.blk then s.acts.map Act.errnoView else s.acts),
      a.restrictsRead Mem.since { q with tags := [] } k = false := by
    intro k a ha
    simp only [StG.untaggedFree, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    split at ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      simp [Act.restrictsRead, Act.right, Act.argOf, Act.basedOn, Act.errnoView, (h a' ha').1.1.2]
    · simp [Act.restrictsRead, Act.right, Act.argOf, Act.basedOn, (h a ha).1.1.1]
  have hc : s.rootSets q = [[]] := by simp [StG.rootSets, rootSetsIn, hq]
  unfold accessVerdict accessVerdictIn
  rw [hc]
  rcases accessCheck_unrooted q.blk q.off.toNat n w mk h with hk | ⟨k, hk⟩
  · left; simp [hk, bind, Except.bind, pure, Except.pure]
  · right
    refine ⟨k, ?_⟩
    cases w with
    | true => simp [hk, bind, Except.bind, pure, Except.pure]
    | false =>
      simp [hk, unreadBytes_of_none _ { q with tags := [] } k _ _ (hr k), bind, Except.bind, pure,
        Except.pure]

/-- `accessCheck_noShadow` for `accessCheckIn`. -/
theorem accessCheckIn_noShadow {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)}
    {n : Nat} {w mk : Bool} (h : s.acts.all (·.quiet) = true)
    {r : Option (BlockMeta × List Act × List Nat)} (hr : accessCheckIn s b x cands n w mk = .ok r) :
    r = none := by
  unfold accessCheckIn at hr
  simp only [St.liveActsFor_eq] at hr
  cases hrf : cands.findSome? (rootsForbid s.acts · x n w) with
  | some why => simp [hrf] at hr; cases hr
  | none =>
    cases hk : s.mem.meta? b with
    | none => simp [hrf, hk] at hr; cases hr; rfl
    | some k =>
      by_cases hf : (s.acts.any fun a => cands.any fun T =>
          a.forbids Mem.since (a.basedOn T) b k w) = true
      · simp [hrf, hk, hf] at hr; cases hr
      · simp [hrf, hk, hf, h] at hr; cases hr; rfl

/-- The `errno` view keeps an activation quiet: a right `write` it reads is `argmem`'s or
`errnomem`'s, which `Act.tracksWrites` counts already (`Access.join` of two rights other than
`write` is not `write`). -/
theorem Act.quiet_errnoView {a : Act} (h : a.quiet = true) : a.errnoView.quiet = true := by
  simp only [Act.quiet, Act.tracksWrites, Act.errnoView, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h ⊢
  refine ⟨h.1, ⟨⟨h.2.1.2, ?_⟩, h.2.1.2⟩, h.2.2⟩
  have h1 := h.2.1.1.2
  have h2 := h.2.1.2
  revert h1 h2
  cases a.argmem <;> cases a.errnomem <;> decide

/-- With every live activation `Act.quiet` (no "based on" shadow, no tracked write), an access
updates nothing: its verdict is a violated rule or `none`. -/
theorem accessCheck_noShadow {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)}
    {n : Nat} {w mk : Bool} (h : s.acts.all (·.quiet) = true)
    {r : Option (BlockMeta × List Act × List Nat)} (hr : accessCheck s b x cands n w mk = .ok r) :
    r = none := by
  unfold accessCheck at hr
  split at hr
  · have hq : s.errnoView.acts.all (·.quiet) = true := by
      simp only [StG.errnoView, StG.setActs, List.all_map, List.all_eq_true,
        Function.comp_def] at h ⊢
      exact fun a ha => Act.quiet_errnoView (h a ha)
    cases hc : accessCheckIn s.errnoView b x cands n w mk with
    | error e => rw [hc] at hr; cases hr
    | ok r' =>
      cases accessCheckIn_noShadow hq hc
      rw [hc] at hr; cases hr; rfl
  · exact accessCheckIn_noShadow h hr

/-- `accessCheck_noShadow` for an access through a pointer. -/
theorem accessVerdict_noShadow {s : St} {q : Ptr} {n : Nat} {w mk : Bool}
    (h : s.acts.all (·.quiet) = true) {r : Option (BlockMeta × List Act × List Nat × List Nat)}
    (hr : accessVerdict s q n w mk = .ok r) : r = none := by
  unfold accessVerdict accessVerdictIn at hr
  cases hc : accessCheck s q.blk q.off.toNat (s.rootSets q) n w mk with
  | error e => simp [hc, bind, Except.bind] at hr
  | ok r' =>
    cases accessCheck_noShadow h hc
    simp [hc, bind, Except.bind, pure, Except.pure] at hr
    exact hr.symm


/-- Some live activation forbids freeing block `b` through one of the pointers `vias` (`none`: not
known), any of which may be the one used (`Act.forbidsFree`, demonic): another thread's
(`HeapReg.foreignFree`, never at `Mem`), or one of the running thread's. -/
def StG.freeForbidden (s : StG H) (b : BlockId) (vias : List (Option Ptr)) :
    Bool :=
  HeapReg.foreignFree s.mem b vias ||
    s.acts.any fun a => vias.any (a.forbidsFree (HeapReg.newer s.mem) b ·)

/-- `StG.freeForbidden` through `via` with each root set it may carry (`StG.rootSets`), or through an
unknown pointer. -/
def StG.freeForbiddenVia (s : StG H) (b : BlockId) : Option Ptr → Bool
  | some q => s.freeForbidden b ((s.rootSets q).map fun T => some { q with tags := T })
  | none => s.freeForbidden b [none]

/-- The pointers a free through `via` may use: `via` with each root set it may carry
(`StG.rootSets`), or an unknown pointer (`StG.freeForbiddenVia`). -/
def StG.freeVias (s : StG H) : Option Ptr → List (Option Ptr)
  | some q => (s.rootSets q).map fun T => some { q with tags := T }
  | none => [none]

/-- **The age test with the blocks the heap cannot place counted new** (`HeapReg.othersBlock`):
what names the rule an exact verdict breaks (`StG.freeWhy`). At `Mem`, `HeapReg.newer`. -/
def StG.placedNewer (s : StG H) : Nat → BlockId → Bool :=
  match HeapReg.othersBlock s.mem with
  | none => HeapReg.newer s.mem
  | some f => fun mark b => HeapReg.newer s.mem mark b || f mark b

/-- **The rule a forbidden free of block `b` through `via` breaks**, for `checkFree`'s message:
another thread's call's `nofreeobj` parameter (`HeapReg.foreignFree` through no pointer, which
only `nofreeobj` answers), or exact `noalias` one it accessed the object through (through the
free's pointers): the free falls inside that call, or after its exit unordered with it
(`Reg.goneFree`);
otherwise the first rule one of the running thread's activations breaks (`Act.freeRule`), a
function's `nofree` only on a block the heap places (`StG.placedNewer`). -/
def StG.freeWhy (s : StG H) (b : BlockId) (via : Option Ptr) : String :=
  if HeapReg.foreignFree s.mem b [] then
    "nofreeobj: an object freed while another thread's call holds it"
  else if HeapReg.foreignFree s.mem b (s.freeVias via) then
    "noalias: a free, not through the parameter, of an object another thread's call accessed \
      through it"
  else freeWhyAt s.acts s.placedNewer b (s.freeVias via)

@[simp] theorem StG.freeWhy_mem (s : St) (b : BlockId) (via : Option Ptr) :
    s.freeWhy b via = freeWhyAt s.acts Mem.since b (s.freeVias via) := rfl

/-- **A forbidden free of block `b` through `via` whose only grounds are a function's `nofree` on a
block whose age the heap cannot judge** (`HeapReg.othersBlock`), read by `checkFree` whatever the
deallocator's family (when it is known, as every caller passes it, the free request decides first
and the reason waits for the end of the thread step: `StG.fnNofreeOnly`, `StG.deferNote`): `b` is
a live heap block, no other thread's `nofreeobj` and no parameter
of the running thread's activations forbids the free (exact rules, UB first), and every
activation whose function `nofree` forbids it counts `b` as older (`HeapReg.newer`) where `b` may
be another thread's: whether it "existed before the call" in happens-before (`LangRef
c46feed:2436-2437`) the heap cannot tell, so the check answers `unsupported` (`checkFree`), never
UB. Never at a heap that places every block (`othersBlock` is `none`; at `Mem`,
`St.freeAgeUnknown_eq`). -/
def StG.freeAgeUnknown (s : StG H) (b : BlockId) (via : Option Ptr) : Bool :=
  match HeapReg.othersBlock s.mem with
  | none => false
  | some f =>
    (match HeapReg.recsOf s.mem b with
      | some k => (match k.kind with | .heap _ => true | _ => false) && k.live == .alive
      | none => false) &&
      !HeapReg.foreignFree s.mem b (s.freeVias via) &&
      s.acts.all fun a => (s.freeVias via).all (fun v => !a.paramForbidsFree b v) &&
        (!(a.nofree && !HeapReg.newer s.mem a.mark b) || f a.mark b)

@[simp] theorem St.freeAgeUnknown_eq (s : St) (b : BlockId) (via : Option Ptr) :
    s.freeAgeUnknown b via = false := rfl

/-- **Some rule whose breach LangRef makes UB forbids freeing block `b` through `via`**: another
thread's `nofreeobj` or exact `noalias` (`HeapReg.foreignFree`), or a parameter of one of the
running thread's activations (`Act.paramForbidsFree`), through any pointer the free may use
(`StG.freeVias`). Not the function's `nofree`. -/
def StG.freeRuleForbids (s : StG H) (b : BlockId) (via : Option Ptr) : Bool :=
  HeapReg.foreignFree s.mem b (s.freeVias via) ||
    s.acts.any fun a => (s.freeVias via).any (a.paramForbidsFree b ·)

/-- The reason a free that only a function's `nofree` forbids is UB (`checkFree`'s callers, after
the free's own checks): the attribute says the function "does not free any memory allocation which
existed before the call" (`LangRef c46feed:2435-2437`), and no sentence gives a consequence to
breaking it, but LLVM 23.1.6 exploits it, a recorded reading (docs: readings of LangRef, "Frees only
a function's nofree forbids"): an argument of a `nofree` function "cannot be freed"
(`Value::canBeFreed`, `Value.cpp:851-856`), so a pointer dereferenceable at its entry stays
dereferenceable (`Loads.cpp:42`), and SimplifyCFG hoists a load of it above the free. -/
def fnNofreeWhy : String :=
  "nofree: a function frees memory that existed when it was called (LLVM reads such memory as \
    never freed)"

/-- The reason a free that only a function's `nofree` forbids is `unsupported` when the heap cannot
place the block against the activation's entry (`StG.freeAgeUnknown`: a block another thread may
have made): whether it "existed before the call" is then not decided. -/
def fnNofreeAgeWhy : String :=
  "nofree: a function frees a block another thread may have made, whose age against the call the \
    heap cannot judge"

/-- **A deferred refusal**: `unsupported` with the reason `why`, raised after the step's decided
UB; otherwise `v` (the thread step's, `raiseDeferred`). A free that only a function's `nofree`
forbids and a built-in's read only a right `none` forbids are UB, raised in their place after the
request's own checks (`Libc.freeChecked`, `realloc`, `Eh.release`, `Libc.readNone`; LLVM's
readings, docs: readings of LangRef, "Frees only a function's nofree forbids"). -/
def fnNofreeAfter {α : Type} (why : Option String) (v : α) : MG H α :=
  match why with
  | some w => unsupported w
  | none => pure v

/-- **A free of block `b` through `via` that only a function's `nofree` forbids** in state `s`: some
live activation forbids it (`StG.freeForbiddenVia`), and no rule whose breach LangRef makes UB does
(`StG.freeRuleForbids`), and the heap places the block against the activation's entry (not
`StG.freeAgeUnknown`, which `checkFree` notes `unsupported` for the end of the thread step). Whether
the free itself is valid is the free request's to decide (`Mem.free`, the guessing heap's log
check): `checkFree`'s callers throw `fnNofreeWhy` after it, UB either way, a reading that follows
LLVM 23.1.6 (`Value::canBeFreed`, `Value.cpp:851-856`; docs: readings of LangRef, "Frees only a
function's nofree forbids"). -/
def StG.fnNofreeOnly (s : StG H) (b : BlockId) (via : Option Ptr) : Bool :=
  s.freeForbiddenVia b via && !s.freeRuleForbids b via && !s.freeAgeUnknown b via



/-! ## The callback cut

(docs: calls, "Environment actions and callbacks"; calls, "Callbacks within the declared
attributes") -/

/-- The limits of the external calls whose callbacks the running thread is in (`Act.ext`), with
their activations' ids, innermost first. -/
def StG.extLimits (s : StG H) : List (Nat × ExtLimits) :=
  s.acts.filterMap fun a => a.ext.map (a.id, ·)

/-- The label of the callback cut, the named assumption a cut run breaks (`Outcome.cut`;
`llvm2lean-run --assumptions`): an external call's callbacks stay within its declared attributes. -/
def callbackCutLabel : String := "callbacks-within-attributes"

/-- The reason of a callback cut: the label, then what the callback did. -/
def cutWhy (what : String) : String := s!"{callbackCutLabel}: {what}"

/-- **A free of block `b` that a live external call's limits forbid** (the callback cut, `StG.extLimits`):
`b` is the object of a `nofreeobj` argument of the call ("the underlying object of the argument
cannot be freed during the execution of the function", `LangRef c46feed:1595-1596`); or the call is
`nofree` and `b` existed when it began (not made since its mark, `HeapReg.newer`; LangRef
`nofree`: the function "does not free any memory allocation which existed before the call",
`LangRef c46feed:2435-2437`). The running thread is in a callback of that call, which is part of
the call, so the free breaks the call's declared attribute, which the environment respects (the
named assumption `callbacks-within-attributes`): the run is cut. The reason, or `none`. -/
def StG.extFreeCut? (s : StG H) (b : BlockId) : Option String :=
  if s.extLimits.any fun (_, L) => L.objs.contains b then
    some (cutWhy "a callback frees the object of a nofreeobj argument of the external")
  else if s.extLimits.any fun (_, L) => L.attrs.nofree && !HeapReg.newer s.mem L.mark b then
    some (cutWhy "a callback frees memory that existed when the nofree external was called")
  else none

/-- **A step that may synchronise in a callback of a live `nosync` external call** (the callback
cut), in a module that may run another thread (`threads`, `Module.mayRunThreads`): an atomic access
or fence whose ordering may synchronise (`Atomic.maySync`), which the caller checks. Under LangRef's
`nosync`, "synchronization is considered possible in the presence of `atomic` accesses that enforce
an order" (`LangRef c46feed:2552-2554`), which the call's declared `nosync` excludes, and the
callback is part of the call; in a module that cannot run another thread, no step communicates with
one, and the run goes on (the reading of the module's own `nosync`). Its call site is the `nosync`
judgement at the end of the instruction's step (`nosyncLate`), after the access's own checks and
before that judgement's `unsupported`. The external's limits also make its activation `nosync` (`Act.pushExt`), so a
judgement that reads the activations treats it as the module's. The reason, or `none`. -/
def StG.extSyncCut? (s : StG H) (threads : Bool) : Option String :=
  if threads && s.extLimits.any (·.2.attrs.nosync) then
    some (cutWhy "a callback's atomic access or fence may synchronise, under the nosync external")
  else none

/-- `StG.extFreeCut?` for a free through `p`: nothing for null, poison or a pointer without
provenance (no block is freed, or the free's own checks decide). `Libc.realloc` reads it from the
state before its copy and raises it after the reallocation's own checks. -/
def StG.extFreeCutAt? (s : StG H) : PPtr → Option String
  | .val q => if q ≠ Ptr.null then s.extFreeCut? q.blk else none
  | _ => none

/-- **The `nofree` check** before freeing block `b` through the pointer `via` (`free`, `delete`,
`realloc`'s free, the C++ runtime's; `none` when the pointer is not known) with the deallocator of
family `fam` (`none` when not known), when an active activation forbids the free
(`Act.forbidsFree`, through a pointer with any root set `via` may carry, `StG.rootSets`; another
thread's `nofreeobj` included, `StG.freeForbidden`, LangRef c46feed:1578-1616):
1. with the family known and no rule whose breach is UB (`StG.freeRuleForbids`: only a function's
   `nofree` forbids it, `StG.fnNofreeOnly`), nothing here but the note: the caller runs the free
   request, whose own checks decide its UB and name their reason (`Mem.free`: a double free, a
   pointer inside its block, another family or kind; the guessing heap's log check), then answers
   UB (`fnNofreeWhy`: LLVM's reading of a function's `nofree`, `Libc.freeGuard`'s
   result, `Eh.release`; docs: readings of LangRef, "Frees only a function's nofree forbids"); on a
   block whose age the heap cannot judge (`StG.freeAgeUnknown`), the note `fnNofreeAgeWhy`,
   `unsupported` at the end of the thread step (`StG.deferNote`);
2. with the family not known, `unsupported` when its only grounds are a function's `nofree` on a
   block the heap cannot place (`StG.freeAgeUnknown`);
3. otherwise UB, with the rule it breaks (`StG.freeWhy`: a parameter's or another thread's rule,
   of any activation, first).
Allowed, the free is noted for the other threads' activations to judge later
(`HeapReg.freeNote`: a parameter or function `nofree` at their exit, the `nofreeobj` of one entered
later), nothing at `Mem`. -/
def checkFree (b : BlockId) (via : Option Ptr := none) (fam : Option Fam := none) :
    MG H Unit := do
  let s ← get
  if s.freeForbiddenVia b via then
    if fam.isSome && !s.freeRuleForbids b via then
      if s.freeAgeUnknown b via then
        modify fun t => { t with deferWhy := t.deferWhy <|> some fnNofreeAgeWhy }
      HeapReg.freeNote [(b, s.freeVias via)]
    else if s.freeAgeUnknown b via then unsupported fnNofreeAgeWhy
    else ub (s.freeWhy b via)
  else HeapReg.freeNote [(b, s.freeVias via)]

/-! ## The other threads' activations

(docs: threads and GPU launches, "A call's own allocas across threads") -/

/-- The reason an access only `memory(...)`'s exemption of allocas could allow, to another thread's
stack block, is `unsupported` (`StG.exemptUnknown`). -/
def exemptWhy : String :=
  "memory(...): an access to another thread's stack block, which LangRef's exemption of allocas \
    may or may not cover"

/-- State `s` with `why` noted for the end of the thread step (`StG.deferWhy`), after a reason
noted before it. -/
def StG.deferNote (s : StG H) (why : String) : StG H := { s with deferWhy := s.deferWhy <|> some why }

/-- **Another thread's live `dead_on_*` parameter that a write through a pointer carrying one of
the root sets `cands` to block `b` may be based on**, `others` the other threads' live activations
(`HeapReg.liveActs` of none: the registry's; none at `Mem` and over the guessing heap): LangRef
poisons at the call's exit "any memory written through the pointer during the execution of the
function" (`LangRef c46feed:1929-1934`), another thread's writes included, but the call's record
is its own thread's (`ParamShadow.wrote`), which another thread's write does not reach. -/
def foreignDeadWrite (others : List Act) (b : BlockId) (cands : List (List Root)) : Bool :=
  others.any fun a => a.params.any fun pr =>
    pr.dead && pr.blk == b && cands.any (·.any (Root.isArg a.id pr.idx))

/-- The reason another thread's write based on a live `dead_on_*` parameter is `unsupported`
(`foreignDeadWrite`). -/
def deadForeignWhy : String :=
  "dead_on_return/dead_on_unwind: another thread writes through a pointer based on the parameter \
    during the call, which the call's record of the bytes written through it does not hold"

/-- **The other threads' activations judge an access** of the running thread, `s` the state
before it, to the bytes `[x, x + n)` of block `b` through a pointer carrying one of the root sets
`cands` (a write when `write`): their `noalias` parameters (LangRef `noalias`, "This restriction
also applies to accesses from other threads", `LangRef c46feed:1523-1527`), through the heap's
hook (`HeapReg.foreignAccess`): UB on a violated rule, otherwise their shadows updated in the
heap. A call is live from the step that enters it to the step that pops it: an access scheduled in
between neither happens before the entry nor after the exit, so it is judged as LangRef has it;
one unordered with them but scheduled outside is judged by the registry's clocks, at the entry or
against the ended call (`RegEntry.enter`, `Reg.goneAccess`, `IR/Concurrency/Registry.lean`).
Then an access only the exemption of allocas could allow to another thread's stack block
(`StG.exemptUnknown`) is noted `unsupported` for the end of the thread step (`StG.deferNote`,
`raiseDeferred`), after the access's own checks and every other UB of the step, the access judged
meanwhile under the reading that exempts the block (`accessVerdict`); with `now` (the
environment's accesses, `checkEnvAccess`, which the reading does not judge) it is `unsupported` at
once. So is a write based on another thread's live `dead_on_*` parameter (`foreignDeadWrite`).
Nothing at `Mem` (`checkForeign_mem`). -/
def checkForeign (s : StG H) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (write : Bool) (now : Bool := false) : MG H Unit := do
  match HeapReg.foreignAccess s.mem b x cands n write with
  | .error why => ub why
  | .ok h? =>
    if s.exemptUnknown b x cands n write then
      if now then unsupported exemptWhy else modify (·.deferNote exemptWhy)
    if foreignDeadWrite (HeapReg.liveActs s.mem []) b cands && write then
      if now then unsupported deadForeignWhy else modify (·.deferNote deadForeignWhy)
    match h? with
    | none => pure ()
    | some h => modify (·.setMem h)

@[simp] theorem checkForeign_mem (s : St) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w now : Bool) : checkForeign s b x cands n w now = pure () := rfl

/-- **The thread step's deferred refusal** (`StG.deferWhy`): `unsupported` with the reason noted, else
`v`. Run at the end of a thread step (`tstep`, `rstep`), after every UB the step decides and the
registry's verdicts (`fnNofreeAfter`). -/
def raiseDeferred {α : Type} (v : α) : MG H α := do
  fnNofreeAfter (← get).deferWhy v

/-- **Blocks of the running thread's stack freed** (`bs k`, `k` the thread's stack): every frame's
blocks and every pending call's `byval` copies at `pthread_exit`, the one stack end that frees
(POSIX ends the thread's automatic objects with it; `freeThreadStack`). UB if another thread's live
activation forbids it (`HeapReg.foreignFree`): its `nofreeobj` parameter on one of them (LangRef
`nofreeobj`, `LangRef c46feed:1594-1606`), or an exact `noalias` one that accessed it. The other
stack ends (a frame's pop, `llvm.stackrestore`, `llvm.lifetime.end`, a `byval` copy's end) leave
their blocks dead, which LangRef does not call a free (`LangRef c46feed:24666-24668`), and are not
judged. The stack is freed through no pointer, so none based on a parameter: a parameter's `nofree`
does not forbid it ("it is still possible to free the underlying object through a pointer that is
not based on the argument", `LangRef c46feed:1578-1590`). The running thread's own activations are
not asked here: `freeThreadStack` asks them itself. Skipped when no other thread's activation
limits frees (`HeapReg.quiet`); allowed, the frees are noted for the other threads' activations
(`HeapReg.freeNote`, as `checkFree`'s), unless `note` is off; nothing at `Mem`
(`checkStackFree_mem`). -/
def checkStackFree (bs : Stack → List BlockId) (note : Bool := true) : MG H Unit := do
  let s ← get
  if !HeapReg.quiet s.mem &&
      (bs s.stack).any fun b => HeapReg.foreignFree s.mem b [some ⟨b, 0, []⟩] then
    ub (if (bs s.stack).any fun b => HeapReg.foreignFree s.mem b [] then
        "nofreeobj: a stack object freed while another thread's call holds it"
      else "noalias: a stack object freed while another thread's call accessed it through an \
        exact noalias parameter")
  else if note then HeapReg.freeNote ((bs s.stack).map fun b => (b, [some ⟨b, 0, []⟩]))
  else pure ()

@[simp] theorem checkStackFree_mem (bs : Stack → List BlockId) (note : Bool := true) :
    (checkStackFree bs note : M Unit) = pure () :=
  SemM.ext fun _ _ => by cases note <;> rfl

/-- Some active activation is `nocallback`. The semantics does not consult it: `nocallback` on a
defined function "has no effect" (LangRef `nocallback`), and the environment's callbacks are
removed by the external call's own attribute only (`FnAttrs.envAllowed`, `beginExit`). Kept for
`Progress/Rule2.lean` (`noDivSO_callbacksForbidden`). -/
def callbacksForbidden : MG H Bool := do return (← get).acts.any (·.nocallback)


end LLVM2Lean.IR
