import Std.Data.HashSet
import LLVM2Lean.IR.Sem.Havoc
import LLVM2Lean.IR.Sem.Libc
import FVM.Core.Effects.EnvFrame
import FVM.Core.Trace.Step

/-!
# Environment frames: actions and callbacks (docs: calls, "Environment actions and callbacks")

Every external call is an environment frame (`envStep`, `Sem/Env.lean`). One that is neither a
built-in (`Decl.builtin?`) nor a C++ runtime function (`Eh.Fn.ofDecl?`) steps by `EnvFrame.step`:
each step does the memory effect of `Sem/Havoc.lean` (escape, then havoc), then one
**action**, an environment answer decoded by the Core's decoder at LLVM's allowed set and fallback
(`FnAttrs.envDecode`):

| action | effect | removed by |
|---|---|---|
| `ret` | return a value (`envResult`), emit `extCall` unless `memory(...)` excludes writes | `noreturn` |
| `unwind` | an exception leaves the call (`unsupported`: not modelled) | `nounwind` |
| `exit` | `exit` with an environment status: the exit handlers run, then `Outcome.exit` | `willreturn` |
| `abort` | `Outcome.trap` | `willreturn` |
| `spin` | a silent step of the environment: the frame steps again; forever is divergence | `willreturn` |
| `callback` | call an exported function with environment arguments; the frame is suspended and resumes afterwards (`EnvFrame.resume`) | `nocallback` |

A disallowed action falls back to `ret`; under `noreturn` to `abort`, under `willreturn` too to
`unwind`, and with `nounwind` as well to `none`, which is UB (`FnAttrs.envFallback`). So the
decoder is total and onto the allowed set (`FnAttrs.envDecode_*`). One answer decides the action
whatever the attributes, so two programs that differ only in inferred attributes read the
environment at the same positions (docs: semantics, "Environment answers and their positions"). The
zero oracle returns at once, writing nothing but the poison its return writes (unmarked
`initializes` bytes, `dead_on_return` memory: `envRelease`, `exitParams`), with value `0` (a
pointer: null), or, when the return attributes forbid that value, the replacement `envVal` and
`envResult` give (a `range`'s lower bound, a value outside the `nofpclass` classes, a fresh block).

**The Core's frame.** The step and the resume are the Core's (`EnvModel`,
`FVM/Core/Effects/EnvFrame.lean`) at LLVM's model (`envModel`): `EnvFrame.step_eq_envModel`,
`EnvFrame.resume_eq_envModel`.

**Callbacks** (a callback pushes a real frame; docs: calls, "Callbacks"). The environment can call
the defined functions of external linkage, those whose address has escaped, and those a live
environment frame holds (`exportedFns`): the functions it can name (`Addrs.named`) escape at every
environment step, an `internal` or `private` one only when its address reaches the environment (an
argument it may capture, or whose address it may keep, `addrFnBlocks`; a pointer stored where it
can load it), and an argument of a live external call is a target while that call runs, its
callbacks and the external calls they make included (`envHold`). The
callee is a real frame
pushed by the machine, so its events, memory effects and UB are the module's. Its arguments are
environment values (`envVal`) that the callee's parameter attributes allow, and all of them: the
environment is UB-free, so it never passes poison to a `noundef` parameter, nor a pointer that is
not dereferenceable to a `dereferenceable` one. A pointer argument is null, a pointer into an
escaped block or into a block a live environment frame holds, at any offset, or a pointer into a
fresh block of environment-owned memory (`freshEnvBlock`): the environment cannot forge
provenance, but it owns memory the module has never seen. A callback's result is handed to the environment, so its pointers escape
(`EnvFrame.resume`). An exception unwinding out of a callback into the environment is
`unsupported`. Only the frame's own `nocallback` (declaration met with call site) removes
callbacks: on a defined function the attribute "has no effect" (LangRef), so an active
`nocallback` definition does not forbid them. A callback is part of the call, and an external
respects its declared attributes (the named assumption `callbacks-within-attributes`): while the
call's callbacks run, its limits act as an activation (`ExtLimits`, `Act.pushExt`), and a callback's
step that breaks one is cut (`Outcome.cut`): under its `norecurse`, a callback into an active
function is not made (`extTargetCut`) and a second call of the external is cut
(`StG.extReentryCut?`); under its `nofree`, a free of a block that existed when it began, and a
free of the object of a `nofreeobj` argument (`StG.extFreeCut?`); under its `nosync`, in a module
that may run another thread, an atomic access or fence that may synchronise (`StG.extSyncCut?`,
called by the `nosync` judgement at the end of the instruction's step, `nosyncLate`; an external
call in the callback is `nosync` too, `FnAttrs.underExt`). A callback that closes a cycle of the
call graph through a `norecurse` function of the module is UB, LLVM's reading (`callbackNorecWhy`,
docs: readings of LangRef, "norecurse cycles on the call stack"), before its refusals. A callback is
`unsupported` (`callbackRefused?`) when its callee's declaration does not bound it within the
external's `memory(...)` or `willreturn` (`callbackFits`), and during a call with a `noalias`,
`readonly`, `readnone` or `nofree` pointer argument, whose rule the callback is not judged
against. An active C++ `main`
is never a target (`cxxMainCut`, the named assumption `cxx-main-not-called`).

**Results** are environment values too (`envResult`): poison unless the declaration's return is
`noundef`, and otherwise in its `range` and outside its `nofpclass` classes; a pointer is null, a
pointer into an escaped block or into a fresh block of environment-owned memory, which the return
attributes allow (`nonnull`, `align`, `dereferenceable`), as a callback's pointer argument
(`envVal`). A `noalias` result is an allocator's (LangRef: the function "acts like a system memory
allocation function"): null or a fresh writable block, of at least the `allocsize` bytes, aligned
only as the return's `align` asks, which has not escaped (the caller's, until the module passes
it on) and which the module may `free` when the declaration's family (`"alloc-family"`) is
`malloc` (`envAllocKind`). An `allockind("alloc,…")` result, with or without `noalias`, is null or
a new block at offset `0`, never poison, zeroed under `zeroed` (escaped without `noalias`); a
non-null `allockind("realloc")` result, and the return of an `allockind("free")` external with a
non-null pointer argument, are `unsupported` (their `allocptr` argument is not modelled). Without either, an
`allocsize` result is null or points to at least its bytes. A pointer result may be based on what
the external got in the step, even one that writes nothing (an identity function): it is decoded
against what the environment holds during the step (`markStepOnly`, `StG.settleHeld`). The call
site's return attributes are obligations of the module (`fnResume`): a call site `noundef` on a
poison result is UB.

**Exit** (C17 7.22.4.4, Itanium ABI §3.3.6): `exit`, from the built-in or the environment, and the
return of the entry function (into the start frame `EnvFrame.start` at the bottom of every run)
run the handlers `__cxa_atexit` registered, latest first, as callbacks of the frame
(`beginExit`, `exitStep`); `abort`, a trap and `std::terminate` run none.

**C++ exception objects** the runtime holds (caught ones, `St.eh`) are reachable by the
environment: their thrown values are havocked and their pointees escape (`envExcEffects`,
`excRoots`), never their header, and the environment never frees them.

**What an external call's arguments give the environment** (`capturedBlocks`,
`writableArgBlocks`, `envHold`): every pointer argument's block is an argument block for `argmem`
unless the declaration's parameter is `readonly`/`readnone`; it escapes unless the parameter's
`captures(...)` excludes provenance (`Captures.escapes`); the pointers stored in it escape in any
case (the callee may load them: `captures` restricts only the argument itself), at every step,
since a callback may have stored new ones.
**An argument that does not escape is held while the call runs**
(`envHold`, `St.envHeld`): "an argument that does not capture provenance effectively provides the
callee a new pointer with the same address and a derived provenance, … but all access permissions
are removed once the function returns (or unwinds)" (`LangRef c46feed:3914-3917`). The call's first
step pushes an activation of the frame (`Act.isEnvFrame`) and records each such argument under a
frame root `arg fa i k` (`k`: what the environment may do through it, `ParamAttrs.envAccess`);
the held set is the process's, so the external calls its callbacks make, and other threads', see
it too (`envHeldBlocks`). A held block is scanned and a havoc candidate at every environment step
while the frame runs, written under `other: write` when its holder lets the environment write,
handed out by `envPtr` and called back if it is a function. A pointer the environment derives from
it carries the frame's root `arg fa i none` (`frameRootsOf`): when the frame returns, its entries
go and its activation is popped (`envRelease`), so an access through such a pointer is then UB
(`rootsForbid`), whoever stored it. A frame that ends with its thread (`pthread_exit` in a
callback) ends its activation with the thread's, which also revokes them. These declaration attributes are guarantees about the
environment, modelled here, so the boundary check skips them (`ParamAttrs.forEnv`).

**An `initializes` argument** (`LangRef c46feed:1867-1886`) gets a shadow at the call's first step,
on an activation of its own below the one that holds the arguments (`envInits`, `Act.envInit`,
`envHold`), and the frame's accesses through the argument carry its root (`StG.frameArgs`): the
environment's stores through it, and its callbacks' stores through a pointer it derived from it,
mark their bytes (`checkEnvAccess`, `ParamShadow.access`), and its loads of an unmarked byte read
poison. At the normal return the bytes no such store marked are written poison (undef in LangRef;
`envRelease`, `poisonInitializes`; docs: readings of LangRef, "undef read as poison"); during the
call, and when it does not return, they keep what was stored in them.

**What the environment does is judged against the live activations** (`checkEnvStep`): its frees
and writes, seen after the fact, and its reads, which are not seen and so are judged demonically,
each through every pointer it may have used: the call's arguments, and the pointers it holds
(`St.envHeld`), gathered from what reached it at earlier steps and calls of externals that may
write, so may keep them (captured arguments, fragments it could load, callback results,
`ptrtoint`), each with the root sets it may carry (`rootSetsIn`: a pointer the environment
produced stands for those it holds). Location kinds no block holds (`inaccessiblemem`, `errnomem`)
are judged on the call's `memory(...)` (`kindExcluded?`), and synchronization on its `nosync` and
`memory(...)` (`FnAttrs.maySync`), demonically too: neither is seen. A read that only a live
activation's right `none` forbids, of a block (`envReadNoneOnly?`) or of a location kind, is UB,
LLVM's reading (`noneReadWhy`): LangRef gives a read under `none` no consequence, but LLVM reads
such a function as reading nothing; a write it forbids is UB. A
write that only the call's `errnomem: write` right allows is `unsupported` (`errnoOnlyBlocks`)
where the running thread has no `errno` object (an unlinked module, a thread of a GPU launch):
which escaped block holds it is not modelled. Where it has one (`Addrs.errno`), that right lets the call
write the object alone (`envErrnoEffect`), the havoc writes other blocks under `other` only
(`FnAttrs.forHavoc`), and the live activations judge the object's change under their `errnomem`
(`StG.errnoAt`, `envCands`). Every
`unsupported` of a step comes after every rule the step breaks has been judged UB: one that the
standard decides is never hidden. The judgement over-approximates in places,
among them the block-level escape flag (docs: calls, "Escape: what the environment can reach";
calls, "The environment's approximate root sets").

**Not modelled, and `unsupported`:** an aggregate, vector or byte value, or a pointer of an
address space other than 0, that the environment gives (an external call's result, a callback's
argument: `envVal`); unwinding environments.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

/-! ## Arguments -/

section
variable [Who]

/-- Whether the provenance dimension lets the callee keep a pointer. Read-only provenance
counts as full escape because the escape flag does not distinguish reads from writes. -/
def Captures.escapes (c : Captures) : Bool := c.provenance != .none

/-- A declaration's parameter attributes as boundary checks: `captures`, `readonly`, `writeonly`,
`readnone`, `nofree`, `nofreeobj` and `initializes` are guarantees about the environment, which the
environment frame models (`capturedBlocks`, `writableArgBlocks`, `envInits`) or which only
remove environment choices (ignoring them is an over-approximation), so they are not checks. -/
def ParamAttrs.forEnv (a : ParamAttrs) : ParamAttrs :=
  { a with captures := .all, readonly := false, writeonly := false, readnone := false,
           nofree := false, nofreeobj := false, initializes := [] }

/-- **A declaration's parameter attributes at its environment frame's exit** (`exitParams`), the
frame's `memory(...)` being `mem`: its `dead_on_*` kept only when the environment may write through
the argument, neither `readonly` nor `readnone` (`LangRef c46feed:1817-1831`) and `memory(...)`
letting `argmem` be written (`:2348-2349`). The frame poisons the whole extent (`poisonParam`), the
bytes one legal environment writes through the pointer; an environment that may not write through it
writes none, and LangRef poisons only "memory written through the pointer" (`:1929-1934`). -/
def ParamAttrs.envDead (mem : MemEffects) (a : ParamAttrs) : ParamAttrs :=
  if a.readonly || a.readnone || !mem.argmem.allows true then
    { a with deadOnReturn := false, deadOnUnwind := false }
  else a

/-- The blocks of the pointer leaves of the arguments whose parameter attributes satisfy `p`. -/
def argBlocksWhere (p : ParamAttrs → Bool) (params : List ParamAttrs) (args : List Val) :
    List BlockId :=
  args.zipIdx.flatMap fun (vi : Val × Nat) =>
    if p (paramAt params vi.2) then vi.1.ptrBlocks else []

/-- The blocks an external call's arguments let the environment capture. -/
def capturedBlocks (params : List ParamAttrs) (args : List Val) : List BlockId :=
  argBlocksWhere (·.captures.escapes) params args

/-- The argument blocks of `argmem`: pointer arguments not declared `readonly`/`readnone` (LangRef:
the callee does not write through such a pointer). -/
def writableArgBlocks (params : List ParamAttrs) (args : List Val) : List BlockId :=
  argBlocksWhere (fun a => !a.readonly && !a.readnone) params args

end

theorem mem_argBlocksWhere {p : ParamAttrs → Bool} {params : List ParamAttrs} {args : List Val}
    {b : BlockId} (h : b ∈ argBlocksWhere p params args) :
    ∃ i v, args[i]? = some v ∧ b ∈ Val.ptrBlocks v ∧ p (paramAt params i) = true := by
  simp only [argBlocksWhere, List.mem_flatMap] at h
  obtain ⟨⟨v, i⟩, hvi, hb⟩ := h
  split at hb
  · rename_i hp
    exact ⟨i, v, List.mem_zipIdx_iff_getElem?.mp hvi, hb, hp⟩
  · cases hb

/-- **`captures(none)` keeps a block from escaping**: a block every argument pointing into which
is declared `captures(none)` (or `captures(address)`) is not captured by the call. -/
theorem not_mem_capturedBlocks {params : List ParamAttrs} {args : List Val} {b : BlockId}
    (h : ∀ i v, args[i]? = some v → b ∈ Val.ptrBlocks v →
      (paramAt params i).captures.escapes = false) :
    b ∉ capturedBlocks params args := fun hb => by
  obtain ⟨i, v, hv, hb, hp⟩ := mem_argBlocksWhere hb
  rw [h i v hv hb] at hp
  cases hp

/-! ## Environment values -/

section
variable [Who]

/-- **`n` bytes of data from one environment answer `k`**: byte `i` is digit `i` of `k` in base
256, so the answers reach every content of `n` bytes, and `0` gives zero bytes. A pointer loaded
from them has no provenance, as from a declared global's environment bytes (`Val.ofEnv`). -/
def envFillBytes (n k : Nat) : List Byte :=
  (List.range n).map fun i => .ofBits (BitVec.ofNat 8 (k / 256 ^ i))

/-- A fresh block of environment-owned memory of `size` bytes, aligned to `align` (16 by default),
at the address that the environment answer `c` decodes to (`Mem.alloc`; `oom` if none is
admissible): writable static memory, read-only memory, or a `malloc` block the module may free, by
`kind % 3`. Its contents are poison (uninitialised; poison is below any content), or zero bytes
when `zeroed`. It is escaped, the environment holding it, unless `escape` is off: an allocator's
result is the caller's until the module passes it on (`envResult`). Null when `malloc` declines (a
size of `2⁶³` or more). With `fill = some k` (and not `zeroed`) its bytes are data, the digits of
`k` in base 256 (`envFillBytes`): every content of `size` bytes for some `k`, zero bytes for
`k = 0`. -/
def freshEnvBlock [HeapMem H] (kind size c : Nat) (align : Nat := 16) (escape : Bool := true)
    (zeroed : Bool := false) (fill : Option Nat := none) : MG H Ptr := do
  let mm ← getMem
  let (p, mm) ← liftExcept <| match kind % 3 with
    | 0 => mm.allocGlobal size align false c
    | 1 => mm.allocGlobal size align true c
    | _ => mm.malloc .malloc size align true c
  let mz := if zeroed then mm.writeBytes p.blk 0 (List.replicate size (.ofBits 0)) else
    match fill with
    | some k => mm.writeBytes p.blk 0 (envFillBytes size k)
    | none => mm
  setMem (if p = Ptr.null then mm else if escape then mz.escape p.blk else mz)
  return p

/-- The roots of a pointer the environment produces into block `b`: `Root.env` when it holds
rooted pointers to `b` (`St.envHeld`), none otherwise (the pointers it holds to `b` have none). -/
def StG.envTags (s : StG H) (b : BlockId) : List Root :=
  if s.envHeld.any (·.1 == b) then [.env] else []

/-! ## What live environment frames hold -/

/-- **An activation of an environment frame** (`envHold`): it has an id, so that the frame roots
(`Root.arg`) of the arguments the frame holds are judged against it, and no parameter shadow, which
every activation of a defined function with an id has (`bindRoots` gives one to each argument it
roots). Its rights are all `readwrite`: it restricts nothing while it is live. -/
def Act.isEnvFrame (a : Act) : Bool := a.id != 0 && a.params.isEmpty

/-- The ids of the live environment frames' activations, seen from the running thread
(`StG.liveActs`: another thread's frames included over the registry). -/
def StG.liveFrames (s : StG H) : List Nat :=
  (s.liveActs.filter Act.isEnvFrame).map (·.id)

/-- **Whether activation `fa` is a live activation of the module** (not an environment frame,
`Act.isEnvFrame`), as the `captures` checks see it from the running thread (`StG.liveActsFor`: over
the registry another thread's live activations, and its ended calls whose exit the running thread's
clock has not seen). A stored copy of a pointer with the root `arg fa _ none` of any other activation
is one the environment may not use for good, which the escape does not follow (`Ptr.revokedFor`,
`Mem.closeFrom`, `Sem/Havoc.lean`; `LangRef c46feed:3914-3917`). -/
def StG.liveModAct (s : StG H) (fa : Nat) : Bool :=
  (s.liveActsFor [.arg fa 0 .none]).any fun a => a.id == fa && !a.isEnvFrame

/-- **The frame root heading an entry of `St.envHeld`** that a live environment frame holds
(`envHold`): `arg fa i k`, `fa` one of the live frames' activations `frames`, `i` the argument's
position and `k` what the environment may do through it (`ParamAttrs.envAccess`). -/
def frameRoot? (frames : List Nat) : List Root → Option (Nat × Nat × Keep)
  | .arg fa i k :: _ => if frames.contains fa then some (fa, i, k) else none
  | _ => none

/-- **The blocks live environment frames hold** (`envHold`), `frames` their activations
(`StG.liveFrames`) and `held` the entries (`St.envHeld`); with `write`, only those held through a
parameter that lets the environment write (`Keep.all`), and not by the frame `except`, which
writes its own arguments through `argmem` (`writableArgBlocks`). -/
def envHeldBlocks (frames : List Nat) (held : List (BlockId × List Root)) (write : Bool := false)
    (except : Option Nat := none) : List BlockId :=
  held.filterMap fun (b, T) => match frameRoot? frames T with
    | some (fa, _, k) => if (!write || k == .all) && except != some fa then some b else none
    | none => none

/-- **The revocation roots of a pointer the environment derives into block `b`** from what live
frames hold: `arg fa i none` for each live frame `fa` holding `b` as its argument `i`. The
environment may have derived it from any of them; each one's permissions end when its frame
returns (`LangRef c46feed:3914-3917`), so the first frame to end, the innermost on a thread,
revokes it (`rootsForbid`). -/
def frameRootsOf (frames : List Nat) (held : List (BlockId × List Root)) (b : BlockId) :
    List Root :=
  held.filterMap fun (c, T) =>
    if c == b then (frameRoot? frames T).map fun (fa, i, _) => .arg fa i .none else none

/-- A pointer the environment can produce, from four answers `c x y a`: null (`c % 3 = 0`); a
pointer into block `x` at offset `y` (`c % 3 = 1`) when `x` has escaped or a live environment frame
holds it (null otherwise: no forged provenance), marked `Root.env` when the environment holds
rooted pointers to `x` (`St.envHeld`): it derived it from one of them (`StG.rootSets`), and with
the revocation roots of the frames that hold `x` (`frameRootsOf`); or offset `y` into a fresh
environment block of `x` bytes at the address `a` decodes to (`c % 3 = 2`,
`freshEnvBlock (c / 3) x a`). Also returns `x` and `a`, which `envVal` reuses when the pointer
breaks the receiving contract. -/
def envPtr [HeapMem H] : MG H (PPtr × Nat × Nat) := do
  let c ← chooseEnv
  let x ← chooseEnv
  let y ← chooseEnv
  let a ← chooseEnv
  match c % 3 with
  | 0 => return (.val Ptr.null, x, a)
  | 1 =>
    let s ← get
    let fr := frameRootsOf s.liveFrames s.envHeld x
    let q : Ptr := if s.view.isEscaped x || !fr.isEmpty then
      ⟨x, BitVec.ofNat 64 y, s.envTags x ++ fr⟩ else Ptr.null
    return (.val q, x, a)
  | _ =>
    let p ← freshEnvBlock (c / 3) x a
    return (.val (if p = Ptr.null then p else { p with off := BitVec.ofNat 64 y }), x, a)

/-- Whether the environment's poison answer `p` makes a value poison: an odd answer, unless the
contract the value crosses carries `noundef` (`noundef = true`). The zero oracle never gives
poison. -/
def envPoison (noundef : Bool) (p : Nat) : Bool := !noundef && p % 2 == 1

/-- Whether the environment may hand `v` across a boundary with attributes `a` (a callback's
parameter, an external call's declared return) without UB of its own: `checkAttrs` would raise
none on it. Poison or a value the attributes make poison (`range`, `nonnull`, `align`: as
`ValMd.applyLeaf`; `nofpclass`: `Val.noFPClass`) only under `noundef`; a `dereferenceable(n)`
pointer must be valid for `n` bytes (`ParamAttrs.derefBytes`: `sret(T)` implies `allocSize T`), and
null is allowed only when no byte is. In a callback the environment is the caller, so the
caller's ABI obligations are its own: an `sret` or `writable` pointer
must be writable for those bytes, an `sret` one aligned as the call would check (`abiCheck`: its
`align`, else `T`'s ABI alignment). Environment frames are UB-free (docs: calls, "Values the
environment hands back"), so the environment passes only such values. Attributes `checkAttrs`
rejects do not restrict here (the boundary rejects them). -/
def envArgOk (mm : Mem) (a : ParamAttrs) : Val → Bool
  | .int _ .poison => !a.noundef
  | .int w (.val x) =>
    !a.noundef || (!a.rangeEmpty && a.range.all (fun (lo, hi) => inRange x lo hi) &&
      !(Val.noFPClass a.nofpclass (.int w (.val x))).hasPoison)
  | .ptr p =>
    let p : PPtr := match p.addr? mm with
      | some ad =>
        if (a.nonnull && ad == 0) || !a.align.all (mm.alignedRun p ·) then .poison else p
      | none => .poison
    let need := max a.derefBytes a.derefOrNull
    let wr := a.writable || a.sret.isSome
    let al := a.align.getD ((a.sret.map (·.abiAlign)).getD 1)
    (!a.noundef || p != .poison) && (need == 0 || match p with
      | .val q => (a.derefBytes == 0 && q.blk == 0 && q.off == 0) ||
          match mm.check q need (if wr then al else 1) (if wr then .write else .read) with
          | .ok _ => true
          | .error _ => false
      | .noprov x .. => a.derefBytes == 0 && x == 0
      | .poison => false)
  | _ => true

/-- A value of type `t` the environment hands across a boundary with attributes `a` (docs: calls,
"Values the environment hands back"): the answers decode onto **exactly** the values the attributes
allow (`envArgOk`), and onto all of them. Integer and floating-point bits come from one answer, then
one more answer makes the value poison (`envPoison`) unless `noundef` (LangRef: without `noundef`, a
callee may return poison and a caller may pass it, as C does when a function falls off its end). The
poison answer is read whatever `noundef` says, so that answer positions do not depend on attributes
(docs: semantics, "Environment answers and their positions"). A pointer comes from `envPtr` when
`ptrOk`, then the poison answer. A decoded value the attributes forbid is replaced by an allowed
one, which the decoding reaches anyway: an integer by the lower bound of its `range` (or `0`); a
floating-point value in a class its `nofpclass` excludes by one outside them (`noFPClassAllowed`); a
pointer by offset `0` of a fresh writable environment block of at least the `dereferenceable` (or
`sret`) size, aligned as `align` (or `sret`) asks (`freshEnvBlock`, from the answers `envPtr` read).
Under `range(iN 0, 0) noundef` or `nofpclass(all) noundef` no value is allowed: the decoded one is
kept, and the boundary raises the UB. Aggregates, vectors, byte values and pointers of an address
space other than 0 are `unsupported`, and so are pointers when not `ptrOk` (every caller passes
`true`). -/
def envVal [HeapMem H] (ptrOk : Bool) (a : ParamAttrs) : Ty → MG H Val
  | .void => return .unit
  | .int w => do
    let b ← chooseEnv
    let p ← chooseEnv
    let v := Val.int w (if envPoison a.noundef p then .poison else .val (BitVec.ofNat w b))
    if envArgOk (← getMem) a v || a.rangeEmpty then return v
    return .int w (.val (BitVec.ofInt w ((a.range.map (·.1)).getD 0)))
  | .fp f => do
    let b ← chooseEnv
    let p ← chooseEnv
    let v := Val.int f.width
      (if envPoison a.noundef p then .poison else .val (BitVec.ofNat f.width b))
    if envArgOk (← getMem) a v then return v
    return match a.nofpclass.bind fun (_, mask) => noFPClassAllowed f mask with
      | some r => .int f.width (.val r)
      | none => v
  | .ptr =>
    if ptrOk then do
      let (q, x, ad) ← envPtr
      let p ← chooseEnv
      let v := Val.ptr (if envPoison a.noundef p then .poison else q)
      if envArgOk (← getMem) a v then return v
      let al := a.align.getD ((a.sret.map (·.abiAlign)).getD 1)
      let r ← freshEnvBlock 0 (max x (max a.derefBytes a.derefOrNull)) ad (max 16 al)
      return .ptr (.val r)
    else unsupported "external call returning a pointer (environment-owned memory results are not modelled)"
  | t => unsupported s!"environment value of type {repr t}"

/-! ## Results -/

/-- The bytes an `allocsize(n[, m])` result points to at least (`FnAttrs.allocSize`, LangRef
`allocsize`): the integer argument `n`, times the integer argument `m` if given; `none` without
the attribute, or when an argument is not a defined integer. -/
def allocSizeOf (a : FnAttrs) (args : List Val) : Option Nat :=
  a.allocSize.bind fun (n, m?) => do
    let x ← intArg args[n]?
    match m? with
    | none => some x
    | some j => (x * ·) <$> intArg args[j]?
where
  /-- A defined integer argument's value. -/
  intArg : Option Val → Option Nat
    | some (.int _ (.val b)) => some b.toNat
    | _ => none

/-- An `allockind("alloc,…")` result (`FnAttrs.allocNew`; `allocZeroed`, which the front end sets
only with it, counts too): a new block or null (`envResult`). -/
def FnAttrs.allocFresh (a : FnAttrs) : Bool := a.allocNew || a.allocZeroed

/-- The kind of the fresh block an allocator returns, as `freshEnvBlock` reads it (`0` writable
static memory, `2` a `malloc` block, by `kind % 3`), writable whatever the answer: the function
"acts like a system memory allocation function" (`LangRef c46feed:1535-1537`). A `malloc` block
when the declaration's family is `malloc` (`FnAttrs.allocFamily`), which the module may `free`;
otherwise the answer's choice `k`, read-only memory (`1`) read as static memory, so that the
module's `free` of the block is UB for some answers, and the environment's own frees, once the
module has passed the block on, are possible for others. -/
def envAllocKind (a : FnAttrs) (k : Nat) : Nat :=
  if a.allocFamily == some "malloc" then 2 else if k % 3 == 1 then 0 else k

/-- **An external call's result** (docs: calls, "Values the environment hands back"): a value of the
declaration's return type that its return attributes `ra` allow (`envVal`), a pointer included, from
the same five answers `c x y a p` as `envVal`'s pointer whatever the attributes (docs: semantics,
"Environment answers and their positions").

Under a `noalias` return the function "acts like a system memory allocation function, returning a
pointer to allocated storage disjoint from the storage for any other object accessible to the
caller" (`LangRef c46feed:1535-1537`), so the pointer is null (`c % 3 = 0`) or points into a fresh
block (`freshEnvBlock`): writable, of the kind `envAllocKind` gives from `c / 3`; of `x` bytes at
offset `y`, or under `allocsize` (`allocSizeOf`) of its bytes plus `x` at offset `0` (LangRef:
"at least" that many bytes); aligned only as the return's `align` asks, at the address `a` decodes
to, so that any address the layout admits is reached; and not escaped: it is the caller's, as
`malloc`'s block is, until the module passes it on (LLVM's alias analysis reads `noalias` results
so). Then poison by `p` unless `noundef`. A result the attributes forbid (`envArgOk`: `nonnull`,
`align`, `dereferenceable`) is replaced, as in `envVal`, by offset `0` of such a block of at least
that size.

Under `allockind("alloc,…")` (`FnAttrs.allocNew`, `FnAttrs.allocFresh`), with or without
`noalias`, "the function returns a new block of memory or null" (`LangRef c46feed:2134`):
the same null or fresh block, at offset `0` (the block is new), never a block that
exists already, and never poison (the poison answer is read, so that answer positions stay, and
ignored). Its bytes are zero under `zeroed` ("any newly-allocated memory … will be zeroed",
`:2145-2147`, `FnAttrs.allocZeroed`), and poison otherwise: uninitialised under `uninitialized`
(`:2142-2144`, `undef` read as poison), and without either kind contents LangRef leaves open, of
which poison, below any content, is one. Without `noalias` the environment may keep a pointer to
it, so the block is escaped. A `realloc` kind's non-null result is `unsupported`
(`reallocRefused?`), and so is the return of a `free` kind with a non-null pointer argument
(`freeKindRefused?`).

Under `allocsize` without `noalias` (and without `allockind("alloc,…")`) the result is
`envVal`'s, which "will always return at least a given number of bytes (or null)"
(`LangRef c46feed:2173-2180`): a pointer not dereferenceable for those bytes is replaced by offset
`0` of a fresh environment block of at least that size, and poison is left as it is. -/
def envResult [HeapMem H] (fa : FnAttrs) (args : List Val) (ra : ParamAttrs) (t : Ty) :
    MG H Val :=
  match t, ra.noalias || fa.allocFresh, allocSizeOf fa args with
  | .ptr, true, sz => do
    let c ← chooseEnv
    let x ← chooseEnv
    let y ← chooseEnv
    let ad ← chooseEnv
    let p ← chooseEnv
    let kind := envAllocKind fa (c / 3)
    let al := ra.align.getD 1
    let esc := !ra.noalias
    let (size, off) := match fa.siteRet, sz with
      | some _, sz => (max (max ra.derefBytes ra.derefOrNull) (sz.getD 0), 0)
      | none, some n => (n + x, 0)
      | none, none => (x, if fa.allocFresh then 0 else y)
    let fill := fa.siteRet.map fun _ => y
    let q ← if c % 3 == 0 then pure Ptr.null else do
      let r ← freshEnvBlock kind size ad al esc fa.allocZeroed fill
      pure (if r = Ptr.null then r else { r with off := BitVec.ofNat 64 off })
    let v := Val.ptr (if !fa.allocFresh && envPoison ra.noundef p then .poison else .val q)
    if envArgOk (← getMem) ra v then return v
    let r ← freshEnvBlock kind (max size (max ra.derefBytes ra.derefOrNull)) ad al esc
      fa.allocZeroed fill
    return .ptr (.val r)
  | .ptr, false, some n => do
    let (q, x, ad) ← envPtr
    let p ← chooseEnv
    let poisoned := envPoison ra.noundef p
    let v := Val.ptr (if poisoned then .poison else q)
    let mm ← getMem
    if envArgOk mm ra v &&
        (poisoned || envArgOk mm { ra with derefOrNull := max ra.derefOrNull n } v) then
      return v
    let r ← freshEnvBlock 0 (max x (max n (max ra.derefBytes ra.derefOrNull))) ad
      (ra.align.getD 1)
    return .ptr (.val r)
  | _, _, _ => envVal true ra t

/-! ## Actions -/

/-- Whether `memory(...)` lets the callee write some location kind. A call that writes nothing
(`memory(none)`, `memory(read)`, any mix of `none` and `read`) can do no I/O, volatile access or
synchronization, which LLVM models as `inaccessiblemem` writes (LangRef `memory`, `mustprogress`):
its return is not an observable interaction, so it emits no `extCall` (docs: termination and
progress, "What counts as progress"). -/
def MemEffects.anyWrite (e : MemEffects) : Bool :=
  e.argmem.writes || e.inaccessiblemem.writes || e.errnomem.writes || e.other.writes

/-- Whether the effective attributes allow an environment action (each attribute
removes choices; docs: calls, "Environment actions and callbacks"); `canCall`: some function is
exported. LLVM's allowed set of the Core's decoder (`EnvAct.decode`). -/
def FnAttrs.envAllowed (a : FnAttrs) (canCall : Bool) : EnvAct → Bool
  | .ret => !a.noreturn
  | .unwind => !a.nounwind
  | .exit | .abort | .spin => !a.willreturn
  | .callback => !a.nocallback && canCall
  | .none => false

/-- The action taken instead of a disallowed one: return, else (under `noreturn`) abort, else
unwind, else `none`. -/
def FnAttrs.envFallback (a : FnAttrs) : EnvAct :=
  if !a.noreturn then .ret else if !a.willreturn then .abort else if !a.nounwind then .unwind
  else .none

/-- Decode the action answer `k` under the effective attributes: the Core's decoder
(`EnvAct.decode`) at LLVM's allowed set and fallback. Total, and onto the allowed actions
(`FnAttrs.envDecode_onto`). -/
def FnAttrs.envDecode (a : FnAttrs) (canCall : Bool) (k : Nat) : EnvAct :=
  EnvAct.decode (a.envAllowed canCall) a.envFallback k

/-- Whether the effective attributes leave the call no way to end: `noreturn`, `willreturn` and
`nounwind` together. A return is then UB (`noreturn`, `LangRef c46feed:2514-2517`), so is an
unwind (`nounwind`), and so is any end that does not come back into the call stack, a callback
that never returns or that ends the program included (`willreturn`: the call "will either exhibit
undefined behavior or comes back and continues execution at a point in the existing call stack
that includes the current invocation", `:2535-2540`). The one end left, a non-local jump to an
outer frame (`longjmp`), is not an environment action: the environment never transfers control
non-locally (a named assumption, docs: calls, "No non-local jumps from the environment"), so under
it the call is UB whatever the environment answers, callbacks or not. It is judged first: in the
first step's checks, before the boundary checks and every refusal of the step (a standard-library
name, the C++ runtime's unmodelled functions, an unmodelled memory effect), in that last refusal
again (`envWholeMemRefusal`, for a frame past its first step), and in `envStepForbids`.
Without a callback every answer decodes to `none` (`FnAttrs.envDecode_none`). -/
def FnAttrs.envNoAction (a : FnAttrs) : Bool :=
  a.noreturn && a.willreturn && a.nounwind

end

/-- **LLVM's fallback is allowed** whenever it is an action. -/
theorem FnAttrs.envFallback_ok (a : FnAttrs) (c : Bool) (h : a.envFallback ≠ .none) :
    a.envAllowed c a.envFallback = true := by
  unfold envFallback at h ⊢
  by_cases h1 : a.noreturn = true <;> by_cases h2 : a.willreturn = true <;>
    by_cases h3 : a.nounwind = true <;> simp_all [envAllowed]

/-- The decoded action is allowed (or `none`, when nothing is): the Core's `EnvAct.decode_allowed`
at LLVM's fallback (`FnAttrs.envFallback_ok`). -/
theorem FnAttrs.envDecode_allowed (a : FnAttrs) (c : Bool) (k : Nat) (h : a.envDecode c k ≠ .none) :
    a.envAllowed c (a.envDecode c k) = true :=
  EnvAct.decode_allowed (a.envFallback_ok c) h

/-- `none` only when `noreturn`, `willreturn` and `nounwind` leave no way to end the call: the
Core's `EnvAct.decode_none` at LLVM's fallback. -/
theorem FnAttrs.envDecode_none {a : FnAttrs} {c : Bool} {k : Nat} (h : a.envDecode c k = .none) :
    a.noreturn = true ∧ a.willreturn = true ∧ a.nounwind = true := by
  have hf := (EnvAct.decode_none h).1
  unfold envFallback at hf
  by_cases h1 : a.noreturn = true <;> by_cases h2 : a.willreturn = true <;>
    by_cases h3 : a.nounwind = true <;> simp_all

theorem FnAttrs.envDecode_nounwind {a : FnAttrs} (h : a.nounwind = true) (c : Bool) (k : Nat) :
    a.envDecode c k ≠ .unwind := fun he => by
  have := a.envDecode_allowed c k (by rw [he]; decide)
  rw [he] at this; simp [envAllowed, h] at this

theorem FnAttrs.envDecode_willreturn {a : FnAttrs} (h : a.willreturn = true) (c : Bool) (k : Nat) :
    a.envDecode c k ≠ .exit ∧ a.envDecode c k ≠ .abort ∧ a.envDecode c k ≠ .spin := by
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;>
  · have := a.envDecode_allowed c k (by rw [he]; decide)
    rw [he] at this; simp [envAllowed, h] at this

theorem FnAttrs.envDecode_nocallback {a : FnAttrs} (h : a.nocallback = true) (c : Bool) (k : Nat) :
    a.envDecode c k ≠ .callback := fun he => by
  have := a.envDecode_allowed c k (by rw [he]; decide)
  rw [he] at this; simp [envAllowed, h] at this

theorem FnAttrs.envDecode_noreturn {a : FnAttrs} (h : a.noreturn = true) (c : Bool) (k : Nat) :
    a.envDecode c k ≠ .ret := fun he => by
  have := a.envDecode_allowed c k (by rw [he]; decide)
  rw [he] at this; simp [envAllowed, h] at this

/-- **Every allowed action is reachable**: the Core's `EnvAct.decode_onto` at LLVM's allowed set. -/
theorem FnAttrs.envDecode_onto {a : FnAttrs} {c : Bool} {act : EnvAct}
    (h : a.envAllowed c act = true) : ∃ k, a.envDecode c k = act :=
  EnvAct.decode_onto h (by intro hn; subst hn; simp [envAllowed] at h)

/-! ## The environment frame -/

section
variable [Who]

/-- The defined functions the environment can call back: those whose code block has escaped (the
functions it can name, `Addrs.named`, among them), and those a live environment frame holds
(`held`, `envHeldBlocks`). -/
def exportedFns (L : Addrs) (mm : Mem) (held : List BlockId) : List FnId :=
  (List.range L.funcs.size).filter fun f =>
    ((L.funcs[f]?).map fun p => mm.isEscaped p.blk || held.contains p.blk).getD false

/-- The answer of an environment step whose memory effect is not modelled (the heap is not the
whole memory, `LHeap.wholeMem`), after the first step's checks (`EnvFrame.step`): UB when the
frame has no way to end (`FnAttrs.envNoAction`), which no effect changes, `unsupported`
otherwise. -/
def envWholeMemRefusal (dc : Decl) (e : EnvFrame) : Outcome :=
  if e.attrs.envNoAction then
    .ub s!"call to external @{dc.name}: noreturn, willreturn and nounwind: no action ends it"
  else .unsupported s!"call to external @{dc.name}: the heap is not the whole memory"

/-- **Whether a callback into a defined function with attributes `f` surely stays within the
external call's effective attributes `ext`**, whatever it does on the path taken: what the
callback does is part of the call (docs: calls, "Environment actions and callbacks"), and an
external function respects its declared attributes (the named assumption
`callbacks-within-attributes`; docs: calls, "Callbacks within the declared attributes"), so a
callback that breaks them is not one the environment makes. Judged on `f`'s declaration, the bound
on what it may do: kind by kind for `inaccessiblemem` and `errnomem`; `f`'s accesses through its
arguments, which the environment chooses, and through other memory may each be either of the
external's `argmem` (its own arguments' memory) or `other`, so both of those rights must cover them
(`Access.join`); a `willreturn` external's callee must carry the attribute too: LangRef makes a
violation UB of the function that breaks it (`c46feed:2539-2540`), so the callee's own attribute
makes it the callee's UB, and an endless callback cannot be cut at a step. A `nosync` external needs
no `nosync` callee: its limits make the callback's activation `nosync` (`Act.pushExt`), and a
callback's step that may synchronise, in a module that may run another thread, cuts the run
(`StG.extSyncCut?`, called by the `nosync` judgement at the end of the instruction's step,
`nosyncLate`). A `nofree` external needs no `nofree` callee: its limits judge the callback's frees
(the callback cut, `Act.pushExt`), and a free of a block that existed when the call began cuts the
run (`StG.extFreeCut?`). A callback that does not surely fit is `unsupported` (`EnvFrame.step`,
`exitStep`): it may break the external's attributes, which would be judged as the module's UB, and
keeping it out would remove the behaviours of a callee declared with more than it does on the path
taken. A `willreturn` external's endless series of callbacks that each fit keeps its frame from
returning: the frame's own `willreturn` judges that run (`WillRetViol`, the declaration's claim
broken, UB by LangRef). An exact form for `memory(...)` would judge the callback's accesses against
the external's rights where the module's own are (the effect check), and cut the run where one
breaks them. -/
def callbackFits (ext f : FnAttrs) : Bool :=
  let fj := f.mem.argmem.join f.mem.other
  ext.mem.argmem.covers fj && ext.mem.other.covers fj &&
    ext.mem.inaccessiblemem.covers f.mem.inaccessiblemem &&
    ext.mem.errnomem.covers f.mem.errnomem && (!ext.willreturn || f.willreturn)

/-- Whether entering the defined function `f` on the stack `active` (innermost first) closes a
cycle of the call graph through a `norecurse` function: the check `enterActive` makes. -/
def closesNorecurse (m : Module) (active : List FnId) (f : FnId) : Bool :=
  (active.reverse.dropWhile (· != f)).any fun g =>
    ((m.funcs[g]?).map (·.attrs.norecurse)).getD false

/-- **Whether `f` is a C++ `main` that runs** (the C++ `main` cut, the named
assumption `cxx-main-not-called`; docs: calls, "Callbacks within the declared attributes"): the
defined function `main`, `norecurse` (Clang marks it so in C++, where calling `main` is not allowed:
C++ [basic.start.main]p3, "The function `main` shall not be used within a program"), active on the
stack `active`. -/
def Module.cxxMainRuns (m : Module) (active : List FnId) (f : FnId) : Bool :=
  active.contains f &&
    ((m.funcs[f]?).map fun fn => fn.name == "main" && fn.attrs.norecurse).getD false

/-- **The callback targets under the C++ `main` cut**: `fs` without a C++ `main` that runs
(`Module.cxxMainRuns`). The environment never calls it back, a named assumption about the
environment (`llvm2lean-run --assumptions`, `cxx-main-not-called`), so the targets leave it out
instead of a callback into it closing a `norecurse` cycle (`closesNorecurse`, `callbackNorecWhy`:
UB, LLVM's reading). Other functions keep that answer. -/
def cxxMainCut (m : Module) (active : List FnId) (fs : List FnId) : List FnId :=
  fs.filter (!m.cxxMainRuns active ·)

/-- What the assumptions report says under the label `cxx-main-not-called` (`cxxMainCut`). -/
def cxxMainCutNote : String :=
  "the environment never calls back main while it runs, when main is norecurse, as Clang marks it \
  in C++: C++ forbids calling main ([basic.start.main]p3). The semantics leaves such a main out of \
  the callback targets while it is active (IR/Sem/Callback.lean, cxxMainCut). Without the \
  assumption, the callback would close a norecurse cycle, which LangRef gives no consequence \
  (LangRef c46feed:2520-2523) and LLVM's reading makes UB (callbackNorecWhy)"

/-- Whether the assumptions report lists `cxx-main-not-called` for `m`: it defines a `norecurse`
`main`, and declares an external function run as an environment frame (`Decl.isEnvFrame`) that
may call back (not `nocallback`). -/
def Module.cxxMainCutUsed (m : Module) : Bool :=
  m.funcs.any (fun fn => fn.name == "main" && fn.attrs.norecurse) &&
    m.decls.any fun d => d.isEnvFrame && !d.attrs.nocallback

mutual
/-- The pointers with provenance among the leaves of a value, and those whose fragments a value of a
byte type holds. -/
def Val.ptrLeaves : Val → List Ptr
  | .ptr (.val p) => [p]
  | .byte bs => Bytes.ptrs bs
  | .vec vs | .agg vs => Val.ptrLeavesList vs
  | _ => []
/-- `Val.ptrLeaves` of a list. -/
def Val.ptrLeavesList : List Val → List Ptr
  | [] => []
  | v :: vs => Val.ptrLeaves v ++ Val.ptrLeavesList vs
end

/-- The pointers with provenance among the leaves of the arguments whose parameter attributes
satisfy `p`. -/
def argPtrsWhere (p : ParamAttrs → Bool) (params : List ParamAttrs) (args : List Val) :
    List Ptr :=
  args.zipIdx.flatMap fun (v, i) => if p (paramAt params i) then Val.ptrLeaves v else []

/-- What the environment may do through a pointer argument it holds (`envHold`), as the `Keep` of
its frame root: read and write; read only under `readonly`; nothing under `readnone` (LangRef: the
function does not write, or access, memory through the argument). -/
def ParamAttrs.envAccess (a : ParamAttrs) : Keep :=
  if a.readnone then .none else if a.readonly then .read else .all

/-- **The pointer arguments an environment frame holds while it runs** (`envHold`): the pointers
with provenance into a block other than null among the arguments whose parameter does not let the
environment capture their provenance (`Captures.escapes`), with their position and what the
environment may do through them (`ParamAttrs.envAccess`). The others escape (`capturedBlocks`). -/
def heldArgs (params : List ParamAttrs) (args : List Val) : List (Nat × Ptr × Keep) :=
  args.zipIdx.flatMap fun (v, i) =>
    let a := paramAt params i
    if a.captures.escapes then [] else
      (Val.ptrLeaves v).filterMap fun q => if q.blk == 0 then none else some (i, q, a.envAccess)

/-- The function blocks among the arguments whose parameter lets the environment keep their address
but not their provenance (`captures(address)`): it may call the function after the call too, so it
stays a callback target; it escapes, as a root of the first step (`EnvFrame.step`). -/
def addrFnBlocks (mm : Mem) (params : List ParamAttrs) (args : List Val) : List BlockId :=
  (argBlocksWhere (fun a => a.captures.address == .all && !a.captures.escapes) params args).filter
    fun b => ((mm.meta? b).map (·.kind == .func)).getD false

/-- `s` with an environment frame holding the arguments `hs` (`heldArgs`): an activation of the
frame (`Act.isEnvFrame`, id `nextAct`) pushed, and each argument in `St.envHeld` (`heldAdd`) with
each root set it may carry (`rootSetsIn`), headed by the frame root `arg fa i k` (`frameRoot?`). -/
def StG.holdArgs (s : StG H) (hs : List (Nat × Ptr × Keep)) : StG H :=
  let fa := s.nextAct
  let s : StG H :=
    { s with acts := ({ id := fa } : Act) :: s.acts, nextAct := fa + 1, tagged := true }
  let rd := HeapReg.recsOf s.mem
  s.setEnvHeld (hs.foldl (init := s.envHeld) fun held (i, q, k) =>
    (rootSetsIn held rd q).foldl
      (fun held T => heldAdd s.addrs.named s.liveActs rd held q.blk (.arg fa i k :: T)) held)

/-- **The `initializes` shadows of an environment frame's arguments** `args`, its declaration's
parameter attributes being `params` (`ParamShadow`; `LangRef c46feed:1867-1886`): one per pointer
argument with provenance into a block other than null whose parameter has `initializes`, its
ranges as block offsets modulo `2^64`, as `rootArgs` makes them for a definition's parameter. -/
def envInits (params : List ParamAttrs) (args : List Val) : List ParamShadow :=
  args.zipIdx.filterMap fun (v, i) =>
    let a := paramAt params i
    match v with
    | .ptr (.val q) =>
      if q.blk != 0 && !a.initializes.isEmpty then
        some { idx := i, blk := q.blk, inits := a.initializes.map fun (lo, hi) =>
          ((q.off + BitVec.ofInt 64 lo).toNat, (hi - lo).toNat) }
      else none
    | _ => none

/-- `s` with an activation holding the `initializes` shadows `sh` of an environment frame
(`Act.envInit`, id `nextAct`) pushed. Its rights are all `readwrite`: it restricts nothing. -/
def StG.pushInits (s : StG H) (sh : List ParamShadow) : StG H :=
  { s with acts := ({ id := s.nextAct, params := sh, envInit := true } : Act) :: s.acts,
           nextAct := s.nextAct + 1, tagged := true }

/-- **The activation with the `initializes` shadows of the environment frame whose step this is**
(`Act.envInit`, `envHold`): below the activations the frame pushed to hold its arguments
(`Act.isEnvFrame`) and to keep its limits (`Act.pushExt`, id `0`); `none` when the frame has
none. -/
def StG.initAct? (s : StG H) : Option Act :=
  (s.acts.dropWhile fun a => a.isEnvFrame || (a.ext.isSome && a.id == 0)).head?.filter (·.envInit)

/-- **The environment frame's arguments `args` as its accesses carry them**: each one with an
`initializes` shadow (`StG.initAct?`) is based on that parameter of the call, the root
`arg ia i all` of the shadows' activation `ia`, so that the environment's stores through it, and
through a pointer it derives from it (`St.envHeld`), mark the bytes (`checkEnvAccess`). The root
restricts nothing once the call has returned (`Keep.all`, `Root.envKeeps`). -/
def StG.frameArgs (s : StG H) (args : List Val) : List Val :=
  match s.initAct? with
  | some a =>
    args.zipIdx.map fun (v, i) =>
      match v with
      | .ptr (.val q) =>
        if a.params.any (·.idx == i) then .ptr (.val { q with tags := .arg a.id i .all :: q.tags })
        else v
      | _ => v
  | none => args

/-- **An environment frame begins holding its arguments** (`heldArgs`, `StG.holdArgs`), at its first
step (`first`; `LangRef c46feed:3914-3917`; docs: calls, "Pointers the environment holds"), after
the activation of its `initializes` shadows, when `inits` (not for an elided allocation,
`EnvFrame.elided`) and it has some (`envInits`, `StG.pushInits`); the arguments it holds carry their
roots (`StG.frameArgs`). Nothing happens at a later step, or when it holds none and has no shadow:
no activation is pushed and no id taken. -/
def envHold (first inits : Bool) (params : List ParamAttrs) (args : List Val) : MG H Unit := do
  let sh := if first && inits then envInits params args else []
  unless sh.isEmpty do modify (·.pushInits sh)
  let s ← get
  let hs := if first then heldArgs params (s.frameArgs args) else []
  unless hs.isEmpty do modify (·.holdArgs hs)

/-- The activation of the environment frame of `params` and `args` while it runs (`envHold`): the
innermost one, when the frame holds an argument (`heldArgs`); callbacks push theirs above it and pop
them before it acts again. -/
def StG.envFrameOf (s : StG H) (params : List ParamAttrs) (args : List Val) : Option Nat :=
  if (heldArgs params args).isEmpty then none else s.acts.head?.map (·.id)

/-- `s` with the innermost activation popped if it is an environment frame's (`Act.isEnvFrame`),
and the entries of `St.envHeld` that carry its root gone (`StG.holdArgs`). -/
def StG.releaseFrame (s : StG H) : StG H :=
  let top := s.acts.head?.filter Act.isEnvFrame
  (s.setActs (if top.isSome then s.acts.tail else s.acts)).setEnvHeld
    (s.envHeld.filter fun e => !e.2.any fun
      | .arg fa _ _ => top.any (·.id == fa)
      | _ => false)

/-- **An environment frame stops holding its arguments** as it returns (`envHold`,
`StG.releaseFrame`): its entries go and its activation is popped. A pointer the environment derived
from them keeps the frame's root (`frameRootsOf`), whose activation has ended: an access through it
is UB (`rootsForbid`; `LangRef c46feed:3909-3916`). Nothing happens for a frame that holds none.
Then, at this normal return, the activation of its `initializes` shadows (`Act.envInit`, below the
one that held its arguments, the limits' popped first, `StG.popExt`) ends: the bytes of each range
that no store based on the argument marked are written poison (`poisonInitializes`;
`LangRef c46feed:1885-1886`), in a block still alive, each judged first as a store through its
argument (`checkFinalize`: by the other threads' activations and the calling thread's, not by the
one ending). `unsupported` where a limit forbids writing the argument and the write would write
bytes (`StG.exitAt`, LLVM's passes reading it two ways): a caller's, or the declaration's own, its
`memory(...)` right `mem` on `argmem` or the parameter's `readonly` or `readnone`, passed in since
its limits are popped by then (`StG.popExt`). -/
def envRelease (params : List ParamAttrs) (args : List Val) (mem : MemEffects) : MG H Unit := do
  unless (heldArgs params args).isEmpty do modify StG.releaseFrame
  if let some a := (← get).acts.head?.filter (·.envInit) then
    -- The shadows of the blocks still alive (a freed block is left alone), all read before the
    -- first write.
    let mut live : List ParamShadow := []
    for pr in a.params do
      if (← LHeap.access ‹Who› (.liveOf pr.blk)).live == .alive then live := pr :: live
    for pr in live do
      let p := paramAt params pr.idx
      match (← get).exitAt pr args[pr.idx]? (!mem.argmem.allows true || p.readonly || p.readnone) with
      | .twoWays => unsupported exitAtWhy
      | .write =>
        checkFinalize pr args[pr.idx]?
        poisonInitializes pr
    modify fun s => s.setActs s.acts.tail

/-- The blocks an environment step of the frame of `params` and `args` may write through `other`
beside the escaped ones: those the other live frames hold through a parameter that lets the
environment write (`envHeldBlocks`). -/
def StG.heldForWrite (s : StG H) (params : List ParamAttrs) (args : List Val) : List BlockId :=
  envHeldBlocks s.liveFrames s.envHeld true (s.envFrameOf params args)

/-- The blocks an environment step scans and may havoc beside the escaped ones: its arguments' and
those live frames hold (`envHeldBlocks`). -/
def StG.envScan (s : StG H) (args : List Val) : List BlockId :=
  Val.ptrBlocksList args ++ envHeldBlocks s.liveFrames s.envHeld

/-- The blocks an environment step may write pointer fragments of beside the escaped ones
(`Mem.envFrag`): those live frames hold (`envHeldBlocks`). A callee may copy a pointer it does not
capture to memory that outlives the call; only accesses through the copy after the return are UB
(`LangRef c46feed:3914-3932`). A fragment written there gets the holding frames' roots
(`frameRootsOf`, `Mem.markEnvFrags`), which revoke it when the first of them returns, and the escape
closure does not follow it (`Ptr.revokedFor`). A scanned argument block no frame holds is not among
them: its fragment would carry no root, and the closure would escape the block for good. -/
def StG.envFrags (s : StG H) : List BlockId :=
  envHeldBlocks s.liveFrames s.envHeld

/-- **The defined functions the environment may call back** (`exportedFns`): the escaped ones and
those live frames hold. -/
def envTargets [HeapMem H] : MG H (List FnId) := do
  let s ← get
  return exportedFns s.addrs (← getMem) (envHeldBlocks s.liveFrames s.envHeld)

/-- **Whether the root set `T` withdraws an access for good** (a write when `write`), `acts` the live
activations: it carries the root of an ended activation whose parameter does not capture
provenance (`captures(none)`, `captures(address…)`: no access), or captures only read provenance
(no store): "all access permissions are removed once the function returns (or unwinds)", or are
changed "to only allow read accesses" (`LangRef c46feed:3914-3919`). The `captures` arms of
`rootsForbid`. -/
def capturesRevoked (acts : List Act) (write : Bool) (T : List Root) : Bool :=
  T.any fun
    | .arg a _ .none => !acts.any (·.id == a)
    | .arg a _ .read => write && !acts.any (·.id == a)
    | .arg _ _ .all | .inr .. | .env | .mask .. => false

/-- Whether the environment may use the held root set `T` for an access (a write when `write`) in
a step of the frame whose activation is `cur` (`StG.envFrameOf`): a set a live frame holds
(`frameRoot?`) only as that frame's parameter lets it (`ParamAttrs.envAccess`: the declaration's
`readonly` and `readnone` are the environment's guarantees), and not one of `cur`'s own, which it
reaches through its arguments (`argmem`); any other set. Never a set through which the
access is revoked (`capturesRevoked`; `acts` the live activations its roots are judged against,
`StG.liveActsFor`, as `rootsForbid` judges them). The environment is judged as legal LLVM code:
storing a copy of a pointer whose provenance is not captured is well-defined in isolation, the
later access through it is the UB (`LangRef c46feed:3909-3917, 3922-3932`), so it never reads or
writes through a copy whose rights ended, held or handed back as an argument (`envCands`). Judging
it as possibly doing so made UB of modules every legal caller runs defined; LLVM's optimiser
assumes the same (`opt -O2` folds a load of such a block across an unknown call, and marks `tail`
an external call given a copy of an `alloca`'s pointer as its argument, `TailCallElimPass`: the
callee accesses nothing of the caller's frame, `LangRef c46feed:14193-14195`). -/
def heldUsable (frames : List Nat) (cur : Option Nat) (acts : List Act) (write : Bool)
    (T : List Root) : Bool :=
  !capturesRevoked acts write T &&
    match frameRoot? frames T with
    | some (fa, _, k) => cur != some fa && (k == .all || (k == .read && !write))
    | none => true

/-- **The root sets of the pointers through which an environment step may access block `b`** (a
write when `write`; `eff` is its effective `memory(...)`, `params` its declaration's parameter
attributes, `mm` the memory after its escape step; docs: attributes and operand bundles,
"Environment steps judged by live activations"): when it may access argument memory, the call's
pointer arguments into `b` it may access through (a write not through a `readonly`/`readnone`
parameter, a read not through a `readnone` or `writeonly` one, whose reads before a write are
poison and not observed, `LangRef c46feed:1833-1841`; LangRef `argmem`: "accesses that are based
on pointer arguments to the function"), each with every root set it may carry (`rootSetsIn`: an
argument the environment produced stands for the pointers it holds), not through a root set whose
access is revoked (`capturesRevoked`, as `heldUsable` judges it); when it may access other
memory, the pointers it holds (`StG.heldOf`) and may use there (`heldUsable`): for a write `other`,
or, where the running thread has no `errno` object, `errnomem` (`MemEffects.othersWrite`, an
over-approximation: which escaped block holds `errno` is not known); for a read `other` only, since
an `errnomem` right reaches `errno` alone. The running thread's `errno` object (`StG.errnoAt`) the
environment reaches without a pointer: under `errnomem`'s write (or read) right, a pointer with no
root. A read is not judged against `inrange` windows (`Root.envKeeps`), whose roots are dropped. -/
def envCands (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val) (mm : Mem)
    (b : BlockId) (write : Bool) : List (List Root) :=
  let viaArgs := if write then eff.argmem.writes else eff.argmem != .none
  let viaHeld := if write then (if s.addrs.errno.isSome then eff.other.writes else eff.othersWrite)
    else eff.other != .none
  let viaErrno := s.errnoAt b && if write then eff.errnomem.writes else eff.errnomem != .none
  let argOk (a : ParamAttrs) := !a.readnone && if write then !a.readonly else !a.writeonly
  -- A copy whose rights ended is never used, an argument as a held one (`heldUsable`).
  let fromArgs := if viaArgs then
    (((argPtrsWhere argOk params args).filter (·.blk == b)).flatMap
      (rootSetsIn s.envHeld mm.meta?)).filter fun T => !capturesRevoked (s.liveActsFor T) write T
    else []
  let held := if viaHeld then
      (s.heldOf mm.meta? b).filter fun T =>
        heldUsable s.liveFrames (s.envFrameOf params args) (s.liveActsFor T) write T
    else []
  let errno := if viaErrno then [[]] else []
  -- A read is not judged against an `inrange` window (`Root.envKeeps`); a write is.
  if write then fromArgs ++ held ++ errno
  else (fromArgs ++ held ++ errno).map (·.filter fun | .inr .. => false | _ => true)

/-- **The blocks an environment step may read a value from**, its effective `memory(...)` being
`eff`, `params` its declaration's parameter attributes and `before` the memory before its escape
step. `write` does not read: "reading the location prior to writing it results in a poison value"
(`LangRef c46feed:2339-2340`); so `Access.allows _ false`.
* Under `argmem` (accesses "based on pointer arguments", `LangRef c46feed:2348-2349`): the block of
  a pointer argument whose parameter neither forbids reading through it (`readnone`,
  `LangRef c46feed:1820-1823`) nor makes such a read poison (`writeonly`, read as `memory(write)`,
  `LangRef c46feed:1833-1841`).
* Under `other`, besides: the blocks escaped before the step, those the environment can name
  (`Addrs.named`), the caught exceptions (`St.eh`) and their thrown values' pointees (`excRoots`),
  those another live environment frame holds through a parameter that lets it read (`frameRoot?`,
  `ParamAttrs.envAccess`), and every block a pointer stored in one of these, or in a block of the
  first item, leads to (`Mem.envEscape`; not through a copy the environment may not use for good).
  An argument's block is not among them for being an argument, captured or not: reaching it through
  the argument is `argmem`.
A step that may not read `c` gets no pointer stored there: it neither keeps one (`StG.keepGot`) nor
surely holds one it loads (`heldExact`). Where unsure it answers no, which can only turn UB into
`unsupported`, with one exception: another live frame's `writeonly` parameter, which
`ParamAttrs.envAccess` reads as `.all` (as `heldUsable` does). -/
def StG.envMayLoad (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (before : Mem) : BlockId → Bool :=
  let viaArgs := if eff.argmem.allows false then
      argBlocksWhere (fun a => !a.readnone && !a.writeonly) params args else []
  if !eff.other.allows false then (viaArgs.contains ·) else
  let cur := s.envFrameOf params args
  let held := s.envHeld.filterMap fun (b, T) => match frameRoot? s.liveFrames T with
    | some (fa, _, k) => if cur != some fa && k != .none then some b else none
    | none => none
  let ehs := s.eh.map (·.blk)
  let thrown := s.eh.flatMap fun p =>
    before.fragTargets s.liveModAct p.blk Eh.hdrSize (before.sizeOf p.blk - Eh.hdrSize) []
  match before.envEscape s.liveModAct none (s.addrs.named ++ thrown) (viaArgs ++ held) with
  | .ok m => fun c => m.isEscaped c || viaArgs.contains c || held.contains c || ehs.contains c
  | .error _ => (viaArgs.contains ·)

/-- The pointers an environment step loads from memory: those stored in the blocks escaped after
its escape step (`after`), its arguments' blocks and those live frames hold (`held`,
`envHeldBlocks`), and the thrown values of the caught exceptions `eh` (`excRoots`), as the step
found them (`before`); only from the blocks `readable` admits: `StG.envMayLoad` where the step
must surely have loaded them (`heldExact`, `StG.keepGot`), every block where it may have
(`StG.noteEnvStep`). -/
def envLoads (args : List Val) (held : List BlockId) (eh : List Ptr) (before after : Mem)
    (readable : BlockId → Bool := fun _ => true) : List Ptr :=
  let scanned := (after.escapedBlocks ++
    (Val.ptrBlocksList args ++ held).filter (!after.isEscaped ·)).filter readable
  scanned.flatMap (fun c => before.fragPtrs c 0 (before.sizeOf c) []) ++
    (eh.filter (readable ·.blk)).flatMap fun p =>
      before.fragPtrs p.blk Eh.hdrSize (before.sizeOf p.blk - Eh.hdrSize) []

/-- The pointers an environment step gets (docs: calls, "Pointers the environment holds"): the
pointer arguments it may capture (`Captures.escapes`), and those it loads from the blocks
`readable` admits (`envLoads`). -/
def envGets (params : List ParamAttrs) (args : List Val) (held : List BlockId) (eh : List Ptr)
    (before after : Mem) (readable : BlockId → Bool := fun _ => true) : List Ptr :=
  argPtrsWhere (·.captures.escapes) params args ++ envLoads args held eh before after readable

/-- **Whether the environment surely holds a pointer to block `b` with the root set `T` of
`St.envHeld`** during a step that loads `loads` (`envLoads`), the live activations being `acts` and
the live frames' `frames` (`StG.liveFrames`): one a live environment frame holds as its argument
(`frameRoot?`), which a call gave it; one without a root, which stands for the block's escape (the
environment can name the block, or a pointer to it reached it, `heldIn`); one it may have kept in
its own memory (`kept`, `St.envKept`: an earlier step that may write `inaccessiblemem` surely held
it, `StG.keepGot`), when this step may read `inaccessiblemem` (`readKept`: a `read` or `readwrite`
right; under `write`, "reading the location prior to writing it results in a poison value",
`LangRef c46feed:2339-2340`): some environment the declarations allow stores it there and loads it
back; or one it loads at this step, with the roots it
is stored with (not one it produced, `Root.env`). Any other entry is one it may or may not hold: a
pointer it kept from an earlier step or call that could store it only where the module may have
overwritten it, or not at all where this step can load it, or got through a parameter that forbids
the access through that copy (docs: calls, "The environment's approximate root sets"). -/
def heldExact (acts : List Act) (frames : List Nat) (loads : List Ptr)
    (kept : List (BlockId × List Root)) (readKept : Bool) (b : BlockId) (T : List Root) : Bool :=
  T.isEmpty || (frameRoot? frames T).isSome || (readKept && kept.contains (b, T)) ||
    loads.any fun q => q.blk == b && !q.tags.contains .env && q.tags.filter (Root.envKeeps acts) == T

/-- **The root sets of `envCands` the environment surely may use** (the exact set), during a step
that loads `loads` (`envLoads`): the call's pointer arguments' own, not the root sets a pointer it
produced (`Root.env`) stands for (`rootSetsIn`), and those of the pointers it holds that it surely
holds (`heldExact`). The others are approximate: an access that breaks a rule, or changes a live
activation's shadows, only through them is `unsupported` (`checkEnvAccess`, `envApproxWhy?`). -/
def envCandsExact (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (mm : Mem) (b : BlockId) (write : Bool) : List (List Root) :=
  let viaArgs := if write then eff.argmem.writes else eff.argmem != .none
  let viaHeld := if write then (if s.addrs.errno.isSome then eff.other.writes else eff.othersWrite)
    else eff.other != .none
  let argOk (a : ParamAttrs) := !a.readnone && if write then !a.readonly else !a.writeonly
  let fromArgs := if viaArgs then
    (((argPtrsWhere argOk params args).filter fun q => q.blk == b && !q.tags.contains .env).map
      (·.tags)).filter fun T => !capturesRevoked (s.liveActsFor T) write T
    else []
  let held := if viaHeld then
      (s.heldOf mm.meta? b).filter fun T =>
        heldUsable s.liveFrames (s.envFrameOf params args) (s.liveActsFor T) write T &&
          heldExact s.liveActs s.liveFrames loads s.envKept (eff.inaccessiblemem.allows false) b T
    else []
  if write then fromArgs ++ held
  else (fromArgs ++ held).map (·.filter fun | .inr .. => false | _ => true)

/-- **What an environment step that may write `inaccessiblemem` keeps** (`St.envKept`): the
pointers it surely got, its pointer arguments it may capture and the pointers it loads from blocks
it may read (`gets`, `envGets`, `envMayLoad`), each as the entry of `St.envHeld` it makes (its
roots that still restrict anything, `Root.envKeeps`). It may store them in its own memory, "memory which is not accessible by the
current module" (`LangRef c46feed:2350-2351`), which no module write reaches, and a later step
that may read that memory may use them (`heldExact`). Not a pointer it produced (`Root.env`),
which stands for those it holds; not one without a root, nor one a live environment frame holds
as its argument (`frameRoot?`), which it surely holds anyway while they are so. -/
def StG.keepGot (s : StG H) (gets : List Ptr) : StG H :=
  s.setEnvKept <| gets.foldl (init := s.envKept) fun kept q =>
    let T := q.tags.filter (Root.envKeeps s.liveActs)
    if q.tags.contains .env || T.isEmpty || (frameRoot? s.liveFrames T).isSome ||
        kept.contains (q.blk, T) then kept
    else (q.blk, T) :: kept

/-- `St.envKept` pruned as `St.envHeld` was (`StG.pruneHeld`): each entry's roots that restrict
nothing any more go, and an entry `St.envHeld` no longer has (a freed block's, or one whose roots
all went) goes. -/
def StG.pruneKept (s : StG H) : StG H :=
  s.setEnvKept <| (s.envKept.map fun (b, T) => (b, T.filter (Root.envKeeps s.liveActs))).filter
    s.envHeld.contains

omit [Who] in
/-- Keeping changes no memory (`StG.keepGot`). -/
@[simp] theorem StG.mem_keepGot (s : StG H) (gets : List Ptr) : (s.keepGot gets).mem = s.mem := rfl

omit [Who] in
/-- Pruning the kept entries changes no memory (`StG.pruneKept`). -/
@[simp] theorem StG.mem_pruneKept (s : StG H) : s.pruneKept.mem = s.mem := rfl

/-- `s` with what an environment step gets recorded (`envGets`, `StG.noteHeld`): the pointers it may
use during the step. Whether it keeps them is `checkEnvStep`'s decision. Nothing to do before a
pointer may carry a root (`StG.tagged`: a parameter root or an `inrange` window). -/
def StG.noteEnvStep (s : StG H) (params : List ParamAttrs) (args : List Val) (before after : Mem) :
    StG H :=
  if !s.tagged then s else
    s.noteHeld before.meta?
      (envGets params args (envHeldBlocks s.liveFrames s.envHeld) s.eh before after)

/-- Whether an external call with effective `memory(...)` `eff` may keep a pointer it is given or
loads, for a later step or call: only by writing it somewhere, so only if `eff` allows some write
(`MemEffects.anyWrite`). An external that writes no memory (`memory(read)`, `memory(none)`: C's
`pure`, `const`) cannot store it, and the callbacks it may make cannot either (`callbackFits`).
LLVM's FunctionAttrs relies on this: it infers `readonly`,
`nofree` and `captures(address)` on a parameter passed to such a call. Such an external still
holds what it got during the step, and may hand it back: its result, or a callback's argument,
may be (based on) one of its arguments, as an identity function's is. So what it got is held for
the step only (`markStepOnly`), and stays held for the blocks the values it hands over point
into, whose `Root.env` stands for it (`StG.settleHeld`). -/
def MemEffects.mayKeep (eff : MemEffects) : Bool := eff.anyWrite

/-- `held` with the entries not in `kept` marked as held for the current environment step only:
`Root.env` first (`St.envHeld`; `heldIn` reads them without the mark). -/
def markStepOnly (kept held : List (BlockId × List Root)) : List (BlockId × List Root) :=
  held.map fun e => if kept.contains e then e else (e.1, .env :: e.2)

/-- **The end of an environment step's holding** (`MemEffects.mayKeep`): the entries held for the
step only (`markStepOnly`) go, except those of the blocks `keep` into which the values the step
hands over point (its result, a callback's arguments). A pointer it produced there carries
`Root.env`, which stands for the pointers the environment held when it produced it
(`rootSetsIn`): those entries stay, unmarked, so that the value keeps the roots of the argument
it may be. Nothing changes after a step that may keep what it got: no entry is marked. -/
def StG.settleHeld (s : StG H) (keep : List BlockId) : StG H :=
  s.setEnvHeld <| s.envHeld.filterMap fun
    | (b, .env :: T) => if keep.contains b then some (b, T) else none
    | e => some e

/-- Some root set of `sets` carries the root of an ended activation whose `captures` withdrew a
right: a pointer through which every access (`captures(none)`), or every store
(`captures(read_provenance)`), is UB (`rootsForbid`). Ended on every thread: another thread's live
activation is live (`StG.liveActs`, docs: threads and GPU launches, "Activations across
threads"). -/
def StG.revokedIn (s : StG H) (sets : List (List Root)) : Bool :=
  sets.any fun T => T.any fun
    | .arg a _ keep => keep != .all && !s.liveActs.any (·.id == a)
    | .inr .. | .env | .mask .. => false

/-- The root sets of the pointers an environment step may use, `held` its held pointers (current
or new) and `args` the call's arguments (each with the sets it may carry, `rootSetsIn`). -/
def StG.envSets (s : StG H) (args : List Val) (mm : Mem) : List (List Root) :=
  s.envHeld.map (·.2) ++ (Val.ptrLeavesList args).flatMap (rootSetsIn s.envHeld mm.meta?)

/-- Nothing an environment step does can break a rule: no live activation restricts memory,
frees or a parameter, and no pointer the step may use, held or an argument (`sets`,
`StG.envSets`), is revoked (`StG.revokedIn`), and no other thread's live activation limits this
thread's accesses and frees (`HeapReg.quiet`, always so at `Mem`). The common case, checked
first. -/
def StG.envFree (s : StG H) (sets : List (List Root)) : Bool :=
  HeapReg.quiet s.mem &&
    (s.acts.all (fun a => a.mem == .readwrite && !a.nofree && a.params.isEmpty &&
      a.inaccmem == .readwrite && a.errnomem == .readwrite) && !s.revokedIn sets)

/-- An environment read can break a rule: a live activation forbids reads of a kind (`none`), or
has a `readnone` or (exact) `noalias` parameter, or a pointer the step may use is revoked (`sets`,
`StG.envSets`), or another thread's live activation may judge them (`HeapReg.quiet` fails; never
at `Mem`). Otherwise judging the reads changes nothing (`checkEnvStep`). -/
def StG.envReadsJudged (s : StG H) (sets : List (List Root)) : Bool :=
  !HeapReg.quiet s.mem ||
    (s.acts.any (fun a => a.mem == .none || a.argmem == .none ||
      a.params.any fun pr => pr.readnone || pr.noalias) || s.revokedIn sets)

/-- The runs `(offset, count)` of the bytes of block `b` (`size` bytes) that differ between `before`
and `after`, in increasing order. -/
def changedRuns (before after : Mem) (b : BlockId) (size : Nat) : List (Nat × Nat) :=
  ((List.range size).foldl (fun (acc : List (Nat × Nat)) o =>
    if before.byteAt b o == after.byteAt b o then acc
    else match acc with
      | (st, n) :: rest => if st + n == o then (st, n + 1) :: rest else (o, 1) :: acc
      | [] => [(o, 1)]) []).reverse

/-- The pointers through which an environment step may have freed block `b`: those it may write
through (`envCands`), or an unknown one if none is known. -/
def envFreeVias (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (mm : Mem) (b : BlockId) : List (Option Ptr) :=
  match envCands s eff params args mm b true with
  | [] => [none]
  | cs => cs.map fun T => some ⟨b, 0, T⟩

/-- The pointers through which an environment step surely may have freed block `b`, during a step
that loads `loads`: those of `envFreeVias` with a root set it surely may use (`envCandsExact`); none
when it may use none of them, and then the free itself rests on pointers it may or may not hold, so
no rule makes it UB (`envStepForbids`; `envFreeUnsupported?`). -/
def envFreeViasExact (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (mm : Mem) (b : BlockId) : List (Option Ptr) :=
  (envCandsExact s eff params args loads mm b true).map fun T => some ⟨b, 0, T⟩

/-- **The frees of an environment step**: the blocks alive in `before` and freed in `after`, each with
the pointers it may have been freed through (`envFreeVias`). -/
def envFrees (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (before after : Mem) : List (BlockId × List (Option Ptr)) :=
  ((List.range before.blocks.size).filter fun b =>
      before.liveOf b != .freed && after.liveOf b == .freed).map fun b =>
    (b, envFreeVias s eff params args after b)

/-- **Some rule whose breach LangRef makes UB forbids an environment step's free of block `b`**,
through one of the pointers `vias`: another thread's call's `nofreeobj` or exact `noalias`
parameter (`HeapReg.foreignFree`), or a parameter of one of the running thread's activations
(`Act.paramForbidsFree`: `nofreeobj`, whatever the pointer; `nofree`, the free based on it; exact
`noalias`, the call having accessed the block through it and the free not based on it). Not a
function's `nofree`, whose breach LangRef gives no consequence (`LangRef c46feed:2435-2450`) and
LLVM 23.1.6 exploits (`fnNofreeWhy`): such a free is UB too, judged after these
(`envStepForbids`), as the module's is (`StG.fnNofreeOnly`). -/
def StG.envFreeRuleForbids (s : StG H) (b : BlockId) (vias : List (Option Ptr)) : Bool :=
  HeapReg.foreignFree s.mem b vias || s.acts.any fun a => vias.any (a.paramForbidsFree b ·)

/-- **The rule an environment step's forbidden free of block `b` breaks**, through one of the
pointers `vias` (`StG.envFreeRuleForbids`), as `StG.freeWhy` names it for the module's frees:
another thread's call's `nofreeobj` parameter (`HeapReg.foreignFree` through no pointer, which only
`nofreeobj` answers) or exact `noalias` one, a `nofreeobj` parameter of one of the running thread's
activations, a `nofree` one through a pointer based on it, or an exact `noalias` one the call
accessed the block through (`Act.paramForbidsFree`). -/
def StG.envFreeWhy (s : StG H) (b : BlockId) (vias : List (Option Ptr)) : String :=
  if HeapReg.foreignFree s.mem b [] then
    s!"nofreeobj: an external call frees block {b} while another thread's call holds it"
  else if HeapReg.foreignFree s.mem b vias then
    s!"noalias: an external call frees block {b}, not through the parameter, while another \
      thread's call that accessed it through a noalias parameter runs"
  else if s.acts.any fun a => a.params.any fun pr => pr.blk == b && pr.nofreeobj then
    s!"nofreeobj: an external call frees block {b}, the object of a nofreeobj parameter"
  else if s.acts.any fun a => a.params.any fun pr => pr.blk == b && pr.nofree &&
      vias.any (·.all fun q => q.tags.any (Root.isArg a.id pr.idx)) then
    s!"nofree: an external call frees block {b} through a pointer based on a nofree parameter"
  else
    s!"noalias: an external call frees block {b}, not through the parameter, which a call \
      accessed through a noalias parameter"

/-- The bytes an environment step changed (from `before` to `after`) that are fragments of a pointer
it produced (`Byte.ofEnv` gives them no root) into a block it holds rooted pointers to, marked with
the roots `tagsOf` gives that block (`Root.env`: the pointer is based on one of those it holds,
`StG.rootSets`; and the revocation roots of the frames that hold it, `frameRootsOf`). A fragment
into a block `tagsOf` gives none keeps no root, which stands for the same (`heldIn`). -/
def Mem.markEnvFrags (before after : Mem) (tagsOf : BlockId → List Root) : Mem :=
  (List.range after.blocks.size).foldl (init := after) fun mm b =>
    match before.meta? b with
    | some k =>
      if before.readBytes b 0 k.size == after.readBytes b 0 k.size then mm
      else (changedRuns before after b k.size).foldl (init := mm) fun mm (o, n) =>
        (List.range n).foldl (init := mm) fun mm i =>
          match after.byteAt b (o + i) with
          | .frag p j as =>
            if p.tags.isEmpty && !(tagsOf p.blk).isEmpty then
              mm.writeBytes b (o + i) [.frag { p with tags := tagsOf p.blk } j as]
            else mm
          | .bits .. | .unspec => mm
    | none => mm

/-- **Whether an environment step reaches block `b` only through copies whose rights ended**
(`mm` the memory after its escape step): no pointer it may write or free through (`envCands`
empty: every one revoked, `capturesRevoked`), and `b` not an exception object the runtime holds,
which no pointer of the module names (`envWriteCands`). LangRef makes the access through such a
copy UB (`LangRef c46feed:3909-3917`), so no legal environment writes or frees `b`, and a run
cannot tell what the module does without it: `revokedWriteWhy`, `revokedFreeWhy`. -/
def envRevokedOnly (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (mm : Mem) (b : BlockId) : Bool :=
  ((mm.meta? b).map (·.kind != .heap .exc)).getD false &&
    (envCands s eff params args mm b true).isEmpty

/-- Why a write of an environment step is `unsupported`: block `b` it reaches only through copies
whose rights ended (`envRevokedOnly`). -/
def revokedWriteWhy (b : BlockId) : String :=
  s!"an external call writes block {b}, which it reaches only through a copy whose rights ended: \
    a write only a revoked copy allows, which no legal environment makes"

/-- Why a free of an environment step is `unsupported`: block `b` it reaches only through copies
whose rights ended (`envRevokedOnly`). -/
def revokedFreeWhy (b : BlockId) : String :=
  s!"an external call frees block {b}, which it reaches only through a copy whose rights ended: \
    a free only a revoked copy allows, which no legal environment makes"

/-- The root sets through which an environment step may have written block `b` (`envCands`), or a
pointer without a root if none is known (an exception object the runtime holds). Another block
without root sets is one the step reaches only through copies whose rights ended
(`capturesRevoked`: an argument's or a held one); `checkEnvStep` refuses a write to it
(`revokedWriteWhy`) before judging it here. -/
def envWriteCands (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (mm : Mem) (b : BlockId) : List (List Root) :=
  match envCands s eff params args mm b true with
  | [] => [[]]
  | cs => cs

/-- The root sets through which an environment step surely may have written block `b`, during a step
that loads `loads` (`envCandsExact`); a pointer without a root where `envWriteCands` gives one for
lack of any known (an exception object the runtime holds). -/
def envWriteCandsExact (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (mm : Mem) (b : BlockId) : List (List Root) :=
  match envCands s eff params args mm b true with
  | [] => [[]]
  | _ => (if s.errnoAt b then [[]] else []) ++ envCandsExact s eff params args loads mm b true

/-- `memory(none)`: no access to any location kind. -/
def MemEffects.noAccess : MemEffects :=
  { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none }

/-- Whether an external call with effective attributes `a` may synchronize with another thread:
it is not `nosync`, and its `memory(...)` lets it access memory. LangRef considers synchronization
possible "in the presence of `atomic` accesses that enforce an order … as well as `convergent`
function calls" (`LangRef c46feed:2552-2554`); a `memory(none)` call makes no access, and at LLVM
23.1.6 the Attributor infers `nosync` for a caller of one (`AttributorAttributes.cpp:2223`; not
FunctionAttrs). A `convergent` call could synchronize without
accessing memory; the front end rejects `convergent` on declarations and call sites
(`Elab.applyFnAttr`, `Elab.elabCall`), so no external call here is one. -/
def FnAttrs.maySync (a : FnAttrs) : Bool := !a.nosync && a.mem != MemEffects.noAccess

/-- The write part of an access right: what it allows of writes. -/
def Access.writePart : Access → Access
  | .read | .none => .none
  | .write | .readwrite => .write

/-- The writes of `memory(...)`: each location kind's right without its reads. -/
def MemEffects.writePart (e : MemEffects) : MemEffects :=
  { argmem := e.argmem.writePart, inaccessiblemem := e.inaccessiblemem.writePart,
    errnomem := e.errnomem.writePart, other := e.other.writePart }

/-- **The blocks an environment step changed that only its `errnomem` right lets it write**: those
whose bytes differ between `before` and `after`, or that it freed, when the call (effective
`memory(...)` `e`, writable argument blocks `args`) has no `other: write` right and the block is
not an argument block it may write under `argmem`. `errno` has no block of its own here: the
havoc lets such a call write any escaped block in its place (`MemEffects.othersWrite`,
`Mem.envWritable`), where LangRef lets it "only write errno" (`LangRef c46feed:2324-2325`). Which
escaped block, if any, holds `errno` is not modelled, so such a change is `unsupported`, after
every rule the step breaks otherwise has been judged UB; the free and write checks skip these
blocks, whose change the declaration may not allow (`checkEnvStep`). An environment that writes
nothing there stays defined. Where the running thread has an `errno` object, that right lets the
call write the object alone instead (`StG.errnoOnly`, `envErrnoEffect`). -/
def errnoOnlyBlocks (e : MemEffects) (args : List BlockId) (before after : Mem) : List BlockId :=
  if e.other.writes || !e.errnomem.writes then []
  else (List.range before.blocks.size).filter fun b =>
    !(e.argmem.writes && args.contains b) &&
      match before.meta? b with
      | some k => (before.liveOf b != .freed && after.liveOf b == .freed) ||
          before.readBytes b 0 k.size != after.readBytes b 0 k.size
      | none => false

/-- `errnoOnlyBlocks` where the running thread has no `errno` object (`Addrs.errno`: a module the
start link has not seen, or a thread of a GPU launch); none where it has one: `errnomem: write` then lets
the environment write that object alone (`envErrnoEffect`), and a change of another block under
that right alone is a write `other` forbids, judged by `envStepForbids` and `checkEnvAccess`. -/
def StG.errnoOnly (s : StG H) (e : MemEffects) (args : List BlockId) (before after : Mem) :
    List BlockId :=
  if s.addrs.errno.isSome then [] else errnoOnlyBlocks e args before after

/-- An activation whose `memory(...)` right `none` on memory blocks hold (`mem`, `argmem`, and
`errnomem`, which judges the `errno` object's block, `Act.errnoView`) reads as `read`: the rights
under which an access the activation forbids is forbidden only as a read under
`none` (`envReadNoneOnly?`). -/
def Act.readsAllowed (a : Act) : Act :=
  { a with mem := if a.mem == .none then .read else a.mem,
           argmem := if a.argmem == .none then .read else a.argmem,
           errnomem := if a.errnomem == .none then .read else a.errnomem }

/-- **Why an environment read of the `size` bytes of block `b`, judged demonically through every
root set `cands` it may use (`checkEnvAccess`), is UB: it breaks only a `memory(...)` right
`none`**:
the access check (`accessCheck`) fails in `s`, and passes once those rights read as `read`
(`Act.readsAllowed`). LangRef gives a read under `none` no consequence ("No reads or writes to the
location are observed outside the function", `LangRef c46feed:2341-2342`; only `read` names one,
for a write, `:2334-2335`), but LLVM reads such a function as reading nothing (`noneReadWhy`), so
such a read is UB once every other rule the step breaks has been judged (`envReadsNoneOnly?`,
`checkEnvReads`); any other rule it breaks (a revoked `captures`, `readnone`, the
exact `noalias` check of this thread's activations, in `s`, and of the other threads',
`checkForeign`) is UB. `s` is the state after the step's writes were judged. An exact form would
have a read under `none` read poison, by `write`'s rule, which would make it defined. -/
def envReadNoneOnly? (s : StG H) (b : BlockId) (size : Nat) (cands : List (List Root)) :
    Option String :=
  if (accessCheck s b 0 cands size false false) matches .error _ &&
      (accessCheck (s.setActs (s.acts.map Act.readsAllowed)) b 0 cands size false false)
        matches .ok _ then
    some s!"memory(...): an external call may read block {b}, which a function's right none \
      excludes (a read under none has no consequence in LangRef)"
  else none

/-- The root sets through which an environment step may read block `b` (`checkEnvStep`, item 6):
those it may read through (`envCands`), and a pointer without a root for an exception object the
runtime holds. -/
def envReadCands (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (after : Mem) (b : BlockId) : List (List Root) :=
  envCands s eff params args after b false ++ (if s.eh.any (·.blk == b) then [[]] else [])

/-- The root sets through which an environment step surely may read block `b`, during a step that
loads `loads` (`envCandsExact`), and a pointer without a root for an exception object the runtime
holds. -/
def envReadCandsExact (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (after : Mem) (b : BlockId) : List (List Root) :=
  envCandsExact s eff params args loads after b false ++
    (if s.eh.any (·.blk == b) then [[]] else [])

/-- **An environment read of the `size` bytes of block `b`** through the root sets `cands` it surely
may use (`envReadCandsExact`), `full` those it may (`envReadCands`; `checkEnvStep`, item 6),
classified on `s₁`, the state after the step's writes were judged: a read that breaks only a right
`none` through `cands` (`envReadNoneOnly?`) is judged by the other threads' activations alone
(`checkForeign`), and answers UB after the step's other reads (`envReadsNoneOnly?`); any
other read is judged whole (`checkEnvAccess`, `full` for the approximation's `unsupported`). -/
def checkEnvRead (s₁ : StG H) (b : BlockId) (size : Nat) (cands full : List (List Root)) :
    MG H Unit :=
  if (envReadNoneOnly? s₁ b size cands).isNone then checkEnvAccess b [(0, size)] cands false full
  else do checkForeign (← get) b 0 cands size false

/-- **Why the reads of an environment step are UB** (LLVM's reading of `none`, `noneReadWhy`): some
live block it may read (root
sets from `s`) is read under a right `none` through the root sets it surely may use
(`envReadCandsExact`, during a step that loads `loads`) and breaks no other rule in `s₁`, the state
after the step's writes (`envReadNoneOnly?`, as `checkEnvRead` classifies it). Checked after every
read that breaks another rule has been judged UB (`checkEnvStep`, item 6): an environment that reads
only that block is one the declaration allows. -/
def envReadsNoneOnly? (s s₁ : StG H) (eff : MemEffects) (params : List ParamAttrs)
    (args : List Val) (loads : List Ptr) (after : Mem) : Option String :=
  (List.range after.blocks.size).findSome? fun b => match after.meta? b with
    | some k =>
      if k.live == .alive && k.size != 0 && !(envReadCands s eff params args after b).isEmpty then
        envReadNoneOnly? s₁ b k.size (envReadCandsExact s eff params args loads after b)
      else none
    | none => none

/-- **The reads of an environment step** (`checkEnvStep`, item 6), judged demonically: every live
block it may read (root sets from `s`, `envReadCands`), each through `checkEnvRead` with the root
sets it surely may use (`envReadCandsExact`, during a step that loads `loads`), classified on `s₁`,
the state after the step's writes (taken here); then UB if one of them breaks only a right `none`
(`envReadsNoneOnly?`, the same classification; LLVM's reading, `noneReadWhy`), after every read
that breaks another rule has been judged UB. -/
def checkEnvReads (s : StG H) (eff : MemEffects) (params : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (after : Mem) : MG H Unit := do
  let s₁ ← get
  for b in List.range after.blocks.size do
    match after.meta? b with
    | some k =>
      let full := envReadCands s eff params args after b
      if k.live == .alive && k.size != 0 && !full.isEmpty then
        checkEnvRead s₁ b k.size (envReadCandsExact s eff params args loads after b) full
    | none => pure ()
  if let some why := envReadsNoneOnly? s s₁ eff params args loads after then ub why

/-- **Why a free of an environment step is `unsupported`**, read after `envStepForbids` found no free
that a rule whose breach LangRef makes UB forbids through the pointers the environment surely may
have used (`envFreeViasExact`), and none that only a function's `nofree` forbids (UB, LLVM's
reading, `fnNofreeWhy`): the first block it freed (`envFrees`, not one of the `errnoOnlyBlocks`)
that such a rule forbids only through a pointer it may or may not hold (one it kept, or an unknown
one). The environment frees only live heap blocks it may write (`Mem.envWritable`), so the free has
no UB of its own. -/
def envFreeUnsupported? (s : StG H) (a : FnAttrs) (params : List ParamAttrs) (args : List Val)
    (before after : Mem) : Option String :=
  let errno := s.errnoOnly a.mem (writableArgBlocks params args) before after
  ((envFrees s a.mem params args before after).find? fun (b, vias) =>
    !errno.contains b && s.freeForbidden b vias && s.envFreeRuleForbids b vias).map fun (b, _) =>
      s!"an external call frees block {b}, which a rule forbids only through a pointer the \
        environment may or may not hold (one it kept from an earlier step or call, or an unknown \
        one)"

/-- The rules an environment step (effective attributes `a`, memory `before` and `after` its
effect, `sets` the root sets it may use, `StG.envSets`) breaks whatever its accesses to blocks:
no way to end (`FnAttrs.envNoAction`: UB whatever the step does, judged here so that it comes
before the step's `unsupported` verdicts), `nosync`, a write to a location kind no block holds that
a live activation excludes, then a read of one that only a right `none` excludes (LLVM's reading),
and a free (`checkEnvStep`, items 2–4) of
a block other than those only `errnomem: write` lets it change (`errnoOnlyBlocks`) that a rule whose
breach LangRef makes UB forbids (`StG.envFreeRuleForbids`) through a pointer the environment surely
may have used (`envFreeViasExact`, during a step that loads `loads`); then a free that only a
function's `nofree` forbids (LLVM's reading, `fnNofreeWhy`). A free such a rule forbids only
through a pointer it may or may not hold is `unsupported` at the end (`envFreeUnsupported?`). -/
def envStepForbids (s : StG H) (a : FnAttrs) (params : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (before after : Mem) (sets : List (List Root)) : Option String :=
  if a.envNoAction then
    some "an external call that is noreturn, willreturn and nounwind: no action ends it"
  else if a.maySync && s.acts.any (·.nosync) then
    some "nosync: an external call that may synchronize with another thread, made by a nosync \
      function"
  else if s.envFree sets then none
  else if let some k := kindExcluded? s.acts a.mem.writePart then
    some s!"memory(...): an external call may access {k}, which the function may not"
  else if let some k := kindExcluded? s.acts a.mem then
    some s!"memory(...): an external call may read {k}, which a function's right none \
      excludes (LLVM reads such a function as reading nothing)"
  else if let some b :=
      ((envFrees s a.mem params args before after).map (·.1)).find? fun b =>
        !(s.errnoOnly a.mem (writableArgBlocks params args) before after).contains b &&
          !(envFreeViasExact s a.mem params args loads after b).isEmpty &&
          s.envFreeRuleForbids b (envFreeViasExact s a.mem params args loads after b) then
    some (s.envFreeWhy b (envFreeViasExact s a.mem params args loads after b))
  else if let some b :=
      ((envFrees s a.mem params args before after).find? fun (b, vias) =>
        !(s.errnoOnly a.mem (writableArgBlocks params args) before after).contains b &&
          !envRevokedOnly s a.mem params args after b &&
          s.freeForbidden b vias && !s.envFreeRuleForbids b vias).map (·.1) then
    some s!"nofree: an external call frees block {b}, which existed when a nofree function was \
      called (LLVM reads such memory as never freed)"
  else none

/-- **Why an environment step is `unsupported` once every rule it breaks has been judged UB**
(`checkEnvStep`, last; a read of a location kind no block holds that only a live activation's
right `none` excludes is UB, LLVM's reading, `envStepForbids`): a block only its `errnomem: write` right
lets it change (`errnoOnlyBlocks`), then a free of a block it reaches only through copies whose
rights ended (`revokedFreeWhy`; never UB, not even under a function's `nofree`), then a free that
only a rule's approximation forbids (`envFreeUnsupported?`; a function's `nofree` is UB,
`envStepForbids`). -/
def envStepUnsupported? (s : StG H) (a : FnAttrs) (params : List ParamAttrs) (args : List Val)
    (before after : Mem) (sets : List (List Root)) (errno : List BlockId) : Option String :=
  if let some b := errno.head? then
    some s!"an external call that may write only errno (errnomem: write) writes block {b}: \
      errno has no block of its own, and which block holds it is not modelled"
  else if s.envFree sets then none
  else if let some (b, _) := (envFrees s a.mem params args before after).find? fun (b, _) =>
      !errno.contains b && envRevokedOnly s a.mem params args after b then
    some (revokedFreeWhy b)
  else envFreeUnsupported? s a params args before after

/-- **Check an environment step against the live activations' limits** (as a frame's
`checkFree` and `checkEffect`; docs: attributes and operand bundles, "Environment steps judged by
live activations"), after the fact (inside `envEffects` it would break `envEffects_run`); `a` is the
call's effective attributes (the declaration's met with the call site's), `params` its declaration's
parameter attributes, `args` its arguments, `before`/`after` the memory around the step's effect:
1. what the environment got (`StG.noteEnvStep`): the pointers it may use in this step; the
   fragments it wrote are marked as produced by it (`Mem.markEnvFrags`); the blocks it changed
   that only its `errnomem: write` right lets it write (`errnoOnlyBlocks`) are left to the end;
2. `nosync`: a live `nosync` activation, "If a `nosync` function does ever synchronize with another
   thread, the behavior is undefined" (`LangRef c46feed:2561-2562`), and an external call that may
   synchronize (`FnAttrs.maySync`: not `nosync`, and not `memory(none)`). UB whatever the
   environment answers, as for its reads: the synchronization is not seen, so the judgement is
   demonic, and it reads no answer (docs: semantics, "Environment answers and their positions"). The
   other ways to synchronise are judged where they happen: an atomic access or fence whose ordering
   may, at the end of the instruction's step (`nosyncLate`, `IR/Sem/Step.lean`); a built-in's or C++
   runtime function's call (`Libc.pending`, `Libc.runtimePending`); a thread-library call
   (`createChecks`, `joinedChecks`, `threadExitWhy`, `syncPending`,
   `IR/Concurrency/ThreadLib.lean`);
3. the location kinds no block holds (`kindExcluded?` on the call's `memory(...)`: demonic, as
   for its reads): UB for a write a live activation excludes, then for a read only a right `none`
   excludes, to which LangRef gives no consequence but LLVM's reading does (`noneReadWhy`);
4. a block alive in `before` and freed in `after` is a free, through any pointer the environment
   may have used (`envFreeVias`; LangRef `nofree` on a parameter: "it is still possible to free the
   underlying object through a pointer that is not based on the argument",
   `LangRef c46feed:1578-1590`), the held ones included: they are pruned only after the step
   (item 7); not the `errnoOnlyBlocks`. UB when a rule LangRef makes UB forbids it
   (`StG.envFreeRuleForbids`) through a pointer the environment surely may have used
   (`envFreeViasExact`: the call's arguments, the live frames' held arguments, rootless pointers,
   the pointers it loads at this step from blocks it may read, `envLoads`, `envMayLoad`);
   `unsupported` at the end when such a rule forbids it only through another pointer it may hold
   (one kept from an earlier step or call, one it produced, an unknown one)
   (`envFreeUnsupported?`); UB when only a function's `nofree` forbids
   it (LLVM's reading, `fnNofreeWhy`), after the rules;
5. a block whose bytes changed is a write of those bytes (`checkEnvAccess`), through every pointer
   it surely may have used (`envWriteCandsExact`), UB on a broken rule; through those it may have
   (`envWriteCands`), noted `unsupported` for the end where they break a rule or change a live
   activation's shadows otherwise (`envApproxWhy?`); a write through pointers all based on an
   `initializes` parameter marks its bytes, through some based and some not it is noted the same
   way (`envMarkSplit`); a write through no pointer it may use (every one a copy whose rights
   ended) is noted `unsupported` (`revokedWriteWhy`); not the `errnoOnlyBlocks`;
6. every live block it may read is read whole (`checkEnvReads`, `checkEnvRead`), through every
   pointer it surely may use (`envReadCandsExact`), and the others as in item 5:
   the environment's reads are not seen, so they are judged demonically, by `readnone`, `noalias`,
   the `memory(...)` rights and revoked `captures`; skipped when none can fire
   (`StG.envReadsJudged`); a read only a right `none` forbids, in the state after item 5, is judged
   by the other threads only (`checkForeign`), then UB (LLVM's reading) once the others are judged
   (`envReadNoneOnly?`, `envReadsNoneOnly?`);
7. the entries of freed blocks and the roots that restrict nothing any more go
   (`StG.pruneHeld`); the environment keeps what it got only if it may write
   (`MemEffects.mayKeep`), otherwise what it got is held for the step only (`markStepOnly`): the
   action's values are decoded against it, then the step's end settles it (`StG.settleHeld`).
   Entries held for an earlier step only (one that ended in a silent step) go first. What a step
   that may write `inaccessiblemem` surely got is kept in its own memory (`StG.keepGot`,
   `St.envKept`), pruned as the held entries are (`StG.pruneKept`).
   Its frees (`envFrees`) and the step itself (`HeapReg.envNote`: the atomic writes it may
   overwrite, its synchronisation) are noted for the other threads' calls (`Reg.noteFree`,
   `Reg.envStep`), after item 4; nothing at `Mem`.
Items 2–4 are `envStepForbids`; 3–6 only when some limit applies, or a pointer the step may use,
held or an argument, is revoked (`StG.envFree`, `StG.envSets`). Last, `unsupported` for the
`errnoOnlyBlocks`, then for a free item 4 leaves (`envStepUnsupported?`), then for an access items
5 and 6 noted (`StG.deferWhy`, unless a refusal was noted before the step: the thread step raises
that one at its end): after every UB the step decides. -/
def checkEnvStep [HeapMem H] (a : FnAttrs) (params : List ParamAttrs) (args : List Val)
    (before after : Mem) : MG H Unit := do
  modify fun t => t.settleHeld []
  let s₀ ← get
  let s := s₀.noteEnvStep params args before after
  let sets := s.envSets args after
  let errno := s.errnoOnly a.mem (writableArgBlocks params args) before after
  -- The pointers the step surely loads: from the blocks it may read (`StG.envMayLoad`).
  let rd := s₀.envMayLoad a.mem params args before
  let loads := envLoads args (envHeldBlocks s₀.liveFrames s₀.envHeld) s₀.eh before after rd
  unless s.envHeld.isEmpty do
    memWrite fun mm => .ok (Mem.markEnvFrags before mm fun b =>
      s.envTags b ++ frameRootsOf s.liveFrames s.envHeld b)
  if let some why := envStepForbids s a params args loads before after sets then ub why
  HeapReg.freeNote (envFrees s a.mem params args before after)
  HeapReg.envNote a.maySync before after
  unless s.envFree sets do
    for b in List.range before.blocks.size do
      match before.meta? b with
      | some k =>
        if after.liveOf b != .freed && !errno.contains b &&
            before.readBytes b 0 k.size != after.readBytes b 0 k.size then
          -- A write no legal environment makes: through no pointer it may use (`revokedWriteWhy`),
          -- noted for the end, after every UB the step decides.
          if envRevokedOnly s a.mem params args after b then
            modify (·.deferNote (revokedWriteWhy b))
          else
            checkEnvAccess b (changedRuns before after b k.size)
              (envWriteCandsExact s a.mem params args loads after b) true
              (envWriteCands s a.mem params args after b)
      | none => pure ()
    if s.envReadsJudged sets then checkEnvReads s a.mem params args loads after
  -- Entries of freed blocks and roots that restrict nothing any more go, after the frees above
  -- were judged through them (`StG.pruneHeld`). The environment keeps what it got only if it may
  -- write it somewhere (`MemEffects.mayKeep`); otherwise it holds it for the step only
  -- (`markStepOnly`), until the action has handed over its values (`StG.settleHeld`).
  modify fun t =>
    let t := (t.setEnvHeld s.envHeld).pruneHeld after.meta?
    t.setEnvHeld <| if a.mem.mayKeep then t.envHeld
      else markStepOnly ((t.setEnvHeld s₀.envHeld).pruneHeld after.meta?).envHeld t.envHeld
  -- A step that may write `inaccessiblemem` may keep what it surely got in its own memory
  -- (`StG.keepGot`): not a pointer stored where it may not read (`envMayLoad`). The kept entries
  -- are pruned as the held ones (`StG.pruneKept`).
  modify fun t => (t.keepGot (if a.mem.inaccessiblemem.writes then
      envGets params args (envHeldBlocks s₀.liveFrames s₀.envHeld) s₀.eh before after rd
    else [])).pruneKept
  if let some why := envStepUnsupported? s a params args before after sets errno then
    unsupported why
  -- An access that only the approximate root sets decide (`envApproxWhy?`), noted as the step's
  -- deferred refusal (`StG.deferNote`): raised here unless one was noted before the step, which
  -- the thread step raises at its end (`raiseDeferred`).
  if s₀.deferWhy.isNone then
    if let some why := (← get).deferWhy then unsupported why

/-! ## Exception objects the C++ runtime holds -/

/-- The live exception objects (family `exc`, `Sem/Eh.lean`) the environment reaches: caught ones
(`St.eh`, which the runtime hands out through `std::current_exception` or a rethrow caught by
reference), escaped ones and arguments. `Mem.envCandidate` leaves them out, since their header is
the runtime's own and only the runtime frees them; `envExcEffects` havocs their thrown values. -/
def excBlocks (mm : Mem) (eh : List Ptr) (args : List BlockId) : List BlockId :=
  (List.range mm.blocks.size).filter fun b => match mm.meta? b with
    | some k => k.kind == .heap .exc && k.live == .alive &&
        (k.escaped || args.contains b || eh.any (·.blk == b))
    | none => false

/-- The blocks the thrown values of the caught exceptions point into: escape roots of every
environment step, since the environment can load any pointer the thrown value holds (not through
a copy it may not use for good, `Byte.reachBlk?`; `live`: the live module activations,
`StG.liveModAct`). -/
def excRoots (mm : Mem) (live : Nat → Bool) (eh : List Ptr) : List BlockId :=
  eh.flatMap fun p => mm.fragTargets live p.blk Eh.hdrSize (mm.sizeOf p.blk - Eh.hdrSize) []

/-- The environment's writes to the thrown values of the exception objects it reaches
(`excBlocks`), after `envEffects`: one answer per byte of `[hdrSize, size)` of each, whatever the
attributes (`havocBlock`: `0` keeps the byte), taking effect when `memory(...)` lets the callee
write escaped memory (or argument memory, for an argument). A fragment it writes points into an
escaped block or one of `frags`, the blocks live environment frames hold (`Mem.envFrag`, as in
`envEffects`; `LangRef c46feed:3914-3932` lets a callee copy a pointer it does not capture), and
gets the holding frames' roots after the step (`Mem.markEnvFrags`). The header is never written and
the object never freed: only the runtime does either. `lim` is the interpreter-only cap. -/
def envExcEffects [HeapMem H] (a : FnAttrs) (args frags : List BlockId) (lim : Option Nat) :
    MG H Unit := do
  let mm ← getMem
  let bs := excBlocks mm (← get).eh args
  let sizes := bs.map fun b => mm.sizeOf b - Eh.hdrSize
  envGuard lim sizes.sum
  let ans ← sizes.mapM chooseEnvs
  let writable (b : BlockId) : Bool := a.mem.othersWrite || (a.mem.argmem.writes && args.contains b)
  setMem <| (bs.zip ans).foldl (init := mm) fun m (b, cs) =>
    if writable b then Mem.havocBlock (mm.envFrag frags) b m Eh.hdrSize cs else m

/-- **The attributes the havoc reads** (`envEffects`, `envExcEffects`) where the running thread has
an `errno` object (`Addrs.errno`, `obj`): `errnomem` no longer lets the havoc write escaped blocks
(`MemEffects.othersWrite`), since `errno` has a block of its own (`envErrnoEffect`). Unchanged
where there is none. -/
def FnAttrs.forHavoc (a : FnAttrs) (obj : Bool) : FnAttrs :=
  if obj then { a with mem := { a.mem with errnomem := .none } } else a

/-- **The environment's write of the running thread's `errno` object** (`Addrs.errno`: the
initial thread's, the start link's global; another thread's, its own block of family `lib`), after
`envEffects`: one answer per byte of the block, read
whenever the object exists, whatever the attributes (`havocBlock`: `0` keeps the byte; data bytes
only, an `int`), taking effect when the call's `errnomem` right lets it write (LangRef `memory`,
`errnomem`, "accesses to the `errno` variable"; LLVM infers `memory(errnomem: write)` for the math
functions, `BuildLibCalls.cpp:1361-1366`), escaped or not: the library reaches its thread's
`errno` without a pointer. The live activations judge the change under their `errnomem` right
(`checkEnvStep`, `envCands`, `StG.errnoAt`). Nothing where there is no object. -/
def envErrnoEffect [HeapMem H] (a : FnAttrs) : MG H Unit := do
  let mm ← getMem
  let bs := ((← get).addrs.errno.map (·.blk)).toList
  let ans ← (bs.map mm.sizeOf).mapM chooseEnvs
  setMem <| (bs.zip ans).foldl (init := mm) fun m (b, cs) =>
    if a.mem.errnomem.writes then Mem.havocBlock (fun _ => false) b m 0 cs else m

/-- Whether a defined function with attributes `f` may access memory the module holds: its declared
`memory(...)` lets it access argument or other memory. A callee that may not can neither access
nor free an object the module passed to the external (a free accesses the object). -/
def FnAttrs.mayAccessMem (f : FnAttrs) : Bool :=
  f.mem.argmem.join f.mem.other != .none

/-- Whether an external's parameter with attributes `a` restricts how its argument's object is
accessed or freed during the call through pointers based on it, or not based on it: `noalias`,
`readonly`, `readnone`, `nofree`. A `nofreeobj` parameter restricts the object whatever the pointer:
its limits judge the callbacks' frees (`ExtLimits.objs`, `StG.extFreeCut?`). -/
def ParamAttrs.restrictsObject (a : ParamAttrs) : Bool :=
  a.noalias || a.readonly || a.readnone || a.nofree

/-- **Why a callback into `fn` during the external call `e` (`who` names it, `params` its
declaration's parameter attributes) is `unsupported`**, if it is, after its UB (`callbackNorecWhy`);
the checks read no answer:
* it does not surely stay within the external's attributes (`callbackFits`);
* a parameter that restricts its object through pointers based on it or not
  (`ParamAttrs.restrictsObject`: `noalias`, `readonly`, `readnone`, `nofree`) has a non-null pointer
  argument and the callee may access memory (`FnAttrs.mayAccessMem`): the callback's accesses are
  part of the call, and they are not judged against that rule (`LangRef c46feed:1511-1517` for
  `noalias`). A `nofreeobj` parameter is judged at the callback's frees (`StG.extFreeCut?`).
  An exact form would judge the other parameters at the callback's steps through the frame roots
  of the arguments the call holds (`heldArgs`), and cut the run where one breaks them. -/
def callbackRefused? (who : String) (params : List ParamAttrs) (e : EnvFrame) (fn : Func) :
    Option String :=
  if !callbackFits e.attrs fn.attrs then
    some s!"callback into @{fn.name}, whose declared attributes may exceed those of {who}"
  else if fn.attrs.mayAccessMem && (params.zip e.args).any fun (a, v) =>
      a.restrictsObject && (Val.ptrLeaves v).any (· ≠ Ptr.null) then
    some s!"callback into @{fn.name} during {who}, whose pointer parameter restricts its object \
      (noalias, readonly, readnone or nofree): the callback is not judged against it"
  else none

/-- **The reason a callback into a defined function that closes a cycle of the call graph through a
`norecurse` function of the module is UB** (`closesNorecurse`), as a call in the module is
(`enterActive`). LangRef gives the violation no consequence (`LangRef c46feed:2520-2523`), but LLVM
23.1.6 turns the globals only a `norecurse` function accesses into its locals (GlobalOpt), a
recorded reading (docs: readings of LangRef, "norecurse cycles on the call stack"). Judged before
the callback's refusals (`callbackRefused?`, a `byval` parameter), the decided UB first
(`EnvFrame.step`); an exit handler's after its type and `returns_twice` refusals, a check-order
residue (`exitStep`). A C++ `main` is never a target (`cxxMainCut`), and a `norecurse` external's
callbacks never close a cycle through it (`extTargetCut`, `StG.extReentryCut?`: the callback
cut). -/
def callbackNorecWhy : String :=
  "norecurse: a callback closes a cycle of the call graph through a norecurse function (LLVM \
    localises its globals)"

/-! ## The external call's limits during its callbacks (the callback cut) -/

/-- **The limits of external call `e`** (`ExtLimits`): its effective attributes and its
declaration. -/
def EnvFrame.extLimits (e : EnvFrame) : ExtLimits := { attrs := e.attrs, decl := e.decl }

/-- The blocks of the non-null pointer arguments `args` of `nofreeobj` parameters (`params`): the
objects an external call's callbacks may not free (`ExtLimits.objs`, `StG.extFreeCut?`). -/
def nofreeobjBlocks (params : List ParamAttrs) (args : List Val) : List BlockId :=
  (argBlocksWhere (·.nofreeobj) params args).filter (· != Ptr.null.blk)

/-- The limits restrict something its callbacks' steps are judged against: the call may call back
(not `nocallback`), and it is `norecurse` (`StG.extReentryCut?`), `nofree` or has a `nofreeobj`
argument (`StG.extFreeCut?`), or `nosync` (an external call in the callback is `nosync` too,
`FnAttrs.underExt`; `StG.extSyncCut?`). -/
def ExtLimits.restricts (L : ExtLimits) : Bool :=
  !L.attrs.nocallback && (L.attrs.norecurse || L.attrs.nofree || L.attrs.nosync ||
    !L.objs.isEmpty)

/-- **The activations with an external call's limits** (`Act.ext`), at its first step, when they
restrict something (`ExtLimits.restricts`): those of the activation the call pushed to hold its
arguments (`held`, `envHold`), otherwise a new activation that holds nothing (id `0`, rights
`readwrite`: it restricts nothing of the module's own). -/
def Act.pushExt (acts : List Act) (held : Bool) (L : ExtLimits) : List Act :=
  if !L.restricts then acts
  else if held then
    match acts with
    | a :: as => { a with ext := some L, nosync := a.nosync || L.attrs.nosync } :: as
    | [] => []
  else { ext := some L, nosync := L.attrs.nosync } :: acts

/-- `s` with an external call's limits on its activations at the call's first step (`first`;
`Act.pushExt`), unchanged at a later step. -/
def StG.pushExtAt (s : StG H) (first held : Bool) (L : ExtLimits) : StG H :=
  s.setActs (if first then Act.pushExt s.acts held L else s.acts)

/-- `s` with the innermost activation popped if it only kept an external call's limits
(`Act.pushExt`): at the call's return, before `envRelease` (an activation that holds the
arguments keeps the limits itself, so this one exists only when that one does not). -/
def StG.popExt (s : StG H) : StG H :=
  s.setActs (match s.acts with
    | a :: as => if a.ext.isSome && a.id == 0 then as else a :: as
    | [] => [])

/-- **The callback targets of external call `e` under its `norecurse`** (the callback cut): none
that is active on the stack `active`, since a callback into it closes a cycle of the call graph
through the external ("the function never occurs inside a cycle in the dynamic call graph",
`LangRef c46feed:2521-2523`, a guarantee the external gives), and the C++ `main` cut
(`cxxMainCut`). -/
def extTargetCut (m : Module) (e : EnvFrame) (active : List FnId) (fs : List FnId) : List FnId :=
  (cxxMainCut m active fs).filter fun f => !(e.attrs.norecurse && active.contains f)

/-- **A call to the external declaration `d` that a callback may not make**: a live `norecurse`
external call of `d` (`StG.extLimits`) is in a callback, so the call closes a cycle of the call
graph through it. The reason, or `none`. -/
def StG.extReentryCut? (s : StG H) (d : DeclId) : Option String :=
  if s.extLimits.any fun (_, L) => L.decl == d && L.attrs.norecurse then
    some (cutWhy "a callback calls again the norecurse external whose callback it is")
  else none

/-- What the assumptions report says under the label `callbacks-within-attributes` (the callback
cut, `Outcome.cut`). -/
def callbackCutNote : String :=
  "an external function's callbacks stay within its declared attributes: under its norecurse, the \
  environment calls back no active function; a run in which a callback calls the external again, \
  or under its nofree frees memory that existed when it was called, or frees the object of a \
  nofreeobj argument, or under its nosync, in a module that may run another thread, makes an \
  atomic access or fence that may synchronise, is not one of the program's runs: it is cut \
  (outcome cut, IR/Sem/Callback.lean, extTargetCut, StG.extReentryCut?, StG.extFreeCut?, \
  StG.extSyncCut?); exit handlers are callbacks of the exit call. A callback whose callee's \
  declaration does not bound it within the call's memory(...) or willreturn, or during a call \
  with a noalias, readonly, readnone or nofree pointer argument, is unsupported (callbackRefused?)"

/-- The environment labels of the callback cut a module takes (`llvm2lean-run --assumptions`): the
callback cut when it declares an external function run as an environment frame, or `exit`, that may
call back and whose limits restrict its callbacks (`ExtLimits.restricts`: `norecurse`, `nofree`,
`nosync`; or a `nofreeobj` parameter; a call site's attribute adds one the report does not see),
the C++ `main` cut (`Module.cxxMainCutUsed`). -/
def Module.envCutNotes (m : Module) : List (String × String) :=
  (if m.decls.any fun d => (d.isEnvFrame || d.builtin? matches some .exit) &&
      (({ attrs := d.attrs } : ExtLimits).restricts ||
        !d.attrs.nocallback && d.paramAttrs.any (·.nofreeobj)) then
    [(callbackCutLabel, callbackCutNote)] else []) ++
  (if m.cxxMainCutUsed then [("cxx-main-not-called", cxxMainCutNote)] else [])

/-! ## Exit processing (C17 7.22.4.4, Itanium ABI §3.3.6) -/

/-- Begin exit processing in frame `e`, to end as `how` (`EnvExit`): UB if it has begun already
(`exit` called twice, or from an exit handler; C17 7.22.4.4p2); when handlers are registered
(each is a call back into the module), UB if the frame's own attributes are `nocallback` (the
built-in `exit`'s declaration or call site claims what it does not do). The frame's limits then act
while the handlers run, its callbacks (`ExtLimits`, `Act.pushExt`: on the activation the built-in
`exit` runs under, `withLimits`, which stays open, so that its own limits count as the call's; on a
new activation for an environment frame's exit; the callback cut: under a `nofree` `exit`, a
handler's free of a block that existed when exit processing began cuts the run). The frame then runs
the handlers (`exitStep`). -/
def beginExit (e : EnvFrame) (how : EnvExit) : MG H StepRes := do
  let x := (← get).atexit
  if x.exiting then ub "exit: exit processing has already begun (C17 7.22.4.4p2)"
  if !x.handlers.isEmpty && e.attrs.nocallback then
    ub "exit: the exit handlers call back into the module, but nocallback forbids it"
  modify fun s => s.setAtexit { x with exiting := true }
  -- The handlers are the call's callbacks: its limits judge them (`ExtLimits`, `Act.pushExt`), on
  -- the activation the built-in `exit` runs under (`withLimits`, open while the handlers run; its
  -- frame is not `started`), otherwise on one of their own; the run ends inside it.
  let mark ← LHeap.access ‹Who› (.actMark false)
  modify fun s => s.setActs (Act.pushExt s.acts (!e.started) { e.extLimits with mark })
  return .inl (.env { e with exit := some how })

/-- What exit processing in frame `e` (to end as `how`) is a callback of, for messages: the
`exit` call's declaration, or the program's start after the entry function returned. -/
def exitWho (m : Module) (e : EnvFrame) (how : EnvExit) : String :=
  match how, m.decls[e.decl]? with
  | .ret _, _ => "the exit processing after the entry function returned"
  | _, some dc => s!"@{dc.name}"
  | _, none => "the exit processing"

/-- The parameter attributes of the call whose exit processing frame `e` runs (`callbackRefused?`):
the `exit` call's declaration's; none for the start frame, which names no declaration. -/
def exitCallParams (m : Module) (e : EnvFrame) (how : EnvExit) : List ParamAttrs :=
  match how, m.decls[e.decl]? with
  | .ret _, _ => []
  | _, some dc => dc.paramAttrs
  | _, none => []

/-- **The answer for an exit handler pointer `p` without provenance** (`exitStep`): `unsupported`
for a nonzero address, which `inttoptr` may have based on a function (`LangRef c46feed:3869-3871`)
the semantics does not track, as a call through one is (`Callee.resolve`); UB for a null or poison
pointer, which designates no function (an invalid argument value of `__cxa_atexit`, C17 7.1.4p1;
`__cxa_atexit`'s own poison check refuses a poison one first). -/
def handlerRefusal : PPtr → Outcome
  | .noprov a .. =>
    if a == 0 then
      .ub "exit handler: not a function, a null pointer (an invalid argument of __cxa_atexit, \
        C17 7.1.4p1)"
    else
      .unsupported "exit handler: a pointer without provenance (inttoptr): the function it is \
        based on is not tracked"
  | _ => .ub "exit handler: not a function (an invalid argument of __cxa_atexit, C17 7.1.4p1)"

omit [Who] in
/-- The answer for a handler without provenance is UB or `unsupported`, never a stack overflow. -/
theorem handlerRefusal_ne_stackOverflow (p : PPtr) : handlerRefusal p ≠ .stackOverflow := by
  unfold handlerRefusal; split
  · split <;> exact fun h => Outcome.noConfusion h
  · exact fun h => Outcome.noConfusion h

/-- The exit handler's function type: `void (ptr)`. -/
def handlerTy : FnTy := ⟨[.ptr], .void, false⟩

/-- **What makes an exit handler `fn` `unsupported`** (`exitStep`): ABI attributes on its parameter
or result, which the runtime's call through `void (*)(void *)` does not pass (`abiMismatch`, as for
a start routine, `startPending`): a `byval` or `sret` parameter is on one side of the call only, and
LangRef says only that the behavior "may be undefined" (`LangRef c46feed:1323-1325`), which leaves
it to the target; a `writable` parameter, whose caller's obligations (the store-back) are not
modelled for the runtime's call. The reason, or `none`. -/
def handlerAttrRefusal? (fn : Func) : Option String :=
  match abiMismatch [{}] {} fn.paramAttrs fn.retAttrs 1 with
  | some why => some s!"exit handler: ABI attributes the runtime's call does not pass: {why}"
  | none =>
    if fn.paramAttrs.any (·.writable) then some "exit handler with a writable parameter" else none

/-- One step of a frame in exit processing (`e.exit = some how`): call back the latest registered
handler `dtor(obj)`, removed first, so that a handler registered meanwhile runs next (C17
7.22.4.4p3); when none is left, end as `how` says: return the entry function's result, or exit
with the status. A handler is called through its pointer as `void (ptr)`, the C library's own
call:

* UB if that pointer designates no function: a null one (a provenance-less 0 included), a pointer
  to a block that is not code, or a poison one (which `__cxa_atexit`'s own poison check already
  refuses). The registration passed an invalid argument value to a library function (C17 7.1.4p1;
  the Itanium ABI states no rule of its own for `__cxa_atexit`);
* `unsupported` for a provenance-less nonzero address, which `inttoptr` may have based on a
  function (`LangRef c46feed:3869-3871`), as a call through one is (`Callee.resolve`;
  `handlerRefusal` answers both without provenance);
* `unsupported` for a function of another type than `void (ptr)`: LangRef leaves a call whose
  signature does not match the callee's to the target (`LangRef c46feed:14347-14350`) and C17's
  rule (6.5.2.2p9) is on C types, which the module does not carry, as for a start routine
  (`startPending`);
* `unsupported` for ABI attributes on its parameter or result, or a `writable` parameter
  (`handlerAttrRefusal?`), as for a start routine (`startPending`);
* `unsupported` if it is a declaration that may return twice (`Code.returnsTwice`, as
  `Call.targetRefusal?`), and when `callbackRefused?` refuses it, as any callback of the frame.

Every refusal of the step comes after its UB: the pointer's (no function), the only UB the step
decides by itself; the handler's own checks of its argument run in its call. -/
def exitStep (m : Module) (e : EnvFrame) (how : EnvExit) : MG H StepRes := do
  let x := (← get).atexit
  match x.handlers, how with
  | _, .main => throwIllFormed "the start frame runs only after the entry function returns"
  | [], .ret v => return .inr (.inl (.ret v))
  | [], .status c => throw (.exit c)
  | (dtor, obj) :: rest, _ => do
    modify fun s => s.setAtexit { x with handlers := rest }
    let code ← match ← dtor.asPtr with
      | .val q =>
        match (← getAddrs).codeAt q with
        | some c => pure c
        | none => ub "exit handler: not a function (an invalid argument of __cxa_atexit, \
            C17 7.1.4p1)"
      | p => throw (handlerRefusal p)
    unless (← codeTy m code) == handlerTy do
      unsupported "exit handler: a function whose type is not void (ptr) (target-specific in \
        LangRef; C17's rule is on C types)"
    -- A handler that may return twice is `unsupported`, as a call of one is
    -- (`Call.targetRefusal?`):
    -- no non-local jump is modelled.
    if code.returnsTwice m {} then
      unsupported s!"exit handler @{code.declName m}, which may return twice (returns_twice): \
        non-local jumps are not modelled"
    -- The runtime calls the handler without ABI attributes (`handlerAttrRefusal?`).
    if let .fn f := code then
      let fn ← m.func? f
      -- A handler that closes a `norecurse` cycle: UB (`callbackNorecWhy`), after the handler's
      -- type and `returns_twice` refusals (a check-order residue), before its attribute refusals.
      if closesNorecurse m (← get).active f then ub callbackNorecWhy
      if let some why := handlerAttrRefusal? fn then unsupported why
      -- A handler is a callback of the frame (`callbackRefused?`): of the `exit` call, or of the
      -- start frame (no declaration, no attributes) after the entry function returned.
      if let some why := callbackRefused? (exitWho m e how) (exitCallParams m e how) e fn then
        unsupported why
    return .inr (.inr ({ code, args := [obj], argTys := [.ptr] }, .env e))

/-- **Why an external call's result `v` is `unsupported`**: a non-null pointer from a declaration
whose `allockind` names `realloc` (`FnAttrs.allocRealloc`), which "returns a new block of memory
or null" whose contents, "from the start of the block up to the smaller of the original
allocation size and the new allocation size", match the `allocptr` argument's, which it
invalidates (`LangRef c46feed:2135-2139`): neither the kept contents nor the invalidation is
modelled. Judged after the result's attributes (UB first). -/
def reallocRefused? (a : FnAttrs) (name : String) (v : Val) : Option String :=
  if a.allocRealloc && (Val.ptrLeaves v).any (· ≠ Ptr.null) then
    some s!"call to @{name}: allockind(\"realloc\"): its result keeps the contents of its \
      allocptr argument, which is not modelled"
  else none

mutual
/-- Whether a value handed to the environment holds a pointer other than null: a pointer with
provenance, a non-zero address without one, or a poison pointer, in any leaf. -/
def Val.someNonNullPtr : Val → Bool
  | .ptr (.val p) => p ≠ Ptr.null
  | .ptr (.noprov x ..) => x ≠ 0
  | .ptr .poison => true
  | .vec vs | .agg vs => Val.someNonNullPtrList vs
  | _ => false
/-- `Val.someNonNullPtr` of a list. -/
def Val.someNonNullPtrList : List Val → Bool
  | [] => false
  | v :: vs => Val.someNonNullPtr v || Val.someNonNullPtrList vs
end

/-- **Why the return of an `allockind("free")` external is `unsupported`** (docs: attributes and
operand bundles, "Attributes the semantics does not judge"): the function "frees the block of memory
specified by `allocptr`" (`LangRef c46feed:2140-2141`), which the environment frame does not do: the
front end does not keep which argument is the `allocptr`, and a free of a block the function's
family does not own, or of a pointer that does not start a block, has no consequence LangRef states.
So a return with a non-null pointer argument `args` has no claim, after every check of the step and
of the result (the declaration's return attributes); one whose pointer arguments are all null frees
nothing, and is exact. An exact form would keep the `allocptr` index and free the block when it is
a live block of the declaration's family at its start, and answer `unsupported` otherwise. -/
def freeKindRefused? (a : FnAttrs) (name : String) (args : List Val) : Option String :=
  if a.allocFree && Val.someNonNullPtrList args then
    some s!"call to @{name}: allockind(\"free\"): it frees the block of its allocptr argument, \
      which is not modelled"
  else none

/-- **Why an environment result is `unsupported` under `nocreateundeforpoison`**
(`FnAttrs.noCreatePoison`): the result "prior to application of return attributes/metadata"
(`r`, before `checkAttrs`) "will not be undef or poison if all arguments are not undef and not
poison" (`LangRef c46feed:3003-3007`). The environment's poison answer is read whatever the
attributes (docs: semantics, "Environment answers and their positions"), so a poison `r` from
arguments `args` without poison is a behaviour the declaration excludes, and such a run has no
claim; every other result is the attribute's. Before, the attribute was dropped, and the poison
result could reach UB in the module. An exact form would read and ignore the poison answer there,
as under `allockind("alloc")` (`envResult`). -/
def noCreatePoisonRefused? (a : FnAttrs) (name : String) (args : List Val) (r : Val) :
    Option String :=
  if a.noCreatePoison && !Val.hasPoisonList args && r.hasPoison then
    some s!"call to @{name}: nocreateundeforpoison: a poison result from arguments without poison"
  else none

/-- **Why an environment frame's return is `unsupported` under a joined `captures(…, ret: …)`**
(`FnAttrs.capturesRetJoined`): a parameter whose return provenance differs from the other
locations' has a pointer argument (not null). The front end joins the two permissions, so the
environment may have kept a pointer it may only return (`Captures.escapes`), and a later external
call may write the block: behaviours the declaration excludes. The exact form keeps the return
channel per parameter (rows still to convert; docs: pointers, "Capture through the return
channel"). -/
def capturesRetRefused? (a : FnAttrs) (name : String) (args : List Val) : Option String :=
  match a.capturesRetJoined.find? fun i =>
      (args[i]?.map fun v => (Val.ptrLeaves v).any (· ≠ Ptr.null)).getD false with
  | some i =>
    some s!"call to external @{name}: parameter {i} is captures(…, ret: …) with a return \
      provenance other than the other locations': the semantics joins them, so the environment \
      could keep a pointer it may only return"
  | none => none

/-- **A call-site `noalias` result without a size** (`FnAttrs.siteRet`, set by `Code.siteAttrs`
with the larger `dereferenceable(_or_null)` of the two sides): a non-null result is `unsupported`
when neither side gives those bytes and the declaration no `allocsize`. The fresh block's size
would be the environment's choice, an access past it UB for some choices only, and the memory
model has no block of unknown size. -/
def siteSizeRefused? (a : FnAttrs) (name : String) (args : List Val) (v : Val) : Option String :=
  match a.siteRet with
  | some sa =>
    if v.nonNullPtr && max sa.deref sa.derefOrNull == 0 && (allocSizeOf a args).isNone then
      some s!"call to external @{name}: noalias at the call site without dereferenceable or \
        allocsize: the fresh block's size is unknown"
    else none
  | none => none

/-- **Why an environment frame's return is `unsupported`**, after every check of the step and of
the result's attributes: a non-null `realloc` result (`reallocRefused?`), a `free` kind's return
with a non-null pointer argument (`freeKindRefused?`), a poison result `r` (before the return
attributes; `v` after them) under `nocreateundeforpoison` (`noCreatePoisonRefused?`), a pointer
argument of a parameter whose `captures(…, ret: …)` was joined (`capturesRetRefused?`), a
non-null result of a call-site `noalias` without a size (`siteSizeRefused?`). -/
def retRefused? (a : FnAttrs) (name : String) (args : List Val) (r v : Val) : Option String :=
  reallocRefused? a name v <|> freeKindRefused? a name args <|> noCreatePoisonRefused? a name args r
    <|> capturesRetRefused? a name args <|> siteSizeRefused? a name args v

/-- The roots of an environment step's escape (docs: calls, "Escape: what the environment can
reach"): the blocks the environment can name (`Addrs.named`), on the first step the arguments it may
capture (`capturedBlocks`) and the functions whose address it may keep (`addrFnBlocks`), and the
pointees of the caught exceptions (`excRoots`), in memory `mm`. -/
def StG.envRoots (s : StG H) (mm : Mem) (first : Bool) (params : List ParamAttrs) (args : List Val) :
    List BlockId :=
  s.addrs.named ++ (if first then capturedBlocks params args ++ addrFnBlocks mm params args else []) ++
    excRoots mm s.liveModAct s.eh

/-! ## The environment's step -/

/-- The roots of frame `e`'s step (`StG.envRoots`); none for an elided allocation
(`EnvFrame.elided`), which the environment does not see. -/
def EnvFrame.envRoots (e : EnvFrame) (s : StG H) (mm : Mem) (first : Bool)
    (params : List ParamAttrs) : List BlockId :=
  if e.elided then [] else s.envRoots mm first params e.args

/-- The blocks frame `e`'s step scans (`StG.envScan`); none for an elided allocation. -/
def EnvFrame.envScan (e : EnvFrame) (s : StG H) : List BlockId :=
  if e.elided then [] else s.envScan e.args

/-- The blocks frame `e`'s step may write pointer fragments of (`StG.envFrags`); none for an elided
allocation. -/
def EnvFrame.envFrags (e : EnvFrame) (s : StG H) : List BlockId :=
  if e.elided then [] else s.envFrags


/-- **Why an environment frame of declaration `dc` is refused by name**, after the first step's
boundary checks (`EnvFrame.step`): one of the C++ runtime's exit functions that are not modelled
(`Eh.unmodelled?`: an environment frame would register and run nothing at exit); another
standard-library name (`Decl.isStdLib`: its contract is the standard's, docs: library functions,
"Standard-library functions without a built-in"). -/
def Decl.envRefusal? (dc : Decl) : Option String :=
  match Eh.unmodelled? dc.name with
  | some why => some s!"call to @{dc.name}: {why}"
  | none =>
    if dc.isStdLib then
      some s!"call to @{dc.name}: a standard-library function without built-in semantics (its \
        contract is the standard's)"
    else none

/-- **The effective attributes of an elided allocation** (`EnvFrame.elided`): a call served by
LLVM's virtual allocator, "side-effect-free" (`LangRef c46feed:2155-2160`), accesses no memory,
synchronises with nothing, makes no callback, neither unwinds nor ends the program, and returns:
the decoder then takes `ret` whatever the answer (`FnAttrs.envDecode`), and `ret` emits no event
(`MemEffects.anyWrite`). The allocation attributes (`allocsize`, `allockind`, the family) stay: the
result is drawn as the allocator's would be. -/
def FnAttrs.elided (a : FnAttrs) : FnAttrs :=
  { a with mem := MemEffects.noAccess, nosync := true, nocallback := true, willreturn := true,
           nounwind := true, noreturn := false }

/-- The return attributes an environment frame's result is drawn under (`envResult`): the
declaration's `ra`, and `noalias` too for an elided allocation (`EnvFrame.elided`), since the
virtual allocator's block is not one the environment knows: it has not escaped.

Under a call site's `noalias` (`FnAttrs.siteRet`, `Code.siteAttrs`), `noalias` with the larger
`dereferenceable` and `dereferenceable_or_null` of the two sides: the result is null or a fresh,
unescaped block of exactly those bytes at offset 0 (`envResult`), holding data the environment
chooses (`envFillBytes`, from the answer `y`), as a function declared `noalias` hands back
initialised storage; without a size, a non-null result is `unsupported` (`siteSizeRefused?`).
LLVM 23.1.6 reads the call as a new
object from either side (`isNoAliasCall`, through `CallBase::hasRetAttr`), and the attribute
promises storage "disjoint from the storage for any other object accessible to the caller"
(`LangRef c46feed:1535-1537`): an answer into existing storage would break it, and a run need not
consider it. The call site's other return attributes stay claims its caller checks
(`checkAttrsAll`), as on every external call. -/
def EnvFrame.retAttrs (e : EnvFrame) (ra : ParamAttrs) : ParamAttrs :=
  let ra := match e.attrs.siteRet with
    | some sa => { ra with noalias := true, deref := max ra.deref sa.deref,
                           derefOrNull := max ra.derefOrNull sa.derefOrNull }
    | none => ra
  if e.elided then { ra with noalias := true } else ra

/-- **The frame after the elision answer** (allocation elision, `LangRef c46feed:2155-2165`): "for
each allocation there is a non-deterministic choice between calling the allocator as usual, or
using a virtual, side-effect-free allocator instead". For a call to an `allockind("alloc,…")`
external (`FnAttrs.allocNew`), the first step reads one more environment answer `k` after its
boundary checks and refusals (`EnvFrame.step`); odd elides the call: the frame is `elided`, with
the attributes `FnAttrs.elided`. Other frames read none. Pairing an elided allocation with the
elided free of its family is the module's: the block is the allocator's (`envAllocKind`), and a
free of it is judged as any free of such a block. -/
def EnvFrame.elide (e : EnvFrame) (k : Nat) : EnvFrame :=
  if e.attrs.allocNew && k % 2 == 1 then { e with elided := true, attrs := e.attrs.elided } else e

/-- **An external call's attributes `a` in a callback of the live external calls `ls`**
(`StG.extLimits`; the callback cut): the call is part of each enclosing call, whose declared
attributes the environment respects, so it is `nosync` under a `nosync` one (the environment does
not synchronise during it). The other limits are judged at the module's steps, not met: `nofree`
counts from the enclosing call's start, `memory(...)`'s `argmem` is the enclosing call's
arguments'. -/
def FnAttrs.underExt (a : FnAttrs) (ls : List (Nat × ExtLimits)) : FnAttrs :=
  if ls.any (·.2.attrs.nosync) then { a with nosync := true } else a

/-- **The first step's checks of environment frame `e`** of declaration `dc` (`EnvFrame.step`,
`envModel`'s `checks`), in this order: the callback cut of a second call of a `norecurse` external
from its callback (`StG.extReentryCut?`, `Outcome.cut`: the run is none the environment makes); the
UB the standard decides, no way to end (`FnAttrs.envNoAction`), then the boundary checks of the
declaration's parameter attributes (`checkArgs`; docs: attributes and operand bundles, "Value
checks"); then the refusal by name (`Decl.envRefusal?`); then, for an `allockind("alloc,…")`
external, the elision answer (`EnvFrame.elide`). The frame with its checked arguments, marked
started, and its attributes under the live external calls' limits (`FnAttrs.underExt`: in a
callback, an external call is part of the enclosing one). -/
def EnvFrame.firstChecks (dc : Decl) (e : EnvFrame) : MG H EnvFrame := do
  if let some why := (← get).extReentryCut? e.decl then throw (.cut why)
  if e.attrs.envNoAction then
    ub s!"call to external @{dc.name}: noreturn, willreturn and nounwind: no action ends it"
  let args ← checkArgs "parameter" ParamAttrs.forEnv dc.paramAttrs e.args
  if let some why := dc.envRefusal? then unsupported why
  let e₁ : EnvFrame := { e with args, started := true, attrs := e.attrs.underExt (← get).extLimits }
  if e.attrs.allocNew then do let k ← chooseEnv; pure (e₁.elide k) else pure e₁

/-- One step of the environment frame `e` of declaration `dc` (docs: calls, "External calls are
environment frames"): on the first step, the UB the standard decides first: no way to end
(`FnAttrs.envNoAction`), then the boundary checks of the declaration's parameter attributes
(`checkArgs`; docs: attributes and operand bundles, "Value checks"); then the refusals, which come
after them on every heap: by name (`Decl.envRefusal?`: one of the C++ runtime's unmodelled
functions, a standard-library name), and a heap that is not the whole memory (`envWholeMemRefusal`).
Then, on the first step, the shadows of its `initializes` arguments (not for an elided allocation)
and the arguments it holds while it runs (`envHold`); then the memory effect (`envEffects`: escape
what the environment can name, the captured arguments, the pointees of the caught exceptions and
everything reachable from them and from the blocks it scans, its arguments' and those live frames
hold, `StG.envRoots`, `StG.envScan`; havoc the writable set; then `envExcEffects`; `cfg.bulkLimit`
caps the bytes scanned and havocked, interpreter only), whose frees, writes and possible reads the
active functions' limits may make UB (`checkEnvStep`, which also records the pointers the
environment got, and judges `nosync`); then one action (`FnAttrs.envDecode`):

* `ret`: the frame stops holding its arguments, and the bytes of its `initializes` ranges that no
  store based on the argument marked are written poison (`envRelease`); then a value of the declaration's
  return type that its return attributes allow
  (`envResult`; under `noalias`, null or a fresh environment block),
  emitting `extCall` unless `memory(...)` excludes every write (`MemEffects.anyWrite`); the memory
  of its `dead_on_return` parameters is poisoned (`exitParams`);
* `exit`: `exit` with an environment status, which runs the exit handlers (`beginExit`); under
  `nocallback`, or once exit processing has begun, the environment ends the run as `_Exit` would
  (the handlers would be a callback, a second `exit` its own UB);
* `callback` (removed by the frame's own `nocallback`): a call of an exported function or one a
  live frame holds (`envTargets`), with
  arguments its parameter attributes allow (`envVal`); UB if it closes a `norecurse` cycle of the
  module (`callbackNorecWhy`); then `unsupported` if one is `byval` (the
  environment's arguments are not the fresh copies the caller would make), and when
  `callbackRefused?` refuses it (a callee not bounded by the frame's attributes,
  `callbackFits`; a callee that may access memory during a call with a non-null `noalias`,
  `readonly`, `readnone` or `nofree` pointer argument); the targets leave out an active C++ `main`
  and, under `norecurse`, the active functions (`extTargetCut`). A `nocallback`
  *defined* function that is active does not forbid it (LangRef: the attribute "has no effect on
  functions defined in the current module"). -/
def EnvFrame.step (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) : MG H StepRes := do
  let first := !e.started
  -- The first step checks the arguments; the frame keeps the checked values, so that a value an
  -- attribute makes poison is poison in the event and the escape scan too. The UB the standard
  -- decides comes first: no way to end (`FnAttrs.envNoAction`), then the boundary checks, and
  -- only then the refusals: by name (`Decl.envRefusal?`), and the whole memory's below.
  let e ← if !first then pure e else e.firstChecks dc
  -- The environment's effects on memory are on the memory as a whole (`LHeap.wholeMem`).
  match LHeap.wholeMem H with
  | none => throw (envWholeMemRefusal dc e)
  | some _ => do
    envHold first (!e.elided) dc.paramAttrs e.args
    -- The heap's activation mark, the limits' (`ExtLimits.mark`; read at every step, kept at the
    -- first).
    let mark ← LHeap.access ‹Who› (.actMark false)
    modify (·.pushExtAt first (!(heldArgs dc.paramAttrs e.args).isEmpty)
      { e.extLimits with mark, objs := nofreeobjBlocks dc.paramAttrs e.args })
    let mm ← getMem
    let s ← get
    let argBlocks := writableArgBlocks dc.paramAttrs e.args
    envEffects (e.attrs.forHavoc s.addrs.errno.isSome) argBlocks
      (s.heldForWrite dc.paramAttrs e.args) (e.envFrags s)
      (e.envRoots s mm first dc.paramAttrs) (e.envScan s) s.liveModAct cfg.bulkLimit
    envExcEffects (e.attrs.forHavoc s.addrs.errno.isSome) argBlocks (e.envFrags s) cfg.bulkLimit
    envErrnoEffect e.attrs
    checkEnvStep e.attrs dc.paramAttrs (s.frameArgs e.args) mm (← getMem)
    -- The functions it may call back: the exported ones and those live frames hold
    -- (`callbackRefused?` judges the callee).
    let exported := extTargetCut m e (← get).active (← envTargets)
    match e.attrs.envDecode (!exported.isEmpty) (← chooseEnv) with
    | .ret => do
      modify StG.popExt
      envRelease dc.paramAttrs e.args e.attrs.mem
      let r ← envResult e.attrs e.args (e.retAttrs dc.retAttrs) dc.ty.ret
      let v ← checkAttrs "external call result" dc.retAttrs.forEnv r
      if let some why := retRefused? e.attrs dc.name e.args r v then unsupported why
      modify fun s => s.settleHeld ((Val.ptrLeaves v).map (·.blk))
      if e.attrs.mem.anyWrite then SemM.emit (Event.extCall e.decl e.args v)
      exitParams false false (e.args[·]?) (dc.paramAttrs.map (ParamAttrs.envDead e.attrs.mem)) 0
      return .inr (.inl (.ret v))
    | .unwind => unsupported s!"call to external @{dc.name}: unwinding environment"
    | .exit => do
      let c := BitVec.ofNat 32 (← chooseEnv)
      modify fun s => s.settleHeld []
      if e.attrs.nocallback || (← get).atexit.exiting then throw (.exit c)
      beginExit e (.status c)
    | .abort => throw .trap
    | .spin => return .inl (.env e)
    | .callback => do
      let f := exported.getD ((← chooseEnv) % exported.length) 0
      let fn ← m.func? f
      if closesNorecurse m (← get).active f then ub callbackNorecWhy
      -- The environment, as the caller, would make the `byval` copies (`makeCopies`); its arguments
      -- (`envVal`) are not fresh copies.
      if fn.paramAttrs.any (·.byval.isSome) then
        unsupported s!"callback into @{fn.name}, which takes a byval argument"
      if let some why := callbackRefused? s!"@{dc.name}" dc.paramAttrs e fn then
        unsupported why
      let args ← fn.ty.params.zipIdx.mapM fun (t, i) => envVal true (paramAt fn.paramAttrs i) t
      modify fun s => s.settleHeld ((Val.ptrLeavesList args).map (·.blk))
      -- The callee's claims about its result, for the callback's return (`Act.cbLate`).
      modify fun s => s.setActs (Act.setCbLate (CalleeLate.of m args false (.fn f)) s.acts)
      return .inr (.inr ({ code := .fn f, args }, .env e))
    | .none => ub s!"call to external @{dc.name}: noreturn, willreturn and nounwind"

/-- A callee ended into the suspended environment frame `e`. After a callback, the callee's claims
about its result that LangRef gives no consequence (`Act.cbLate`: `returned`, a `noalias` result;
`CalleeLate.why?`) are `unsupported` when broken, after the callee's own UB: the environment was not
compiled against the definition, so they have no stated consequence there either. Then its result
is handed to the environment (its pointers escape, and the environment holds them, `StG.noteHeld`),
which then acts again; an exception from it is
`unsupported` (the environment would catch or propagate it; not modelled). The start frame
(`EnvExit.main`) receives the entry function's result and begins exit processing (C17 5.1.2.2.3:
returning from `main` is calling `exit`); an exception out of the entry function passes through it
(`IR.run` makes it `trap`, which runs no handler). After an exit handler, exit processing goes on;
an exception out of a handler calls `std::terminate` (`trap`). -/
def EnvFrame.resume (e : EnvFrame) : Ret → MG H (CallFrame ⊕ Ret)
  | .ret v => do
    match e.exit with
    | some .main =>
      modify fun s => s.setAtexit { s.atexit with exiting := true }
      return .inl (.env { e with exit := some (.ret v) })
    | some _ => return .inl (.env e)
    | none =>
      match LHeap.wholeMem H with
      | none => unsupported "a callback's result into the environment: the heap is not the whole memory"
      | some _ => do
        let l := ((← get).acts.head?.map (·.cbLate)).getD {}
        let _ ← (if (l.why? v).isSome then unsupported ((l.why? v).getD "") else pure () : MG H Unit)
        modify fun s => s.setActs (Act.setCbLate {} s.acts)
        modify fun s => s.noteHeld (HeapReg.recsOf s.mem) (Val.ptrLeaves v)
        memWrite fun mm => .ok (mm.escapeVal v)
        return .inl (.env e)
  | .unwind _ => do
    match e.exit with
    | some _ => do
      SemM.emit (.signaled 6)
      throw .trap
    | none => unsupported "an exception from a callback unwinding into the environment"

/-! ## LLVM's environment model -/

/-- Run `k` over the whole memory (`LHeap.wholeMem`), or `unsupported` with `what` when the heap
does not offer it. -/
def withWholeMem {α : Type} (what : String) (k : [HeapMem H] → MG H α) : MG H α :=
  match LHeap.wholeMem H with
  | none => unsupported what
  | some _ => k

/-- **LLVM's environment frame as the Core's model** (`EnvModel`, docs: calls, "External calls are
environment frames") for declaration `dc`: the memory effect over the whole memory (`envHold` on the
first step, `envEffects`, `envExcEffects`, judged by `checkEnvStep`), the boundary checks of the
first step, every exported function and every one a live frame holds as a callback target
(`envTargets`; `callbackRefused?` refuses one the frame's attributes do not bound), LLVM's allowed
set and fallback (`FnAttrs.envAllowed`,
`FnAttrs.envFallback`), the values the answers stand for (`envResult`, `envVal`), exit processing
(`beginExit`) and a callback's result handed to the environment. `EnvFrame.step` is the Core's step
at it (`EnvFrame.step_eq_envModel`), `EnvFrame.resume` its resume
(`EnvFrame.resume_eq_envModel`). -/
def envModel (cfg : SemCfg) (m : Module) (dc : Decl) :
    EnvModel Outcome (StG H) Event EnvFrame CallFrame CallTarget Ret FnId where
  frame := .env
  effect := (LHeap.wholeMem H).map fun (_ : HeapMem H) first e => do
    envHold first (!e.elided) dc.paramAttrs e.args
    -- The heap's activation mark, the limits' (`ExtLimits.mark`; read at every step, kept at the
    -- first).
    let mark ← LHeap.access ‹Who› (.actMark false)
    modify (·.pushExtAt first (!(heldArgs dc.paramAttrs e.args).isEmpty)
      { e.extLimits with mark, objs := nofreeobjBlocks dc.paramAttrs e.args })
    let mm ← getMem
    let s ← get
    let argBlocks := writableArgBlocks dc.paramAttrs e.args
    envEffects (e.attrs.forHavoc s.addrs.errno.isSome) argBlocks
      (s.heldForWrite dc.paramAttrs e.args) (e.envFrags s)
      (e.envRoots s mm first dc.paramAttrs) (e.envScan s) s.liveModAct cfg.bulkLimit
    envExcEffects (e.attrs.forHavoc s.addrs.errno.isSome) argBlocks (e.envFrags s) cfg.bulkLimit
    envErrnoEffect e.attrs
    checkEnvStep e.attrs dc.paramAttrs (s.frameArgs e.args) mm (← getMem)
  unsupported e := envWholeMemRefusal dc e
  started e := e.started
  checks e := e.firstChecks dc
  targets e := withWholeMem s!"call to external @{dc.name}: the heap is not the whole memory" do
    return extTargetCut m e (← get).active (← envTargets)
  allowed e c := e.attrs.envAllowed c
  fallback e := e.attrs.envFallback
  ret e := withWholeMem s!"call to external @{dc.name}: the heap is not the whole memory" do
    modify StG.popExt
    envRelease dc.paramAttrs e.args e.attrs.mem
    let r ← envResult e.attrs e.args (e.retAttrs dc.retAttrs) dc.ty.ret
    let v ← checkAttrs "external call result" dc.retAttrs.forEnv r
    if let some why := retRefused? e.attrs dc.name e.args r v then unsupported why
    modify fun s => s.settleHeld ((Val.ptrLeaves v).map (·.blk))
    if e.attrs.mem.anyWrite then SemM.emit (Event.extCall e.decl e.args v)
    exitParams false false (e.args[·]?) (dc.paramAttrs.map (ParamAttrs.envDead e.attrs.mem)) 0
    return .ret v
  unwind _ := unsupported s!"call to external @{dc.name}: unwinding environment"
  exit e k := do
    let c := BitVec.ofNat 32 k
    modify fun s => s.settleHeld []
    if e.attrs.nocallback || (← get).atexit.exiting then throw (.exit c)
    beginExit e (.status c)
  abort := .trap
  call e f := withWholeMem s!"call to external @{dc.name}: the heap is not the whole memory" do
    let fn ← m.func? f
    if closesNorecurse m (← get).active f then ub callbackNorecWhy
    if fn.paramAttrs.any (·.byval.isSome) then
      unsupported s!"callback into @{fn.name}, which takes a byval argument"
    if let some why := callbackRefused? s!"@{dc.name}" dc.paramAttrs e fn then
      unsupported why
    let args ← fn.ty.params.zipIdx.mapM fun (t, i) => envVal true (paramAt fn.paramAttrs i) t
    modify fun s => s.settleHeld ((Val.ptrLeavesList args).map (·.blk))
    modify fun s => s.setActs (Act.setCbLate (CalleeLate.of m args false (.fn f)) s.acts)
    return { code := .fn f, args }
  noAction _ := .ub s!"call to external @{dc.name}: noreturn, willreturn and nounwind"
  exiting e := e.exit.isSome
  exitResume e r := match e.exit, r with
    | some .main, .ret v => do
      modify fun s => s.setAtexit { s.atexit with exiting := true }
      return .inl (.env { e with exit := some (.ret v) })
    | _, .ret _ => return .inl (.env e)
    | _, .unwind _ => do
      SemM.emit (.signaled 6)
      throw .trap
  receive _ r := match r with
    | .ret v =>
      withWholeMem "a callback's result into the environment: the heap is not the whole memory" do
        let l := ((← get).acts.head?.map (·.cbLate)).getD {}
        let _ ← (if (l.why? v).isSome then unsupported ((l.why? v).getD "") else pure () : MG H Unit)
        modify fun s => s.setActs (Act.setCbLate {} s.acts)
        modify fun s => s.noteHeld (HeapReg.recsOf s.mem) (Val.ptrLeaves v)
        memWrite fun mm => .ok (mm.escapeVal v)
    | .unwind _ => unsupported "an exception from a callback unwinding into the environment"

end

/-! ## The step and the resume are the Core's -/

private theorem throw_bind_mg {α β : Type} (x : Outcome) (f : α → MG H β) :
    (throw x >>= f : MG H β) = throw x :=
  SemM.ext fun o s => by
    rw [SemM.run_bind, SemM.run_throw, SemM.run_throw]
    exact pure_bind _ _

private theorem ite_bind_mg {α β : Type} (c : Prop) [Decidable c] (x y : MG H α)
    (f : α → MG H β) : ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  cases ‹Decidable c› <;> rfl

private theorem default_fnId : (default : FnId) = 0 := rfl

variable {w : Who}

set_option linter.unusedSimpArgs false in
/-- **The environment frame's step is the Core's** (docs: calls, "External calls are environment
frames"), at LLVM's model (`envModel`): `unsupported` unless the heap is the whole memory, then the
boundary checks on the first step, the memory effect, the callback targets, and one action decoded
from one environment answer. -/
theorem EnvFrame.step_eq_envModel (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) :
    EnvFrame.step (H := H) cfg m dc e = (envModel cfg m dc).step e := by
  unfold EnvFrame.step EnvModel.step
  simp only [envModel, withWholeMem]
  cases LHeap.wholeMem H with
  | none =>
    simp only [Option.map, bind_assoc, pure_bind, ite_bind_mg]
  | some inst =>
    simp only [Option.map, bind_assoc, pure_bind, ite_bind_mg, EnvModel.decode, FnAttrs.envDecode]
    -- The first step's checks are one call on both sides (`EnvFrame.firstChecks`).
    cases hs : e.started <;>
      simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind_assoc, pure_bind] <;>
      (repeat (refine bind_congr fun _ => ?_)) <;>
      split <;> rename_i h <;>
      simp only [h, EnvModel.act_ret, EnvModel.act_unwind, EnvModel.act_exit,
        EnvModel.act_abort, EnvModel.act_spin, EnvModel.act_callback, EnvModel.act_none,
        EnvModel.target, default_fnId, unsupported, ub, bind_assoc, pure_bind, ite_bind_mg,
        throw_bind_mg] <;>
      -- A callback's refusal (`callbackRefused?`): the same match on both sides, its continuation
      -- inside it on the step's side and after it on the model's.
      (repeat (refine bind_congr fun _ => ?_)) <;> (try split) <;> (try rfl) <;>
      (try (refine bind_congr fun _ => ?_)) <;> (try split) <;>
      (try simp only [bind_assoc, pure_bind, throw_bind_mg]) <;>
      -- A callback that closes a `norecurse` cycle (`callbackNorecWhy`): UB on both sides.
      (try (rename_i hc; simp only [hc, ↓reduceIte, throw_bind_mg])) <;>
      (try split) <;> (try simp only [bind_assoc, pure_bind, throw_bind_mg])

/-- **The environment frame's resume is the Core's**, at LLVM's model: exit processing goes on
(`EnvModel.exitResume`), or the callback's result is handed to the environment
(`EnvModel.receive`: its pointers escape, and the environment holds them), which acts again. -/
theorem EnvFrame.resume_eq_envModel (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame)
    (r : Ret) : EnvFrame.resume (H := H) e r = (envModel cfg m dc).resume e r := by
  unfold EnvFrame.resume EnvModel.resume
  simp only [envModel, withWholeMem]
  rcases r with v | p <;> rcases hx : e.exit with _ | (_ | v' | c) <;>
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | rfl
    | (cases LHeap.wholeMem H <;>
        simp only [unsupported, bind_assoc, throw_bind_mg] <;> rfl)

end LLVM2Lean.IR
