import LLVM2Lean.IR.Sem.Inst

/-!
# A minimal C++ exception runtime (Itanium C++ ABI, "Exception Handling"; docs: calls, "Exceptions")

The Itanium runtime functions Clang calls for `throw`/`catch`, `llvm.eh.typeid.for`, and the
landing-pad selection of the `__gxx_personality_v0` personality, for the fragment the semantics
supports (docs: limits, "Constructs out of scope"): cleanups, `catch (...)` and exact-type catches.
`filter` clauses are rejected by the front end; rethrow (catching an exception already caught
included), and catches that need the class hierarchy or pointer conversions, of a pointer to member
or by a type-info without an Itanium `_ZTI` name, are `unsupported` (never a wrong match), and so is
destroying an exception with a non-trivial destructor (`__cxa_end_catch`).

**The exception object** is one heap block of its own family `exc`, in the ABI's order: a header
of the semantics' own (three of the ABI's `__cxa_exception` fields, below), then the thrown value.
`__cxa_allocate_exception(n)` returns a pointer *past* the header. No program deallocator frees it
(`Mem.free` requires offset 0, so a deallocation of the object's pointer is UB, as with the real
runtime, which allocates with `malloc` behind a larger header; one of the block's start is
`unsupported`, the ABI saying nothing of how the runtime allocates, `Libc.cxxUnsettled`), and only
a block of family `exc` is an exception (`excBlock`): `__cxa_throw` of an `operator new` block is
UB. The
header stays reachable from the thrown value by pointer arithmetic inside the block, as in the real
runtime: a program that writes it (C++ UB, outside the object) is caught only where a corrupted
field is not a valid pointer.

| offset | field |
|---|---|
| `0`  | type-info pointer, set by `__cxa_throw` (null until then) |
| `8`  | destructor pointer, set by `__cxa_throw` |
| `16` | the pointer the selected handler binds (the ABI's `adjustedPtr`) |
| `32` | the thrown value |

**The runtime's thread state** (the ABI's `__cxa_eh_globals`) is the caught-exceptions stack
`St.eh`, innermost first: `__cxa_begin_catch` pushes, `__cxa_end_catch` (which takes no argument)
pops. It replaces the ABI's `nextException` links and handler counts; an exception on it is caught.

**The payload** of an exception in flight is `{ptr obj, i32 sel}` (`Ty.lpad`): `obj` the thrown
value, `sel` the selector the last landing pad computed (`0` from `__cxa_throw`). The type travels
in the header, so the payload a program rebuilds for `resume` keeps it.

**Selectors**: `0` for a cleanup, `1` for `catch ptr null`, and `g + 2` for `catch ptr @g`, which is
what `llvm.eh.typeid.for(@g)` returns. LLVM's exception-handling document (LangRef defers to it for
the `llvm.eh` intrinsics) asks only that the selector of a clause equal the `typeid.for` of its
type-info within the function; a module-wide numbering meets that in every function at once. The
numbers differ from the backend's per-function type tables, which a program observes by any use of
a selector other than comparing it with `llvm.eh.typeid.for` (printing it, say).

**One phase.** Unwinding enters each cleanup pad on its way up, and an exception that no handler
catches ends the run with `trap` when it leaves the entry point, a thread's start routine, a
launched kernel or an exit handler, and is `unsupported` when it leaves a callback into the
environment (docs: calls, "Uncaught exceptions: cleanups, then trap"). The real runtime searches for
a handler first and calls `std::terminate` without running cleanups when there is none ([except.
handle]/9 leaves it implementation-defined). The outcome is the same unless a cleanup ends the
program (`exit`), diverges, or (hand-written IR) does not `resume`: then the semantics follows an
implementation that unwinds before terminating, which C++ permits, and not libstdc++/libc++abi,
which abort without entering the pad. Otherwise the cleanups' events are extra.

**Exit handlers** (Itanium ABI §3.3.6). `__cxa_atexit(dtor, obj, dso)` registers `dtor(obj)` in
`St.atexit`: the handlers run, latest first, when exit processing begins (`Sem/Env.lean`,
`exitStep`, which judges the handler pointer then: `handlerRefusal`). The thread-local and
shared-object variants (`__cxa_thread_atexit`, `__cxa_thread_atexit_impl`, `__cxa_finalize`) are
`unsupported` (`unmodelled?`), after the call's boundary checks.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

namespace Eh

/-! ## The exception object -/

section
variable [Who]

/-- The header size; the thrown value starts here, 16-aligned as after `__cxa_exception`. -/
def hdrSize : Nat := 32
def tinfoOff : Nat := 0
def dtorOff : Nat := 8
def adjOff : Nat := 16

/-- Pointer `p` moved to offset `o` of its block. -/
def offPtr (p : Ptr) (o : Nat) : PPtr := .val { p with off := BitVec.ofNat 64 o }

/-- The null pointer value. -/
def nullV : Val := .ptr (.val Ptr.null)

/-- The block of the exception whose thrown value `v` points to: just past the header of a live
heap block of family `exc`, which only `__cxa_allocate_exception` returns. Anything else is UB:
the ABI's functions take only such pointers. -/
def excBlock (what : String) (v : Val) : MG H Ptr := do
  let bad : MG H Ptr := ub s!"{what}: not an exception object"
  match ← v.asPtr with
  | .val p =>
    match ← LHeap.access ‹Who› (.fixedOf p.blk) with
    | some k =>
      if k.kind == .heap .exc && (← LHeap.access ‹Who› (.liveOf p.blk)).live == .alive &&
          p.off == BitVec.ofNat 64 hdrSize then
        return p
      else bad
    | none => bad
  | _ => bad

/-- Read a header field. -/
def getField (p : Ptr) (o : Nat) (t : Ty) : MG H Val := LHeap.access ‹Who› (.load {} t (offPtr p o) 8 [] none)

/-- Write a header field. -/
def setField (p : Ptr) (o : Nat) (t : Ty) (v : Val) : MG H Unit :=
  LHeap.access ‹Who› (.store {} t (offPtr p o) v 8 none)

/-- A pointer field that must hold a pointer with provenance (or null). -/
def getPtrField (what : String) (p : Ptr) (o : Nat) : MG H Ptr := do
  match ← (← getField p o .ptr).asPtr with
  | .val q => return q
  | _ => ub s!"{what}: corrupted exception header"

/-- The type-info global a pointer designates: the base of a global variable. -/
def globalOf? (A : Addrs) (q : Ptr) : Option GlobalId := A.globals.findIdx? (· == q.untagged)

/-- The thrown type of a thrown exception, as its type-info global. -/
def thrownType (what : String) (p : Ptr) : MG H GlobalId := do
  let q ← getPtrField what p tinfoOff
  if q == Ptr.null then ub s!"{what}: the exception was never thrown"
  match globalOf? (← getAddrs) q with
  | some g => return g
  | none => ub s!"{what}: corrupted exception header"

/-! ## The caught-exceptions stack -/

/-- The caught exceptions, innermost first. -/
def caught : MG H (List Ptr) := do return (← get).eh

/-- Replace the caught exceptions. -/
def setCaught (e : List Ptr) : MG H Unit := modify (·.setEh e)

/-! ## The ABI functions -/

/-- `__cxa_allocate_exception(n)`: a fresh exception object for an `n`-byte value. The runtime
calls `std::terminate` when it cannot allocate (libc++abi `__cxa_allocate_exception`, after its
emergency pool), so a failed allocation (an internal choice: answer `1`, as
`Libc.allocSucceeds`; docs: library functions, "Allocations that may fail") is `trap`. -/
def allocate (n : Nat) : MG H Val := do
  if (← chooseInt) == 1 || Mem.maxAlloc ≤ hdrSize + n then do
    SemM.emit (.signaled 6)
    throw .trap
  let c ← chooseInt
  let p ← LHeap.access ‹Who› (.malloc .exc (hdrSize + n) 16 true c)
  -- The three pointer fields, contiguous from `tinfoOff`, in one store: one write per step (the
  -- guessing heap's shape rule, `Bind/Guess.lean`, `gWriteChk`).
  setField p tinfoOff (.arr 3 .ptr) (.agg [nullV, nullV, .ptr (offPtr p hdrSize)])
  return .ptr (offPtr p hdrSize)

/-- Free an exception's block: a free like any other for an active `nofree` function
(`checkFree`, docs: attributes and operand bundles, "nofree and nofreeobj"), of the block's start,
with the runtime's family (`exc`); a free only a function's `nofree` forbids is UB after the free's
own checks (`fnNofreeWhy`). -/
def release (p : Ptr) : MG H Unit := do
  let s ← get
  checkFree p.blk (some { p with off := 0 }) (some .exc)
  LHeap.access ‹Who› (.free .exc (offPtr p 0))
  -- After the free's own checks: the callback cut (`StG.extFreeCut?`), then a free only a
  -- function's `nofree` forbids (`fnNofreeWhy`).
  if let some c := s.extFreeCut? p.blk then throw (.cut c)
  if s.fnNofreeOnly p.blk (some { p with off := 0 }) then ub fnNofreeWhy

/-- `__cxa_free_exception(obj)`: free an exception that was never thrown (Clang calls it when the
construction of the thrown value throws). -/
def free (obj : Val) : MG H Unit := do
  let p ← excBlock "__cxa_free_exception" obj
  unless (← getPtrField "__cxa_free_exception" p tinfoOff) == Ptr.null do
    ub "__cxa_free_exception: the exception was thrown"
  release p

/-- The landing-pad payload `{ptr obj, i32 sel}`. -/
def payload (obj : Val) (sel : Nat) : Val := .agg [obj, .int 32 (.val (BitVec.ofNat 32 sel))]

/-- `__cxa_throw(obj, tinfo, dtor)`: record the thrown type and its destructor in the header; the
call then unwinds with the returned payload. `tinfo` must be a global (a `std::type_info` object)
and `dtor` null or a pointer with provenance. -/
def throw_ (obj tinfo dtor : Val) : MG H Val := do
  let p ← excBlock "__cxa_throw" obj
  unless (← getPtrField "__cxa_throw" p tinfoOff) == Ptr.null do
    ub "__cxa_throw: the exception was already thrown"
  match ← tinfo.asPtr with
  | .val q => if (globalOf? (← getAddrs) q).isNone then ub "__cxa_throw: not a type-info object"
  | _ => ub "__cxa_throw: not a type-info object"
  match ← dtor.asPtr with
  | .val _ => pure ()
  | _ => ub "__cxa_throw: invalid destructor pointer"
  -- The type-info and destructor fields, contiguous from `tinfoOff`, in one store (as in
  -- `allocate`).
  setField p tinfoOff (.arr 2 .ptr) (.agg [tinfo, dtor])
  return payload obj 0

/-- `__cxa_get_exception_ptr(exn)`: the pointer the selected handler binds (`adjustedPtr`), without
beginning the catch (Clang calls it to copy-construct a by-value catch parameter). -/
def getExceptionPtr (exn : Val) : MG H Val := do
  let p ← excBlock "__cxa_get_exception_ptr" exn
  discard <| thrownType "__cxa_get_exception_ptr" p
  getField p adjOff .ptr

/-- `__cxa_begin_catch(exn)`: push the exception on the caught stack and return the pointer the
selected handler binds (`adjustedPtr`, set by `landing?`). Catching an exception that is already
caught needs a rethrow, which is not modelled. -/
def beginCatch (exn : Val) : MG H Val := do
  let p ← excBlock "__cxa_begin_catch" exn
  discard <| thrownType "__cxa_begin_catch" p
  let e ← caught
  if e.contains p then unsupported "__cxa_begin_catch: an exception caught twice (rethrow)"
  setCaught (p :: e)
  getField p adjOff .ptr

/-- `__cxa_end_catch()`: pop the caught stack and destroy the exception. Running a non-trivial
destructor would need a call from the runtime back into the module, which an environment frame
does not make (docs: calls, "Environment actions and callbacks"): an exception with a destructor is
`unsupported`. Without a caught exception, the call breaks the ABI's pairing with
`__cxa_begin_catch`: UB (libc++abi ignores it). -/
def endCatch : MG H Unit := do
  let p :: e ← caught | ub "__cxa_end_catch: no caught exception"
  unless (← getPtrField "__cxa_end_catch" p dtorOff) == Ptr.null do
    unsupported "__cxa_end_catch: destroying an exception with a non-trivial destructor"
  setCaught e
  release p

/-- `resume` of the payload `e` (LangRef `resume`: "an existing (in-flight) exception"): its object
must be a thrown exception's (`excBlock`, `thrownType`), as for `_Unwind_Resume`; anything else
(null, poison, an exception `__cxa_end_catch` destroyed) is UB, wherever the unwinding ends: in a
landing pad (`landing?` checks again) or out of the entry function. -/
def checkResume (e : Val) : MG H Unit := do
  let obj ← match e with
    | .agg [obj, _] => pure obj
    | _ => throwIllFormed "resume: the payload is not a { ptr, i32 }"
  discard <| thrownType "resume" (← excBlock "resume" obj)

/-! ## Exit handlers -/

/-- `__cxa_atexit(dtor, obj, dso)`: register `dtor(obj)` to run at exit, before the handlers
registered earlier (Itanium ABI §3.3.6; C17 7.22.4.4p3). `dso` only matters to `__cxa_finalize`,
which is not modelled. Registration always succeeds (`0`); the real function fails only when it
cannot allocate, and a failure would only remove the handler's behaviours. -/
def atexit (dtor obj : Val) : MG H Val := do
  modify fun s => s.setAtexit { s.atexit with handlers := (dtor, obj) :: s.atexit.handlers }
  return .int 32 (.val 0)

/-- The C++ runtime's exit functions that are not modelled, and why: rejected (`unsupported`)
rather than run as environment frames, which would register nothing and run nothing at exit; the
refusal comes after the boundary checks of the call's first step (`Decl.envRefusal?`,
`EnvFrame.step`), so a poison argument of a `noundef` parameter is UB first. -/
def unmodelled? : String → Option String
  | "__cxa_thread_atexit" | "__cxa_thread_atexit_impl" =>
    some "thread_local destructors (run at thread exit, before the exit handlers)"
  | "__cxa_finalize" => some "__cxa_finalize (exit handlers of a shared object)"
  | _ => none

/-! ## Selectors and catch matching -/

/-- The selector of a `catch ptr null` clause. -/
def catchAllSel : Nat := 1

/-- The selector of a `catch ptr @g` clause. -/
def typeSel (g : GlobalId) : Nat := g + 2

end

/-- Selectors tell clauses apart: a type-info's is neither a cleanup's nor a catch-all's. -/
theorem typeSel_ne_cleanup (g : GlobalId) : typeSel g ≠ 0 := by simp [typeSel]

theorem typeSel_ne_catchAll (g : GlobalId) : typeSel g ≠ catchAllSel := by
  simp [typeSel, catchAllSel]

/-- Different type-infos have different selectors (as `i32`, for fewer than `2³² - 2` globals). -/
theorem typeSel_inj {g g' : GlobalId} (h : typeSel g = typeSel g') : g = g' := by
  simp [typeSel] at h; exact h

section
variable [Who]

/-- `llvm.eh.typeid.for(tinfo)`: the selector of the clause `catch ptr tinfo`. -/
def typeidFor (tinfo : Val) : MG H Val := do
  match ← tinfo.asPtr with
  | .val q =>
    match globalOf? (← getAddrs) q with
    | some g => return .int 32 (.val (BitVec.ofNat 32 (typeSel g)))
    | none => ub "llvm.eh.typeid.for: not a type-info global"
  | _ => ub "llvm.eh.typeid.for: not a type-info global"

/-- The Itanium `<builtin-type>` manglings of the types a `catch` can name that are neither
classes nor pointers (`v` and `z` cannot be caught). -/
def fundamentalTypes : List String :=
  ["w", "b", "c", "a", "h", "s", "t", "i", "j", "l", "m", "x", "y", "n", "o", "f", "d", "e", "g",
   "Di", "Ds", "Du", "Dh", "Dn"]

/-- The mangled type of a type-info global, from its name `_ZTI<type>`. -/
def mangledType? (m : Module) (g : GlobalId) : Option String :=
  (m.globals[g]?).bind fun gl =>
    if gl.name.startsWith "_ZTI" then some (gl.name.drop 4).toString else none

/-- The vtables of the ABI's `std::type_info` classes for a class without bases and for an
enumeration (Itanium ABI §2.9.4). -/
def classNoBasesVtable : String := "_ZTVN10__cxxabiv117__class_type_infoE"
def enumVtable : String := "_ZTVN10__cxxabiv116__enum_type_infoE"

/-- The vtable of a type-info global the module defines: the global its first field points into
(`{ ptr getelementptr (ptr, ptr @_ZTVN10__cxxabiv1…E, i64 2), ptr @_ZTS…, … }`). The runtime
library's type-infos (fundamental types) are external and have none. -/
def typeInfoVtable? (m : Module) (g : GlobalId) : Option String :=
  match (m.globals[g]?).bind (·.init) with
  | some (.struct _ (.gep _ _ (.global v _) _ :: _)) => (m.globals[v]?).map (·.name)
  | _ => none

/-- An exception of type `t` is caught only by a handler of type `t`: `t` has no base class and is
neither a pointer nor `std::nullptr_t` (`Dn`, which pointer handlers catch). -/
def caughtOnlyExactly (m : Module) (t : GlobalId) : Bool :=
  (mangledType? m t).any (fun n => n ∈ fundamentalTypes && n != "Dn") ||
    (typeInfoVtable? m t).any (· ∈ [classNoBasesVtable, enumVtable])

/-- A handler of type `h` catches only exceptions of type `h`: `h` is neither a class (whose
derived classes it catches) nor a pointer (which catches convertible pointers). -/
def catchesOnlyExactly (m : Module) (h : GlobalId) : Bool :=
  (mangledType? m h).any (· ∈ fundamentalTypes) || typeInfoVtable? m h == some enumVtable

/-- Whether a handler for type-info `h` catches an exception of type-info `t` (C++
[except.handle]/3). The same type-info is the same type: a match. Two `_ZTI` globals of different
names are different types (the mangling is injective, a name is one global), and then a match
needs `h` to be a base class of `t` or a pointer conversion: none exists when one side matches only
exactly. Every other pair needs the class hierarchy or the pointer conversions, which are not
modelled: `unsupported`, never a guess. -/
def catches (m : Module) (h t : GlobalId) : MG H Bool := do
  if h == t then return true
  let named := (mangledType? m h).isSome && (mangledType? m t).isSome
  if named && (catchesOnlyExactly m h || caughtOnlyExactly m t) then return false
  let name (g : GlobalId) := ((m.globals[g]?).map (·.name)).getD "?"
  unsupported s!"catch: whether a handler for @{name h} catches @{name t} needs the class \
    hierarchy or a pointer conversion"

end

/-- A handler catches its own type. -/
@[simp] theorem catches_self (m : Module) (g : GlobalId) : (catches m g g : MG H Bool) = pure true := by
  simp [catches]

section
variable [Who]

/-- The first clause of a landing pad that catches type `t`, if any. -/
def firstCatch (m : Module) (t : GlobalId) : List CatchClause → MG H (Option CatchClause)
  | [] => return none
  | .all :: _ => return some .all
  | .typeinfo g :: cs => do
    if ← catches m g t then return some (.typeinfo g) else firstCatch m t cs

/-- The selector of a clause. -/
def clauseSel : CatchClause → Nat
  | .all => catchAllSel
  | .typeinfo g => typeSel g

/-- The pointer a handler binds to the exception whose block is `p` (the ABI's `adjustedPtr`, set
by the personality when it selects the handler): the thrown value, except that a handler for a
pointer type receives the thrown pointer itself, by value (libsupc++ `get_adjusted_ptr`, libc++abi
`__pointer_type_info::can_catch`), which Clang's catch code uses directly. Only exact matches
reach this, so the handler's type is the thrown type. Pointers to members are not modelled. -/
def adjustedFor (m : Module) (p : Ptr) : CatchClause → MG H Val
  | .all => return .ptr (offPtr p hdrSize)
  | .typeinfo g =>
    match mangledType? m g with
    | some n =>
      if n.startsWith "P" then getField p hdrSize .ptr
      else if n.startsWith "M" then unsupported "catch of a pointer to member"
      else return .ptr (offPtr p hdrSize)
    | none => unsupported "catch: a type-info global without an Itanium `_ZTI` name"

/-- The payload with which landing pad `lp` is entered by the exception in flight `e`, or `none`
when the pad is not entered and unwinding continues past its frame (LangRef `landingpad`; docs:
calls, "Exceptions"): the first matching clause's selector, recording the pointer its handler binds,
else `0` if the pad is a cleanup. The payload must be a thrown exception's (`__cxa_throw`'s,
possibly rebuilt for `resume`); anything else is UB, as `_Unwind_Resume` of it would be. -/
def landing? (m : Module) (lp : LandingPad) (e : Val) : MG H (Option Val) := do
  let obj ← match e with
    | .agg [obj, _] => pure obj
    | _ => throwIllFormed "landing pad: the payload is not a { ptr, i32 }"
  let p ← excBlock "landing pad" obj
  match ← firstCatch m (← thrownType "landing pad" p) lp.catches with
  | some c =>
    setField p adjOff .ptr (← adjustedFor m p c)
    return some (payload obj (clauseSel c))
  | none => return if lp.cleanup then some (payload obj 0) else none

/-! ## Dispatch by declaration -/

/-- The runtime functions with built-in semantics. -/
inductive Fn where
  | allocateException | freeException | throw_ | rethrow
  | beginCatch | endCatch | getExceptionPtr | atexit
  deriving DecidableEq, Repr

/-- The runtime function a declaration name designates. -/
def Fn.ofName? : String → Option Fn
  | "__cxa_allocate_exception" => some .allocateException
  | "__cxa_free_exception" => some .freeException
  | "__cxa_throw" => some .throw_
  | "__cxa_rethrow" => some .rethrow
  | "__cxa_begin_catch" => some .beginCatch
  | "__cxa_end_catch" => some .endCatch
  | "__cxa_get_exception_ptr" => some .getExceptionPtr
  | "__cxa_atexit" => some .atexit
  | _ => none

/-- The C prototype on the fixed target (`size_t` is `i64`). -/
def Fn.ty : Fn → FnTy
  | .allocateException => ⟨[.int 64], .ptr, false⟩
  | .freeException => ⟨[.ptr], .void, false⟩
  | .throw_ => ⟨[.ptr, .ptr, .ptr], .void, false⟩
  | .rethrow | .endCatch => ⟨[], .void, false⟩
  | .beginCatch | .getExceptionPtr => ⟨[.ptr], .ptr, false⟩
  | .atexit => ⟨[.ptr, .ptr, .ptr], .int 32, false⟩

/-- The runtime function a declaration designates: its name and prototype are one of `Fn`'s. A
declaration of the name at another type is not the built-in. -/
def Fn.ofDecl? (dc : Decl) : Option Fn := (Fn.ofName? dc.name).filter (·.ty == dc.ty)

/-- **The location kinds runtime function `f` may access**, as a `memory(...)` (LangRef `memory`;
the named target fact `cxx-runtime-effects`), from what the Itanium C++ ABI says each function does
(§2.4.2-§2.5.3, §3.3.6 **[recalled]**): `__cxa_allocate_exception` "Allocates memory to hold the
exception to be thrown", from the allocator (`inaccessiblemem`); `__cxa_throw` writes the
exception's header, which lies before the object its argument points to (`argmem`), counts the
uncaught exceptions and starts the unwinder (the runtime's per-thread state, `inaccessiblemem`);
`__cxa_begin_catch` increments the exception's handler count (`argmem`) and pushes it on the stack
of caught exceptions (`inaccessiblemem`); `__cxa_end_catch`, which takes no argument, pops that
stack and destroys the exception it held (the header of an object the module can reach, `other`,
and the allocator); `__cxa_free_exception` frees through its argument; `__cxa_get_exception_ptr`
reads the header; `__cxa_atexit` records a handler in the runtime's list. None writes `errno`: the
allocator writes it only on failure (`errno-on-failure-only`), where the runtime calls
`std::terminate` instead, and `free` "shall not modify errno" (POSIX.1-2024). -/
def Fn.effects : Fn → MemEffects
  | .allocateException | .atexit =>
    { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .freeException | .throw_ | .beginCatch =>
    { argmem := .readwrite, inaccessiblemem := .readwrite, errnomem := .none, other := .none }
  | .endCatch | .rethrow =>
    { argmem := .none, inaccessiblemem := .readwrite, errnomem := .none, other := .readwrite }
  | .getExceptionPtr =>
    { argmem := .read, inaccessiblemem := .none, errnomem := .none, other := .none }

/-- **The runtime functions that may synchronise with another thread**: those that allocate or free
(C17 7.22.3p2: a deallocation "synchronizes with" the next allocation of the region), `__cxa_throw`,
whose unwinder reads the process's tables under the dynamic loader's lock **[inferred]**, and
`__cxa_atexit`, whose list of handlers is the process's. `__cxa_begin_catch` and
`__cxa_get_exception_ptr` touch the thread's own state and the exception only. -/
def Fn.maySync : Fn → Bool
  | .allocateException | .freeException | .throw_ | .rethrow | .endCatch | .atexit => true
  | .beginCatch | .getExceptionPtr => false

/-- Run the runtime function `f` on `args`: `.ok v` returns `v`, `.error e` unwinds with payload
`e` (only `__cxa_throw`). A poison argument is UB, as for every library function (docs: calls,
"Exceptions"). -/
def exec (f : Fn) (args : List Val) : MG H (Except Val Val) := do
  if Val.hasPoisonList args then ub "poison argument to a C++ runtime function"
  match f, args with
  | .allocateException, [n] => do
    match ← n.asInt 64 with
    | .val x => return .ok (← allocate x.toNat)
    | .poison => ub "poison argument to a C++ runtime function"
  | .freeException, [obj] => do free obj; return .ok .unit
  | .throw_, [obj, tinfo, dtor] => return .error (← throw_ obj tinfo dtor)
  | .rethrow, [] => unsupported "__cxa_rethrow"
  | .beginCatch, [exn] => return .ok (← beginCatch exn)
  | .endCatch, [] => do endCatch; return .ok .unit
  | .getExceptionPtr, [exn] => return .ok (← getExceptionPtr exn)
  | .atexit, [dtor, obj, _] => return .ok (← atexit dtor obj)
  | _, _ => throwIllFormed "C++ runtime call: arguments do not match the prototype"

end

end Eh

end LLVM2Lean.IR
