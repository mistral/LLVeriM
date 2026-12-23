import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.IR.Sem.HeapClass
import LLVM2Lean.IR.Sem.Inst

/-!
# Tests of the heap class at `Mem` (`IR/Sem/HeapClass.lean`, `IR/Sem/Access.lean`)

Content requests run through `LHeap.access` at `Mem` read and write as the memory operations they
name: an atomic load as the plain one, a masked byte as poison, a copy moving the bytes. A literal
load's `Inst.exec` is, at `Mem`, the code it had before the heap was generic, by `rfl`.
-/

namespace LLVM2Lean.Tests.IR.Sem.HeapClass

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- A 4-byte stack block holding `x`, stored by a request, then loaded by a request with atomic
part `ao` and masked offsets `ur`. -/
def storeLoad (x : BitVec 32) (ao : Option Atomic) (ur : List Nat) : M Val := do
  let p ← liftMem (·.alloca 4 4 false 0)
  LHeap.access Who.main (.store {} (.int 32) (.val p) (.int 32 (.val x)) 4 none)
  LHeap.access Who.main (.load {} (.int 32) (.val p) 4 ur ao)

#guard value? (storeLoad 7 none []) == some (.int 32 (.val 7))
-- On one thread the ordering changes nothing (docs: memory model and atomic orderings, "Atomic
-- accesses on one thread").
#guard value? (storeLoad 7 (some ⟨.seqCst, .system⟩) []) == some (.int 32 (.val 7))
-- A masked byte reads as poison (`Mem.maskUnread`).
#guard value? (storeLoad 7 none [0]) == some (.int 32 .poison)

/-- An 8-byte block whose first word holds `5`, copied over its second word by `copy`
(`memmove` when `move`), then the second word loaded. -/
def copied (move : Bool) : M Val := do
  let p ← liftMem (·.alloca 8 4 false 0)
  LHeap.access Who.main (.store {} (.int 32) (.val p) (.int 32 (.val 5)) 4 none)
  let q : Ptr := { p with off := 4 }
  LHeap.access Who.main (.copy (move = true) (.val q) (.val p) 4)
  LHeap.access Who.main (.load {} (.int 32) (.val q) 4 [] none)

#guard value? (copied false) == some (.int 32 (.val 5))
#guard value? (copied true) == some (.int 32 (.val 5))

/-- A fence does nothing at `Mem`. -/
def fenced : M Val := do
  LHeap.access Who.main (.fence ⟨.seqCst, .system⟩)
  return .unit

#guard value? fenced == some .unit

-- The whole memory is whole: the environment step and `printf` run over it.
#guard (LHeap.wholeL (H := Mem)).isSome

/-- `Inst.exec` of `load i32, p, align 4` at `Mem`: the pointer, resolved if it is an address
without provenance with a resolved contributor (`PPtr.resolveR`), the memory's `load` at the
alignment the resolution leaves, with the pairs whose address a live `captures` keeps private
(`StG.addrBarSet`, read by an integer load), the metadata, as before the heap was generic. -/
example (ρ : Env) (p : Opd) :
    Inst.exec ρ (.load (.int 32) p 4 false) =
      (do
        if false then
          unless volatileOk .x86 (.int 32) 4 do
            unsupported "volatile load of a type, width or alignment the semantics does not run \
              (scalars of 1, 2, 4 or 8 natural bytes)"
          if (kindExcluded? (← get).acts volatileEffects).isSome then
            unsupported "volatile access under a memory(...) that excludes inaccessible memory: \
              whether it touches inaccessible memory is the target's"
          SemM.emit Event.sideeffect
        let (p, al) ← (← (← p.eval ρ).asPtr).resolveR (Ty.int 32).storeSize (alignOr (.int 32) 4)
        if false then
          unless (← get).volatileReaches p (Ty.int 32).storeSize do
            unsupported "volatile access outside the module's memory: the target's semantics"
        let bar ← if (Ty.int 32).readsAddrBits then do pure (← get).addrBarSet else pure []
        let v ← memRead fun mm => (mm.maskUnread p []).loadViaUB bar {} (.int 32) p al
        ValMd.apply {} v) :=
  rfl

/-! ## The OS requests at `Mem` (`OSReq`, `osReqPlain`)

A state starts with the empty OS state; an update reads a drawn word's counter and writes it; a
lock, an unlock and a store change nothing; a heap request keeps the OS state, and an OS request
keeps every other field but the heap and the counters. -/

/-- The reference count of description `0`, a drawn word. -/
def refWord : FVM.OS.Word := .referenceCount 0

#guard value? (LHeap.osReq Who.main .get) == some (.init {})

/-- Two updates of `refWord` by `+1`: the values read, then the counter left. -/
def twice : M (Int × Int × Int) := do
  let a ← LHeap.osReq Who.main (.update refWord .relaxed false fun v => some (v + 1))
  let b ← LHeap.osReq Who.main (.update refWord .acqRel true fun v => some (v + 1))
  let o ← LHeap.osReq Who.main .get
  return (a, b, o.counterAt refWord)

#guard value? twice == some (0, 1, 2)

/-- An update that writes nothing (`none`), then a lock-free read of the word. -/
def noWrite : M (Int × Int) := do
  let a ← LHeap.osReq Who.main (.update refWord .relaxed false fun _ => none)
  let b ← LHeap.osReq Who.main (.peek refWord .relaxed)
  return (a, b)

#guard value? noWrite == some (0, 0)

/-- A state replaced, then read back by a lock-free read. -/
def setPeek : M Int := do
  LHeap.osReq Who.main (.set ((FVM.OS.State.init {}).setCounter refWord 5))
  LHeap.osReq Who.main (.peek refWord .seqCst)

#guard value? setPeek == some 5

/-- The touches that log nothing at `Mem` leave the OS state as it is. -/
def touches : M (FVM.OS.State PosixExt) := do
  LHeap.osReq Who.main (.lock .tableLock)
  LHeap.osReq Who.main (.put (.slot 0) .release 1)
  LHeap.osReq Who.main (.unlock .tableLock)
  LHeap.osReq Who.main .get

#guard value? touches == some (.init {})

/-- A heap request keeps the OS state. -/
example {β : Type} (w : Who) (r : CReq β) : Fixes StG.os (LHeap.access (H := Mem) w r) :=
  (LHeapFrame.access w r).comp StG.os

/-- An OS request keeps the exit state. -/
example {β : Type} (w : Who) (r : OSReq β) : Fixes StG.atexit (LHeap.osReq (H := Mem) w r) :=
  (LHeapFrame.osReq w r).comp StG.atexit

end LLVM2Lean.Tests.IR.Sem.HeapClass
