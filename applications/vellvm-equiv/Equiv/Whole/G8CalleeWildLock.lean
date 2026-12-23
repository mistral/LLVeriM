import Equiv.Whole.RelF6
import Equiv.Ops.PtrFragCanonRangeWildExamples
import Equiv.FragmentXMono

/-!
# The resume's memory lock at `wild := true` on the G8 callee-store probes

The G8 callee-store setting has two
all-premise probes where a callee stores an `inttoptr` pointer into memory that outlives its frame,
so the caller's resume after `call @put` sees 8 wildcard pointer cells:

```
; g8_callee_store.ll                         ; g8_callee_global.ll
define void @put(ptr %s, i64 %x) {           @gp = global ptr null
  %p = inttoptr i64 %x to ptr                define void @put(i64 %x) {
  store ptr %p, ptr %s, align 8                %p = inttoptr i64 %x to ptr
  ret void }                                   store ptr %p, ptr @gp, align 8
define i32 @main() {                           ret void }
  %a = alloca i32, align 4                   define i32 @main() {
  %s = alloca ptr, align 8                     %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64                  %x = ptrtoint ptr %a to i64
  call void @put(ptr %s, i64 %x)  ...          call void @put(i64 %x)  ...
```

The requirement on callret.envrel is that the resume/ret path read memory only at
`MemF6 … wild`, never at `wild := false`. This file shows why, on these two programs, at the lock
`RelF6.LockF6` (`PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag`), the only field of `MemF6` that depends on
`wild`:

* **Instances** (`lockW_store`, `lockW_global`): at the resume, after `@put`'s frame is popped,
  Vellvm's memory holds the 8 bytes `BYTE_Pointer (A, none) i` of the wildcard pointer (in `%s`'s
  slot of `@main`'s frame, resp. in `@gp`), LLVM2Lean's holds the 8 data bytes of `.noprov A`
  (`.bits (addrByte A i) 0`). `MemRel` relates them (`rel_store`, `rel_global`) and `LockF6 … true`
  holds, so `PtrFragCanon` follows (`canon_store`, `canon_global`). Not vacuous: 8 mapped wildcard
  cells face `.bits` (`cells_store`, `cells_global`).
* **Mutation (the flag)**: the same pairs fail `LockF6 … false` (`not_lock_store`,
  `not_lock_global`): F6a's lock asks `p.2 ≠ none` and a fragment. So a resume helper that reads
  the lock at `false` (a `.weaken`-to-false or a false-only binder) cannot be applied at these
  states.
* **Mutation (the facing)**: LLVM2Lean stores the null block's `.val ⟨0, A, []⟩` instead
  (`PtrRel.nullBlockWild`, which `ValRel` also relates to `(A, none)`): `MemRel` still holds
  (`rel_storeN`) and the `false` frag text holds (`ptrBytesFrag_false_storeN`), but
  `LockF6 … true` fails (`not_lockW_storeN`): at `true` a wildcard cell must face data bytes.

**What is reached and what is constructed.** The memories are built by the handlers the two runs
call, in the probes' order (Vellvm: `MemPush`, `Alloca`, `Alloca`, `MemPush`, `Store`, `MemPop`
through `handle_memoryM`; for `@gp`, its `Alloca` before `@main`'s frame; LLVM2Lean: `pushFrame`,
`alloca`, `allocGlobal`, `store`, `popFrame`), with the stored value written as the `inttoptr`
result `(A, none)` / `.noprov A` of `%a`'s address `A`. The programs are in F6 (`inF6_store`,
`inF6_global`). The steps from `@main`'s entry to the resume are not reached here: the
`StepF6 … true` run through `call @put` is callret's `callStep6W`. Predefined function blocks are
omitted, so the addresses differ from a full run's, which `LockF6` does not read.

All proofs use only the three standard axioms.
-/

namespace Equiv.Whole.G8CalleeWildLock

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Equiv.Ops.PtrFragCanonRangeExamples Equiv.Ops.PtrFragCanonRangeWildExamples
open Equiv.Whole.RelF6 (LockF6)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (memM)
open Vellvm.Semantics.LLVMEvents (MemPush MemPop Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## The programs -/

def storeP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/g8_callee_store.v.ast"
def globalP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/g8_callee_global.v.ast"

theorem inF6_store : Equiv.Fragment.InF6 storeP := by decide +kernel
theorem inF6_global : Equiv.Fragment.InF6 globalP := by decide +kernel

/-! ## The states at the resume -/

private def pT : dtyp := .DTYPE_Base .DTYPE_Pointer
private def iT : dtyp := .DTYPE_Base (.DTYPE_I 32)

/-- Store `inttoptr (ptrtoint a)` (the wildcard pointer at `a`'s address) at `dst`. -/
private def storeWild (dst a : dvalue) : memM Unit :=
  match a with
  | .DVALUE_Base (.DVALUE_Pointer p) =>
    handle_memoryM (Store pT dst (.DVALUE_Base (.DVALUE_Pointer (p.1, none))))
  | _ => pure ()

/-- Vellvm, `g8_callee_store.ll` at the resume: `@main`'s `%a`, `%s`; `@put`'s frame pushed,
`store ptr %p, ptr %s` with `%p = inttoptr (ptrtoint %a)`, `ret void` pops it. -/
def storeV : memM dvalue := do
  handle_memoryM MemPush
  let a ← handle_memoryM (Alloca iT (N.ofNat 1) none)
  let s ← handle_memoryM (Alloca pT (N.ofNat 1) none)
  handle_memoryM MemPush
  storeWild s a
  handle_memoryM MemPop
  pure s

/-- Vellvm, `g8_callee_global.ll` at the resume: `@gp`'s storage, `@main`'s `%a`, then `@put`'s
`store ptr %p, ptr @gp` in its own frame, popped. -/
def globalV : memM dvalue := do
  let g ← handle_memoryM (Alloca pT (N.ofNat 1) none)
  handle_memoryM MemPush
  let a ← handle_memoryM (Alloca iT (N.ofNat 1) none)
  handle_memoryM MemPush
  storeWild g a
  handle_memoryM MemPop
  pure g

/-- LLVM2Lean's side: the stored value is `v` of `%a`'s address. -/
def storeLv (v : BitVec 64 → LLVM2Lean.IR.PPtr) : Mem := ok do
  let (a, m) ← Mem.empty.pushFrame.alloca 4 4 false 4
  let (s, m) ← m.alloca 8 8 false 8
  let m := m.pushFrame
  let x := ((m.meta? a.blk).map (·.addr)).getD 0
  let m ← m.store (.ptr 0) (.val s) (.ptr (v x)) 8
  m.popFrame

/-- LLVM2Lean, `g8_callee_store.ll` at the resume: `.noprov` of `%a`'s address in `%s`. -/
def storeL : Mem := storeLv fun x => .noprov x

/-- The facing mutation: the null block's `.val` of the same address. -/
def storeLN : Mem := storeLv fun x => .val ⟨0, x, []⟩

/-- LLVM2Lean, `g8_callee_global.ll` at the resume: `.noprov` of `%a`'s address in `@gp`. -/
def globalL : Mem := ok do
  let (g, m) ← Mem.empty.allocGlobal 8 8 false 8
  let (a, m) ← m.pushFrame.alloca 4 4 false 16
  let m := m.pushFrame
  let x := ((m.meta? a.blk).map (·.addr)).getD 0
  let m ← m.store (.ptr 0) (.val g) (.ptr (.noprov x)) 8
  m.popFrame

def tabS : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 4), (N.ofNat 2, 2, Z.ofInt 8)]
def sizeS : List (N × Nat) := [(N.ofNat 1, 4), (N.ofNat 2, 8)]
abbrev μS : MemMap := MemMap.ofList tabS sizeS []

def tabG : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 8), (N.ofNat 2, 2, Z.ofInt 16)]
def sizeG : List (N × Nat) := [(N.ofNat 1, 8), (N.ofNat 2, 4)]
abbrev μG : MemMap := MemMap.ofList tabG sizeG []

/-- Both Vellvm runs succeed (the handlers do not fail). -/
example : (runMem storeV Vellvm.Semantics.Interfaces.Memory.initial_state).isSome = true ∧
    (runMem globalV Vellvm.Semantics.Interfaces.Memory.initial_state).isSome = true := by
  decide +kernel

/-! ## Instances -/

theorem rel_store : MemRel μS (final storeV) storeL := (memRel?_sound (gs := []) (by decide +kernel)).1
theorem rel_global : MemRel μG (final globalV) globalL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- **Instance**: `LockF6 … true` at `g8_callee_store.ll`'s resume. -/
theorem lockW_store : LockF6 μS (final storeV) storeL true :=
  ⟨ptrBytesOkW?_sound (by decide +kernel), fragsIn?_sound (by decide +kernel),
    ptrBytesFragW?_sound (by decide +kernel)⟩

/-- **Instance**: `LockF6 … true` at `g8_callee_global.ll`'s resume. -/
theorem lockW_global : LockF6 μG (final globalV) globalL true :=
  ⟨ptrBytesOkW?_sound (by decide +kernel), fragsIn?_sound (by decide +kernel),
    ptrBytesFragW?_sound (by decide +kernel)⟩

theorem canon_store : PtrFragCanon μS (final storeV) storeL := LockF6.canon rel_store lockW_store
theorem canon_global : PtrFragCanon μG (final globalV) globalL := LockF6.canon rel_global lockW_global

/-- The number of mapped wildcard pointer cells (Vellvm `BYTE_Pointer (_, none)`) whose block is
alive and faces LLVM2Lean `.bits`. -/
def wildCells (μ : MemMap) (s : VState) (m : Mem) : Nat :=
  ((Vellvm.Utils.IntMaps.IM.elements (memV s)).filter fun e =>
    match e.2.1, e.2.2 with
    | .BYTE_Pointer (_, none) _, some aid => match μ.ι.blockOf aid with
      | some (b, base) => match m.meta? b with
        | some k => decide (k.live = .alive) &&
            (match m.byteAt b (e.1.toInt - base.toInt).toNat with
              | .bits .. => true
              | _ => false)
        | none => false
      | none => false
    | _, _ => false).length

/-- Not vacuous: 8 wildcard cells at each resume. -/
theorem cells_store : wildCells μS (final storeV) storeL = 8 := by decide +kernel
theorem cells_global : wildCells μG (final globalV) globalL = 8 := by decide +kernel

/-! ## Mutations -/

/-- **Mutation (the flag)**: F6a's lock fails at `g8_callee_store.ll`'s resume. -/
theorem not_lock_store : ¬ LockF6 μS (final storeV) storeL false := fun h =>
  absurd (ptrBytesOk?_complete h.1) (by decide +kernel)

/-- **Mutation (the flag)**: F6a's lock fails at `g8_callee_global.ll`'s resume. -/
theorem not_lock_global : ¬ LockF6 μG (final globalV) globalL false := fun h =>
  absurd (ptrBytesOk?_complete h.1) (by decide +kernel)

/-- The `false` frag text fails as well, on its own (a wildcard cell faces `.bits`). -/
theorem not_ptrBytesFrag_false_store : ¬ PtrBytesFrag μS (final storeV) storeL := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

theorem not_ptrBytesFrag_false_global : ¬ PtrBytesFrag μG (final globalV) globalL := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

/-- **Mutation (the facing)**: the null block's `.val` in place of `.noprov`. -/
theorem rel_storeN : MemRel μS (final storeV) storeLN := (memRel?_sound (gs := []) (by decide +kernel)).1

theorem ptrBytesFrag_false_storeN : PtrBytesFrag μS (final storeV) storeLN :=
  ptrBytesFrag?_sound (by decide +kernel)

theorem not_lockW_storeN : ¬ LockF6 μS (final storeV) storeLN true := fun h =>
  absurd (ptrBytesFragW?_complete h.2.2) (by decide +kernel)

end Equiv.Whole.G8CalleeWildLock
