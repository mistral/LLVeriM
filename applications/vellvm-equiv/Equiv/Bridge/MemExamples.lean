import Equiv.Bridge.Mem
import Vellvm.Semantics.Handlers.Memory

/-!
# `MemRel μ` on real states

Non-vacuity and mutation tests of `MemRel`, through its checker `memRel?` (`memRel?_sound`).

Each Vellvm state is the result of running, from `initial_state`, the memory events that
Vellvm's top level and the program trigger (`build_global_environment`, `push_call_frame`,
`TopLevel.lean:173-289`, `Denotation.lean:940`), handled by `handle_memoryM` and run by `runMem`,
which answers the memory's choices as `memM_interp` does (`Handlers/Memory.lean:78`): the address
of a new block by `nextKey`, equal to `next_key_with_alignment` (`nextKey_eq`; written over the
sorted bindings so that the kernel reduces it), the fresh provenance by `next_provenance`. Each
LLVM2Lean memory is built by the operations of `initModule` (`Sem/Run.lean:93`) and of a call
(`pushFrame`, `alloca`), at the all-zero oracle.

The proofs are `decide +kernel`: the kernel evaluates `memRel?`, no compiled code is trusted.
-/

namespace Equiv.Bridge.MemExamples

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory (State handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM Mret Moom Mub Merr Mget Mput Mchoose Cnext_key
  Cfresh_prov Cexposed_prov initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Utils.IntMaps (IntMap IM_greatest_key)
open Vellvm.Utils.IntMaps.IM (elements)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `next_key_with_alignment` over the sorted bindings: the greatest key is the last one. -/
def nextKey {A : Type} (m : IntMap A) (align : N) : Z :=
  match ((elements m).map Prod.fst).getLast? with
  | some k => Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to align (1 + Z.to_N k))
  | none => Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to align 1)

theorem nextKey_eq {A : Type} (m : IntMap A) (align : N) :
    nextKey m align = Vellvm.Semantics.Handlers.Memory.next_key_with_alignment m align := by
  have h : IM_greatest_key m = ((elements m).map Prod.fst).getLast? := by
    have := @Std.TreeMap.maxKey?_eq_getLast?_keys Vellvm.Utils.IntMaps.IM.key A Vellvm.Utils.IntMaps.IM.cmp m _
    rw [← @Std.TreeMap.map_fst_toList_eq_keys Vellvm.Utils.IntMaps.IM.key A Vellvm.Utils.IntMaps.IM.cmp m] at this
    exact this
  unfold nextKey Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  rw [h]; rfl

/-- Run a computation of the memory monad from a state, answering its choices as `memM_interp`
does (`none` on an error, UB or out-of-memory). -/
def runMem {X : Type} (m : memM X) (s : VState) : Option (VState × X) :=
  match m with
  | Mret x => some (s, x)
  | Moom _ => none
  | Mub _ => none
  | Merr _ => none
  | Mget k => runMem (k s) s
  | Mput s' k => runMem (k ()) s'
  | Mchoose (Cnext_key _ align) k =>
      runMem (k (nextKey s.state_memory_stack.Memory_stack_memory align)) s
  | Mchoose Cfresh_prov k =>
      let p' := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance
      runMem (k p') { state_memory_stack := s.state_memory_stack, state_provenance := p' }
  | Mchoose Cexposed_prov k => runMem (k none) s

/-- The state a run ends in (`initial_state` if it fails; each example checks it does not). -/
def final {X : Type} (m : memM X) : VState := ((runMem m initial_state).map Prod.fst).getD initial_state

/-- LLVM2Lean's memory of a successful build (the empty memory otherwise). -/
def ok : Except _root_.LLVM2Lean.IR.Outcome _root_.LLVM2Lean.IR.Mem → _root_.LLVM2Lean.IR.Mem
  | .ok m => m
  | .error _ => _root_.LLVM2Lean.IR.Mem.empty

private def i64 : dtyp := .DTYPE_Base (.DTYPE_I 64)
private def iv (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n)))
private def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer

/-! ## `third_party/vellvm/tests/ll/gep2.ll`, on entry to `main`'s body

```llvm
@tmp = global [5 x i64] [i64 1, i64 2, i64 3, i64 4, i64 5]
define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64
  ...
```

Vellvm: `build_main_args []` (an `alloca ptr, 0` and its empty store: allocation 1, no bytes),
`main`'s 8-byte function slot (allocation 2, address 8), `@tmp` (allocation 3, address 16) and its
initialiser, then the call: `MemPush`, the varargs struct `<{}>` (allocation 4, empty) and `%1`
(allocation 5, address 56). LLVM2Lean: `@tmp` (block 1, 40 bytes), `main`'s code block (block 2,
zero-size), the initialiser, the frame and `%1` (block 3). -/

private def arr5 : dtyp := .DTYPE_Array false (N.ofNat 5) i64

def gep2V : memM dvalue := do
  let v ← handle_memoryM (Alloca ptrT (N.ofNat 0) none)
  handle_memoryM (Store (.DTYPE_Array false (N.ofNat 0) ptrT) v (.DVALUE_Array false []))
  let _ ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let g ← handle_memoryM (Alloca arr5 (N.ofNat 1) none)
  handle_memoryM (Store arr5 g (.DVALUE_Array false [iv 1, iv 2, iv 3, iv 4, iv 5]))
  handle_memoryM MemPush
  let va ← handle_memoryM (Alloca (.DTYPE_Struct true []) (N.ofNat 1) none)
  handle_memoryM (Store (.DTYPE_Struct true []) va (.DVALUE_Struct true []))
  handle_memoryM (Alloca i64 (N.ofNat 1) none)

open _root_.LLVM2Lean.IR in
/-- LLVM2Lean's memory, with `@tmp`'s elements `xs`, the frame pushed iff `push`, `%1` allocated
iff `local`. -/
def gep2L (xs : List Nat) (push «local» : Bool) : Mem := ok do
  let (g, m) ← Mem.empty.allocGlobal 40 16 false 0
  let (_, m) ← m.allocFunc 0
  let m ← m.initGlobal g.blk (.arr 5 (.int 64)) (.agg (xs.map fun x => .int 64 (.val (BitVec.ofNat 64 x))))
  let m := if push then m.pushFrame else m
  if «local» then return (← m.alloca 8 8 false 0).2 else return m

/-- The map: allocation 2 (`main`'s slot) to block 2, 3 (`@tmp`) to block 1, 5 (`%1`) to 3. -/
def gep2Tab : List (N × Nat × Z) :=
  [(N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 1, Z.ofInt 16), (N.ofNat 5, 3, Z.ofInt 56)]
def gep2Size : List (N × Nat) := [(N.ofNat 2, 8), (N.ofNat 3, 40), (N.ofNat 5, 8)]
/-- The global blocks and their types (`globalTys`): `@tmp`, block 1. -/
def gep2Gs : List (Nat × _root_.LLVM2Lean.IR.Ty) := [(1, .arr 5 (.int 64))]

example : (runMem gep2V initial_state).isSome = true := by decide +kernel

/-- **Non-vacuity**: the two memories on entry to `main` are related. -/
theorem gep2_memRel : MemRel (MemMap.ofList gep2Tab gep2Size []) (final gep2V)
    (gep2L [1, 2, 3, 4, 5] true true) ∧ (MemMap.ofList gep2Tab gep2Size []).PadOf gep2Gs :=
  memRel?_sound (by decide +kernel)

/-- Mutation: a wrong byte (`@tmp`'s fourth element 5, not 4). -/
example : memRel? gep2Tab gep2Size [] gep2Gs (final gep2V) (gep2L [1, 2, 3, 5, 5] true true) = false := by
  decide +kernel
/-- Mutation: `%1` missing on the LLVM2Lean side (Vellvm's bytes of allocation 5 have no block). -/
example : memRel? gep2Tab gep2Size [] gep2Gs (final gep2V) (gep2L [1, 2, 3, 4, 5] true false) = false := by
  decide +kernel
/-- Mutation: no frame on the LLVM2Lean side (`%1` cannot be allocated: the build fails). -/
example : memRel? gep2Tab gep2Size [] gep2Gs (final gep2V) (gep2L [1, 2, 3, 4, 5] false true) = false := by
  decide +kernel
/-- Mutation: `@tmp` mapped at the wrong base. -/
example : memRel? [(N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 1, Z.ofInt 24), (N.ofNat 5, 3, Z.ofInt 56)]
    gep2Size [] gep2Gs (final gep2V) (gep2L [1, 2, 3, 4, 5] true true) = false := by decide +kernel
/-- Mutation: `%1` and `@tmp`'s blocks swapped. -/
example : memRel? [(N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 3, Z.ofInt 16), (N.ofNat 5, 1, Z.ofInt 56)]
    gep2Size [] gep2Gs (final gep2V) (gep2L [1, 2, 3, 4, 5] true true) = false := by decide +kernel
/-- Mutation: `%1` unmapped (an alive block no allocation maps to). -/
example : memRel? [(N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 1, Z.ofInt 16)]
    gep2Size [] gep2Gs (final gep2V) (gep2L [1, 2, 3, 4, 5] true true) = false := by decide +kernel
/-- Mutation: a wrong size of `@tmp` (Vellvm's bytes past it). -/
example : memRel? gep2Tab [(N.ofNat 2, 8), (N.ofNat 3, 32), (N.ofNat 5, 8)] [] gep2Gs (final gep2V)
    (gep2L [1, 2, 3, 4, 5] true true) = false := by decide +kernel

/-! ## `../../llvm2lean/corpus/stage1/upstream/global.ll`: initialiser padding

```llvm
@value = global i32 41
@value_ptr = global ptr @value
@aggregate = global { i32, [2 x i8] } { i32 7, [2 x i8] c"hi" }
define void @main() { ... }
```

On entry to `main`'s body. `@aggregate`'s bytes 6 and 7 are padding (`Ty.isPad`): poison in
Vellvm (its initialising `store`), zero in LLVM2Lean (`encodeInit`), D-0027. The relation holds
with the padding table `[(3, 6), (3, 7)]`, which `PadOf` pins to the module, and not without it.
`@value_ptr` holds a pointer to `@value`: Vellvm's `BYTE_Pointer`
fragments against LLVM2Lean's `frag`. Vellvm: `main`'s args (allocation 1, empty), `main`'s slot
(2, address 8), the globals (3 at 16, 4 at 24, 5 at 32), the frame and its empty varargs struct (6).
LLVM2Lean: the globals (blocks 1, 2, 3), `main`'s code block (4), the initialisers, the frame. -/

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def i8 : dtyp := .DTYPE_Base (.DTYPE_I 8)
private def iv32 (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt n)))
private def iv8 (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Z.ofInt n)))
private def aggT : dtyp := .DTYPE_Struct false [i32, .DTYPE_Array false (N.ofNat 2) i8]

def globalV : memM dvalue := do
  let v ← handle_memoryM (Alloca ptrT (N.ofNat 0) none)
  handle_memoryM (Store (.DTYPE_Array false (N.ofNat 0) ptrT) v (.DVALUE_Array false []))
  let _ ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let pv ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let pp ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let pa ← handle_memoryM (Alloca aggT (N.ofNat 1) none)
  handle_memoryM (Store i32 pv (iv32 41))
  handle_memoryM (Store ptrT pp pv)
  handle_memoryM (Store aggT pa (.DVALUE_Struct false [iv32 7, .DVALUE_Array false [iv8 104, iv8 105]]))
  handle_memoryM MemPush
  let va ← handle_memoryM (Alloca (.DTYPE_Struct true []) (N.ofNat 1) none)
  handle_memoryM (Store (.DTYPE_Struct true []) va (.DVALUE_Struct true []))
  pure va

open _root_.LLVM2Lean.IR in
private def aggTyL : Ty := .struct false [.int 32, .arr 2 (.int 8)]

open _root_.LLVM2Lean.IR in
/-- LLVM2Lean's memory, `@aggregate`'s second character `c`, with `extra` an additional global
block allocated (unmapped), `@value`'s block marked dead iff `deadG`. -/
def globalL (c : Nat) (extra deadG : Bool) : Mem := ok do
  let (gv, m) ← Mem.empty.allocGlobal 4 4 false 0
  let (gp, m) ← m.allocGlobal 8 8 false 0
  let (ga, m) ← m.allocGlobal 8 4 false 0
  let (_, m) ← m.allocFunc 0
  let m ← if extra then return (← m.allocGlobal 4 4 false 0).2 else pure m
  let m ← m.initGlobal gv.blk (.int 32) (.int 32 (.val 41))
  let m ← m.initGlobal gp.blk (.ptr) (.ptr (.val gv))
  let m ← m.initGlobal ga.blk aggTyL
    (.agg [.int 32 (.val 7), .agg [.int 8 (.val 104), .int 8 (.val (BitVec.ofNat 8 c))]])
  let m := if deadG then m.modifyMeta gv.blk fun k => { k with live := .dead } else m
  return m.pushFrame

def globalTab : List (N × Nat × Z) :=
  [(N.ofNat 2, 4, Z.ofInt 8), (N.ofNat 3, 1, Z.ofInt 16), (N.ofNat 4, 2, Z.ofInt 24),
    (N.ofNat 5, 3, Z.ofInt 32)]
def globalSize : List (N × Nat) :=
  [(N.ofNat 2, 8), (N.ofNat 3, 4), (N.ofNat 4, 8), (N.ofNat 5, 8)]
/-- `@aggregate`'s padding offsets. -/
def globalPad : List (Nat × Nat) := [(3, 6), (3, 7)]
/-- The global blocks and their types (`globalTys`). -/
def globalGs : List (Nat × _root_.LLVM2Lean.IR.Ty) := [(1, .int 32), (2, .ptr), (3, aggTyL)]

example : (runMem globalV initial_state).isSome = true := by decide +kernel
/-- `globalPad` is exactly `Ty.isPad` of `@aggregate`'s type below its size. -/
example : (List.range 8).filter aggTyL.isPad = [6, 7] := by decide +kernel

/-- **Non-vacuity, padding slack**: the memories on entry to `main` are related, with the
module's padding. -/
theorem global_memRel : MemRel (MemMap.ofList globalTab globalSize globalPad) (final globalV)
    (globalL 105 false false) ∧ (MemMap.ofList globalTab globalSize globalPad).PadOf globalGs :=
  memRel?_sound (by decide +kernel)

/-- Mutation: no padding slack (Vellvm's poison padding against LLVM2Lean's zero). -/
example : memRel? globalTab globalSize [] globalGs (final globalV) (globalL 105 false false)
    = false := by decide +kernel
/-- Mutation: a slack offset that is not padding (`@aggregate`'s byte 0): `PadOf` fails. -/
example : memRel? globalTab globalSize ((3, 0) :: globalPad) globalGs (final globalV)
    (globalL 105 false false) = false := by decide +kernel
/-- Mutation: the slack on the wrong block (`@value`, no padding). -/
example : memRel? globalTab globalSize [(1, 6), (1, 7)] globalGs (final globalV)
    (globalL 105 false false) = false := by decide +kernel
/-- Mutation: a flipped data byte (`c"hj"`). -/
example : memRel? globalTab globalSize globalPad globalGs (final globalV) (globalL 106 false false)
    = false := by decide +kernel
/-- Mutation: Vellvm's bytes past the allocation's size (`@aggregate` of 6 bytes). -/
example : memRel? globalTab [(N.ofNat 2, 8), (N.ofNat 3, 4), (N.ofNat 4, 8), (N.ofNat 5, 6)]
    globalPad globalGs (final globalV) (globalL 105 false false) = false := by decide +kernel
/-- Mutation: an extra alive block that no allocation maps to. -/
example : memRel? globalTab globalSize globalPad globalGs (final globalV) (globalL 105 true false)
    = false := by decide +kernel
/-- Mutation: a dead global (non-stack) block holding Vellvm bytes. -/
example : memRel? globalTab globalSize globalPad globalGs (final globalV) (globalL 105 false true)
    = false := by decide +kernel
/-- Mutation: `@value_ptr` pointing to `@aggregate` (allocation 5) in the map: its pointer bytes
no longer relate. -/
example : memRel? [(N.ofNat 2, 4, Z.ofInt 8), (N.ofNat 3, 3, Z.ofInt 16), (N.ofNat 4, 2, Z.ofInt 24),
    (N.ofNat 5, 1, Z.ofInt 32)] globalSize globalPad globalGs (final globalV)
    (globalL 105 false false) = false := by decide +kernel

end Equiv.Bridge.MemExamples
