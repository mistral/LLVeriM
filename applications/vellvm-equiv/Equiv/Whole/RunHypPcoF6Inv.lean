import Equiv.Whole.RunHypPcoF6
import Equiv.Whole.RunHypG8csF6State

/-!
# `RunHypF6` for `ptr_callee_out.ll`: the state facts and the run invariant (statements)

`ptr_callee_out.ll` is
```
put(ptr %out, ptr %x) { store ptr %x, ptr %out, align 8; ret void }
get(ptr %slot) { %p = load ptr, ptr %slot, align 8; %v = load i32, ptr %p, align 4; ret i32 %v }
main(i32 %argc, ptr %argv) { %x = alloca i32, align 4; %slot = alloca ptr, align 8;
  store i32 %argc, ptr %x, align 4; call void @put(ptr %slot, ptr %x);
  %v = call i32 @get(ptr %slot); ret i32 %v }
```
This file states the interface the proof of `RunHypF6 pcoP` splits along:
* `PcoState x`: what F6's clauses read at a reached position (the per-position facts, as
  `RunHypG8csF6.G8csState`): the key bound at `@main`'s two `alloca`s, `%argc` an `i32` and `%x`'s
  block at `@main`'s `store`, `%out`'s and `%x`'s blocks at `@put`'s `store`, `%slot`'s block and its
  eight bytes one pointer's at `@get`'s first `load`, and `%p`'s block at its second `load`.
* `PcoInv x`: the run invariant (closed under `VStep6`), from which `pcoState_of_inv` projects
  `PcoState`. With no caller it is `@main`'s part by position; with one caller (`@put` or `@get`) it
  holds the caller's `%x` and `%slot`, the two blocks in the callee's memory and log, the callee's
  memory frame (empty, over the caller's), the caller's continuation (`callPost` with no range
  metadata), the callee's terminator (`@put`'s `ret void` or `@get`'s `ret i32`), and the callee's
  facts by position.
* `CalleeStep`: a step from a position with one caller keeps `PcoInv`.
-/

namespace Equiv.Whole.RunHypPcoF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 pId)
open Equiv.Whole.F6RunHypInst (vId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- A logged block of `n` bytes of type `t` (`alloca t, align al`) at `(a, aid)`: in `[0, 2^64)`,
`n`-aligned, its `n` bytes owned by `aid` in Vellvm's memory of `st`, and `log aid` the entry
`logAfter` wrote. -/
def BlkAt (st : FusedS) (log : N → Option LogE) (a : Z) (aid : N) (n : Nat) (t : dtyp)
    (al : annotation dtyp) : Prop :=
  0 ≤ a.toInt ∧ a.toInt + n ≤ 2 ^ 64 ∧ (n : Int) ∣ a.toInt ∧
  (∀ i : Nat, i < n → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) ∧
  log aid = some ⟨a, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t [al]⟩

/-- The local `id` of `st` is the pointer `(a, some [aid])`. -/
abbrev LocPtr (st : FusedS) (id : raw_id) (a : Z) (aid : N) : Prop :=
  Maps.lookup id (locals st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))

/-- The local `id` of `st` is the pointer of a `BlkAt` block. -/
def LocBlk (st : FusedS) (log : N → Option LogE) (id : raw_id) (n : Nat) (t : dtyp)
    (al : annotation dtyp) (a : Z) (aid : N) : Prop :=
  LocPtr st id a aid ∧ BlkAt st log a aid n t al

/-- The eight bytes at `a` are the pointer `pp`'s, in order, owned by `ow`. -/
def PtrBytes (st : FusedS) (a : Z) (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (ow : Option N) : Prop :=
  ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (a.toInt + j)) =
    some (BYTE_Pointer pp (N.ofNat j), ow)

/-- `%x`'s block (`alloca i32, align 4`). -/
abbrev XBlk (st : FusedS) (log : N → Option LogE) (a : Z) (aid : N) : Prop := BlkAt st log a aid 4 i32 al4

/-- `%slot`'s block (`alloca ptr, align 8`). -/
abbrev SBlk (st : FusedS) (log : N → Option LogE) (a : Z) (aid : N) : Prop := BlkAt st log a aid 8 ptrT al8

/-- **The state facts at a position of ptr_callee_out** (what F6's clauses read):
* at `@main`'s two `alloca`s, Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`;
* at `@main`'s `store i32 %argc, ptr %x`: `%argc` is an `i32` and `%x` a block of 4 bytes;
* at `@put`'s `store ptr %x, ptr %out`: `%out` a block of 8 bytes and `%x` one of 4 bytes;
* at `@get`'s `load ptr, ptr %slot`: `%slot` a block of 8 bytes holding one pointer's bytes;
* at `@get`'s `load i32, ptr %p`: `%p` a block of 4 bytes. -/
def PcoState (x : VPos) : Prop :=
  (x.top.code = mainB0.blk_code ∨ x.top.code = mainB0.blk_code.drop 1 →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (x.top.code = mainB0.blk_code.drop 2 →
    (∃ i, Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 i))) ∧
    ∃ a aid, LocBlk x.st x.log xId 4 i32 al4 a aid) ∧
  (x.top.code = putB0.blk_code →
    (∃ a aid, LocBlk x.st x.log outId 8 ptrT al8 a aid) ∧ ∃ a aid, LocBlk x.st x.log xId 4 i32 al4 a aid) ∧
  (x.top.code = getB0.blk_code →
    ∃ a aid pp ow, LocBlk x.st x.log slotId 8 ptrT al8 a aid ∧ PtrBytes x.st a pp ow) ∧
  (x.top.code = getB0.blk_code.drop 1 → ∃ a aid, LocBlk x.st x.log pId 4 i32 al4 a aid)

/-- `@main`'s two blocks in `(st, log)`, with `%x`'s and `%slot`'s pointers read in `loc`: distinct
allocations, `%x`'s 4 bytes below `%slot`'s. -/
def MainBlks (loc st : FusedS) (log : N → Option LogE) (ax : Z) (aidx : N) (as : Z) (aids : N) : Prop :=
  aids ≠ aidx ∧ ax.toInt + 4 ≤ as.toInt ∧ LocPtr loc xId ax aidx ∧ LocPtr loc slotId as aids ∧
    XBlk st log ax aidx ∧ SBlk st log as aids

/-- **The run invariant of ptr_callee_out.**
* With no caller (`@main`), by position: the key bound at the `alloca`s (room for both at `drop 0`,
  for the second at `drop 1`); `%argc` an `i32` up to the `store`; `%x`'s block from `drop 1`, whose
  allocation id is Vellvm's last provenance there (so `%slot`'s differs);
  `MainBlks` from `drop 2` to the call of `@get`; `%slot`'s bytes `%x`'s pointer's at the call of `@get`.
* With one caller: the caller holds `%x` and `%slot` (`MainBlks` with the caller's locals and the
  callee's memory and log), the callee's memory frame is the empty frame over the caller's, the
  callee's terminator is its block's, and
  - (`@put`) the caller is at the call of `@get` (`drop 4`) with `callPost (IVoid 1) void`; at `@put`'s
    `store`, `%out` is `%slot`'s pointer and `%x` is `%x`'s; at its `ret`, `%slot`'s bytes are `%x`'s
    pointer's;
  - (`@get`) the caller is at the `ret` (`drop 5`) with `callPost (IId %v) i32`; `%slot`'s bytes are
    `%x`'s pointer's; at the first `load`, `%slot` is `%slot`'s pointer; at the second, `%p` is `%x`'s. -/
def PcoInv (x : VPos) : Prop :=
  (x.callers = [] →
    (x.top.code = mainB0.blk_code →
      ∃ B, 1 ≤ B ∧ B + 24 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (x.top.code = mainB0.blk_code.drop 1 →
      ∃ B, 1 ≤ B ∧ B + 16 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (x.top.code = mainB0.blk_code ∨ x.top.code = mainB0.blk_code.drop 1 ∨
        x.top.code = mainB0.blk_code.drop 2 →
      ∃ i, Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 i))) ∧
    (x.top.code = mainB0.blk_code.drop 1 → ∃ ax aidx, LocBlk x.st x.log xId 4 i32 al4 ax aidx ∧
      x.st.1.state_provenance = aidx) ∧
    (x.top.code = mainB0.blk_code.drop 2 ∨ x.top.code = mainB0.blk_code.drop 3 ∨
        x.top.code = mainB0.blk_code.drop 4 →
      ∃ ax aidx as aids, MainBlks x.st x.st x.log ax aidx as aids ∧
        (x.top.code = mainB0.blk_code.drop 4 → PtrBytes x.st as (ax, some [aidx]) (some aids)))) ∧
  (∀ cl, x.callers = [cl] →
    ∃ ax aidx as aids, MainBlks cl.st x.st x.log ax aidx as aids ∧
      x.st.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cl.st.1.state_memory_stack.Memory_stack_frame_stack [] ∧
      ((cl.frm.code = mainB0.blk_code.drop 4 ∧
          (∃ md, metadata_range md = none ∧
            cl.kV = Equiv.Sim.Call.callPost (IVoid 1) (DTYPE_Base DTYPE_Void) [] md) ∧
          x.top.term = putB0.blk_term ∧ (∃ k, x.top.code = putB0.blk_code.drop k) ∧
          (x.top.code = putB0.blk_code → LocPtr x.st outId as aids ∧ LocPtr x.st xId ax aidx) ∧
          (x.top.code = [] → PtrBytes x.st as (ax, some [aidx]) (some aids))) ∨
        (cl.frm.code = mainB0.blk_code.drop 5 ∧
          (∃ md, metadata_range md = none ∧ cl.kV = Equiv.Sim.Call.callPost (IId vId) i32 [] md) ∧
          x.top.term = getB0.blk_term ∧ (∃ k, x.top.code = getB0.blk_code.drop k) ∧
          PtrBytes x.st as (ax, some [aidx]) (some aids) ∧
          (x.top.code = getB0.blk_code → LocPtr x.st slotId as aids) ∧
          (x.top.code = getB0.blk_code.drop 1 → LocPtr x.st pId ax aidx))))

/-- **A step of a callee keeps the invariant**:
`@put`'s `store` and `ret void`, `@get`'s two `load`s and `ret i32`, and the caller's `callPost`. -/
def CalleeStep : Prop :=
  ∀ (F : FTab) (x y : VPos) (cl : VCaller), Reach6 pcoP F x → PcoInv x → x.callers = [cl] →
    VStep6 (lower pcoP) F x y → PcoInv y

end Equiv.Whole.RunHypPcoF6
