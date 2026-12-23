import Equiv.Bridge.Val
import Equiv.Bridge.Int
import Vellvm.Semantics.Implementations.Memory
import LLVM2Lean.IR.Memory.Mem
import LLVM2Lean.IR.Syntax.Ast

/-!
# The memory bridge: `ByteRel ι` and `MemRel μ`

Definitions, the checkers `byteRel?` (sound and complete) and `memRel?` (sound), and the
extension order `MemMap.Le`. Examples on real states:
`Equiv/Bridge/MemExamples.lean`.

Vellvm's memory (`Implementations/Memory.lean:374-420`) is a map from integer addresses to bytes
tagged with the allocation that owns them (`memory := IntMap (memory_byte × allocationId)`), a
stack of frames listing the addresses of each frame's allocations (`Framestack`, `Frame := List
ptr`), and a heap of `malloc` roots (`Heap := IntMap (List ptr)`, keyed by the root address).
LLVM2Lean's memory (`LLVM2Lean/IR/Memory/Mem.lean:258`) is block-based: per-block metadata
(`BlockMeta`: size, address, kind, lifecycle), a byte store keyed by `(block, offset)`, and frames
of blocks, innermost first. The relation is modelled on LLVM2Lean's own `MemRel` and `PtrInj`
(`LLVM2Lean/IR/Refine/Mem.lean:50,80`), with the pointer map `ι : PtrMap` of `Equiv.Bridge.Val`
in place of the block injection: `ι.blockOf aid = some (b, base)` says that Vellvm's allocation
`aid`, starting at address `base`, is LLVM2Lean's block `b`.

## Bytes: `ByteRel ι`

Vellvm's `memory_byte` is `dvalue_bv 8` (`MemoryBytes.lean:104`); LLVM2Lean's is `Byte`
(`Basic.lean:208`).

| Vellvm | LLVM2Lean |
|---|---|
| `BYTE_I x` | `bits (byteBits x) 0` (`Int.toBV 8`): defined data |
| `BYTE_Pointer p i`, `PtrRel ι p (.val q)`, `i < 8` | `frag q i 0`: fragment `i` of `q`, address space 0 |
| `BYTE_Pointer p i`, `PtrRel ι p (.noprov a ..)`, `i < 8` | `bits (byte i of a) 0`: LLVM2Lean stores an address without provenance as data (`PPtr.encode`, `Encode.lean:108`) |
| `BYTE_Mixed bits`, 8 bits, none `Bit_ptr` | `bits v pm`: bit `j` poison iff `pm`'s bit `j` is set; a defined bit equal to `v`'s |

Fully poison bytes (`poison_memory_byte`, eight `Bit_psn`) relate to `bits v 0xFF` for every
`v`, `Byte.poison` included: a poison bit's data is irrelevant (`Basic.lean:211`). Related to
nothing: a `BYTE_Mixed` holding pointer bits (LLVM2Lean has no byte mixing pointer bits with
others), a `BYTE_Pointer` chunk `i ≥ 8`, fragments of another address space, and `unspec`.

## Memory: `MemRel μ`

`MemRel μ s m` (`s` Vellvm's state, `m` LLVM2Lean's memory) is relative to a `MemMap μ`, data
that the preservation lemmas extend at each allocation:

* `μ.ι : PtrMap`, the allocation-to-block map of `Equiv.Bridge.Val`;
* `μ.size aid`, the size of Vellvm's allocation `aid` in bytes. It is not LLVM2Lean's block size:
  Vellvm allocates `count × store_size` (`allocate_dtyp`, `generate_poison_bytes`,
  `Memory.lean:134-153`; globals through the same `alloca`, `TopLevel.lean:177`), LLVM2Lean
  `count × allocSize` (`allocaStep`, `Step.lean:901`; `initModule`). They differ for `i24` (3
  against 4), `<3 x i24>` (9 against 16), … (**D-0026**). LLVM2Lean's tail past
  Vellvm's size is unconstrained. Vellvm's function slots (8 bytes) and block-address
  allocations (1 byte) are larger than LLVM2Lean's zero-size `.func` blocks;
* `μ.pad b o`, the initialiser padding of global blocks: offsets where Vellvm's initialising
  `store` writes poison (`accumulate_padding`, `MemoryBytes.lean:126`; `TopLevel.lean:253`) and
  LLVM2Lean's `encodeInit` zero (`Encode.lean:933`). Set once by module initialisation to
  `Ty.isPad` of each global's type, never extended. A **named slack** for a difference
  (**D-0027**), not a refinement: it relates only a fully poison Vellvm byte
  to the zero byte, only in a global or constant block, only at those offsets (`CellRel`). It is
  not free data: `MemMap.PadOf μ (globalTys M gp)` pins it to the module's
  padding, `MemMap.Le` (the extension order of the preservation lemmas) keeps it fixed, and the
  statements that consume `MemRel μ` carry `PadOf`; `memRel?` checks it.

The fields:

* `inj`: `ι` is injective and avoids the null block (`PtrMap.Injective`).
* `mapped`: a mapped allocation's block exists.
* `bytesV`: every byte of Vellvm's memory belongs to an allocation `aid` (never the wildcard),
  either **Vellvm-only** (`VOnly μ.ι μ.vo aid`: in the ghost set `μ.vo` and unmapped, its bytes
  unconstrained; e.g. `@main`'s varargs block, `Ops/MemInvVOnly.lean`) or
  mapped to a block `b` from `base`, at an offset `o = a - base` with `0 ≤ o < μ.size aid`. If
  `b` is alive, then inside the block the byte is `CellRel`-related to `m.byteAt b o`, and past
  the block only a code block (`.func`) has Vellvm bytes (a function slot, `TopLevel.lean:221-226`,
  or a block address, against `allocFunc`). If `b` is a **dead stack block**, its Vellvm bytes are
  unconstrained: an `alloca` that LLVM2Lean creates dead (`startsDead`, `Mem.alloca`) or kills
  (`lifetime.end`, `popFrame`'s `endAll`) may keep bytes in Vellvm (the
  observable reads are differences: D-0001 for a returned callee's `alloca`, **D-0028** for
  `llvm.lifetime.*`). Bytes of a freed block are excluded.
* `bytesL`: every offset `o < μ.size aid` of an allocation mapped to an *alive* block has its
  Vellvm byte, owned by `aid`. With `bytesV`, the alive allocations of the two sides correspond
  byte for byte up to Vellvm's size.
* `alive`: every alive non-null LLVM2Lean block of positive size, other than a `byval` copy
  (`k.copy`, `allocCopy`: Vellvm has no `byval` semantics; out of scope), is
  the image of an allocation. (A freed or dead block may stay in `ι`: pointers to it remain related
  values, Vellvm having deleted its bytes, LLVM2Lean marked it `freed`/`dead`.)
* `frames`: Vellvm's frame stack, innermost first (`framesV`), is LLVM2Lean's frames followed by
  one bottom frame, where Vellvm allocates the globals, the functions' slots and `main`'s `argv`
  (`build_main_args`) before the entry function's `MemPush` (`TopLevel.lean:173-179`; LLVM2Lean
  allocates globals outside any frame, `Sem/Run.lean`). Paired frames own the same allocations
  (`FrameRel`), except Vellvm-only ones, which a Vellvm frame (or the bottom one, `GlobalFrame`)
  may hold with no LLVM2Lean block. `memRel?` checks the relation with `vo` empty
  (`MemMap.ofList`).
* `heap`: Vellvm's heap roots are the alive heap blocks of positive size (`HeapRel`). A
  zero-size `malloc` registers no root in Vellvm (`add_all_to_heap []`, `Memory.lean:484-488`), so
  its `free` is UB in Vellvm and not in LLVM2Lean: the `free` lemma will need a hypothesis
  or a difference entry for it (**D-0004**).

Obligations on the preservation lemmas:

* **`llvm.lifetime.start` on a written `alloca`**. LLVM2Lean's `Mem.lifetime` with
  `start` erases the block's contents (`eraseRange`, `Mem.lean:1264-1276`): the bytes become
  poison and the block alive. Vellvm keeps the old bytes. After `store 5; lifetime.end;
  lifetime.start`, `bytesV` requires `CellRel` between Vellvm's byte 5 and LLVM2Lean's poison, which
  fails, so **no lemma preserves `MemRel` across `lifetime.start` of a block holding defined
  bytes**: a load of the revived object gives 5 in Vellvm and poison in LLVM2Lean. The question does
  not arise on whole programs: `llvm.lifetime.*` are absent from
  Vellvm's `intrinsic_table`, so the call is left to the driver, which stops ("Uninterpreted Call",
  **D-0028**, class *scope*). A lifetime lemma must exclude this case or cite D-0028.
* **`free` of a zero-size `malloc`** (D-0004) and the **alloca size** (D-0026): the
  `free` and `alloca`/`load`/`store` lemmas carry the hypothesis or cite the entry.

Not related on purpose:

* **Addresses.** `MemRel` does not compare Vellvm's addresses (`base`) with LLVM2Lean's (`k.addr`),
  which are oracle choices (addresses never observed). `AddrAgree ι m`, separate,
  adds the equality when an oracle replays Vellvm's addresses.
* **Stack budget** (`used`, `peak`), `hidden`, `escaped`, regions, address spaces: Vellvm has
  no counterpart.
* **Zero-size allocations.** Vellvm's frame and heap list the *byte* addresses of an allocation
  (`get_consecutive_ptrs`), so an empty allocation leaves no trace in them; `FrameRel` and
  `HeapRel` therefore only constrain blocks of positive size. `stacksave` tokens are zero-size.
* **Pointer bits in a `BYTE_Mixed`.** Eight consecutive `Bit_ptr p (8i..8i+7)` are read by
  Vellvm as chunk `i` of `p` (`valid_pointer_byte`, `MemoryBytes.lean:380`) and would be
  LLVM2Lean's `frag q i 0`; such a byte comes only from `memory_byte_of_dvalue_bv` on a
  `DVALUE_B` holding a pointer, and is out of scope with the byte type (`ByteRel` relates it to
  nothing).

## Checkers

`byteRel?` is the checker of `ByteRel` (sound and complete). `memRel?` checks `MemRel` for a map
given as finite tables (`MemMap.ofList`), by enumerating Vellvm's bytes, LLVM2Lean's blocks and
their offsets, the frames and the heap.
-/

namespace Equiv.Bridge

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.DynamicValues (dvalue_bv memory_bit)
open Vellvm.Semantics.MemoryBytes (memory_byte)

attribute [local instance] IPZ IPZTheory

/-! ## Bytes -/

/-- Byte `i` (little endian) of a 64-bit address. -/
def addrByte (a : BitVec 64) (i : Nat) : BitVec 8 := a.extractLsb' (8 * i) 8

/-- The bits of a Vellvm byte value (the integer bridge's `toBV` at width 8). -/
def byteBits (x : Vellvm.Numeric.Integers.bit_int 8) : BitVec 8 := Equiv.Bridge.Int.toBV 8 x

/-- One Vellvm bit against LLVM2Lean's bit `j` of data `v` and poison mask `pm`. -/
def BitRel (b : memory_bit) (v pm : BitVec 8) (j : Nat) : Prop :=
  match b with
  | .Bit_psn => pm.getLsbD j = true
  | .Bit_bit x => pm.getLsbD j = false ∧ v.getLsbD j = (Vellvm.Numeric.Integers.unsigned 1 x == 1)
  | .Bit_ptr _ _ => False

instance (b : memory_bit) (v pm : BitVec 8) (j : Nat) : Decidable (BitRel b v pm j) := by
  cases b <;> unfold BitRel <;> infer_instance

/-- **The byte relation** (module docstring). -/
inductive ByteRel (ι : PtrMap) : memory_byte → LLVM2Lean.IR.Byte → Prop where
  | int (x : Vellvm.Numeric.Integers.bit_int 8) :
      ByteRel ι (.BYTE_I x) (.bits (byteBits x) 0)
  | frag (p : VPtr) (q : LLVM2Lean.IR.Ptr) (i : N) (h : i.toNat < 8) :
      PtrRel ι p (.val q) → ByteRel ι (.BYTE_Pointer p i) (.frag q ⟨i.toNat, h⟩ 0)
  | noprov (p : VPtr) (a : BitVec 64) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool) (i : N) :
      i.toNat < 8 → PtrRel ι p (.noprov a res sole) →
      ByteRel ι (.BYTE_Pointer p i) (.bits (addrByte a i.toNat) 0)
  | mixed (bits : List memory_bit) (v pm : BitVec 8) :
      bits.length = 8 → (∀ j (h : j < bits.length), BitRel bits[j] v pm j) →
      ByteRel ι (.BYTE_Mixed bits) (.bits v pm)

/-- The checker of `ByteRel`. -/
def byteRel? (ι : PtrMap) : memory_byte → LLVM2Lean.IR.Byte → Bool
  | .BYTE_I x, .bits v pm => decide (v = byteBits x) && decide (pm = 0)
  | .BYTE_Pointer p i, .frag q i' as =>
      decide (as = 0) && decide (i.toNat = i'.val) && ptrRel? ι p (.val q)
  | .BYTE_Pointer (a, pr) i, .bits v pm =>
      decide (pm = 0) && decide (i.toNat < 8) &&
        (match pr with | none | some [] => true | _ => false) &&
        decide (v = addrByte (BitVec.ofInt 64 a.toInt) i.toNat)
  | .BYTE_Mixed bits, .bits v pm =>
      decide (bits.length = 8) && decide (∀ j (h : j < bits.length), BitRel bits[j] v pm j)
  | _, _ => false

theorem byteRel?_sound {ι : PtrMap} {mb : memory_byte} {b : LLVM2Lean.IR.Byte} :
    byteRel? ι mb b = true → ByteRel ι mb b := by
  cases mb with
  | BYTE_I x =>
    cases b with
    | bits v pm =>
      simp only [byteRel?, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨rfl, rfl⟩; exact .int x
    | frag | unspec => simp [byteRel?]
  | BYTE_Pointer p i =>
    obtain ⟨a, pr⟩ := p
    cases b with
    | frag q i' as =>
      simp only [byteRel?, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨⟨rfl, hi⟩, hp⟩
      obtain ⟨i', hi'⟩ := i'
      simp only at hi; subst hi
      exact .frag _ _ _ _ (ptrRel?_sound hp)
    | bits v pm =>
      simp only [byteRel?, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨⟨⟨rfl, hi⟩, hpr⟩, rfl⟩
      rcases pr with _ | _ | ⟨_, _ | _⟩
      · exact .noprov _ _ none false _ hi (.noprovWild _ _ _)
      · exact .noprov _ _ none false _ hi (.noprovNil _ _ _)
      · simp at hpr
      · simp at hpr
    | unspec => simp [byteRel?]
  | BYTE_Mixed bits =>
    cases b with
    | bits v pm =>
      simp only [byteRel?, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨h1, h2⟩; exact .mixed _ _ _ h1 h2
    | frag | unspec => simp [byteRel?]

theorem byteRel?_complete {ι : PtrMap} {mb : memory_byte} {b : LLVM2Lean.IR.Byte} :
    ByteRel ι mb b → byteRel? ι mb b = true := by
  rintro (_ | ⟨p, q, i, h, hp⟩ | ⟨⟨a, pr⟩, x, res, sole, i, hi, hp⟩ | ⟨bits, v, pm, h1, h2⟩)
  · simp [byteRel?]
  · simp [byteRel?, ptrRel?_complete hp]
  · cases hp <;> simp [byteRel?, hi]
  · simp [byteRel?, h1, h2]

/-- The poison bytes correspond, whatever LLVM2Lean's (irrelevant) data bits. -/
theorem ByteRel.poison (ι : PtrMap) (v : BitVec 8) :
    ByteRel ι Vellvm.Semantics.MemoryBytes.poison_memory_byte (.bits v 0xFF) := by
  unfold Vellvm.Semantics.MemoryBytes.poison_memory_byte
  refine .mixed _ _ _ (by simp) ?_
  intro j h
  simp only [List.length_replicate] at h
  simp only [List.getElem_replicate, BitRel]
  revert j; decide

/-- `ByteRel` is decidable through its checker. -/
instance ByteRel.decide (ι : PtrMap) (mb : memory_byte) (b : LLVM2Lean.IR.Byte) :
    Decidable (ByteRel ι mb b) :=
  decidable_of_iff _ ⟨byteRel?_sound, byteRel?_complete⟩

section ByteExamples

open Vellvm.Numeric.Integers (repr)

/-- Allocation 1 of Vellvm, from address 1000, is LLVM2Lean's block 3. -/
private def ι₁ : PtrMap := PtrMap.ofList [(N.ofNat 1, 3, Z.ofInt 1000)]

/-- `store i32 5, ptr %a` (`third_party/vellvm/tests/ub/call-ptr-attrs.ll:152`): its low byte. -/
example : ByteRel ι₁ (.BYTE_I (repr 8 (Z.ofInt 5))) (.bits 5 0) := by decide
/-- Mutation: another constant. -/
example : ¬ ByteRel ι₁ (.BYTE_I (repr 8 (Z.ofInt 5))) (.bits 6 0) := by decide
/-- Mutation: a poison bit. -/
example : ¬ ByteRel ι₁ (.BYTE_I (repr 8 (Z.ofInt 5))) (.bits 5 1) := by decide
/-- `store ptr %p, ptr @slot` (`tests/ub/call-ptr-attrs.ll:130`): fragment 2 of a pointer of
allocation 1 at offset 8. -/
example : ByteRel ι₁ (.BYTE_Pointer (Z.ofInt 1008, some [N.ofNat 1]) (N.ofNat 2))
    (.frag ⟨3, 8, []⟩ 2 0) := by decide
/-- Mutation: another fragment index. -/
example : ¬ ByteRel ι₁ (.BYTE_Pointer (Z.ofInt 1008, some [N.ofNat 1]) (N.ofNat 2))
    (.frag ⟨3, 8, []⟩ 3 0) := by decide
/-- Mutation: another address space. -/
example : ¬ ByteRel ι₁ (.BYTE_Pointer (Z.ofInt 1008, some [N.ofNat 1]) (N.ofNat 2))
    (.frag ⟨3, 8, []⟩ 2 1) := by decide
/-- Mutation: a chunk index out of the pointer. -/
example : ¬ ByteRel ι₁ (.BYTE_Pointer (Z.ofInt 0x1234, none) (N.ofNat 8)) (.bits 0 0) := by
  decide
/-- An `inttoptr` pointer stored (`tests/ub/provenance.ll`): LLVM2Lean stores its address as
data, byte 1 of `0x1234` is `0x12`. -/
example : ByteRel ι₁ (.BYTE_Pointer (Z.ofInt 0x1234, none) (N.ofNat 1)) (.bits 0x12 0) := by
  decide
/-- Mutation: byte 0 for byte 1. -/
example : ¬ ByteRel ι₁ (.BYTE_Pointer (Z.ofInt 0x1234, none) (N.ofNat 1)) (.bits 0x34 0) := by
  decide
/-- Uninitialised memory (`alloca`, `generate_poison_bytes`) against LLVM2Lean's absent byte. -/
example : ByteRel ι₁ Vellvm.Semantics.MemoryBytes.poison_memory_byte LLVM2Lean.IR.Byte.poison := by
  decide
/-- Mutation: one defined bit. -/
example : ¬ ByteRel ι₁ Vellvm.Semantics.MemoryBytes.poison_memory_byte (.bits 0 0x7F) := by
  decide
/-- Mutation: an `unspec` byte. -/
example : ¬ ByteRel ι₁ Vellvm.Semantics.MemoryBytes.poison_memory_byte .unspec := by decide

end ByteExamples

/-! ## Memory -/

section Memory

open Vellvm.Semantics.Implementations.Memory (State Framestack Frame Heap
  read_byte_raw_mem state_memory_stack Memory_stack_memory Memory_stack_frame_stack
  Memory_stack_heap)

/-- Vellvm's state at the interpreter's parameters. -/
abbrev VState : Type := @State ParamsV

/-- Vellvm's frames, innermost first. -/
def framesV : @Framestack ParamsV → List (List VPtr)
  | .Singleton f => [f]
  | .Snoc s f => f :: framesV s

/-- The allocation a pointer of an allocation's frame or heap entry belongs to. -/
def VPtr.aid? : VPtr → Option N
  | (_, some [aid]) => some aid
  | _ => none

/-- Blocks of positive size: the blocks a Vellvm frame or heap entry can witness. -/
def memSized (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId) : Prop :=
  ∃ k, m.meta? b = some k ∧ 0 < k.size

/-- **Vellvm-only allocations**: `vo` is a ghost set of Vellvm allocation
ids that have no LLVM2Lean counterpart and are not in `ι`: the varargs block Vellvm's
`push_call_frame` allocates for `@main` (`Sim/VVarargs.lean`), and `build_main_args`'s `argv`
and its strings when `@main` takes no parameter. Their bytes and frame entries are unconstrained;
no related value points to them, since `PtrRel` needs `ι`. They do occupy Vellvm addresses that
LLVM2Lean does not allocate, so address agreement (`AddrAgree`) does not survive them: see the
note in `Sim/VVarargs.lean` (addresses are observed). -/
def VOnly (ι : PtrMap) (vo : N → Bool) (aid : N) : Prop := vo aid = true ∧ ι.blockOf aid = none

instance (ι vo aid) : Decidable (VOnly ι vo aid) := by unfold VOnly; infer_instance

/-- A frame pointer of a Vellvm-only allocation. -/
def VOnlyPtr (ι : PtrMap) (vo : N → Bool) (p : VPtr) : Prop :=
  ∃ aid, VPtr.aid? p = some aid ∧ VOnly ι vo aid

/-- A Vellvm frame (the addresses of its allocations' bytes) owns the same allocations as an
LLVM2Lean frame (its blocks): every pointer of `f` belongs to an allocation mapped to a block of
`fr`, or to a Vellvm-only allocation (`VOnly`), and every block of `fr` of positive size is the
image of an allocation of `f`. -/
structure FrameRel (ι : PtrMap) (vo : N → Bool) (m : LLVM2Lean.IR.Mem) (f : List VPtr)
    (fr : LLVM2Lean.IR.Frame) : Prop where
  toL : ∀ p ∈ f, VOnlyPtr ι vo p ∨
    ∃ aid b base, VPtr.aid? p = some aid ∧ ι.blockOf aid = some (b, base) ∧ b ∈ fr.blks
  toV : ∀ b ∈ fr.blks, memSized m b →
    ∃ p ∈ f, ∃ aid base, VPtr.aid? p = some aid ∧ ι.blockOf aid = some (b, base)

/-- The bottom frame of Vellvm, the globals' (module docstring): its allocations are mapped to
LLVM2Lean blocks owned by no frame. -/
def GlobalFrame (ι : PtrMap) (vo : N → Bool) (f : List VPtr) : Prop :=
  ∀ p ∈ f, VOnlyPtr ι vo p ∨ ∃ aid b base, VPtr.aid? p = some aid ∧ ι.blockOf aid = some (b, base)

/-- Vellvm's heap roots are LLVM2Lean's alive heap blocks of positive size: a root `r` with
its pointers belongs to an allocation mapped to an alive heap block from `r`, and every such block
is mapped from a root. -/
structure HeapRel (ι : PtrMap) (h : @Heap ParamsV) (m : LLVM2Lean.IR.Mem) : Prop where
  toL : ∀ r ps, Vellvm.Utils.IntMaps.lookup r h = some ps → ∀ p ∈ ps,
    ∃ aid b k fam, VPtr.aid? p = some aid ∧ ι.blockOf aid = some (b, r) ∧ m.meta? b = some k ∧
      k.kind = .heap fam ∧ k.live = .alive
  toV : ∀ b k fam, m.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size →
    ∃ aid r ps, ι.blockOf aid = some (b, r) ∧ Vellvm.Utils.IntMaps.lookup r h = some ps ∧
      ∃ p ∈ ps, VPtr.aid? p = some aid

/-- The data `MemRel` is relative to (module docstring): the pointer map, Vellvm's allocation
sizes, and the initialiser padding of global blocks. -/
structure MemMap where
  ι : PtrMap
  size : N → Nat
  pad : LLVM2Lean.IR.BlockId → Nat → Bool
  /-- The Vellvm-only allocations (`VOnly`). -/
  vo : N → Bool

/-- The global blocks of a module `M` and their types: the `i`-th global's type at the block of
`gp[i]`, LLVM2Lean's pointer to it (`initModule`'s `globals`, `Sem/Run.lean:97-101`, recorded in
`Addrs.globals`). -/
def globalTys (M : LLVM2Lean.IR.Module) (gp : List LLVM2Lean.IR.Ptr) :
    List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty) :=
  (gp.zip M.globals.toList).map fun (p, g) => (p.blk, g.ty)

/-- **`μ.pad` is the module's initialiser padding**: every padding offset
`μ.pad` allows is an offset of a global block `b` (`gs`, `globalTys`) where its type has padding
(`Ty.isPad`, `Encode.lean:903`, the offsets `encodeInit` zeroes). The statements that consume
`MemRel μ` carry `μ.PadOf (globalTys M gp)`, so the slack cannot be chosen: it is at most D-0027. -/
def MemMap.PadOf (μ : MemMap) (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) : Prop :=
  ∀ b o, μ.pad b o = true → ∃ t, (b, t) ∈ gs ∧ t.isPad o = true

/-- **Extension of a `MemMap`**, the only way the preservation lemmas may
change `μ`: the entries of `ι` and their sizes stay, new allocations may be added, the padding
does not change. -/
structure MemMap.Le (μ μ' : MemMap) : Prop where
  ι : ∀ aid e, μ.ι.blockOf aid = some e → μ'.ι.blockOf aid = some e
  size : ∀ aid e, μ.ι.blockOf aid = some e → μ'.size aid = μ.size aid
  pad : μ'.pad = μ.pad
  /-- A Vellvm-only allocation stays Vellvm-only (never mapped later). -/
  vo : ∀ aid, VOnly μ.ι μ.vo aid → VOnly μ'.ι μ'.vo aid

theorem MemMap.Le.refl (μ : MemMap) : μ.Le μ := ⟨fun _ _ h => h, fun _ _ _ => rfl, rfl, fun _ h => h⟩

theorem MemMap.Le.trans {μ₁ μ₂ μ₃ : MemMap} (h₁ : μ₁.Le μ₂) (h₂ : μ₂.Le μ₃) : μ₁.Le μ₃ :=
  ⟨fun aid e h => h₂.ι aid e (h₁.ι aid e h),
    fun aid e h => (h₂.size aid e (h₁.ι aid e h)).trans (h₁.size aid e h),
    h₂.pad.trans h₁.pad, fun aid h => h₂.vo aid (h₁.vo aid h)⟩

/-- `PadOf` survives extension. -/
theorem MemMap.PadOf.mono {μ μ' : MemMap} {gs} (h : μ.PadOf gs) (hle : μ.Le μ') : μ'.PadOf gs :=
  fun b o hp => h b o (hle.pad ▸ hp)

/-- A Vellvm byte against LLVM2Lean's byte at offset `o` of the alive block `b` (metadata `k`):
`ByteRel`, or the named slack of global initialiser padding (module docstring): poison against zero,
at a padding offset of a global or constant block. -/
def CellRel (μ : MemMap) (b : LLVM2Lean.IR.BlockId) (k : LLVM2Lean.IR.BlockMeta) (o : Nat)
    (mb : memory_byte) (lb : LLVM2Lean.IR.Byte) : Prop :=
  ByteRel μ.ι mb lb ∨
    (μ.pad b o = true ∧ (k.kind = .global ∨ k.kind = .const) ∧
      ByteRel μ.ι mb LLVM2Lean.IR.Byte.poison ∧ lb = .bits 0 0)

instance (μ : MemMap) (b k o mb lb) : Decidable (CellRel μ b k o mb lb) := by
  unfold CellRel; infer_instance

/-- **The memory relation** (module docstring). -/
structure MemRel (μ : MemMap) (s : VState) (m : LLVM2Lean.IR.Mem) : Prop where
  inj : μ.ι.Injective
  mapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k
  bytesV : ∀ (a : Z) mb aid',
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, aid') →
    (∃ aid, aid' = some aid ∧ VOnly μ.ι μ.vo aid) ∨
    ∃ aid b base k, aid' = some aid ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
      base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < μ.size aid ∧
      (k.live = .alive →
        if (a.toInt - base.toInt).toNat < k.size
        then CellRel μ b k (a.toInt - base.toInt).toNat mb (m.byteAt b (a.toInt - base.toInt).toNat)
        else k.kind = .func) ∧
      (k.live = .dead → k.kind = .stack) ∧ k.live ≠ .freed
  bytesL : ∀ aid b base k (o : Nat), μ.ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.live = .alive → o < μ.size aid →
    ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
      (Z.ofInt (base.toInt + o)) = some (mb, some aid)
  alive : ∀ b k, b ≠ 0 → m.meta? b = some k → k.live = .alive → 0 < k.size → k.copy = false →
    ∃ aid base, μ.ι.blockOf aid = some (b, base)
  frames : ∃ fs g, framesV (Memory_stack_frame_stack (state_memory_stack s)) = fs ++ [g] ∧
    LLVM2Lean.IR.ListRel (FrameRel μ.ι μ.vo m) fs m.frames ∧ GlobalFrame μ.ι μ.vo g
  heap : HeapRel μ.ι (Memory_stack_heap (state_memory_stack s)) m

theorem VOnly.not_mapped {ι : PtrMap} {vo : N → Bool} {aid : N} {e}
    (he : ι.blockOf aid = some e) : ¬ VOnly ι vo aid := fun h => by rw [h.2] at he; cases he

/-- `bytesV` at a byte whose allocation is not Vellvm-only (e.g. mapped, `VOnly.not_mapped`):
the conclusion of `bytesV`. -/
theorem MemRel.bytesV' {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (h : MemRel μ s m)
    (a : Z) (mb : memory_byte) (aid : N)
    (hr : read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid))
    (hn : ¬ VOnly μ.ι μ.vo aid) :
    ∃ aid0 b base k, some aid = some aid0 ∧ μ.ι.blockOf aid0 = some (b, base) ∧ m.meta? b = some k ∧
      base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < μ.size aid0 ∧
      (k.live = .alive →
        if (a.toInt - base.toInt).toNat < k.size
        then CellRel μ b k (a.toInt - base.toInt).toNat mb (m.byteAt b (a.toInt - base.toInt).toNat)
        else k.kind = .func) ∧
      (k.live = .dead → k.kind = .stack) ∧ k.live ≠ .freed := by
  rcases h.bytesV a mb (some aid) hr with ⟨aid0, e, hv⟩ | h'
  · cases e; exact absurd hv hn
  · exact h'

/-- Every byte of Vellvm's memory has an allocation id. -/
theorem MemRel.bytesV_aid {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (h : MemRel μ s m)
    {a : Z} {mb : memory_byte} {aid' : Option N}
    (hr : read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, aid')) :
    ∃ aid, aid' = some aid := by
  rcases h.bytesV a mb aid' hr with ⟨aid, e, -⟩ | ⟨aid, -, -, -, e, -⟩ <;> exact ⟨aid, e⟩

/-- Fragment F6: the mapped blocks sit at Vellvm's addresses (modulo `2^64`). -/
def AddrAgree (ι : PtrMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.addr = BitVec.ofInt 64 base.toInt

/-- The `MemMap` of tables: sizes absent from `size` are 0, padding is the listed offsets. -/
def MemMap.ofList (l : List (N × LLVM2Lean.IR.BlockId × Z)) (size : List (N × Nat))
    (pad : List (LLVM2Lean.IR.BlockId × Nat)) : MemMap :=
  ⟨PtrMap.ofList l, fun aid => ((size.find? (·.1 == aid)).map Prod.snd).getD 0,
    fun b o => pad.contains (b, o), fun _ => false⟩

/-! ### The checker of `MemRel`

`memRel?` checks each field of `MemRel` over finite enumerations: the entries of the table `l`,
Vellvm's bytes (`IM.elements`) and heap roots, LLVM2Lean's blocks (`List.range m.blocks.size`), the
offsets below `μ.size`, and the paired frames. It also checks that `l` has one entry per allocation,
so that `PtrMap.ofList l` maps exactly the entries of `l`. -/

section Checker

open _root_.LLVM2Lean.IR (BlockMeta Mem BlockId)

/-- The byte condition of `bytesV` at fixed witnesses. -/
def ByteVAt (μ : MemMap) (m : Mem) (a : Z) (mb : memory_byte) (aid : N) (b : BlockId) (base : Z)
    (k : BlockMeta) : Prop :=
  base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < μ.size aid ∧
    (k.live = .alive →
      if (a.toInt - base.toInt).toNat < k.size
      then CellRel μ b k (a.toInt - base.toInt).toNat mb (m.byteAt b (a.toInt - base.toInt).toNat)
      else k.kind = .func) ∧
    (k.live = .dead → k.kind = .stack) ∧ k.live ≠ .freed

instance (μ m a mb aid b base k) : Decidable (ByteVAt μ m a mb aid b base k) := by
  unfold ByteVAt; infer_instance

/-- `bytesV` at one Vellvm byte. -/
def byteV? (μ : MemMap) (m : Mem) (a : Z) (mb : memory_byte) : Option N → Bool
  | some aid =>
    match μ.ι.blockOf aid with
    | some (b, base) =>
      match m.meta? b with
      | some k => decide (ByteVAt μ m a mb aid b base k)
      | none => false
    | none => false
  | none => false

/-- `bytesL` at one entry `(aid, b, base)` of the table. -/
def bytesL? (μ : MemMap) (s : VState) (m : Mem) (e : N × BlockId × Z) : Bool :=
  match m.meta? e.2.1 with
  | some k =>
    k.live != .alive || (List.range (μ.size e.1)).all fun o =>
      match read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
          (Z.ofInt (e.2.2.toInt + o)) with
      | some (_, some aid) => aid == e.1
      | _ => false
  | none => true

/-- The allocation an entry of the table maps to block `b`, if any. -/
def tabHas (l : List (N × BlockId × Z)) (b : BlockId) : Bool := l.any (·.2.1 == b)

/-- `alive` at block `b`. -/
def alive? (l : List (N × BlockId × Z)) (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k => b == 0 || k.live != .alive || k.size == 0 || k.copy || tabHas l b
  | none => true

/-- A pointer's allocation is mapped to a block satisfying `P`. -/
def ptrTo (ι : PtrMap) (P : BlockId → Z → Bool) (p : VPtr) : Bool :=
  match VPtr.aid? p with
  | some aid => match ι.blockOf aid with
    | some (b, base) => P b base
    | none => false
  | none => false

/-- `memSized` as a test. -/
def sized? (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k => 0 < k.size
  | none => false

/-- The checker of `FrameRel`. -/
def frameRel? (ι : PtrMap) (m : Mem) (f : List VPtr) (fr : LLVM2Lean.IR.Frame) : Bool :=
  f.all (ptrTo ι fun b _ => fr.blks.contains b) &&
    fr.blks.all fun b => !sized? m b || f.any (ptrTo ι fun b' _ => b' == b)

/-- Pairwise `frameRel?` of two lists of equal length. -/
def framesRel? (ι : PtrMap) (m : Mem) : List (List VPtr) → List LLVM2Lean.IR.Frame → Bool
  | [], [] => true
  | f :: fs, fr :: frs => frameRel? ι m f fr && framesRel? ι m fs frs
  | _, _ => false

/-- A heap block of `b` alive. -/
def heapAlive? (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k => (match k.kind with | .heap _ => true | _ => false) && k.live == .alive
  | none => false

/-- The checker of `HeapRel`, `toV` at block `b`. -/
def heapV? (l : List (N × BlockId × Z)) (h : @Heap ParamsV) (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k =>
    !((match k.kind with | .heap _ => true | _ => false) && k.live == .alive && 0 < k.size) ||
      l.any fun e => e.2.1 == b &&
        match Vellvm.Utils.IntMaps.lookup e.2.2 h with
        | some ps => ps.any fun p => VPtr.aid? p == some e.1
        | none => false
  | none => true

/-- The table `l` has one entry per allocation, is injective, avoids the null block and maps to
existing blocks. -/
def tabOk (l : List (N × BlockId × Z)) (m : Mem) : Bool :=
  l.all (fun e => l.all fun e' => (e.1 != e'.1 || e == e') && (e.2.1 != e'.2.1 || e.1 == e'.1)) &&
  l.all (fun e => e.2.1 != 0 && (m.meta? e.2.1).isSome)

/-- The checker of `PadOf` for a padding table. -/
def padOf? (pad : List (BlockId × Nat)) (gs : List (BlockId × LLVM2Lean.IR.Ty)) : Bool :=
  pad.all fun e => gs.any fun g => g.1 == e.1 && g.2.isPad e.2

/-- **The checker of `MemRel` and `PadOf`** for the tables `l`, `size`, `pad` (`MemMap.ofList`)
and the global blocks `gs` (`globalTys`). -/
def memRel? (l : List (N × BlockId × Z)) (size : List (N × Nat))
    (pad : List (BlockId × Nat)) (gs : List (BlockId × LLVM2Lean.IR.Ty)) (s : VState) (m : Mem) :
    Bool :=
  let μ := MemMap.ofList l size pad
  padOf? pad gs &&
  let ms := state_memory_stack s
  let fsV := framesV (Memory_stack_frame_stack ms)
  let h := Memory_stack_heap ms
  let nb := m.blocks.size
  tabOk l m &&
  -- bytesV, bytesL, alive
  (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory ms)).all
    (fun x => byteV? μ m x.1 x.2.1 x.2.2) &&
  l.all (bytesL? μ s m) &&
  (List.range nb).all (alive? l m) &&
  -- frames
  (fsV.length == m.frames.length + 1) && framesRel? μ.ι m fsV.dropLast m.frames &&
  (fsV.getLast?.getD []).all (ptrTo μ.ι fun _ _ => true) &&
  -- heap
  (Vellvm.Utils.IntMaps.IM.elements h).all (fun x => x.2.all
    (ptrTo μ.ι fun b base => base == x.1 && heapAlive? m b)) &&
  (List.range nb).all (heapV? l h m)

end Checker

/-! ### Soundness of `memRel?` -/

section Sound

open _root_.LLVM2Lean.IR (BlockMeta Mem BlockId)

theorem PtrMap.ofList_mem {l : List (N × BlockId × Z)} {aid : N} {b : BlockId} {base : Z} :
    (PtrMap.ofList l).blockOf aid = some (b, base) → (aid, b, base) ∈ l := by
  simp only [PtrMap.ofList, Option.map_eq_some_iff]
  rintro ⟨⟨aid', b', base'⟩, he, h⟩
  cases h
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  simp only [beq_iff_eq] at h1
  subst h1; exact h2

theorem PtrMap.ofList_of_mem {l : List (N × BlockId × Z)}
    (hu : ∀ e ∈ l, ∀ e' ∈ l, e.1 = e'.1 → e = e') {e : N × BlockId × Z} (he : e ∈ l) :
    (PtrMap.ofList l).blockOf e.1 = some e.2 := by
  simp only [PtrMap.ofList, Option.map_eq_some_iff]
  have : (l.find? (fun e' => e'.1 == e.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨e, he, by simp⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp this
  refine ⟨e', he', ?_⟩
  have h1 := List.find?_some he'
  simp only [beq_iff_eq] at h1
  rw [hu _ (List.mem_of_find?_eq_some he') _ he h1]

theorem IM_mem_elements {α : Type} {mem : Vellvm.Utils.IntMaps.IM.t α} {a : Z} {v : α} :
    Vellvm.Utils.IntMaps.IM.find a mem = some v →
      (a, v) ∈ Vellvm.Utils.IntMaps.IM.elements mem := by
  intro h
  exact (Std.TreeMap.mem_toList_iff_getElem?_eq_some
    (t := (mem : Std.TreeMap Vellvm.Utils.IntMaps.IM.key α Vellvm.Utils.IntMaps.IM.cmp))).mpr h

theorem ptrTo_sound {ι : PtrMap} {P : BlockId → Z → Bool} {p : VPtr} :
    ptrTo ι P p = true →
      ∃ aid b base, VPtr.aid? p = some aid ∧ ι.blockOf aid = some (b, base) ∧ P b base = true := by
  unfold ptrTo
  split
  · rename_i aid h
    split
    · rename_i b base hb; exact fun hP => ⟨aid, b, base, h, hb, hP⟩
    · simp
  · simp

theorem frameRel?_sound {ι : PtrMap} {vo : N → Bool} {m : Mem} {f : List VPtr}
    {fr : LLVM2Lean.IR.Frame} : frameRel? ι m f fr = true → FrameRel ι vo m f fr := by
  simp only [frameRel?, Bool.and_eq_true, List.all_eq_true]
  rintro ⟨h1, h2⟩
  refine ⟨fun p hp => ?_, fun b hb hs => ?_⟩
  · obtain ⟨aid, b, base, ha, hb, hP⟩ := ptrTo_sound (h1 p hp)
    exact .inr ⟨aid, b, base, ha, hb, by simpa using hP⟩
  · have := h2 b hb
    have hs' : sized? m b = true := by
      obtain ⟨k, hk, hpos⟩ := hs; simp [sized?, hk, hpos]
    simp only [hs', Bool.not_true, Bool.false_or, List.any_eq_true] at this
    obtain ⟨p, hp, hP⟩ := this
    obtain ⟨aid, b', base, ha, hb', hP⟩ := ptrTo_sound hP
    simp only [beq_iff_eq] at hP; subst hP
    exact ⟨p, hp, aid, base, ha, hb'⟩

theorem framesRel?_sound {ι : PtrMap} {vo : N → Bool} {m : Mem} :
    ∀ {fs : List (List VPtr)} {frs : List LLVM2Lean.IR.Frame},
      framesRel? ι m fs frs = true → LLVM2Lean.IR.ListRel (FrameRel ι vo m) fs frs
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    simp only [framesRel?, Bool.and_eq_true] at h
    exact .cons (frameRel?_sound h.1) (framesRel?_sound h.2)
  | [], _ :: _, h => by simp [framesRel?] at h
  | _ :: _, [], h => by simp [framesRel?] at h

theorem meta?_lt {m : Mem} {b : BlockId} {k : BlockMeta} (h : m.meta? b = some k) :
    b < m.blocks.size := by
  unfold Mem.meta? at h
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem padOf?_sound {pad : List (BlockId × Nat)} {gs : List (BlockId × LLVM2Lean.IR.Ty)}
    {l : List (N × BlockId × Z)} {size : List (N × Nat)} :
    padOf? pad gs = true → (MemMap.ofList l size pad).PadOf gs := by
  simp only [padOf?, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  intro h b o hp
  simp only [MemMap.ofList, List.contains_iff_mem] at hp
  obtain ⟨⟨b', t⟩, hg, hb, ht⟩ := h _ hp
  simp only at hb ht; subst hb
  exact ⟨t, hg, ht⟩

theorem memRel?_sound {l : List (N × BlockId × Z)} {size : List (N × Nat)}
    {pad : List (BlockId × Nat)} {gs : List (BlockId × LLVM2Lean.IR.Ty)} {s : VState} {m : Mem} :
    memRel? l size pad gs s m = true →
      MemRel (MemMap.ofList l size pad) s m ∧ (MemMap.ofList l size pad).PadOf gs := by
  intro hc
  have hpad : padOf? pad gs = true := by
    cases h : padOf? pad gs
    · simp [memRel?, h] at hc
    · rfl
  refine ⟨?_, padOf?_sound hpad⟩
  revert hc
  simp only [memRel?, hpad, Bool.true_and, tabOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hb0⟩, hV⟩, hL⟩, hA⟩, hlen⟩, hfr⟩, hg⟩, hH⟩, hHV⟩
  -- the table: one entry per allocation
  have huniq : ∀ e ∈ l, ∀ e' ∈ l, e.1 = e'.1 → e = e' := by
    intro e he e' he' h
    have := (hu e he e' he').1
    simpa [h] using this
  have hof : ∀ {aid b base}, (MemMap.ofList l size pad).ι.blockOf aid = some (b, base) →
      (aid, b, base) ∈ l := PtrMap.ofList_mem
  have hto : ∀ e ∈ l, (MemMap.ofList l size pad).ι.blockOf e.1 = some e.2 :=
    fun e he => PtrMap.ofList_of_mem huniq he
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inj: the null block
    intro aid b base h
    have := (hb0 _ (hof h)).1
    simpa using this
  · -- inj: distinct allocations, distinct blocks
    intro aid aid' b base base' h h'
    have := (hu _ (hof h) _ (hof h')).2
    simpa using this
  · -- mapped
    intro aid b base h
    exact Option.isSome_iff_exists.mp (hb0 _ (hof h)).2
  · -- bytesV
    intro a mb aid' h
    have := hV _ (IM_mem_elements h)
    simp only at this
    unfold byteV? at this
    split at this
    · rename_i aid
      split at this
      · rename_i b base hb
        split at this
        · rename_i k hk
          obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true this
          exact .inr ⟨aid, b, base, k, rfl, hb, hk, h1, h2, h3, h4, h5⟩
        · simp at this
      · simp at this
    · simp at this
  · -- bytesL
    intro aid b base k o hb hk hlive ho
    have := hL _ (hof hb)
    simp only [bytesL?, hk, hlive, bne_self_eq_false, Bool.false_or, List.all_eq_true,
      List.mem_range] at this
    have := this o ho
    split at this
    · rename_i mb aid'' hr
      simp only [beq_iff_eq] at this; subst this; exact ⟨mb, hr⟩
    · simp at this
  · -- alive
    intro b k hb hk hlive hpos hcopy
    have := hA b (List.mem_range.mpr (meta?_lt hk))
    simp only [alive?, hk, hlive, hcopy] at this
    have hb' : (b == 0) = false := by simpa using hb
    have hs' : (k.size == 0) = false := by simpa using Nat.pos_iff_ne_zero.mp hpos
    simp only [hb', hs', bne_self_eq_false, Bool.or_false, Bool.false_or, tabHas] at this
    obtain ⟨e, he, heb⟩ := List.any_eq_true.mp this
    simp only [beq_iff_eq] at heb
    exact ⟨e.1, e.2.2, by rw [← heb]; exact hto e he⟩
  · -- frames
    have hne : framesV (Memory_stack_frame_stack (state_memory_stack s)) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    refine ⟨_, _, (List.dropLast_concat_getLast hne).symm, framesRel?_sound hfr, ?_⟩
    intro p hp
    rw [List.getLast?_eq_some_getLast hne] at hg
    obtain ⟨aid, b, base, ha, hb, -⟩ := ptrTo_sound (hg p hp)
    exact .inr ⟨aid, b, base, ha, hb⟩
  · -- heap
    constructor
    · intro r ps hr p hp
      have := hH _ (IM_mem_elements hr) p hp
      obtain ⟨aid, b, base, ha, hb, hP⟩ := ptrTo_sound this
      simp only [Bool.and_eq_true, beq_iff_eq] at hP
      obtain ⟨rfl, hP⟩ := hP
      unfold heapAlive? at hP
      split at hP
      · rename_i k hk
        simp only [Bool.and_eq_true, beq_iff_eq] at hP
        obtain ⟨hkind, hlive⟩ := hP
        split at hkind
        · rename_i fam hfam; exact ⟨aid, b, k, fam, ha, hb, hk, hfam, hlive⟩
        · simp at hkind
      · simp at hP
    · intro b k fam hk hkind hlive hpos
      have := hHV b (List.mem_range.mpr (meta?_lt hk))
      simp only [heapV?, hk, hkind, hlive, hpos] at this
      simp only [beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true,
        Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨e, he, heb, hps⟩ := this
      split at hps
      · rename_i ps hlk
        obtain ⟨p, hp, hpa⟩ := List.any_eq_true.mp hps
        simp only [beq_iff_eq] at hpa
        exact ⟨e.1, e.2.2, ps, by rw [← heb]; exact hto e he, hlk, p, hp, hpa⟩
      · simp at hps

end Sound

end Memory

end Equiv.Bridge
