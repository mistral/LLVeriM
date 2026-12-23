/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ExtLib.Data.List
import Vellvm.Utils.IntMaps
import Vellvm.Utils.ListUtil
import Vellvm.Semantics.EOU
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.Interfaces.Memory
import Vellvm.Semantics.MemoryBytes
import Vellvm.Semantics.Operations.Conversion
import Vellvm.Semantics.IntrinsicsDefinitions

/-!
# The memory model of the interpreter (Rocq: `Vellvm.Semantics.Implementations.Memory`)

The operations on memory that any `MemoryModelPrimitives` supports (Rocq's `Section
MemoryModel`): the consecutive addresses of an access, reading and writing bytes and values,
allocations, the impure conversions (`inttoptr`, `ptrtoint`, …), the handler of the memory events
`handle_memoryM`, and the memory intrinsics (`memcpy`, `memmove`, `memset`, `malloc`, `free`)
with their handler `handle_intrinsicM`; then the memory model of the interpreter (Rocq's `Section
Implementation`): a map from addresses to bytes tagged with their allocation, a stack of frames
and a heap, with its `MemoryModelStateV` and `MemoryModelPrimitivesV`. Ported literally, in the
source order.

Notes on the port:
* Rocq's sections (`Context {Pa : Params} {MMP : @MemoryModelPrimitives Pa}`, then
  `Context {Pa : Params}`): `Pa` is a `variable`, and each definition that uses the memory
  primitives takes `[MMP : MemoryModelPrimitives Pa]` itself, so that the others do not (as in the
  extraction: `ptr_byte_offset pa`, `read_bytes pa mMP`).
* ExtLib's `ret`/`bind`/`fmap` are Lean's `pure`/`bind`/`<$>`; `x <- c ;; k`, `c ;; k` and
  `'(a, b) <- c ;; k` are `do` blocks. Rocq's `++` on strings is right associative: written with
  its parentheses. `N.length` is `ListUtil.N.length`, `fold_left f l a` is `List.foldl f a l`.
* Rocq's nested or-patterns (`DVALUE_Poison, (DTYPE_I _ | DTYPE_Iptr)`) are written as
  alternatives (`DVALUE_Poison, DTYPE_I _ | DVALUE_Poison, DTYPE_Iptr`); the variables of the
  destructuring patterns that would shadow a type name (`ptr`, `byte`, `block`) are named `ptr0`,
  `byte0`, `block0`, as the extraction names them.
* `unsigned`, `repr`, `equ`, `one` on `bit_int sz` are `VellvmIntegers`' (`VInt_Bounded sz`, as
  the extraction shows); `lookup`, `delete`, `add_with`, `add_all_index_acc` are `IntMaps`'; the
  `ret` of `add_with … ret cons` is the list monad's (ExtLib's `Monad_list`: `[p]`).
* The type synonyms (`byte`, `memory`, `Frame`, `block`, `Heap`) are `abbrev`s. Records keep
  Rocq's constructor names (`mkMemoryStack`, `mkState`). `Framestack`'s constructors are not
  exported: `Singleton` would clash with Lean's class `Singleton`; they are written
  `Framestack.Singleton`, `Framestack.Snoc` (or `.Singleton`, `.Snoc`).
* `MemoryModelStateV` and `MemoryModelPrimitivesV` are instances local to Rocq's section
  (Rocq: an `Instance` in a section): here `local instance`s, whose instance attribute ends with
  the section. Elsewhere (`Handlers/Memory`) Rocq declares `Existing Instance
  MemoryModelPrimitivesV`, here `attribute [local instance] MemoryModelPrimitivesV`. Within
  `Section Implementation`, `state`, `memory_stack`, `heap`, … are the fields of
  `MemoryModelStateV` (the type of `add_to_frame` is `memory_stack → ptr → memory_stack`), which
  unfold to `State`, `Memory_stack`, `Heap`, as in Rocq.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Implementations.Memory

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.DynamicValues Vellvm.Semantics.VellvmIntegers
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Operations.Conversion Vellvm.Semantics.IntrinsicsDefinitions
open Vellvm.Utils Vellvm.Utils.IntMaps
open Vellvm.Utils.ListUtil (map_monad map_monad_acc loop_monad zip_acc seq_map_acc N_to_nat_safe
  repeatN concat_acc map_acc)

/-! ## Rocq: `Section MemoryModel` -/

section MemoryModel

variable [Pa : Params]

def ptr_byte_offset (a : ptr) (ix : iptr) : EOU ptr :=
  let ptr := ptr_to_int a
  let prov := ptr_provenance a
  let byte_size := alloc_size_dtyp (DTYPE_Base (DTYPE_B 8))
  let addr := (ptr + (Z.of_N (byte_size) * (to_Z ix)))
  int_to_ptr addr prov

/-- We would like a better representation than a list. `map_monad_acc` rather than `map_monad`:
the list is as long as the access is wide, and the collecting `map_monad` recurses that deep. -/
def get_consecutive_ptrs (p : ptr) (size : N) : EOU (List ptr) := do
  let ixs ← intptr_seq 0 size
  map_monad_acc
    (ptr_byte_offset p)
    ixs

/-! ### Reading dvalues -/

/-- `map_monad_acc` rather than `map_monad`: under the free-monad interpretation the collecting
`map_monad` makes a bulk read quadratic in its size (see perf/memcpy-chunk.ll). -/
def read_bytes [MMP : MemoryModelPrimitives Pa] (p : ptr) (size : N) : memM (List memory_byte) := do
  let ptrs ← lift (get_consecutive_ptrs p size)
  -- Actually perform reads
  map_monad_acc read_byte ptrs

def read_dvalue [MMP : MemoryModelPrimitives Pa] (dt : dtyp) (p : ptr) : memM dvalue := do
  let bytes ← read_bytes p (store_size_dtyp dt)
  lift (memory_bytes_to_dvalue bytes dt)

/-! ### Writing dvalues -/

def write_bytes [MMP : MemoryModelPrimitives Pa] (p : ptr) (bytes : List memory_byte) :
    memM Unit := do
  let ptrs ← lift (get_consecutive_ptrs p (Vellvm.Utils.ListUtil.N.length bytes))
  let ptr_bytes := zip_acc ptrs bytes
  -- Actually perform writes
  loop_monad (fun ((ptr0, byte0) : ptr × memory_byte) => write_byte ptr0 byte0) ptr_bytes

/-- TODO: not sure about sub-byte-sized values and bits / poison / padding -/
def write_dvalue [MMP : MemoryModelPrimitives Pa] (p : ptr) (dt : dtyp) (v : dvalue) :
    memM Unit := do
  let bytes ← lift (dvalue_to_memory_bytes dt v none)
  write_bytes p bytes

/-- `seq_map_acc`/`N_to_nat_safe` rather than `N.recursion`: the latter's doubling composition
is non-tail (same disease as `Pos.to_nat` — see perf/global-init.ll), so filling a large fresh
allocation's poison bytes this way blew the native stack. -/
def generate_num_poison_bytes_h
    (start_ix : N) (num : N) : List memory_byte :=
  seq_map_acc (fun _ => poison_memory_byte) start_ix (N_to_nat_safe num)

def generate_num_poison_bytes (num : N) : List memory_byte :=
  generate_num_poison_bytes_h 0 num

def generate_poison_bytes (dt : dtyp) : List memory_byte :=
  generate_num_poison_bytes (store_size_dtyp dt)

/-! ### Allocating dtyps -/

def allocate_bytes [MMP : MemoryModelPrimitives Pa] (init_bytes : List memory_byte) (align : N) :
    memM ptr := do
  let pr ← fresh_prov ()
  allocate_bytes_with_pr init_bytes align pr

/-- `concat_acc` rather than `List.concat`: for a single (num_elements = 1) large allocation this
reduces to `poison_bytes ++ []` under the hood — `++`/`app` is non-tail, blowing the native stack
(see perf/global-init.ll). `concat_acc_eq` shows it is a faithful replacement. -/
def allocate_dtyp [MMP : MemoryModelPrimitives Pa] (dt : dtyp) (num_elements : N) (align : N) :
    memM ptr :=
  if dtyp_eqb dt (DTYPE_Base DTYPE_Void)
  then mub (string% "allocating void type")
  else let element_bytes := repeatN num_elements (generate_poison_bytes dt)
       let bytes := concat_acc element_bytes
       allocate_bytes bytes align

def assert_inttoptr_types_ok [MMP : MemoryModelPrimitives Pa] (t_from : dtyp_base)
    (t_to : dtyp_base) : memM Unit :=
  match t_from, t_to with
  | DTYPE_I _, DTYPE_Pointer => pure ()
  | DTYPE_Iptr, DTYPE_Pointer => pure ()
  | _, _ => mub (string% "inttoptr: illegal type cast")

def convert_impure_base [MMP : MemoryModelPrimitives Pa] (conv : impure_conversion)
    (t_from : dtyp_base) (dv : dvalue_base) (t_to : dtyp_base) : memM dvalue_base :=
  match conv with
  | Inttoptr => do
      assert_inttoptr_types_ok t_from t_to
      match dv with
      | DVALUE_Poison => lift (pure DVALUE_Poison)
      | _ => lift (DVALUE_Pointer <$> (int_to_ptr (dvalue_base_int_unsigned dv) wildcard_prov))
  | Ptrtoint | Ptrtoaddr =>
    -- In this memory model there is no difference because we don't (yet) "leak" any state by
    -- these casts
     match dv, t_to with
      | DVALUE_Pointer ptr0, DTYPE_I sz => lift (coerce_integer_to_int (some sz) (ptr_to_int ptr0))
      | DVALUE_Pointer ptr0, DTYPE_Iptr => lift (coerce_integer_to_int none (ptr_to_int ptr0))
      | DVALUE_Poison, DTYPE_I _ | DVALUE_Poison, DTYPE_Iptr => lift (pure DVALUE_Poison)
      | _, _ => mub (string% "Invalid PTOI conversion")
  | Addrspacecast => merr (string% "convert_impure: addrspacecast unimplemented")

/-- At a vector type `t_from`, `vector_elts` expands the scalar `DVALUE_Poison` to all-poison
lanes, and the result is built in canonical form at `t_to` (as in `convert_pure`). -/
def convert_impure [MMP : MemoryModelPrimitives Pa] (conv : impure_conversion) (t_from : dtyp)
    (dv : dvalue) (t_to : dtyp) : memM dvalue :=
  match t_from with
  | DTYPE_Array true sz _ =>
      match get_vector_conversion_type t_from t_to, vector_elts sz dv with
      | some (t_from', t_to'), some elts1 => do
            let elts1' ← lift (map_monad dvalue_to_dvalue_base elts1)
            let val ← map_monad (fun v => convert_impure_base conv t_from' v t_to') elts1'
            pure (canonicalize_agg t_to (List.map DVALUE_Base val))
      | none, _ =>
          merr (string% "convert_impure: type or vector size mismatch")
      | _, none => merr (string% "convert_impure: invalid input dvalue")
  | _ =>
      match dv with
      | (DVALUE_Base dv) =>
          match get_base_conversion_type t_from t_to with
          | some (t_from', t_to') =>
              DVALUE_Base <$> (convert_impure_base conv t_from' dv t_to')
          | none =>
              merr (string% "convert_impure: type mismatch")
      | _ => merr (string% "convert_impure: invalid input dvalue")

def handle_memoryM [MMP : MemoryModelPrimitives Pa] : MemoryE ~> memM :=
  fun m =>
    match m with
    | MemPush => mempush
    | MemPop => mempop
    | Alloca t n align =>
        -- LangRef (alloca): "If not specified, the target can choose to align the allocation
        -- on any convenient boundary compatible with the type."  Like LLVM (which uses the
        -- preferred type alignment), default to the type's preferred alignment.  An explicit
        -- alignment is a minimum ("at least that boundary") and is used as given. A larger
        -- alignment would also be allowed, but it would hide overestimated-alignment UB in
        -- later accesses.
        let align :=
          match align with
          | none => preferred_alignment (dtyp_alignment t)
          | some align => align
        do
        let ptr ← allocate_dtyp t n align
        pure (DVALUE_Base (DVALUE_Pointer ptr))
    | Load t a =>
        match a with
        | DVALUE_Base (DVALUE_Pointer a) =>
            read_dvalue t a
        | _ => mub (string% "Loading from something that isn't an address.")
    | Store t a v =>
        match a with
        | DVALUE_Base (DVALUE_Pointer a) =>
            write_dvalue a t v
        | _ => mub (string% "Writing something to somewhere that isn't an address.")
    | Conv ct t_from v t_to =>
        convert_impure ct t_from v t_to

/-! ### Memory-sensitive intrinsics -/

/-- Malloc -/
def malloc_bytes [MMP : MemoryModelPrimitives Pa] (init_bytes : List memory_byte) (align : N) :
    memM ptr := do
  let pr ← fresh_prov ()
  malloc_bytes_with_pr init_bytes align pr

/-- Handle memcpy. From LangRef: The ‘llvm.memcpy.*’ intrinsics copy a block of memory from the
source location to the destination location, which must either be equal or non-overlapping. -/
def memcpy [MMP : MemoryModelPrimitives Pa] (src dst : ptr) (size : N) (volatile : Bool) :
    memM Unit :=
  if (no_overlap dst size src size)
       || (Z.eqb (ptr_to_int src) (ptr_to_int dst))
  then do
    let src_bytes ← read_bytes src size
    -- TODO: Double check that this is correct... Should we check if all writes are allowed
    -- first?
    write_bytes dst src_bytes
  else
    mub (string% "memcpy with overlapping or non-equal src and dst memory locations.")

/-- LangRef: "The 'llvm.memmove.*' intrinsics copy a block of memory from the source location to
the destination location, which may overlap." All the source bytes are read before any is
written, so overlapping ranges are copied correctly. -/
def memmove [MMP : MemoryModelPrimitives Pa] (src dst : ptr) (size : N) (volatile : Bool) :
    memM Unit := do
  let src_bytes ← read_bytes src size
  write_bytes dst src_bytes

/-- memset spec -/
def memset [MMP : MemoryModelPrimitives Pa]
    (dst : ptr) (byte : memory_byte) (len : N) (volatile : Bool) : memM Unit :=
  write_bytes dst (repeatN len byte)

/-- The shared argument handling of memcpy and memmove: `overlap_ok` is true for memmove
(overlapping ranges allowed) and false for memcpy. -/
def handle_memtransfer [MMP : MemoryModelPrimitives Pa] (overlap_ok : Bool)
    (args : List dvalue_base) : memM Unit :=
  let name := if overlap_ok then string% "memmove" else string% "memcpy"
  match args with
  | [dst, src, len, DVALUE_I _ volatile] /- volatile ignored -/ => do
      let size ← match len with
             | DVALUE_I _ size => pure (Z.to_N (unsigned size))
             | DVALUE_Iptr size => pure (Z.to_N (to_Z size))
             -- LangRef: "If <len> is not a well-defined value, the behavior is undefined."
             | DVALUE_Poison => mub (name ++ string% " with poison length.")
             | _ => merr (string% "Unsupported arguments to " ++ (name ++ string% "."))
      match dst, src with
      | DVALUE_Pointer dst, DVALUE_Pointer src =>
          (if overlap_ok then memmove else memcpy)
            src dst size (equ volatile VellvmIntegers.one)
      | DVALUE_Poison, DVALUE_Pointer _ | DVALUE_Poison, DVALUE_Poison
      | DVALUE_Pointer _, DVALUE_Poison =>
          -- LangRef: "If <len> is 0, it is no-op ...  If <len> is not zero, both <dest> and
          -- <src> should be well-defined, otherwise the behavior is undefined."
          if N.eqb size 0 then pure ()
          else mub (name ++ string% " with a poison source or destination and nonzero length.")
      | _, _ => merr (string% "Unsupported arguments to " ++ (name ++ string% "."))
  | _ => merr (string% "Unsupported arguments to " ++ (name ++ string% "."))

def handle_memcpy [MMP : MemoryModelPrimitives Pa] (args : List dvalue_base) : memM Unit :=
  handle_memtransfer false args

def handle_memmove [MMP : MemoryModelPrimitives Pa] (args : List dvalue_base) : memM Unit :=
  handle_memtransfer true args

def handle_memset [MMP : MemoryModelPrimitives Pa] (args : List dvalue_base) : memM Unit :=
  match args with
  | [dst, val, len, DVALUE_I _ volatile] /- volatile ignored -/ => do
      -- The fill byte: an i8 value, or poison bytes for a poison value (which is not UB: it
      -- just stores poison).
      let byte ← match val with
             | DVALUE_I sz v =>
                 if Pos.eqb sz 8 then pure (BYTE_I (repr (unsigned v) : int8))
                 else merr (string% "Unsupported arguments to memset.")
             | DVALUE_Poison => pure poison_memory_byte
             | _ => merr (string% "Unsupported arguments to memset.")
      let size ← match len with
             | DVALUE_I _ len => pure (Z.to_N (unsigned len))
             -- LangRef: "If <len> is not a well-defined value, the behavior is undefined."
             | DVALUE_Poison => mub (string% "memset with poison length.")
             | _ => merr (string% "Unsupported arguments to memset.")
      match dst with
      | DVALUE_Pointer dst => memset dst byte size (equ volatile VellvmIntegers.one)
      -- LangRef: "If <len> is 0, it is no-op ...  If <len> is not zero, <dest> should be
      -- well-defined, otherwise the behavior is undefined."
      | DVALUE_Poison =>
          if N.eqb size 0 then pure ()
          else mub (string% "memset with a poison destination and nonzero length.")
      | _ => merr (string% "Unsupported arguments to memset.")
  | _ => merr (string% "Unsupported arguments to memset.")

def handle_malloc [MMP : MemoryModelPrimitives Pa] (args : List dvalue_base) (align : N) :
    memM ptr :=
  match args with
  | [DVALUE_I bitwidth sz] =>
      malloc_bytes (generate_num_poison_bytes (Z.to_N (unsigned sz))) align
  | [DVALUE_Iptr sz] =>
      malloc_bytes (generate_num_poison_bytes (Z.to_N (to_unsigned sz))) align
  | _ => merr (string% "Malloc: invalid arguments.")

def handle_free [MMP : MemoryModelPrimitives Pa] (args : List dvalue_base) : memM Unit :=
  match args with
  | [DVALUE_Pointer ptr0] =>
      -- C11 7.22.3.3: "If ptr is a null pointer, no action occurs." Compare addresses only:
      -- provenance does not matter, so e.g. `inttoptr 0` (which has wildcard provenance) is
      -- also null.
      if Z.eqb (ptr_to_int ptr0) (ptr_to_int null) then pure () else free ptr0
  | [DVALUE_Poison] =>
      -- Poison could be any address, including one that is neither null nor the start of a
      -- live heap block.
      mub (string% "Free of a poison pointer.")
  | _ => merr (string% "Free: invalid arguments.")

def NONE : dvalue := DVALUE_Base DVALUE_None

def handle_intrinsicM [MMP : MemoryModelPrimitives Pa] : IntrinsicE ~> memM :=
  fun e =>
    match e with
    | Intrinsic t name args _ => do
        let args' ← lift (map_monad dvalue_to_dvalue_base (List.map Prod.snd args))
        match lookup_intrinsic name with
        | some Intr_memcpy => do handle_memcpy args'; pure (.inr NONE)
        | some Intr_memmove => do handle_memmove args'; pure (.inr NONE)
        | some Intr_memset => do handle_memset args'; pure (.inr NONE)
        | some Intr_malloc => do
            -- NOTE: We are defaulting to 64 for now, it should be implemented as the best
            -- alignment given the size.
            let ptr ← handle_malloc args' 8
            pure (.inr (DVALUE_Base (DVALUE_Pointer ptr)))
        | some Intr_free => do handle_free args'; pure (.inr NONE)
        | _ => merr (string% "Unknown intrinsic: " ++ name)

end MemoryModel

/-! ## Rocq: `Section Implementation` -/

section Implementation

variable [Pa : Params]

abbrev byte : Type := memory_byte × allocationId
abbrev memory : Type := IntMap byte

/-! ### Frame and Stack frames

A frame contains the list of block ids that need to be freed when popped, i.e. when the function
returns. A `frame_stack` is a list of such frames. -/

abbrev Frame : Type := List ptr

inductive Framestack : Type where
  | Singleton (f : Frame)
  | Snoc (s : Framestack) (f : Frame)

/-! ### Heaps -/

abbrev block : Type := List ptr
abbrev Heap : Type := IntMap block

/-! ### Memory stack

The full notion of state manipulated by the monad is a pair of a `memory` and a `mem_stack`. -/

structure Memory_stack : Type where
  mkMemoryStack ::
  Memory_stack_memory : memory
  Memory_stack_frame_stack : Framestack
  Memory_stack_heap : Heap

export Memory_stack (mkMemoryStack Memory_stack_memory Memory_stack_frame_stack
  Memory_stack_heap)

def memory_empty : memory := IntMaps.empty
def frame_empty : Framestack := Framestack.Singleton []
def heap_empty : Heap := IntMaps.empty
def empty_memory_stack : Memory_stack :=
  mkMemoryStack memory_empty frame_empty heap_empty

/-! ### MemState

A memory stack enriched with a provenance -/

structure State : Type where
  mkState ::
  state_memory_stack : Memory_stack
  /-- Used to keep track of allocation ids in use -/
  state_provenance : provenance

export State (mkState state_memory_stack state_provenance)

local instance MemoryModelStateV : MemoryModelState Pa where
  state := State
  memory_stack := Memory_stack
  frame := Frame
  framestack := Framestack
  heap := Heap
  state_get_memory := state_memory_stack
  state_get_provenance := state_provenance
  memory_stack_framestack := Memory_stack_frame_stack
  memory_stack_heap  := Memory_stack_heap
  state_put_memory s m := match s with | (mkState m' p) => mkState m p
  initial_state := mkState empty_memory_stack initial_provenance
  initial_frame := ([] : Frame)
  initial_heap := heap_empty

/-! ### Operations on memory -/

def read_byte_raw_mem (mem : memory) (phys_ptr : Z) : Option byte :=
  IM.find phys_ptr mem
def set_byte_raw_mem  (mem : memory) (phys_ptr : Z) (byte : byte) : memory :=
  IM.add phys_ptr byte mem

/-- Add block to memory with a given allocation id. `map_acc` rather than `map`: the latter's
`f a :: map f t` is non-tail, recursing as deep as `bytes` — a problem for large allocations
(see perf/global-init.ll). -/
def memory_bytes_to_bytes
    (aid : allocationId) (bytes : List memory_byte) : List byte :=
  map_acc (fun b => (b, aid)) bytes

/-- Register a concrete address in a frame -/
def add_to_frame (m : memory_stack) (k : ptr) : memory_stack :=
  match m with
  | (mkMemoryStack m s h) =>
    match s with
    | .Singleton f => mkMemoryStack m (.Singleton (k :: f)) h
    | .Snoc s f => mkMemoryStack m (.Snoc s (k :: f)) h

/-- Register a list of concrete addresses in a frame -/
def add_all_to_frame (ks : List ptr) (m : memory_stack) : memory_stack :=
  List.foldl (fun ms k => add_to_frame ms k) m ks

/-- Register a ptr with the heap -/
def add_to_heap (m : memory_stack) (root : ptr) (p : ptr) : memory_stack :=
  match m with
  | (mkMemoryStack m s h) =>
    let h' := add_with (ptr_to_int root) p pure List.cons h
    mkMemoryStack m s h'

/-- Register a list of concrete addresses in the heap -/
def add_all_to_heap' (m : memory_stack) (root : ptr) (ks : List ptr) : memory_stack :=
  List.foldl (fun ms k => add_to_heap ms root k) m ks

def add_all_to_heap (ks : List ptr) (m : memory_stack) : memory_stack :=
  match ks with
  | [] => m
  | (root :: _) =>
      add_all_to_heap' m root ks

def get_frame_stack : memM Framestack := do
  let s ← get
  pure (Memory_stack_frame_stack (state_get_memory s))
def get_frame : memM Frame := do
  let fs ← get_frame_stack
  match fs with
  | .Singleton f | .Snoc _ f => pure f
def get_mem : memM memory := do
  let s ← get
  pure (Memory_stack_memory (state_get_memory s))
def get_framestack : memM Framestack := do
  let s ← get
  pure (Memory_stack_frame_stack (state_get_memory s))
def get_provenance : memM provenance := do
  let s ← get
  pure (state_get_provenance s)
def get_heap : memM heap := do
  let s ← get
  pure (Memory_stack_heap (state_get_memory s))
def app_provenance (f : provenance → provenance) : memM Unit := do
  let s ← get
  put { state_memory_stack := state_memory_stack s,
        state_provenance := f (state_provenance s) : State }
def app_state (f : state → state) : memM Unit := do
  let s ← get
  put (f s)
def app_mem_stack (f : Memory_stack → Memory_stack) : memM Unit := do
  let s ← get
  put { state_memory_stack := f (state_memory_stack s),
        state_provenance := state_provenance s : State }
def upd_provenance (p : provenance) : memM Unit := app_provenance (fun _ => p)
def upd_mem_stack (m : Memory_stack) : memM Unit := app_mem_stack (fun _ => m)
def app_mem (f : memory → memory) : memM Unit := do
  let s ← get
  put { state_memory_stack :=
          { Memory_stack_memory      := f (Memory_stack_memory (state_memory_stack s)),
            Memory_stack_frame_stack := Memory_stack_frame_stack (state_memory_stack s),
            Memory_stack_heap        := Memory_stack_heap (state_memory_stack s) },
        state_provenance := state_provenance s : State }
def upd_mem (m : memory) : memM Unit := app_mem (fun _ => m)
def app_heap (f : heap → heap) : memM Unit := do
  let s ← get
  put { state_memory_stack :=
          { Memory_stack_memory      := Memory_stack_memory (state_memory_stack s),
            Memory_stack_frame_stack := Memory_stack_frame_stack (state_memory_stack s),
            Memory_stack_heap        := f (Memory_stack_heap (state_memory_stack s)) },
        state_provenance := state_provenance s : State }
def upd_heap (h : heap) : memM Unit := app_heap (fun _ => h)
def app_frame_stack (f : Framestack → Framestack) : memM Unit := do
  let s ← get
  put { state_memory_stack :=
          { Memory_stack_memory      := Memory_stack_memory (state_memory_stack s),
            Memory_stack_frame_stack := f (Memory_stack_frame_stack (state_memory_stack s)),
            Memory_stack_heap        := Memory_stack_heap (state_memory_stack s) },
        state_provenance := state_provenance s : State }
def upd_frame_stack (fs : Framestack) : memM Unit := app_frame_stack (fun _ => fs)
def app_frame_stack_eob : (Framestack → EOU Framestack) → memM Unit :=
  fun f => do
    let fs ← get_framestack
    let f' ← lift (f fs)
    upd_frame_stack f'

def push_frame_stack (f : Frame) (fs : Framestack) : Framestack :=
  .Snoc fs f
def pop_frame_stack (fs : Framestack) : EOU Framestack :=
  match fs with
  | .Singleton f => raise_error (string% "Last frame, cannot pop.")
  | .Snoc s f => pure s

def read_byte_raw (msg : string) (phys_ptr : Z) : memM byte := do
  let s ← get
  match read_byte_raw_mem (Memory_stack_memory (state_get_memory s)) phys_ptr with
  | some b => pure b
  | none => Mub msg

def set_byte_raw (phys_addr : Z) (byte : byte) : memM Unit := do
  let m ← get_mem
  upd_mem (set_byte_raw_mem m phys_addr byte)

/-- Add block to memory with a given allocation id. `add_all_index_acc` rather than
`add_all_index`: the latter's recursive call is not in tail position, so bulk-inserting a large
allocation's bytes blew the native stack (see perf/global-init.ll).
`IntMaps.add_all_index_acc_eq` shows it is a faithful replacement. -/
def add_block (aid : allocationId) (p : ptr)
    (ptrs : List ptr) (init_bytes : List memory_byte) : memM Unit :=
  let mem_bytes := memory_bytes_to_bytes aid init_bytes
  do
  let m ← get_mem
  upd_mem (add_all_index_acc mem_bytes (ptr_to_int p) m)

/-- Add pointers to the stack frame -/
def add_ptrs_to_frame (ptrs : List ptr) : memM Unit :=
  app_mem_stack (add_all_to_frame ptrs)

def add_ptrs_to_heap (ptrs : List ptr) : memM Unit :=
  app_mem_stack (add_all_to_heap ptrs)

/-- Add a block of bytes to memory, and register it in the current stack frame. -/
def add_block_to_stack (aid : allocationId) (p : ptr)
    (ptrs : List ptr) (init_bytes : List memory_byte) : memM Unit := do
  add_block aid p ptrs init_bytes
  add_ptrs_to_frame ptrs

/-- Add a block of bytes to memory, and register it in the heap. Should we make sure ptr (the
root) is added even if ptrs is empty? -/
def add_block_to_heap (aid : allocationId) (p : ptr)
    (ptrs : List ptr) (init_bytes : List memory_byte) : memM Unit := do
  add_block aid p ptrs init_bytes
  add_ptrs_to_heap ptrs

def Read_byte (p : ptr) : memM memory_byte :=
  let addr := ptr_to_int p
  let pr := ptr_provenance p
  do
  let (byte0, aid) ← read_byte_raw (string% "Reading from unallocated memory.") addr
  if access_allowed pr aid
  then pure byte0
  else mub (string% "Read from memory with invalid provenance")

/-- Writes -/
def Write_byte (p : ptr) (byte : memory_byte) : memM Unit :=
  let addr := ptr_to_int p
  let pr := ptr_provenance p
  do
  let (_, aid) ← read_byte_raw (string% "Writing to unallocated memory") addr
  if access_allowed pr aid
  then set_byte_raw addr (byte, aid)
  else mub (string% "Trying to write to memory with invalid provenance")

def get_free_block (size : N) (align : N) (pr : provenance) : memM (ptr × List ptr) :=
  let aid := provenance_to_allocation_id pr
  do
  let addr ← next_key size align
  let ptr ← lift (int_to_ptr addr (allocation_id_to_prov aid))
  let ptrs ← lift (get_consecutive_ptrs ptr size)
  pure (ptr, ptrs)

def Allocate_bytes_with_pr (init_bytes : List memory_byte) (align : N) (pr : provenance) :
    memM ptr :=
  let size := Vellvm.Utils.ListUtil.N.length init_bytes
  let aid := provenance_to_allocation_id pr
  do
  let (ptr0, ptrs) ← get_free_block size align pr
  add_block_to_stack aid ptr0 ptrs init_bytes
  pure ptr0

/-- Heap allocation -/
def Malloc_bytes_with_pr (init_bytes : List memory_byte) (align : N) (pr : provenance) :
    memM ptr :=
  let size := Vellvm.Utils.ListUtil.N.length init_bytes
  let aid := provenance_to_allocation_id pr
  do
  let (ptr0, ptrs) ← get_free_block size align pr
  add_block_to_heap aid ptr0 ptrs init_bytes
  pure ptr0

def Mempush : memM Unit :=
  app_frame_stack (push_frame_stack initial_frame)

def free_byte (b : Z) (m : memory) : memory :=
  delete b m

def free_frame_memory (f : Frame) (m : memory) : memory :=
  List.foldl (fun m key => free_byte (ptr_to_int key) m) m f

/-- Stack free -/
def Mempop : memM Unit := do
  let f ← get_frame
  app_frame_stack_eob pop_frame_stack
  app_mem (free_frame_memory f)

def free_block_memory (b : block) (m : memory) : memory :=
  List.foldl (fun m key => free_byte (ptr_to_int key) m) m b

def Free (p : ptr) : memM Unit :=
  let raw_addr := ptr_to_int p
  do
  let h ← get_heap
  match lookup raw_addr h with
  | none => mub (string% "Attempt to free non-heap allocated address.")
  | some block0 =>
      let h' := delete raw_addr h
      do
      app_mem (free_block_memory block0)
      upd_heap h'

local instance MemoryModelPrimitivesV : MemoryModelPrimitives Pa where
  mm_state := MemoryModelStateV
  read_byte := Read_byte
  write_byte := Write_byte
  allocate_bytes_with_pr := Allocate_bytes_with_pr
  malloc_bytes_with_pr := Malloc_bytes_with_pr
  mempush := Mempush
  mempop := Mempop
  free := Free

end Implementation

end Vellvm.Semantics.Implementations.Memory
