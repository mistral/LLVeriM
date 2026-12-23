/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.DynamicValues

/-!
# Values as bytes of memory (Rocq: `Vellvm.Semantics.MemoryBytes`)

Extraction and concatenation of bits and bytes of integers, the bytes of memory (`memory_byte`,
a `dvalue_bv 8`), the serializer `dvalue_to_memory_bytes` (the layout of a value of a type,
padding included) and the deserializer `memory_bytes_to_dvalue`, which returns values in
canonical form. Ported literally, in the source order.

Notes on the port:
* `Section MemoryByte` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`.
  `memory_byte` is an `abbrev`, so that Lean sees through it as Rocq does.
* The `VInt` operations (`unsigned`, `repr`, `add`, …) are VellvmIntegers' (at
  `Integers.bit_int sz`, the instance `VInt_Bounded sz`); `take` and `drop` with an `N` count are
  ListUtil's. `EOUP` computations use `EOUP_Monad`; Rocq's `ret Pois` at type `EOUP Z` is
  `EOU`'s `ret` of `Pois` (the extraction: `ret coq_EOU_monad None`), written
  `(pure Pois : EOU (Option _))`.
* Rocq's `if pad then a else b` on an `option` is a `match` on it.
* The local recursive functions of the two `Fixpoint`s (`accumulate_struct_bytes`,
  `dvalue_extract_array_bytes` in `acc_dvalue_to_memory_bytes_h`; `list_memory_bytes_to_dvalue`,
  `array_elts_to_dvalue` in `memory_bytes_to_dvalue`) are `where` functions of the same
  well-founded recursion, with Rocq's names; the variables they capture in Rocq (`tail_align`)
  are passed explicitly. Rocq's `dvalue_extract_array_bytes vector dt` and
  `array_elts_to_dvalue np stride t` compute a value (`elt_pad`, `ssz`) once before their inner
  `fix loop`/`fix go`; here they do the same and call the loop (`…_loop`, `…_go`), which takes it
  as an argument.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.MemoryBytes

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.ShowAST
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof
open Vellvm.Utils Vellvm.Utils.StringUtil
open Vellvm.Utils.ListUtil (map_monad take drop)

/-! TODO: Make these take endianess into account. -/

def extract_bit_vint {I : Type} [VInt I] (i : I) (idx : N) : Z :=
  unsigned (modu (shru i (repr (Z.of_N idx))) (repr 2))

def concat_bits_vint {I : Type} [VInt I] (bits : List I) : I :=
  match bits with
  | [] => repr 0
  | (bit :: bits) =>
      add bit (shl (concat_bits_vint bits) (repr 1))

def extract_byte_vint {I : Type} [VInt I] (i : I) (idx : N) : Z :=
  unsigned (modu (shru i (repr ((Z.of_N idx) * 8))) (repr 256))

def concat_bytes_vint {I : Type} [VInt I] (bytes : List I) : I :=
  match bytes with
  | [] => repr 0
  | (byte :: bytes) =>
      add byte (shl (concat_bytes_vint bytes) (repr 8))

/-- TODO: Endianess -/
def extract_bit_Z (x : Z) (idx : N) : Z :=
  (Z.shiftr x (Z.of_N idx)) % 2

/-- TODO: Endianess -/
def concat_bits_Z_vint {I : Type} [VInt I] (bits : List Z) : I :=
  concat_bits_vint (List.map repr bits)

/-- TODO: does this work correctly with negative x? -/
def extract_byte_Z (x : Z) (idx : N) : Z :=
  (Z.shiftr x ((Z.of_N idx) * 8)) % 256

/-- TODO: Endianess -/
def concat_bytes_Z_vint {I : Type} [VInt I] (bytes : List Z) : I :=
  concat_bytes_vint (List.map repr bytes)

def concat_bits_Z (bits : List Z) : Z :=
  match bits with
  | [] => 0
  | (bit :: bits) =>
      bit + (Z.shiftl (concat_bits_Z bits) 1)

/-- TODO: Endianess -/
def concat_bytes_Z (bytes : List Z) : Z :=
  match bytes with
  | [] => 0
  | (byte :: bytes) =>
      byte + (Z.shiftl (concat_bytes_Z bytes) 8)

section MemoryByte

variable [Pa : Params]

/-- Memory bytes are dvalue_bv values of 8 memory_bits: `BYTE_Pointer p i` is the i'th byte of
pointer p, `BYTE_I x` an 8-bit integral value, `BYTE_Mixed 8 bits` a combination of bits,
pointers, poison (unlike in the LLVM Side, all of them may be poison). -/
abbrev memory_byte : Type := dvalue_bv 8

/-- A byte of poison in the memory model -/
def poison_memory_byte : memory_byte :=
  BYTE_Mixed (List.replicate 8 Bit_psn)

/-- Accumulates num_bytes copies of mb. -/
def accumulate_memory_bytes (mb : memory_byte) (num_bytes : N) :
    List memory_byte → List memory_byte :=
  ListUtil.N.rev_loop_acc (fun _ => mb) num_bytes 0

def accumulate_poison_bytes (num_bytes : N) : List memory_byte → List memory_byte :=
  accumulate_memory_bytes poison_memory_byte num_bytes

/-- Emit exactly `n` poison padding bytes. Distinct from `accumulate_padding`, which aligns an
absolute offset. -/
def accumulate_padding_bytes (offset : N) (n : N) (acc : List memory_byte) :
    N × (List memory_byte) :=
  ((offset + n), accumulate_poison_bytes n acc)

/-- Align an absolute offset: emit `pad_amount` poison bytes so that the offset becomes
`pad_to align offset`. `None` means "no alignment requested" and is the identity. -/
def accumulate_padding (offset : N) (opt_align : Option N) (acc : List memory_byte) :
    N × (List memory_byte) :=
  match opt_align with
  | none => (offset, acc)
  | some align =>
      let n := pad_amount align offset
      ((offset + n), accumulate_poison_bytes n acc)

/-- Returns a memory byte at index 0 <= idx < (max 1 (bit_sz / 8)). If bit_sz is not divisible
by 8, returns a BYTE_Mixed value with poison as the pad bits. -/
def memory_byte_of_dvalue_bv {bit_sz : positive} (bv : dvalue_bv bit_sz) (idx : N) :
    memory_byte :=
  match bv with
  | BYTE_Pointer p idx' =>
      -- TODO: Case when pointer bit_sz is not a mulutiple of 8 ?
      BYTE_Pointer p (((Npos bit_sz) * idx' / 8) + idx)
  | BYTE_I x =>
      -- LangRef ('store'): a value whose width is not a whole number of bytes "will be zero
      -- extended to the next larger multiple of the byte size".
      BYTE_I (repr (extract_byte_vint x idx))
  | BYTE_Mixed bits =>
      -- byte `idx` is bits `8*idx .. 8*idx+7`
      let mbits := take 8 (drop (8 * idx) bits)
      let pad := if !(N.eqb (N.of_nat (List.length mbits)) 8) then
                   List.replicate (8 - (List.length mbits)) Bit_psn else
                   []
      BYTE_Mixed (mbits ++ pad)

/-- Accumulates the memory_byte representation of `dv` at the store size of the dynamic type
`dt`. Returns the new offset and list of memory_bytes. -/
def acc_memory_bytes_of_dvalue_base (dt : dtyp_base)
    (dv : dvalue_base) (offset : N) (acc : List memory_byte) :
    N × (List memory_byte) :=
  let byte_size := store_size_dtyp (DTYPE_Base dt)
  let byte_gen : N → memory_byte :=
    match dv with
    | DVALUE_I sz x => memory_byte_of_dvalue_bv (BYTE_I x)
    | DVALUE_Iptr x => fun idx => BYTE_I (repr (extract_byte_Z (to_Z x) idx))
    | DVALUE_Pointer ptr => BYTE_Pointer ptr
    | DVALUE_Float f => fun idx =>
        BYTE_I (repr (extract_byte_Z (unsigned (Floats.Float32.to_bits f)) idx))
    | DVALUE_Double d => fun idx =>
        BYTE_I (repr (extract_byte_Z (unsigned (Floats.Float.to_bits d)) idx))
    | DVALUE_Poison => fun idx => poison_memory_byte
    | DVALUE_None => fun idx => poison_memory_byte
                      -- was: raise_error "dvalue_extract_byte on DVALUE_None"
    | DVALUE_B sz bits => memory_byte_of_dvalue_bv bits
  (byte_size + offset, ListUtil.N.rev_loop_acc byte_gen byte_size 0 acc)

/-! ## Packed vectors

LangRef (vector type, "Memory Layout"): a vector `<N x iM>` is laid out as the bitcast to an
integer of `N * M` bits. For non-byte-sized `iM` / `bM` elements the vectors are serialized bit by
bit. -/

/-- `Some (t, M)` when `dt` is a vector of non-byte-sized `iM` / `bM` -/
def packed_vector_type (dt : dtyp) : Option (dtyp_base × positive) :=
  match dt with
  | DTYPE_Array true _ (DTYPE_Base t) =>
      match t with
      | DTYPE_I m | DTYPE_B m =>
          if N.eqb (Npos m % 8) 0 then none else some (t, m)
      | _ => none
  | _ => none

/-- The `n` memory bits `f start`, ..., `f (start + n - 1)`, in order. -/
def memory_bits_from (f : N → memory_bit) (n start : N) : List memory_bit :=
  List.reverseAux (ListUtil.N.rev_loop_acc f n start []) []

/-- The bits of a `dvalue_bv`, least significant first. -/
def dvalue_bv_to_memory_bits {sz : positive} (bv : dvalue_bv sz) : List memory_bit :=
  match bv with
  | BYTE_I x => memory_bits_from (fun i => Bit_bit (repr (extract_bit_vint x i))) (Npos sz) 0
  | BYTE_Pointer p idx => memory_bits_from (fun i => Bit_ptr p i) (Npos sz) (Npos sz * idx)
  | BYTE_Mixed bits => bits

/-- The `m` bits of one element of a packed vector. -/
def packed_elt_bits (m : positive) (dv : dvalue) : EOU (List memory_bit) :=
  match dv with
  | DVALUE_Base (DVALUE_I _ x) =>
      pure (memory_bits_from (fun i => Bit_bit (repr (extract_bit_vint x i))) (Npos m) 0)
  | DVALUE_Base (DVALUE_B _ bv) => pure (dvalue_bv_to_memory_bits bv)
  | DVALUE_Base DVALUE_Poison => pure (List.replicate (Pos.to_nat m) Bit_psn)
  | _ => raise_error (string% "packed vector: element is not an integer or byte value: " ++
      Show.show (self := showDValue) dv)

/-- Eight bits as a memory byte, in the canonical form the readers expect: `BYTE_I` when every
bit is an integer bit, `BYTE_Mixed` otherwise. -/
def memory_byte_of_bits (bits : List memory_bit) : memory_byte :=
  if List.all bits is_int_bit
  then BYTE_I (repr (int_bits_to_Z bits))
  else BYTE_Mixed bits

/-- Push `n` bytes of `bits`, eight bits each, onto `acc` (which is in reverse order). -/
def acc_bits_to_memory_bytes (n : Nat) (bits : List memory_bit) (acc : List memory_byte) :
    List memory_byte :=
  match n with
  | 0 => acc
  | n' + 1 => acc_bits_to_memory_bytes n' (drop 8 bits) (memory_byte_of_bits (take 8 bits) :: acc)

/-- `nbytes` bytes holding `bits`, zero-padded at the top. -/
def acc_packed_bits_to_memory_bytes (nbytes : N) (bits : List memory_bit)
    (acc : List memory_byte) : List memory_byte :=
  let pad := List.replicate (N.to_nat (8 * nbytes) - List.length bits) (Bit_bit (repr 0))
  acc_bits_to_memory_bytes (N.to_nat nbytes) (bits ++ pad) acc

/-- Invariants: `acc`, the accumulated list of memory_bytes so far, is in _reverse_ order;
`offset` is the offset in bytes of the next byte to be accumulated; `tail_align` gives an
(option) target that determines the amount of padding added to the end of the dvalue. -/
def acc_dvalue_to_memory_bytes_h
    (dt : dtyp)
    (dv : dvalue) (offset : N)
    (tail_align : Option N) (acc : List memory_byte) :
    EOU (N × (List memory_byte)) :=
  match dt with
  | DTYPE_Base dtb =>
      match dv with
      | DVALUE_Base dv =>
          let (offset', bs) := acc_memory_bytes_of_dvalue_base dtb dv offset acc
          pure (accumulate_padding offset' tail_align bs)
      | _ => raise_error (string% "acc_dvalue_to_memory_bytes_h: type-mismatch non-base value")
  | DTYPE_Struct packed dts =>
      match dv with
        -- TODO: could check that the type and dvalue packed flag agree
      | DVALUE_Struct _ fields =>
          -- A *packed* struct gets no inter-field padding; an unpacked one lays its fields out
          -- at their preferred alignments.
          let pad := if packed then none else some (max_preferred_dtyp_alignment dts)
          accumulate_struct_bytes tail_align pad fields dts offset acc
      | DVALUE_Base DVALUE_Poison =>
          -- Poison inhabits every non-empty type, so a poison at aggregate type serializes to
          -- the type's worth of poison bytes.
          let (offset', bs) := accumulate_padding_bytes offset (store_size_dtyp dt) acc
          pure (accumulate_padding offset' tail_align bs)
      | _ => raise_error (string% "acc_dvalue_to_memory_bytes_h: type-mismatch non-struct value")
  | DTYPE_Array _vector sz elt_t =>
      match dv with
      | DVALUE_Array v elts =>
          match packed_vector_type dt with
          | some (_, m) => do
              -- a vector of non-byte-sized elements: pack the bits
              let bits ← map_monad (packed_elt_bits m) elts
              let nbytes := store_size_dtyp dt
              let bs := acc_packed_bits_to_memory_bytes nbytes (List.flatten bits) acc
              pure (accumulate_padding (offset + nbytes) tail_align bs)
          | none =>
              dvalue_extract_array_bytes tail_align _vector elt_t elts offset acc
      | DVALUE_Base DVALUE_Poison =>
          -- Poison inhabits every non-empty type, so a poison at aggregate type serializes to
          -- the type's worth of poison bytes.
          let (offset', bs) := accumulate_padding_bytes offset (store_size_dtyp dt) acc
          pure (accumulate_padding offset' tail_align bs)
      | _ => raise_error (string% "acc_dvalue_to_memory_bytes_h: type-mismatch non-array value: " ++
          (Show.show (self := showDValue) dv))
termination_by sizeOf dv
where
  /-- Rocq: the local `accumulate_struct_bytes pad` (its `fix loop`). `pad` is `Some a` for an
  unpacked struct (a = its own alignment) and `None` for a packed one. Each field is laid out as
  LLVM's `StructLayout` does: align the offset (unpacked only), emit the field, then pad it out
  to its *alloc* size. The `[], []` case emits the struct's own tail padding. -/
  accumulate_struct_bytes (tail_align : Option N) (pad : Option N) (fields : List dvalue)
      (types : List dtyp) (offset : N) (acc : List memory_byte) : EOU (N × List memory_byte) :=
    match fields, types with
    | [], [] =>
        let (offset, acc) := accumulate_padding offset pad acc
        pure (accumulate_padding offset tail_align acc)
    | f :: fs, dt :: dts =>
        let a := preferred_alignment (dtyp_alignment dt)
        -- `alloc_size_dtyp` recomputes `store_size_dtyp` internally, so bind both once per field
        let ssz := store_size_dtyp dt
        let asz := alloc_size_dtyp dt
        let (offset, acc) :=
          accumulate_padding offset (match pad with | some _ => some a | none => none) acc
        -- The field is laid out relative to *its own* start, so the recursive call begins at 0
        -- and the parent adds the field's extent.
        do
        let (coff, bs) ← acc_dvalue_to_memory_bytes_h dt f 0 none acc
        let (offset'', bs') :=
          accumulate_padding_bytes (offset + coff) (asz - ssz) bs
        accumulate_struct_bytes tail_align pad fs dts offset'' bs'
    | _, _ => raise_error (string% "type-mismatch: structs / fields have different lengths")
  termination_by sizeOf fields
  /-- Rocq: the local `dvalue_extract_array_bytes vector dt`. Array elements sit at their alloc
  size; vector elements are contiguous at their store size. `dt` is fixed for the whole loop, so
  the per-element tail padding is computed once here rather than at every element. -/
  dvalue_extract_array_bytes (tail_align : Option N) (vector : Bool) (dt : dtyp)
      (elts : List dvalue) (offset : N) (acc : List memory_byte) : EOU (N × List memory_byte) :=
    let elt_pad :=
      if vector then 0 else (alloc_size_dtyp dt - store_size_dtyp dt)
    dvalue_extract_array_bytes_loop tail_align dt elt_pad elts offset acc
  termination_by sizeOf elts + 1
  /-- Rocq: the `fix loop` of `dvalue_extract_array_bytes`. -/
  dvalue_extract_array_bytes_loop (tail_align : Option N) (dt : dtyp) (elt_pad : N)
      (elts : List dvalue) (offset : N) (acc : List memory_byte) : EOU (N × List memory_byte) :=
    match elts with
    | [] => pure (accumulate_padding offset tail_align acc)
    | e :: es => do
        -- as in the struct loop: the element is laid out from 0
        let (coff, bs) ← acc_dvalue_to_memory_bytes_h dt e 0 none acc
        let (offset'', bs') :=
          accumulate_padding_bytes (offset + coff) elt_pad bs
        dvalue_extract_array_bytes_loop tail_align dt elt_pad es offset'' bs'
  termination_by sizeOf elts

/-- `dvalue_to_memory_bytes dt dv tail_align` lays `dv` out as the bytes of a value of type
`dt`, as they would appear in memory. -/
def dvalue_to_memory_bytes (dt : dtyp) (dv : dvalue) (tail_align : Option N) :
    EOU (List memory_byte) := do
  let (offset, bytes) ← acc_dvalue_to_memory_bytes_h dt dv 0 tail_align []
  -- reverse the list
  pure (List.reverseAux bytes [])

def memory_bit_to_bit (mb : memory_bit) : EOUP Z :=
  match mb with
  | Bit_ptr p i => pure (extract_bit_Z (ptr_to_int p) i)
  | Bit_psn => (pure Pois : EOU (Option Z))
  | Bit_bit b => pure (unsigned b)

/-- Extract the bits from (non-poison) memory_bits or raise poison otherwise. -/
def memory_bits_to_Z (bits : List memory_bit) : EOUP Z := do
  let bits ← map_monad memory_bit_to_bit bits
  pure (concat_bits_Z bits)

def memory_byte_to_Z (mb : memory_byte) : EOUP Z :=
  match mb with
  | BYTE_Pointer p i => pure (extract_byte_Z (ptr_to_int p) i)
  | BYTE_I x => pure (unsigned x)
  | BYTE_Mixed bits =>
      memory_bits_to_Z bits

def absorb_pois {A : Type} (c : EOUP A) (k : A → EOU dvalue_base) : EOU dvalue_base :=
  catch_pois DVALUE_Poison c k

/-- Recover a pointer from a byte representation for pointer p. The byte at index
0 <= i < pointer_size must be `BYTE_Pointer 8 p i` or `BYTE_Mixed 8 [Bit_ptr p (8*i)+0; …]`. -/
def valid_pointer_bits (p : ptr) (base offset : N) (bits : List memory_bit) : EOUP Bool :=
  match bits with
  | [] => pure (N.eqb offset 8)
  | (Bit_ptr q j) :: rest =>
      if @decide _ (eq_dec_ptr p q) then
        if N.eqb j (base + offset) then
          valid_pointer_bits p base (1 + offset) rest
        else
          pure false
      else
        pure false
  | Bit_bit _ :: _ => pure false  -- an integer bit: not this pointer
  | Bit_psn :: _ => (pure Pois : EOU (Option Bool))

def valid_pointer_byte (p : ptr) (idx : N) (mb : memory_byte) : EOUP Bool :=
  match mb with
  | BYTE_Pointer q i =>
      if @decide _ (eq_dec_ptr p q) then pure (N.eqb idx i) else pure false
  | BYTE_Mixed bits =>
      valid_pointer_bits p (idx * 8) 0 bits
  | BYTE_I _ => pure false

def valid_pointer_bytes (p : ptr) (idx : N) (bytes : List memory_byte) : EOUP Bool :=
  match bytes with
  | [] => pure (N.eqb idx (store_size_dtyp (DTYPE_Base DTYPE_Pointer)))
  | b :: rest => do
      let v ← valid_pointer_byte p idx b
      if v then valid_pointer_bytes p (1 + idx) rest else pure false

/-- LangRef ('bitcast', a byte value to a pointer type): if no bit is poison but the bits are
not all those of one pointer, correctly ordered, the result is a pointer with the address given
by the integer value of the bits, and without provenance. Any poison byte makes it poison. -/
def memory_bytes_to_address_ptr (dbs : List memory_byte) : EOUP ptr := do
  let zs ← map_monad memory_byte_to_Z dbs
  (NoPois <$> int_to_ptr (concat_bytes_Z zs) nil_prov : EOU (Option ptr))

def memory_bytes_to_pointer (dbs : List memory_byte) : EOUP ptr :=
  match dbs with
  | ((BYTE_Pointer p _) :: _)
  | ((BYTE_Mixed ((Bit_ptr p _) :: _)) :: _) => do
      let v ← valid_pointer_bytes p 0 dbs
      if v then pure p else memory_bytes_to_address_ptr dbs
  | _ => memory_bytes_to_address_ptr dbs

def memory_byte_to_memory_bits (mb : memory_byte) : List memory_bit :=
  match mb with
  | BYTE_Pointer p idx =>
      List.reverseAux (ListUtil.N.rev_loop_acc (fun i => Bit_ptr p i) 8 (8 * idx) []) []
  | BYTE_I x =>
      List.reverseAux
        (ListUtil.N.rev_loop_acc (fun i => Bit_bit (repr (extract_bit_vint x i))) 8 0 []) []
  | BYTE_Mixed bits => bits

/-- Like `concat_bytes_Z`, but only the low `extra` bits of the last byte belong to the value;
the rest is padding. Each byte is weighted by its position, exactly as `concat_bytes_Z` does. -/
def concat_bytes_Z_mixed (extra : N) (dbs : List memory_byte) : EOUP Z :=
  match dbs with
  | [] => pure 0
  -- only the low `extra` bits of the last byte belong to the value, whatever wrote it
  | (BYTE_I y) :: [] => pure (unsigned y % Z.pow 2 (Z.of_N extra))
  | b :: [] => memory_bits_to_Z (take extra (memory_byte_to_memory_bits b))
  | b :: rest => do
      let z ← memory_byte_to_Z b
      let r ← concat_bytes_Z_mixed extra rest
      pure (z + Z.shiftl r 8)

def memory_bytes_to_int (bit_sz : positive) (dbs : List memory_byte) : EOUP Z :=
  let extra_bits := N.modulo (Npos bit_sz) 8
  if !(N.eqb extra_bits 0) then
    -- we need to deal with padding
    concat_bytes_Z_mixed extra_bits dbs
  else do
    let v ← map_monad (m := EOUP) (memory_byte_to_Z) dbs
    pure (concat_bytes_Z v)

def get_bits_of_memory_byte_list (bit_sz : N) (dbs : List memory_byte) (acc : List memory_bit) :
    List memory_bit :=
  match dbs with
  | [] => if (N.eqb bit_sz 0) then
           acc
         else
           -- still need poison bits as padding
           ListUtil.N.rev_loop_acc (fun _ => Bit_psn) bit_sz 0 acc
  | b :: bs =>
      let bits := memory_byte_to_memory_bits b
      if (N.ltb bit_sz 8) then
        List.reverseAux (take bit_sz bits) acc
      else
        get_bits_of_memory_byte_list (bit_sz - 8) bs (List.reverseAux bits acc)

/-- Is `mb` byte number `idx` of pointer `p`? This is just `valid_pointer_byte` read as a plain
predicate. -/
def pointer_byte_at (p : ptr) (idx : N) (mb : memory_byte) : Bool :=
  match valid_pointer_byte p idx mb with
  | raise_ret (NoPois b) => b
  | _ => false

def pointer_slice_from (p : ptr) (idx : N) (dbs : List memory_byte) : Bool :=
  match dbs with
  | [] => true
  | b :: rest => pointer_byte_at p idx b && pointer_slice_from p (1 + idx) rest

/-- Recognise a contiguous run of bytes of a *single* pointer, starting at whatever index the
run happens to begin at. -/
def memory_bytes_to_pointer_slice (dbs : List memory_byte) : Option (ptr × N) :=
  match dbs with
  | (BYTE_Pointer p k) :: _ =>
      if pointer_slice_from p k dbs then some (p, k) else none
  | (BYTE_Mixed ((Bit_ptr p j) :: _)) :: _ =>
      let k := j / 8
      if pointer_slice_from p k dbs then some (p, k) else none
  | _ => none

/-- Is a pointer slice starting at byte `k` a whole `BYTE_Pointer` chunk at width `bit_sz`? -/
def pointer_chunk_aligned (bit_sz : positive) (k : N) : Bool :=
  N.eqb (Npos bit_sz % 8) 0 && N.eqb ((k * 8) % Npos bit_sz) 0

/-- The bits read as bits: `BYTE_Mixed` if any of them is poison or part of a pointer,
otherwise `BYTE_I`. -/
def memory_bytes_to_bits_value (bit_sz : positive) (dbs : List memory_byte) :
    dvalue_bv bit_sz :=
  let bits := List.reverseAux (get_bits_of_memory_byte_list (Npos bit_sz) dbs []) []
  if List.any bits is_ptr_bit || List.any bits is_poison_bit then BYTE_Mixed bits
  else
    match memory_bytes_to_int bit_sz dbs with
    | raise_ret (NoPois x) => BYTE_I (repr x)
    | _ => BYTE_I (repr (int_bits_to_Z bits))

/-- The canonical representation of the bits, except for the all-poison case, which
`memory_bytes_to_dvalue_base` handles. -/
def memory_bytes_to_byte_value (bit_sz : positive) (dbs : List memory_byte) :
    EOU (dvalue_bv bit_sz) :=
  match memory_bytes_to_pointer_slice dbs with
  -- A slice of one pointer keeps its provenance and index -- as a `BYTE_Pointer` when it is a
  -- whole aligned chunk, otherwise as bits.
  | some (p, k) =>
      if pointer_chunk_aligned bit_sz k
      then
        -- `k` is a *byte* index, but `BYTE_Pointer`'s index counts chunks of `bit_sz` bits.
        pure (BYTE_Pointer p ((k * 8) / Npos bit_sz))
      else pure (memory_bytes_to_bits_value bit_sz dbs)
  | none => pure (memory_bytes_to_bits_value bit_sz dbs)

def all_poison_bits (bits : List memory_bit) : Bool :=
  List.all bits is_poison_bit

def is_all_poison_byte (mb : memory_byte) : Bool :=
  match mb with
  | BYTE_Mixed bits => all_poison_bits bits
  | _ => false

/-- `poison_split dbs = (k, rest)` splits `dbs` at its first non-poison byte: `k` is the number
of leading all-poison bytes and `rest` is what follows. -/
def poison_split (dbs : List memory_byte) : N × List memory_byte :=
  match dbs with
  | [] => (0, [])
  | b :: rest =>
      if is_all_poison_byte b
      then let (k, tl) := poison_split rest; ((1 + k), tl)
      else (0, b :: rest)

def all_poison_bytes (bytes : List memory_byte) : Bool :=
  match Prod.snd (poison_split bytes) with
  | [] => true
  | _ :: _ => false

def memory_bytes_to_dvalue_base (dbs : List memory_byte) (dt : dtyp_base) : EOU dvalue_base :=
  match dt with
  | DTYPE_I sz =>
      absorb_pois
        (memory_bytes_to_int sz dbs)
        (fun v => pure (DVALUE_I sz (repr v)))

  | DTYPE_Iptr =>
      absorb_pois
        (map_monad memory_byte_to_Z dbs)
        (fun zs => DVALUE_Iptr <$> from_Z (concat_bytes_Z zs))

  | DTYPE_Pointer =>
      absorb_pois (memory_bytes_to_pointer dbs)
                  (fun p => pure (DVALUE_Pointer p))
  | DTYPE_Void =>
      raise_error (string% "memory_bytes_to_dvalue on void type.")
  | DTYPE_FP .FP_half =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported half.")
  | DTYPE_FP .FP_bfloat =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported bfloat")
  | DTYPE_FP .FP_float =>
      absorb_pois (map_monad memory_byte_to_Z dbs)
        (fun zs => pure (DVALUE_Float (Floats.Float32.of_bits (concat_bytes_Z_vint zs))))
  | DTYPE_FP .FP_double =>
      absorb_pois (map_monad memory_byte_to_Z dbs)
        (fun zs => pure (DVALUE_Double (Floats.Float.of_bits (concat_bytes_Z_vint zs))))
  | DTYPE_FP .FP_x86_fp80 =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported X86_fp80.")
  | DTYPE_FP .FP_fp128 =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported fp128.")
  | DTYPE_FP .FP_ppc_fp128 =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported ppc_fp128.")
  | DTYPE_Label =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported DTYPE_Label.")
  | DTYPE_Token =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported DTYPE_Token.")
  | DTYPE_Metadata =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported DTYPE_Metadata.")
  | DTYPE_X86_mmx =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported DTYPE_X86_mmx.")
  | DTYPE_Opaque =>
      raise_error (string% "memory_bytes_to_dvalue: unsupported DTYPE_Opaque.")
  | DTYPE_B sz =>
      -- If all the bytes are poison then create the poison value
      if all_poison_bytes dbs then
        pure DVALUE_Poison
      else do
      let dv ← memory_bytes_to_byte_value sz dbs
      -- The byte test above also sees bits beyond the value (the padding of a last, partial
      -- byte), so the value's own bits can still all be poison.
      if dvalue_bv_all_poison dv then pure DVALUE_Poison
      else pure (DVALUE_B sz dv)

/-- One element of a packed vector from its `m` bits. An `iM` with any poison bit is poison;
pointer bits count as the bits of the address. A `bM` keeps its bits in canonical form. -/
def packed_bits_to_dvalue (t : dtyp_base) (m : positive) (bits : List memory_bit) : dvalue :=
  match t with
  | DTYPE_B _ =>
      if List.all bits is_poison_bit then DVALUE_Base DVALUE_Poison
      else if List.all bits is_int_bit
           then DVALUE_Base (DVALUE_B m (BYTE_I (repr (int_bits_to_Z bits))))
           else DVALUE_Base (DVALUE_B m (BYTE_Mixed bits))
  | _ =>
      match memory_bits_to_Z bits with
      | raise_ret (NoPois z) => DVALUE_Base (DVALUE_I m (repr z))
      | _ => DVALUE_Base DVALUE_Poison

/-- The first `n` elements, `m` bits each, of a packed vector. -/
def packed_bits_to_elts (t : dtyp_base) (m : positive) (n : Nat) (bits : List memory_bit) :
    List dvalue :=
  match n with
  | 0 => []
  | n' + 1 =>
      packed_bits_to_dvalue t m (take (Npos m) bits)
        :: packed_bits_to_elts t m n' (drop (Npos m) bits)

/-- The reader: the inverse of `dvalue_to_memory_bytes`, which returns values in canonical form
(all-poison bytes read as `poison_of_dtyp dt`, aggregates built with `canonicalize_agg dt`).
`dbs` is expected to be exactly `store_size_dtyp dt` bytes. -/
def memory_bytes_to_dvalue (dbs : List memory_byte) (dt : dtyp) : EOU dvalue :=
  match dt with
  | DTYPE_Base dt =>
      -- Trim to the type's store size, mirroring the `take ssz _` the aggregate loops below
      -- already hand their children.
      DVALUE_Base <$> (memory_bytes_to_dvalue_base
                         (take (store_size_dtyp (DTYPE_Base dt)) dbs) dt)

  | DTYPE_Array vector sz t =>
      -- An all-poison aggregate canonicalises to `DVALUE_Poison` rather than to an aggregate of
      -- poisons. (No bytes at all is the all-poison case too: an empty type reads as its one
      -- value.)
      let (np, rest) := poison_split dbs
      match rest with
      | [] => pure (poison_of_dtyp (DTYPE_Array vector sz t))
      | _ :: _ =>
          match packed_vector_type (DTYPE_Array vector sz t) with
          | some (tb, m) =>
              -- a vector of non-byte-sized elements: unpack the bits; any padding bits above
              -- the last element are ignored, as for a non-byte-sized integer
              let bits := List.reverseAux (get_bits_of_memory_byte_list (sz * Npos m) dbs []) []
              pure (canonicalize_agg (DTYPE_Array vector sz t)
                     (packed_bits_to_elts tb m (N.to_nat sz) bits))
          | none => do
              let stride := if vector then store_size_dtyp t else alloc_size_dtyp t
              let elts ← array_elts_to_dvalue np stride t (N.to_nat sz) 0 dbs
              pure (canonicalize_agg (DTYPE_Array vector sz t) elts)

  | DTYPE_Struct packed fields =>
      let (np, rest) := poison_split dbs
      match rest with
      | [] => pure (poison_of_dtyp (DTYPE_Struct packed fields))
      | _ :: _ =>
          let pad := if packed then none else some (max_preferred_dtyp_alignment fields)
          (canonicalize_agg (DTYPE_Struct packed fields))
            <$> (list_memory_bytes_to_dvalue np pad 0 fields dbs)
termination_by (sizeOf dt, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp_all; omega)
where
  /-- Rocq: the local `list_memory_bytes_to_dvalue np pad` (its `fix go`). `np` is the index of
  the first non-poison byte of the *whole* aggregate: a field lying entirely below it is poison,
  so it is answered directly rather than reconstructed. -/
  list_memory_bytes_to_dvalue (np : N) (pad : Option N) (offset : N) (dts : List dtyp)
      (dbs : List memory_byte) : EOU (List dvalue) :=
    match dts with
    | [] =>
        -- TODO: should we check that we have the appropriate number of extra padding bytes here?
        pure []
    | (dt :: dts) =>
        -- mirror of the writer: skip the field's leading padding, read its store-size bytes,
        -- then advance by its alloc size
        let padding :=
          match pad with
          | some _ => pad_amount (preferred_alignment (dtyp_alignment dt)) offset
          | none => 0
        let dbs' := drop padding dbs
        let start := (offset + padding)
        let ssz := store_size_dtyp dt
        let asz := alloc_size_dtyp dt
        let rest_bytes := drop asz dbs'
        do
        let f ← (if N.leb (start + ssz) np
                 then pure (poison_of_dtyp dt)
                 else memory_bytes_to_dvalue (take ssz dbs') dt)
        let rest ← list_memory_bytes_to_dvalue np pad (start + asz) dts rest_bytes
        pure (f :: rest)
  termination_by (sizeOf dts, 0)
  /-- Rocq: the local `array_elts_to_dvalue np stride t`: array/vector elements, `stride` apart;
  only the first `store_size_dtyp t` bytes of each slot carry the value. -/
  array_elts_to_dvalue (np : N) (stride : N) (t : dtyp) (n : Nat) (offset : N)
      (dbs : List memory_byte) : EOU (List dvalue) :=
    let ssz := store_size_dtyp t
    array_elts_to_dvalue_go np stride t ssz n offset dbs
  termination_by (sizeOf t + 1, n + 1)
  /-- Rocq: the `fix go` of `array_elts_to_dvalue`. -/
  array_elts_to_dvalue_go (np : N) (stride : N) (t : dtyp) (ssz : N) (n : Nat) (offset : N)
      (dbs : List memory_byte) : EOU (List dvalue) :=
    match n with
    | 0 => pure []
    | n' + 1 => do
        let e ← (if N.leb (offset + ssz) np
                 then pure (poison_of_dtyp t)
                 else memory_bytes_to_dvalue (take ssz dbs) t)
        let rest ← array_elts_to_dvalue_go np stride t ssz n' (offset + stride) (drop stride dbs)
        pure (e :: rest)
  termination_by (sizeOf t + 1, n)

end MemoryByte

end Vellvm.Semantics.MemoryBytes
