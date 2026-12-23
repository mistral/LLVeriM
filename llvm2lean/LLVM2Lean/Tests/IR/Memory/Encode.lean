import LLVM2Lean.IR.Memory.Encode

/-!
# Tests for `LLVM2Lean.IR.Memory.Byte` and `LLVM2Lean.IR.Memory.Encode`
-/

namespace LLVM2Lean.Tests.IR.Memory.Encode
open LLVM2Lean.IR

-- Little endian: `i32 0x01020304` is `04 03 02 01`.
#guard encode (.int 32) (.int 32 (.val 0x01020304)) =
  [.ofBits 4, .ofBits 3, .ofBits 2, .ofBits 1]
-- `i20` is zero-extended to 3 bytes (`LangRef c46feed:12569-12576`).
#guard encode (.int 20) (.int 20 (.val 0xABCDE)) = [.ofBits 0xDE, .ofBits 0xBC, .ofBits 0x0A]
-- A poison value writes poison bytes.
#guard encode (.int 16) (.int 16 .poison) = [Byte.poison, Byte.poison]
-- A pointer writes its 8 fragments; `noprov` writes its address bits.
#guard encode .ptr (.ptr (.val ⟨3, 5, []⟩)) = (List.finRange 8).map (Byte.frag ⟨3, 5, []⟩ · 0)
-- At another space, the fragments record it.
#guard encode (.ptr 3) (.ptr (.val ⟨3, 5, []⟩)) = (List.finRange 8).map (Byte.frag ⟨3, 5, []⟩ · 3)
#guard encode .ptr (.ptr (.noprov 0x1122)) =
  [.ofBits 0x22, .ofBits 0x11, .ofBits 0, .ofBits 0, .ofBits 0, .ofBits 0, .ofBits 0, .ofBits 0]
-- `{ i8, i32 }`: three poison padding bytes after the `i8`.
#guard encode (.struct false [.int 8, .int 32]) (.agg [.int 8 (.val 1), .int 32 (.val 2)]) =
  [.ofBits 1, Byte.poison, Byte.poison, Byte.poison, .ofBits 2, .ofBits 0, .ofBits 0, .ofBits 0]
-- `{ i32, i8 }`: tail padding.
#guard (encode (.struct false [.int 32, .int 8]) (.agg [.int 32 (.val 2), .int 8 (.val 1)])).drop 5 =
  Byte.poisons 3
-- Packed: no padding.
#guard (encode (.struct true [.int 8, .int 32]) (.agg [.int 8 (.val 1), .int 32 (.val 2)])).length = 5
-- `<4 x i4>` packs lane 0 in the low bits (`LangRef c46feed:4982-4998`: 0x5321 for lanes 1,2,3,5).
#guard encode (.vec 4 (.int 4)) (.vec [.int 4 (.val 1), .int 4 (.val 2), .int 4 (.val 3), .int 4 (.val 5)]) =
  [.ofBits 0x21, .ofBits 0x53]

-- Decoding: any poison bit, a fragment, or a nonzero excess bit gives poison.
#guard decode (.int 16) [.ofBits 1, .bits 0 1] = .int 16 .poison
#guard decode (.int 16) [.ofBits 1, .frag ⟨1, 0, []⟩ 0 0] = .int 16 .poison
#guard decode (.int 4) [.ofBits 0x10] = .int 4 .poison
#guard decode (.int 4) [.ofBits 0x0F] = .int 4 (.val 0xF)
-- A vector lane with a poison bit is poison; the other lanes are defined.
#guard decode (.vec 2 (.int 4)) [.bits 0x21 0xF0] = .vec [.int 4 (.val 1), .int 4 .poison]
-- Fragments of one pointer in order give it back; out of order or mixed gives poison.
#guard decode .ptr ((List.finRange 8).map (Byte.frag ⟨3, 5, []⟩ · 0)) = .ptr (.val ⟨3, 5, []⟩)
#guard decode .ptr (((List.finRange 8).map (Byte.frag ⟨3, 5, []⟩ · 0)).reverse) = .ptr .poison
#guard decode .ptr (((List.finRange 7).map fun i => Byte.frag ⟨3, 5, []⟩ i.castSucc 0) ++ [.ofBits 0]) =
  .ptr .poison
-- Fragments stored at space 3 give the pointer back at space 3 only (docs: modules and global
-- values, "addrspacecast and accesses through a space").
#guard decode (.ptr 3) ((List.finRange 8).map (Byte.frag ⟨3, 5, []⟩ · 3)) = .ptr (.val ⟨3, 5, []⟩)
#guard decode .ptr ((List.finRange 8).map (Byte.frag ⟨3, 5, []⟩ · 3)) = .ptr .poison
-- Poison values of every type.
#guard Ty.poison (.struct false [.int 8, .ptr]) = .agg [.int 8 .poison, .ptr .poison]
#guard decode (.struct false [.int 8, .ptr]) (Byte.poisons 16) = .agg [.int 8 .poison, .ptr .poison]
-- `storable`: `<3 x i4>` (12 bits) has no specified layout; `void` is unsized.
#guard !(Ty.vec 3 (.int 4)).storable
#guard (Ty.vec 4 (.int 4)).storable
#guard !Ty.void.storable

-- The round-trip theorem, on instances.
example : decode (.int 37) (encode (.int 37) (.int 37 (.val 12345))) = .int 37 (.val 12345) :=
  decode_encode _ _ rfl rfl rfl
example (v : PVal 32) : decode (.int 32) (encode (.int 32) (.int 32 v)) = .int 32 v :=
  decode_encode _ _ rfl (by simp [Ty.admits]) rfl
example (p : PPtr) (hp : p.resFree = true) : decode .ptr (encode .ptr (.ptr p)) = .ptr p :=
  decode_encode _ _ rfl rfl hp
example (t : Ty) (v : Val) : (encode t v).length = t.storeSize := length_encode t v
example (w : Nat) (p : Ptr) (i : Fin 8) : decode (.int w) (.frag p i 0 :: []) = .int w .poison :=
  decode_int_frag [] [] p i 0
example (p : PPtr) (as : AddrSpace) (hp : p.resFree = true) :
    decode (.ptr as) (encode (.ptr as) (.ptr p)) = .ptr p :=
  decode_encode _ _ rfl rfl hp


/-! ## Global initialisers: padding is zero (`encodeInit`) -/

/-- `struct { char text[3]; int flag; }` (GCC torture `921117-1`): byte 3 is padding. -/
def S3 : Ty := .struct false [.arr 3 (.int 8), .int 32]
#guard (List.range 8).map S3.isPad = [false, false, false, true, false, false, false, false]
-- `x86_fp80` elements are 10 bytes in a 16-byte stride; `{ i8, i64 }` has 7 bytes of padding.
#guard (List.range 16).filter (Ty.arr 2 (.fp .x86_fp80)).isPad = [10, 11, 12, 13, 14, 15]
#guard ((List.range 16).filter (Ty.struct false [.int 8, .int 64]).isPad).length = 7
#guard (List.range 6).all fun i => !(Ty.struct true [.int 8, .int 32, .int 8]).isPad i
-- `zeroinitializer`: every byte zero, padding included (a `store` writes poison padding).
def zeroS3 : Val :=
  .agg [.agg [.int 8 (.val 0), .int 8 (.val 0), .int 8 (.val 0)], .int 32 (.val 0)]
#guard encodeInit S3 zeroS3 8 = List.replicate 8 (Byte.ofBits 0)
#guard (encode S3 zeroS3)[3]? = some Byte.poison
-- A non-zero initialiser too; the value's poison stays poison; the block's tail past the value
-- is zero.
#guard encodeInit S3 (.agg [.agg [.int 8 (.val 1), .int 8 (.val 2), .int 8 .poison],
    .int 32 (.val 7)]) 10 =
  [.ofBits 1, .ofBits 2, Byte.poison, .ofBits 0, .ofBits 7, .ofBits 0, .ofBits 0, .ofBits 0,
   .ofBits 0, .ofBits 0]
example (v : Val) : (encodeInit S3 v 8).length = 8 := length_encodeInit v (by decide)
-- An `undef` or `poison` initialiser: poison in every byte, padding and tail included.
#guard encodeInit S3 (.agg [.agg [.int 8 .poison, .int 8 .poison, .int 8 .poison], .int 32 .poison]) 8
  = Byte.poisons 8
#guard encodeInit (.int 32) (.int 32 .poison) 8 = Byte.poisons 8

/-! ## Byte types (`bN`) -/

-- A value of `b64` holding a pointer's fragments is stored and loaded as is.
#guard encode (.byte 64) (.byte (Ptr.frags ⟨3, 5, []⟩)) = Ptr.frags ⟨3, 5, []⟩
#guard decode (.byte 64) (Ptr.frags ⟨3, 5, []⟩) = .byte (Ptr.frags ⟨3, 5, []⟩)
-- Per-bit poison survives the round trip.
#guard decode (.byte 16) (encode (.byte 16) (.byte [.bits 0xA0 0x1F, Byte.poison])) =
  .byte [.bits 0xA0 0x1F, Byte.poison]
-- A value of the wrong size writes poison bytes of the type's size.
#guard encode (.byte 32) (.byte [.ofBits 1]) = Byte.poisons 4
-- `bN` is stored at a multiple of 8 only; `b32`'s layout is `i32`'s.
#guard (Ty.byte 32).storable && !(Ty.byte 12).storable && !(Ty.byte 0).storable
#guard (Ty.byte 32).storeSize == 4 && (Ty.byte 32).abiAlign == 4 && (Ty.byte 128).abiAlign == 16
-- The all-poison value of `b32`, what a load from fresh memory gives.
#guard Ty.poison (.byte 32) = .byte (Byte.poisons 4)
-- Bit ranges on the raw view.
#guard Bytes.extractRaw [.ofBits 4, .ofBits 3] 4 8 = [.ofBits 0x30]
#guard Bytes.insertRaw [Byte.poison] 5 3 [.ofBits 5] = [.bits 0xA0 0x1F]

end LLVM2Lean.Tests.IR.Memory.Encode
