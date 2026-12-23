import LLVM2Lean.IR.Basic

/-!
# The x86-64 Linux data layout (fixed target; docs: modules and global values, "The data layout")

Sizes, ABI alignments and struct field offsets for the one target the semantics supports,

```
e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128
```

(Clang 23.1.3, `x86_64-unknown-linux-gnu`). The rules transcribe LLVM's `DataLayout.cpp` at
`llvmorg-23.1.3` (`StructLayout::StructLayout`, `getAlignment`, `getTypeAllocSize`) and
LangRef's *Data Layout* section (`LangRef c46feed:3533-3743`):

* **size in bits** (`getTypeSizeInBits`): `iN` and `bN` are `N`, `ptr` 64 in every address space (the
  supported spaces of every target have 64-bit pointers, `Target.uniform`), FP its format width,
  `<n x T>` is `n` times the element's bits (vectors are bit-packed, `LangRef c46feed:4951-4967`), `[n x T]` is
  `n` times the element's allocation size, a struct its laid-out size;
* **store size** (`getTypeStoreSize`): the bits rounded up to whole bytes; a load or store of a
  type reads or writes exactly this many bytes (`LangRef c46feed:12471-12479`, `:12569-12576`);
* **allocation size** (`getTypeAllocSize`): the store size rounded up to the ABI alignment; the
  stride of arrays and of `getelementptr`, and what `alloca` reserves;
* **ABI alignment** (`getABITypeAlign`), in bytes: integers take the smallest `i` spec at least as
  wide, else the widest (`LangRef c46feed:3736-3742`: here `i8:1 i16:2 i32:4 i64:8 i128:16`); `bN`
  as `iN`: the layout string has no spec for it, the code generator lowers it as `iN`
  (`LangRef c46feed:4772-4776`), and a `bN` constant is "strictly equivalent" to the `iN` one
  (`:5207-5209`); FP formats their `f` spec (`f16:2 f32:4 f64:8 f80:16 f128:16`); `ptr` 8; vectors
  their natural alignment `PowerOf2Ceil(store size)` (the layout string has no `v` spec, and
  LangRef's default ones, `v64:64` and `v128:128`, agree); arrays their element's; packed
  structs 1; other structs the largest field alignment.

Struct layout (`LangRef c46feed:5146-5150`): each field of a non-packed struct starts at the next
multiple of its ABI alignment, consumes its *allocation* size, and the struct is padded at the
end to its alignment; a packed struct has alignment 1 and no padding between fields.

`void` is unsized; it gets size 0 so that the functions are total, and the checker rejects a
`load`, `store` or `alloca` of it.
-/

namespace LLVM2Lean.IR

/-- `n` rounded up to a multiple of `a` (`llvm::alignTo`); `a = 0` leaves `n` unchanged. -/
def alignTo (n a : Nat) : Nat := if a = 0 then n else (n + a - 1) / a * a

theorem le_alignTo (n a : Nat) : n ≤ alignTo n a := by
  unfold alignTo
  split
  · exact Nat.le_refl n
  · rename_i h
    have ha : 0 < a := Nat.pos_of_ne_zero h
    have := Nat.lt_div_mul_add (a := n + a - 1) ha
    omega

theorem alignTo_dvd (n a : Nat) (ha : 0 < a) : a ∣ alignTo n a := by
  unfold alignTo
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp ha)]
  exact Nat.dvd_mul_left a _

@[simp] theorem alignTo_one (n : Nat) : alignTo n 1 = n := by simp [alignTo]

/-- Rounding a multiple of `a` up to a multiple of `a` changes nothing. -/
theorem alignTo_of_dvd {n a : Nat} (h : a ∣ n) : alignTo n a = n := by
  unfold alignTo
  split
  · rfl
  · rename_i ha
    obtain ⟨k, rfl⟩ := h
    have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have : (a * k + a - 1) / a = k := by
      rw [Nat.div_eq_iff hpos]; constructor
      · rw [Nat.mul_comm]; omega
      · have := Nat.mul_comm a k; omega
    rw [this, Nat.mul_comm]

@[simp] theorem alignTo_zero_left (a : Nat) : alignTo 0 a = 0 := alignTo_of_dvd (Nat.dvd_zero a)

theorem alignTo_alignTo (n a : Nat) : alignTo (alignTo n a) a = alignTo n a := by
  by_cases ha : a = 0
  · simp [alignTo, ha]
  · exact alignTo_of_dvd (alignTo_dvd n a (Nat.pos_of_ne_zero ha))

/-- ABI alignment of `iN` in bytes: the smallest of `i8:8 i16:16 i32:32 i64:64 i128:128` that is
at least `N` bits wide, else the widest (`LangRef c46feed:3736-3742`; LLVM `getIntegerAlignment`). -/
def intAlign (w : Nat) : Nat :=
  if w ≤ 8 then 1 else if w ≤ 16 then 2 else if w ≤ 32 then 4 else if w ≤ 64 then 8 else 16

/-- ABI alignment of a floating-point format: the `f` spec of its width (`f16`, `f32`, `f64` and
`f128` by default, `f80:128` from the layout string); `bfloat` shares `f16`'s spec. -/
def FTy.abiAlign : FTy → Nat
  | .half | .bfloat => 2
  | .float => 4
  | .double => 8
  | .x86_fp80 | .fp128 => 16

/-- The two layout facts every other quantity is derived from. -/
structure Layout where
  /-- `getTypeSizeInBits`. -/
  bits : Nat
  /-- ABI alignment in bytes (a power of two). -/
  align : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Bytes read or written by a load or store (`getTypeStoreSize`). -/
def Layout.storeSize (l : Layout) : Nat := (l.bits + 7) / 8

/-- The stride between consecutive objects (`getTypeAllocSize`). -/
def Layout.allocSize (l : Layout) : Nat := alignTo l.storeSize l.align

mutual
/-- The layout of a type. Structural over `Ty`, with `layoutFields` for the nested field list. -/
def Ty.layout : Ty → Layout
  | .void => ⟨0, 1⟩
  | .int w | .byte w => ⟨w, intAlign w⟩
  | .fp f => ⟨f.width, f.abiAlign⟩
  | .ptr _ => ⟨64, 8⟩
  | .vec n t =>
    let b := n * (Ty.layout t).bits
    ⟨b, Nat.nextPowerOfTwo ((b + 7) / 8)⟩
  | .arr n t =>
    let l := Ty.layout t
    ⟨8 * (n * l.allocSize), l.align⟩
  | .struct packed fs =>
    let r := Ty.layoutFields packed fs 0 1
    ⟨8 * alignTo r.1 r.2, r.2⟩
/-- Fold over struct fields from offset `off` with running alignment `al`: the end offset of the
last field and the struct's alignment (`StructLayout::StructLayout`). -/
def Ty.layoutFields (packed : Bool) : List Ty → Nat → Nat → Nat × Nat
  | [], off, al => (off, al)
  | t :: ts, off, al =>
    let l := Ty.layout t
    let a := if packed then 1 else l.align
    Ty.layoutFields packed ts (alignTo off a + l.allocSize) (max al a)
end

/-- `getTypeSizeInBits`. -/
def Ty.bits (t : Ty) : Nat := t.layout.bits
/-- `getABITypeAlign`, in bytes. -/
def Ty.abiAlign (t : Ty) : Nat := t.layout.align
/-- `getTypeStoreSize`: the bytes a load or store of `t` accesses. -/
def Ty.storeSize (t : Ty) : Nat := t.layout.storeSize
/-- `getTypeAllocSize`: the stride of `t` in arrays and `getelementptr`, and `alloca t`'s size. -/
def Ty.allocSize (t : Ty) : Nat := t.layout.allocSize

/-- `DataLayout::getPrefTypeAlign` on the fixed target, in bytes: the ABI alignment, except that
structs, packed ones included, are at least 8-aligned (the layout string has no `a` spec, so the
default aggregate spec `a:0:64`, `StructPrefAlignment = 8` in `DataLayout.h`), and arrays take their
element's (`DataLayout::getAlignment` at `llvmorg-23.1.3`). Every other spec of the layout string
has its preferred alignment equal to its ABI one. LLParser gives it to an `alloca` without
`align`. -/
def Ty.prefAlign : Ty → Nat
  | .arr _ e => e.prefAlign
  | t@(.struct ..) => max 8 t.abiAlign
  | t => t.abiAlign

/-- `DataLayout::getPreferredAlign` for a global variable of type `t` that has an initialiser and
no explicit alignment (`DataLayout.cpp:1150-1180` at `llvmorg-23.1.3`): `t`'s preferred alignment,
raised to 16 when `t` is larger than 128 bits ("If no explicit alignment is specified, and the
global is large, increase the alignment to 16"). -/
def Ty.globalAlign (t : Ty) : Nat := if t.prefAlign < 16 && 128 < t.bits then 16 else t.prefAlign

/-- The alignment a field of `t` is placed at: its ABI alignment, or 1 in a packed struct. -/
def Ty.fieldAlign (packed : Bool) (t : Ty) : Nat := if packed then 1 else t.abiAlign

/-- Byte offsets of a struct's fields (`StructLayout::getElementOffset`), from offset `off`. -/
def Ty.fieldOffsetsFrom (packed : Bool) : List Ty → Nat → List Nat
  | [], _ => []
  | t :: ts, off =>
    let o := alignTo off (t.fieldAlign packed)
    o :: Ty.fieldOffsetsFrom packed ts (o + t.allocSize)

/-- Byte offsets of the fields of `struct packed fs`. -/
def Ty.fieldOffsets (packed : Bool) (fs : List Ty) : List Nat := Ty.fieldOffsetsFrom packed fs 0

/-- The byte stride of `[n x t]` and of a `getelementptr` index over `t`. -/
abbrev Ty.stride (t : Ty) : Nat := t.allocSize

/-! ## Normal forms -/

section
variable (w n : Nat) (f : FTy) (t : Ty) (packed : Bool) (fs : List Ty)

@[simp] theorem Ty.bits_int : (Ty.int w).bits = w := rfl
@[simp] theorem Ty.bits_byte : (Ty.byte w).bits = w := rfl
@[simp] theorem Ty.bits_ptr (as : AddrSpace) : (Ty.ptr as).bits = 64 := rfl
@[simp] theorem Ty.bits_fp : (Ty.fp f).bits = f.width := rfl
@[simp] theorem Ty.bits_vec : (Ty.vec n t).bits = n * t.bits := rfl
@[simp] theorem Ty.abiAlign_int : (Ty.int w).abiAlign = intAlign w := rfl
@[simp] theorem Ty.abiAlign_byte : (Ty.byte w).abiAlign = intAlign w := rfl
@[simp] theorem Ty.abiAlign_ptr (as : AddrSpace) : (Ty.ptr as).abiAlign = 8 := rfl
@[simp] theorem Ty.abiAlign_fp : (Ty.fp f).abiAlign = f.abiAlign := rfl
@[simp] theorem Ty.abiAlign_arr : (Ty.arr n t).abiAlign = t.abiAlign := rfl

@[simp] theorem Ty.storeSize_int : (Ty.int w).storeSize = (w + 7) / 8 := rfl
@[simp] theorem Ty.storeSize_byte : (Ty.byte w).storeSize = (w + 7) / 8 := rfl
@[simp] theorem Ty.storeSize_ptr (as : AddrSpace) : (Ty.ptr as).storeSize = 8 := by
  simp [Ty.storeSize, Ty.layout, Layout.storeSize]
@[simp] theorem Ty.storeSize_fp : (Ty.fp f).storeSize = (f.width + 7) / 8 := rfl
@[simp] theorem Ty.storeSize_void : Ty.void.storeSize = 0 := rfl
@[simp] theorem Ty.storeSize_vec : (Ty.vec n t).storeSize = (n * t.bits + 7) / 8 := rfl

@[simp] theorem Ty.storeSize_arr : (Ty.arr n t).storeSize = n * t.allocSize := by
  simp only [Ty.storeSize, Layout.storeSize, Ty.layout, Ty.allocSize]; omega

theorem Ty.storeSize_struct :
    (Ty.struct packed fs).storeSize =
      alignTo (Ty.layoutFields packed fs 0 1).1 (Ty.layoutFields packed fs 0 1).2 := by
  simp only [Ty.storeSize, Layout.storeSize, Ty.layout]; omega

theorem Ty.storeSize_le_allocSize : t.storeSize ≤ t.allocSize := le_alignTo _ _

@[simp] theorem Ty.allocSize_arr : (Ty.arr n t).allocSize = n * t.allocSize := by
  have h1 : (Ty.arr n t).allocSize = alignTo (n * t.allocSize) t.abiAlign := by
    rw [← Ty.storeSize_arr]; rfl
  rw [h1]
  by_cases ha : t.abiAlign = 0
  · simp [alignTo, ha]
  · exact alignTo_of_dvd (Nat.dvd_mul_left_of_dvd (alignTo_dvd _ _ (Nat.pos_of_ne_zero ha)) n)

end

end LLVM2Lean.IR
