import LLVM2Lean.IR.Memory.DataLayout

/-!
# Tests for `LLVM2Lean.IR.Memory.DataLayout`

Every expected value below was produced by LLVM 23.1.3: `opt -passes=instcombine`
folding `ptrtoint (getelementptr …)` on null under the x86-64 Linux data layout (sizes: `gep T,
null, 1`; alignments: offset of field 1 in `{i1, T}`; field offsets: `gep S, null, 0, i`), and
cross-checked for the C structs with `clang -target x86_64-unknown-linux-gnu` (`sizeof`,
`_Alignof`, `offsetof`).
-/

namespace LLVM2Lean.Tests.IR.Memory.DataLayout
open LLVM2Lean.IR

/-- `struct A { char c; int i; long l; }` = `{ i8, i32, i64 }`. -/
def S1 : Ty := .struct false [.int 8, .int 32, .int 64]
/-- `struct __attribute__((packed)) B` = `<{ i8, i32, i64 }>`. -/
def S2 : Ty := .struct true [.int 8, .int 32, .int 64]
/-- `struct C { char c; long double ld; short s; }` = `{ i8, x86_fp80, i16 }`. -/
def S3 : Ty := .struct false [.int 8, .fp .x86_fp80, .int 16]
/-- `{ i20, i128, i1 }`: odd widths and the 16-byte `i128`. -/
def S4 : Ty := .struct false [.int 20, .int 128, .int 1]
/-- `{ <3 x i32>, i8 }`: a vector is aligned to its power-of-two-rounded store size. -/
def S5 : Ty := .struct false [.vec 3 (.int 32), .int 8]
/-- `struct D { short a[3]; void *p; struct { char x; double d; } in; }`. -/
def S6 : Ty := .struct false [.arr 3 (.int 16), .ptr, .struct false [.int 8, .fp .double]]
/-- `{ i8, <{ i8, i32 }>, i8 }`: a packed struct nested in an unpacked one. -/
def S7 : Ty := .struct false [.int 8, .struct true [.int 8, .int 32], .int 8]
/-- `{ <4 x i1>, i8 }`: a bit-packed vector occupies one byte. -/
def S8 : Ty := .struct false [.vec 4 (.int 1), .int 8]

-- (allocation size, ABI alignment) of each type, as LLVM computes them.
#guard (S1.allocSize, S1.abiAlign) = (16, 8)
#guard (S2.allocSize, S2.abiAlign) = (13, 1)
#guard (S3.allocSize, S3.abiAlign) = (48, 16)
#guard (S4.allocSize, S4.abiAlign) = (48, 16)
#guard (S5.allocSize, S5.abiAlign) = (32, 16)
#guard (S6.allocSize, S6.abiAlign) = (32, 8)
#guard (S7.allocSize, S7.abiAlign) = (7, 1)
#guard (S8.allocSize, S8.abiAlign) = (2, 1)

-- Field offsets.
#guard Ty.fieldOffsets false [.int 8, .int 32, .int 64] = [0, 4, 8]
#guard Ty.fieldOffsets true [.int 8, .int 32, .int 64] = [0, 1, 5]
#guard Ty.fieldOffsets false [.int 8, .fp .x86_fp80, .int 16] = [0, 16, 32]
#guard Ty.fieldOffsets false [.int 20, .int 128, .int 1] = [0, 16, 32]
#guard Ty.fieldOffsets false [.vec 3 (.int 32), .int 8] = [0, 16]
#guard Ty.fieldOffsets false [.arr 3 (.int 16), .ptr, .struct false [.int 8, .fp .double]] =
  [0, 8, 16]
#guard Ty.fieldOffsets false [.int 8, .struct true [.int 8, .int 32], .int 8] = [0, 1, 6]
#guard Ty.fieldOffsets false [.vec 4 (.int 1), .int 8] = [0, 1]

-- Scalars, arrays and vectors: (allocation size, ABI alignment).
#guard ((Ty.int 1).allocSize, (Ty.int 1).abiAlign) = (1, 1)
#guard ((Ty.int 20).allocSize, (Ty.int 20).abiAlign) = (4, 4)
#guard ((Ty.int 24).allocSize, (Ty.int 24).abiAlign) = (4, 4)
#guard ((Ty.int 36).allocSize, (Ty.int 36).abiAlign) = (8, 8)
#guard ((Ty.int 128).allocSize, (Ty.int 128).abiAlign) = (16, 16)
#guard ((Ty.int 129).allocSize, (Ty.int 129).abiAlign) = (32, 16)
#guard ((Ty.fp .x86_fp80).allocSize, (Ty.fp .x86_fp80).abiAlign) = (16, 16)
#guard ((Ty.fp .half).allocSize, (Ty.fp .half).abiAlign) = (2, 2)
#guard ((Ty.fp .bfloat).allocSize, (Ty.fp .bfloat).abiAlign) = (2, 2)
#guard ((Ty.fp .fp128).allocSize, (Ty.fp .fp128).abiAlign) = (16, 16)
#guard ((Ty.vec 3 (.int 32)).allocSize, (Ty.vec 3 (.int 32)).abiAlign) = (16, 16)
#guard ((Ty.vec 4 (.int 1)).allocSize, (Ty.vec 4 (.int 1)).abiAlign) = (1, 1)
#guard ((Ty.vec 3 (.int 8)).allocSize, (Ty.vec 3 (.int 8)).abiAlign) = (4, 4)
#guard ((Ty.vec 2 (.int 20)).allocSize, (Ty.vec 2 (.int 20)).abiAlign) = (8, 8)
#guard ((Ty.arr 3 (.int 20)).allocSize, (Ty.arr 3 (.int 20)).abiAlign) = (12, 4)

-- Store sizes: what a load or store touches (`LangRef c46feed:12471-12479`).
#guard (Ty.int 20).storeSize = 3
#guard (Ty.int 36).storeSize = 5
#guard (Ty.fp .x86_fp80).storeSize = 10
#guard (Ty.vec 3 (.int 32)).storeSize = 12
#guard S1.storeSize = 16

example : (Ty.arr 4 (.int 32)).allocSize = 16 := by simp; rfl
example (n : Nat) (t : Ty) : (Ty.arr n t).storeSize = n * t.stride := Ty.storeSize_arr n t
example (t : Ty) : t.storeSize ≤ t.allocSize := Ty.storeSize_le_allocSize t


/-! ## Preferred alignment (`DataLayout::getPrefTypeAlign`, `getPreferredAlign`) -/

-- Scalars, pointers and vectors: the ABI alignment; structs at least 8 (`a:0:64`), packed ones
-- too; arrays their element's.
#guard (Ty.int 32).prefAlign = 4
#guard Ty.ptr.prefAlign = 8
#guard (Ty.vec 4 (.int 32)).prefAlign = 16
#guard (Ty.struct false [.int 8, .int 32]).prefAlign = 8
#guard (Ty.struct true [.int 8, .int 32]).prefAlign = 8
#guard (Ty.struct false [.int 128]).prefAlign = 16
#guard (Ty.arr 4 (.struct false [.int 8])).prefAlign = 8
#guard (Ty.arr 152 (.int 8)).prefAlign = 1
-- A global larger than 128 bits is 16-aligned (GCC torture `20071120-1`: `[152 x i8]`).
#guard (Ty.arr 152 (.int 8)).globalAlign = 16
#guard (Ty.arr 16 (.int 8)).globalAlign = 1
#guard (Ty.arr 17 (.int 8)).globalAlign = 16
#guard (Ty.int 32).globalAlign = 4
#guard (Ty.int 256).globalAlign = 16
#guard (Ty.struct false [.int 8, .int 32]).globalAlign = 8
#guard (Ty.struct false [.int 64, .int 64, .int 8]).globalAlign = 16
#guard (Ty.fp .x86_fp80).globalAlign = 16

end LLVM2Lean.Tests.IR.Memory.DataLayout
