import Equiv.Whole.MemF6InitF6Null

/-!
# Rule 6 for `MemF6InitF6Null`

`fragFacing_encodeInit` / `nullBytesFrag_init_store` cover aggregates: a `null` leaf inside an
aggregate initialiser is written by `initGlobal` as `Ptr.null`'s fragments too, at the leaf's
offset of `encodeInit`'s non-pad prefix `lbs1`.

* **Instance** `agg_null_frags`: `{ptr null, i32 0}` (`encodeInit` over a 16-byte block): bytes 0..7
  are `Ptr.null.frags 0` (`.frag` cells), so `FragFacing` holds at Vellvm's pointer bytes 0..7.
* **Instance** `scalar_null_frags`: D-0030's `@slot = global ptr null` shape (`encodeInit (ptr) null 8`).
* **Mutation** `noprov_not_frag`: the same aggregate with a `noprov` (integer-cast) pointer leaf
  writes `.bits`, not fragments. So `nullBytesFrag_init_store`'s `valNoprov w = false` is needed:
  `PtrRel.noprovNil` relates Vellvm's `(0, some [])` to such a leaf.
* **Mutation** `poison_all_not_frag`: an all-poison initialiser is poison everywhere
  (`encodeInit`'s first branch), the case `not_byteRel_ptr_poison` excludes for Vellvm pointer bytes.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.MemF6InitF6NullExamples

open LLVM2Lean.IR

/-- `{ptr, i32}` (16 bytes, 4 bytes of tail padding). -/
def aggTy : Ty := .struct false [.ptr 0, .int 32]

/-- `{ptr null, i32 0}`. -/
def aggNull : Val := .agg [.ptr (.val Ptr.null), .int 32 (.val 0)]

/-- **Instance**: an aggregate's `null` leaf is written as `null`'s eight fragments. -/
theorem agg_null_frags : (encodeInit aggTy aggNull 16).take 8 = Ptr.null.frags 0 := by
  decide +kernel

/-- A `.frag` cell. -/
def isFrag : Byte → Bool
  | .frag .. => true
  | _ => false

theorem isFrag_iff (b : Byte) : isFrag b = true ↔ ∃ q j as, b = .frag q j as := by
  cases b <;> simp [isFrag]

/-- Every one of them is a `.frag` cell. -/
theorem agg_null_isFrag : ((encodeInit aggTy aggNull 16).take 8).all isFrag = true := by
  decide +kernel

/-- **Instance** (scalar, D-0030's `@slot`): `ptr null` is written as fragments. -/
theorem scalar_null_frags : encodeInit (.ptr 0) (.ptr (.val Ptr.null)) 8 = Ptr.null.frags 0 := by
  decide +kernel

/-- **Mutation**: a `noprov` leaf (address 0, no provenance) is written as `.bits`, no fragment. -/
theorem noprov_not_frag :
    ((encodeInit aggTy (.agg [.ptr (.noprov 0), .int 32 (.val 0)]) 16).take 8).any isFrag = false := by
  decide +kernel

/-- **Mutation**: an all-poison initialiser is poison everywhere. -/
theorem poison_all_not_frag :
    encodeInit aggTy (.agg [.ptr .poison, .int 32 .poison]) 16 = Byte.poisons 16 := by
  decide +kernel

end Equiv.Whole.MemF6InitF6NullExamples
