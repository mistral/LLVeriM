import Equiv.Ops.InitModuleNoOom

/-!
# A pointer-valued global initialiser writes the pointer's fragments

LLVM2Lean's `initGlobal` (LLVM2Lean `IR/Memory/Mem.lean`) writes `encodeInit t v k.size`
(`IR/Memory/Encode.lean`) at offset 0 of the global's block. For a global of type
`ptr addrspace(as)` initialised with a defined pointer `.ptr (.val p)` (`null` is `p := Ptr.null`),
that is the pointer's eight fragments `p.frags as` followed by zeros to the block size:

* `encodeInit_ptr_val`: `encodeInit (.ptr as) (.ptr (.val p)) size = p.frags as ++ zeros (size - 8)`;
* `initGlobal_ptr_val`: after `initGlobal m b (.ptr as) (.ptr (.val p)) = .ok m'`, the eight bytes
  at `b[0, 8)` are `p.frags as` (`readBytes`, and per offset `byteAt`), and every other byte is as in
  `m` or zero.
-/

namespace Equiv.Ops.EncodeInitPtr

open LLVM2Lean FVM LLVM2Lean.IR

/-- A pointer's fragments are not all poison (there are 8 of them, each a `.frag`). -/
theorem frags_not_all_poison (p : Ptr) (as : AddrSpace) :
    ((p.frags as).all (· == Byte.poison)) = false := by
  simp [Ptr.frags, Byte.poison, List.all_eq_false]

/-- **The initialiser bytes of a defined pointer**: its fragments, then zeros to the block size. -/
theorem encodeInit_ptr_val (as : AddrSpace) (p : Ptr) (size : Nat) :
    encodeInit (.ptr as) (.ptr (.val p)) size =
      p.frags as ++ List.replicate (size - 8) (Byte.ofBits 0) := by
  unfold encodeInit
  simp only [encode, PPtr.encode, frags_not_all_poison, Bool.false_eq_true, ↓reduceIte,
    Ty.storeSize_ptr]
  congr 1

/-- **`initGlobal` at a defined pointer**: it succeeds only on an existing block `b` of size at least
8, and writes `p.frags as` then zeros at offset 0. -/
theorem initGlobal_ptr_val_eq {m m' : Mem} {b : BlockId} {as : AddrSpace} {p : Ptr}
    (h : m.initGlobal b (.ptr as) (.ptr (.val p)) = .ok m') :
    ∃ k, m.meta? b = some k ∧ 8 ≤ k.size ∧
      m' = m.writeBytes b 0 (p.frags as ++ List.replicate (k.size - 8) (Byte.ofBits 0)) := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  · split at h
    · rename_i k hk
      split at h
      · rename_i hs
        cases h
        exact ⟨k, hk, by simpa using hs.2, by rw [encodeInit_ptr_val]⟩
      · cases h
    · cases h

/-- **The eight bytes a pointer initialiser leaves at `b[0, 8)`** are the pointer's fragments. -/
theorem initGlobal_ptr_val {m m' : Mem} {b : BlockId} {as : AddrSpace} {p : Ptr}
    (h : m.initGlobal b (.ptr as) (.ptr (.val p)) = .ok m') :
    m'.readBytes b 0 8 = p.frags as := by
  obtain ⟨k, -, h8, rfl⟩ := initGlobal_ptr_val_eq h
  simp only [Mem.readBytes, Mem.byteAt_writeBytes]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [h1, List.getElem_append_left]
  omega

/-- Per offset: byte `i < 8` of `b` after a pointer initialiser is the `i`-th fragment. -/
theorem initGlobal_ptr_val_byteAt {m m' : Mem} {b : BlockId} {as : AddrSpace} {p : Ptr}
    (h : m.initGlobal b (.ptr as) (.ptr (.val p)) = .ok m') (i : Fin 8) :
    m'.byteAt b i = Byte.frag p i as := by
  have := congrArg (fun l => l[i.1]?) (initGlobal_ptr_val h)
  simpa [Mem.readBytes, Ptr.frags] using this

/-- `Ptr.null`'s instance. -/
theorem initGlobal_null {m m' : Mem} {b : BlockId} {as : AddrSpace}
    (h : m.initGlobal b (.ptr as) (.ptr (.val Ptr.null)) = .ok m') :
    m'.readBytes b 0 8 = Ptr.null.frags as :=
  initGlobal_ptr_val h

/-- The frame: a byte outside `b[0, k.size)` is unchanged, and a byte of `b` at offset `8 ≤ o <
k.size` is zero. -/
theorem initGlobal_ptr_val_frame {m m' : Mem} {b : BlockId} {as : AddrSpace} {p : Ptr}
    (h : m.initGlobal b (.ptr as) (.ptr (.val p)) = .ok m') :
    ∃ k, m.meta? b = some k ∧ 8 ≤ k.size ∧
      (∀ b' o, (b' ≠ b ∨ k.size ≤ o) → m'.byteAt b' o = m.byteAt b' o) ∧
      (∀ o, 8 ≤ o → o < k.size → m'.byteAt b o = Byte.ofBits 0) := by
  obtain ⟨k, hk, h8, rfl⟩ := initGlobal_ptr_val_eq h
  refine ⟨k, hk, h8, fun b' o ho => ?_, fun o h1 h2 => ?_⟩
  · rw [Mem.byteAt_writeBytes, dite_eq_right_iff.mpr]
    rintro ⟨rfl, -, h2⟩
    simp only [List.length_append, Ptr.length_frags, List.length_replicate] at h2
    rcases ho with ho | ho
    · exact absurd rfl ho
    · omega
  · rw [Mem.byteAt_writeBytes]
    split
    · rw [List.getElem_append_right (by simp; omega)]
      simp
    · rename_i hn
      exact absurd ⟨rfl, Nat.zero_le _, by simp; omega⟩ hn

/-- Sanity instance: `null` in an 8-byte block. -/
example : encodeInit (.ptr 0) (.ptr (.val Ptr.null)) 8 = Ptr.null.frags 0 := by
  rw [encodeInit_ptr_val]; rfl

end Equiv.Ops.EncodeInitPtr
