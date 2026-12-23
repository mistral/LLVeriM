import LLVM2Lean.IR.Own.Arr64
import LLVM2Lean.IR.Own.Writers

/-!
# Writers over stored bytes, 64-bit elements

The 64-bit forms of `IR/Own/Writers.lean`'s writer layer: a writer's array of 64-bit elements owned
by its values (`ownReadsG m₀ 64 q π acc 8 ys`: the bytes stored there, whatever they are, read as
the values), read and written in the walk, and read back as a whole-state writable array. A
`double` is its 64 bits: a `load double` is the integer load of its width (`IR/Own/Arr64.lean`), and
a `store double` writes the bytes of the integer store of its width (`encode_double`), so an array
of `double`s is an array of 64-bit patterns. The loads and the reading are `IR/Own/Writers.lean`'s
forms for any width, at 64 bits; the store is this module's.

- **The load of element `j / 8`** at byte offset `j` (`ltripleL_loadInt64J` over the stored bytes,
  `ltripleL_loadInt64R` over the array by its values: `ltripleL_loadIntJ`, `ltripleL_loadIntR` at
  64 bits), as the walk meets a `load double` or a `load i64` after a `getelementptr`.
- **The store of element `j / 8`** of a type whose stores write the bytes of `i64`'s
  (`ltripleL_store64R`; `store double` is `ltripleL_storeDoubleR`): of any operand value that is a
  defined 64-bit integer, the array then holds `ys.set (j / 8) (i64D v)` (`ReadsInts.set`).
- **A writer's original statement** from its native contract over a non-empty 64-bit array by its
  values (`triple_of_writer64R`: `triple_of_writerR` at 64 bits): `St.WritesOnlyR` over the array's
  range and `IntArrW` of the result, from `IntArrW` and `Mem.Wf` at the call. From and back to
  `IntArrW` are the generic `own_ownReadsG_of_intArrW` and `intArrW_of_ownReads`, room to an element
  inside a writer's call `WriterInvG.room64` (`IR/Own/Guarded.lean`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- The 64 bits of a value: a defined integer's bits at width 64, `0` otherwise. -/
def i64D : Val → BitVec 64
  | .int _ (.val x) => x.setWidth 64
  | _ => 0

end

section
variable {w : Who}

/-- `i64D` of a defined 64-bit integer is its bits. -/
@[simp] theorem i64D_int64 (x : BitVec 64) : i64D (.int 64 (.val x)) = x := by
  simp [i64D]

/-- A `store double` writes the bytes of the `i64` store of the same bits. -/
theorem encode_double (v : Val) : encode (.fp .double) v = encode (.int 64) v := by
  cases v <;> rfl

/-- **The load of the 64-bit element at byte offset `j` of guarded stored bytes read as 64-bit
values** (`ltripleL_loadIntJ` at 64 bits, alignment 8; the walk's form of a `getelementptr`
result). -/
theorem ltripleL_loadInt64J {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 64)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 64 (globOf s.mem) q bs xs)
    (j : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hj : j / 8 < xs.length) (hj8 : j % 8 = 0) (hL : xs.length = L) :
    LTriple stL (loadInt 64 (.val (q.add j)) 8)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 64 q 8 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 64 (.val (xs.getD (j / 8) 0)) ∧ Φ s ∧ IntsOK m₀ 64 q 8 L acc ∧
        (ownArr q π bs ∗ F) r) QE D :=
  ltripleL_loadIntJ (by decide) Φ hK hR j F QE D hj hj8 hL

/-- **The load of the 64-bit element at byte offset `j` of a guarded array by its values** (the
walk's form; `ltripleL_loadIntR` at 64 bits, alignment 8): it answers element `j / 8`; the array,
`F` and `Φ` are kept; no error. `Φ` keeps the snapshot's global records. -/
theorem ltripleL_loadInt64R {m₀ : Mem} {a : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    (Φ : St → Prop) (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (ys : List (BitVec 64)) (j : Nat) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hj : j / 8 < ys.length) (hj8 : j % 8 = 0) (hL : ys.length = L) :
    LTriple stL (loadInt 64 (.val (a.add j)) 8)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 64 a 8 L acc ∧ (ownReads m₀ 64 a π ys ∗ F) r)
      (fun v _ s _ r => v = .int 64 (.val (ys.getD (j / 8) 0)) ∧ Φ s ∧
        IntsOK m₀ 64 a 8 L acc ∧ (ownReads m₀ 64 a π ys ∗ F) r) QE D :=
  ltripleL_loadIntR (by decide) Φ hB ys j F QE D hj hj8 hL

/-- **The store of a 64-bit element at byte offset `j` of a guarded array by its values**, through
a type `t` whose stores write `i64`'s bytes (full permission, write guards): of any operand value
`v` that is a defined 64-bit integer (`hv`), the array then holds `ys.set (j / 8) (i64D v)`
(`ReadsInts.set`); `F` and `Φ` are kept; no error. -/
theorem ltripleL_store64R {t : Ty} (ht : t.storable = true) (hs : t.storeSize = 8)
    (he : ∀ v, encode t v = encode (.int 64) v) (hadm : ∀ x : BitVec 64, t.admits (.int 64 (.val x)))
    {m₀ : Mem} {a : Ptr} {L : Nat} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 64)) (j : Nat) (v : Val) (F : LProp) (QE : OwnQE) (D : DivPost Event)
    (hj : j / 8 < ys.length) (hj8 : j % 8 = 0) (hL : ys.length = L)
    (hv : v = .int 64 (.val (i64D v))) :
    LTriple stL (memWrite (·.store t (.val (a.add j)) v 8) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 64 a 8 L .write ∧ (ownReads m₀ 64 a Perm.full ys ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 64 a 8 L .write ∧
        (ownReads m₀ 64 a Perm.full (ys.set (j / 8) (i64D v)) ∗ F) r) QE D := by
  subst hL
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 8 := ⟨j / 8, by omega⟩
  have hi8 : i * 8 / 8 = i := by omega
  rw [hi8] at hj ⊢
  suffices key : ∀ bs, LTriple stL (memWrite (·.store t (.val (a.add (i * 8))) v 8) : M Unit)
      (fun _ s _ r => (Φ s ∧ IntsOK m₀ 64 a 8 ys.length .write ∧
        ReadsInts 64 (globOf m₀) a bs ys) ∧ (ownArr a Perm.full bs ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 64 a 8 ys.length .write ∧
        (ownReads m₀ 64 a Perm.full (ys.set i (i64D v)) ∗ F) r) QE D by
    refine (LTriple.exists (A := List Byte) key).pre fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ?_
    obtain ⟨bs, hR, hr⟩ := ownReads_sep.mp hr
    exact ⟨bs, ⟨hΦ, hok, hR⟩, hr⟩
  intro bs
  by_cases hnw : a.off.toNat + bs.length < 2 ^ 64
  · by_cases hlen : bs.length = ys.length * 8
    · have hd : i * 8 + t.storeSize ≤ bs.length := by rw [hs, hlen]; omega
      have h := ltripleL_store_ownArr (t := t) (v := v) (d := i * 8) (a := 8) ht
        (by rw [hv]; exact hadm _) hd hnw
        (fun s => Φ s ∧ IntsOK m₀ 64 a 8 ys.length .write ∧ ReadsInts 64 (globOf m₀) a bs ys)
        (fun s h => by rw [hs]; exact (h.2.1.kept (.of_blocks (hB s h.1))).2 i hj)
        (fun s m h hg => ⟨hkeep s m h.1 hg, h.2⟩) F QE D
      refine h.post fun _ _ _ _ _ ⟨⟨hΦ, hok, hR⟩, hr⟩ => ⟨hΦ, hok, ownReads_sep.mpr ⟨_, ?_, hr⟩⟩
      have hset := hR.set (by decide) hj (i64D v) hnw
      have hev : encode t v = encode (.int 64) (.int 64 (.val (i64D v))) := by
        rw [he]; exact congrArg (encode (.int 64)) hv
      rw [hev, hs]
      exact hset
    · exact LTriple.of_false fun _ _ _ _ h => hlen (by have := h.1.2.2.1; simpa using this)
  · exact LTriple.of_false fun _ _ _ _ h => hnw (by
      have h1 := h.1.2.2.1
      have h2 := h.1.2.1.lt
      simp only [Ty.storeSize_int] at h1 h2
      omega)

/-- **The store of a `double` at byte offset `j` of a guarded 64-bit array by its values**
(`ltripleL_store64R` at `.fp .double`; `llvm_lvcgen`'s form of `store double`). -/
theorem ltripleL_storeDoubleR {m₀ : Mem} {a : Ptr} {L : Nat} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 64)) (j : Nat) (v : Val) (F : LProp) (QE : OwnQE) (D : DivPost Event)
    (hj : j / 8 < ys.length) (hj8 : j % 8 = 0) (hL : ys.length = L)
    (hv : v = .int 64 (.val (i64D v))) :
    LTriple stL (memWrite (·.store (.fp .double) (.val (a.add j)) v 8) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 64 a 8 L .write ∧ (ownReads m₀ 64 a Perm.full ys ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 64 a 8 L .write ∧
        (ownReads m₀ 64 a Perm.full (ys.set (j / 8) (i64D v)) ∗ F) r) QE D :=
  ltripleL_store64R (t := .fp .double) rfl rfl encode_double (fun _ => rfl) Φ hB hkeep ys j v F QE
    D hj hj8 hL hv

/-! ## A writer's original statement -/

/-- **A writer's original statement from its native contract over a guarded 64-bit array by its
values** (`triple_of_writerR` at 64 bits, alignment 8). -/
theorem triple_of_writer64R {α : Type} {x : M α} {P : St → Prop} {a : Ptr}
    {xs ys : List (BitVec 64)} {v₀ : α} {D : DivPost Event} (s₀ : St)
    (h : LTriple stL x (fun _ s _ r => P s ∧ ownReadsG s₀.mem 64 a Perm.full .write 8 xs r)
      (fun v _ s _ r => (v = v₀ ∧ KeptG s₀ s) ∧ ownReadsG s₀.mem 64 a Perm.full .write 8 ys r)
      (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s = s₀ ∧ P s ∧ IntArrW s.mem 64 8 8 a xs ∧ 0 < xs.length ∧
        s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 8))) ∧
      ∀ v o s hi, v = v₀ → St.WritesOnlyR [(a.blk, a.off.toNat, xs.length * 8)] s₀ s →
        IntArrW s.mem 64 8 8 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_writerR s₀ h hPQ

end

end LLVM2Lean.IR.Own
