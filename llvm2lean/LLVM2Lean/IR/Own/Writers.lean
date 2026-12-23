import LLVM2Lean.IR.Own.StoredInts

/-!
# Writers over stored bytes

A writer's contract over data bytes (`ownIntsG`) asks more than a whole-state writable array
(`IntArrW`) gives: an array whose bytes are the fragments of a stored pointer reads as its address
bytes, so `IntArrW` holds there and data bytes do not. This module states a writer's array the way
a reader's is stated (`IR/Own/StoredInts.lean`), as the bytes stored there read as values, so that
`IntArrW` gives the contract's precondition with `Mem.Wf` and `NoArgFrag` of the stored bytes. The
last is needed because an integer load of the fragments of a pointer based on a parameter may be
refused (`IntReadOK`, `IR/Spec/Inst.lean`), which `IntArrW` does not exclude; `NoArgFrag` is the
shortcut of that obligation that names no activation (`IR/Own/Bytes.lean`).

- **The array by its values** (`ownReads m₀ w q π ys`): some bytes stored from `q`, owned at `π`,
  that the global part of the snapshot `m₀` reads as the `iw` values `ys` (`ReadsInts`). Indexed by
  the values, so a loop's invariant names the values it has written and the walk matches a load or
  a store against the resource; the bytes stay hidden. With the guards of the elements
  (`ownReadsG`, the counterpart of `ownIntsG`). Data bytes are such an array
  (`ownReadsG_of_ownIntsG`).
- **A store into it** (`ReadsInts.set`, `IR/Own/StoredInts.lean`): the stored element reads as its
  value, the others keep their bytes. **The load** of an element at a byte offset in the walk's
  form, at any width (`ltripleL_loadIntJ` over the stored bytes, `ltripleL_loadIntR` over the array
  by its values; at `i32`, `ltripleL_loadInt32J`, `ltripleL_loadInt32R`), and **the store** of an
  `i32` element (`ltripleL_storeInt32R`), from a fact on the state that keeps the snapshot's global
  records (`(globOf s.mem).blocks = (globOf m₀).blocks`, which the call's own invariant `InCallG`
  gives). The 64-bit forms are `IR/Own/Writers64.lean`'s.
- **From and back to `IntArrW`**, at any width: a non-empty writable array owned by its stored
  bytes (`own_ownReadsG_of_intArrW`, its write guards `IntArrW.intsOK`), and an owned array read as
  values is writable (`intArrW_of_ownReads`).
- **A writer's original statement** from its native contract over a non-empty array by its values,
  at any width (`triple_of_writerR`; at `i32`, `triple_of_writer32R`): `St.WritesOnlyR` over the
  array's range and `IntArrW` of the result, from `IntArrW`, `Mem.Wf` and `NoArgFrag` at the
  call. The frame's reading is `triple_of_ltripleL_writerE`, the form of
  `triple_of_ltripleL_writer` whose end bytes are not named. Beside a precise resource the
  contract gives back as it was (a second array a caller passes to a reader),
  `triple_of_writer32RS`, through `triple_of_ltripleL_writerS`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **An array of `iw` integers by its values**: some bytes stored from `q`, owned at `π`
(`ownArr`) that the global part of the snapshot `m₀` reads as `ys` (`ReadsInts`: data bytes, or
the fragments of a stored pointer not based on a parameter, read as their address bytes). -/
def ownReads (m₀ : Mem) (w : Nat) (q : Ptr) (π : Perm) (ys : List (BitVec w)) : LProp :=
  fun r => ∃ bs, ReadsInts w (globOf m₀) q bs ys ∧ ownArr q π bs r

/-- **A guarded array of `iw` integers by its values**: `ownReads` with the guards of every
element for the access `acc` at alignment `al`, read off the snapshot `m₀` (`IntsOK`); the
counterpart of `ownIntsG`. -/
def ownReadsG (m₀ : Mem) (w : Nat) (q : Ptr) (π : Perm) (acc : Mem.Access) (al : Nat)
    (ys : List (BitVec w)) : LProp :=
  fun r => IntsOK m₀ w q al ys.length acc ∧ ownReads m₀ w q π ys r

end

attribute [lvcgen_unfold] ownReadsG

section
variable {w : Who}

/-- The array by its values, apart: some bytes read as the values, owned. -/
theorem ownReads_sep {m₀ : Mem} {wd : Nat} {q : Ptr} {π : Perm} {ys : List (BitVec wd)}
    {F : LProp} {r : MemInst.LRes} :
    (ownReads m₀ wd q π ys ∗ F) r ↔ ∃ bs, ReadsInts wd (globOf m₀) q bs ys ∧ (ownArr q π bs ∗ F) r :=
  ⟨fun h => by
    obtain ⟨bs, h⟩ := SepTactic.exists_sep.mp h
    exact ⟨bs, SepTactic.pure_sep.mp h⟩,
   fun ⟨bs, hR, h⟩ => SepTactic.exists_sep.mpr ⟨bs, SepTactic.pure_sep.mpr ⟨hR, h⟩⟩⟩

/-- The array by its values over another snapshot with the same global records. -/
theorem ownReads_congr {m₀ m₁ : Mem} {wd : Nat} {q : Ptr} {π : Perm} {ys : List (BitVec wd)}
    (hB : (globOf m₁).blocks = (globOf m₀).blocks) {r : MemInst.LRes}
    (h : ownReads m₀ wd q π ys r) : ownReads m₁ wd q π ys r :=
  let ⟨bs, hR, hb⟩ := h
  ⟨bs, hR.congr hB, hb⟩

/-- **Data bytes are an array by its values**: a guarded array of `iw` integers (`ownIntsG`) is
the guarded array by its values (`readsInts_intBytes`). -/
theorem ownReadsG_of_ownIntsG {m₀ : Mem} {wd : Nat} (hw : 0 < wd) {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al : Nat} {ys : List (BitVec wd)} {r : MemInst.LRes}
    (h : ownIntsG m₀ wd q π acc al ys r) : ownReadsG m₀ wd q π acc al ys r :=
  ⟨h.1, intBytes wd ys, readsInts_intBytes hw _ q ys (by have := h.1.lt; omega), h.2⟩

/-- Guarded data bytes owned are a guarded array by its values, owned. -/
theorem own_ownReadsG_of {m₀ m : Mem} {wd : Nat} (hw : 0 < wd) {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al : Nat} {ys : List (BitVec wd)} (hok : IntsOK m₀ wd q al ys.length acc)
    (h : own (ownInts wd q π ys) m) : own (ownReadsG m₀ wd q π acc al ys) m :=
  own_mono (fun _ hr => ownReadsG_of_ownIntsG hw ⟨hok, hr⟩) h

/-- **The load of the `iw` integer at byte offset `j` of guarded stored bytes read as `iw` values**
(`ltripleL_loadIntG_ownArr` keyed on the byte offset, `llvm_lvcgen`'s form of a `getelementptr`
result): it answers element `j / sz`, `sz` the integer's store size. -/
theorem ltripleL_loadIntJ {wd : Nat} (hw : 0 < wd) {m₀ : Mem} {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al L : Nat} {bs : List Byte} {xs : List (BitVec wd)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts wd (globOf s.mem) q bs xs)
    (j : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hj : j / (Ty.int wd).storeSize < xs.length)
    (hjs : j % (Ty.int wd).storeSize = 0) (hL : xs.length = L) :
    LTriple stL (loadInt wd (.val (q.add j)) al)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ wd q al L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int wd (.val (xs.getD (j / (Ty.int wd).storeSize) 0)) ∧ Φ s ∧
        IntsOK m₀ wd q al L acc ∧ (ownArr q π bs ∗ F) r) QE D := by
  have hsz : 0 < (Ty.int wd).storeSize := by simp only [Ty.storeSize_int]; omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i * (Ty.int wd).storeSize :=
    ⟨j / (Ty.int wd).storeSize, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hjs)).symm⟩
  rw [Nat.mul_div_cancel i hsz] at hj ⊢
  exact ltripleL_loadIntG_ownArr hw Φ hK hR i F QE D hj hL

/-- **The load of the `iw` integer at byte offset `j` of a guarded array by its values**
(`llvm_lvcgen`'s form): it answers element `j / sz`, `sz` the integer's store size; the array, `F`
and `Φ` are kept; no error. `Φ` keeps the snapshot's global records, so the guards and the reading
hold in the current state. -/
theorem ltripleL_loadIntR {wd : Nat} (hw : 0 < wd) {m₀ : Mem} {a : Ptr} {π : Perm}
    {acc : Mem.Access} {al L : Nat} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (ys : List (BitVec wd)) (j : Nat) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hj : j / (Ty.int wd).storeSize < ys.length) (hjs : j % (Ty.int wd).storeSize = 0)
    (hL : ys.length = L) :
    LTriple stL (loadInt wd (.val (a.add j)) al)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ wd a al L acc ∧ (ownReads m₀ wd a π ys ∗ F) r)
      (fun v _ s _ r => v = .int wd (.val (ys.getD (j / (Ty.int wd).storeSize) 0)) ∧ Φ s ∧
        IntsOK m₀ wd a al L acc ∧ (ownReads m₀ wd a π ys ∗ F) r) QE D := by
  refine (LTriple.exists (A := List Byte) fun bs => (ltripleL_loadIntJ hw (π := π) (acc := acc)
      (al := al) (bs := bs) (fun s => Φ s ∧ ReadsInts wd (globOf m₀) a bs ys)
      (fun s h => .of_blocks (hB s h.1)) (fun s h => h.2.congr (hB s h.1)) j F QE D hj hjs
      hL).post
    fun _ _ _ _ _ ⟨hv, ⟨hΦ, hR⟩, hok, hr⟩ => ⟨hv, hΦ, hok, ownReads_sep.mpr ⟨bs, hR, hr⟩⟩).pre
    fun _ _ _ _ ⟨hΦ, hok, hr⟩ => by
      obtain ⟨bs, hR, hr⟩ := ownReads_sep.mp hr
      exact ⟨bs, ⟨hΦ, hR⟩, hok, hr⟩

/-- **The load of the `i32` at byte offset `j` of guarded stored bytes read as `i32` values**
(`ltripleL_loadIntJ` at `i32`, alignment 4). -/
theorem ltripleL_loadInt32J {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    (j : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hj : j / 4 < xs.length) (hj4 : j % 4 = 0) (hL : xs.length = L) :
    LTriple stL (loadInt 32 (.val (q.add j)) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 q 4 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD (j / 4) 0)) ∧ Φ s ∧ IntsOK m₀ 32 q 4 L acc ∧
        (ownArr q π bs ∗ F) r) QE D :=
  ltripleL_loadIntJ (by decide) Φ hK hR j F QE D hj hj4 hL

/-- **The load of the `i32` at byte offset `j` of a guarded array by its values** (`llvm_lvcgen`'s
form; `ltripleL_loadIntR` at `i32`, alignment 4): it answers element `j / 4`. -/
theorem ltripleL_loadInt32R {m₀ : Mem} {a : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    (Φ : St → Prop) (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (ys : List (BitVec 32)) (j : Nat) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hj : j / 4 < ys.length) (hj4 : j % 4 = 0) (hL : ys.length = L) :
    LTriple stL (loadInt 32 (.val (a.add j)) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L acc ∧ (ownReads m₀ 32 a π ys ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (ys.getD (j / 4) 0)) ∧ Φ s ∧
        IntsOK m₀ 32 a 4 L acc ∧ (ownReads m₀ 32 a π ys ∗ F) r) QE D :=
  ltripleL_loadIntR (by decide) Φ hB ys j F QE D hj hj4 hL

/-- **The store of an `i32` at byte offset `j` of a guarded array by its values** (full
permission, write guards; `llvm_lvcgen`'s form): of any operand value `v` that is a defined `i32`
(`hv`), the array then holds `ys.set (j / 4) (i32D v)` (`ReadsInts.set`); `F` and `Φ` are kept; no
error. -/
theorem ltripleL_storeInt32R {m₀ : Mem} {a : Ptr} {L : Nat} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 32)) (j : Nat) (v : Val) (F : LProp) (QE : OwnQE) (D : DivPost Event)
    (hj : j / 4 < ys.length) (hj4 : j % 4 = 0) (hL : ys.length = L)
    (hv : v = .int 32 (.val (i32D v))) :
    LTriple stL (memWrite (·.store (.int 32) (.val (a.add j)) v 4) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L .write ∧ (ownReads m₀ 32 a Perm.full ys ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L .write ∧
        (ownReads m₀ 32 a Perm.full (ys.set (j / 4) (i32D v)) ∗ F) r) QE D := by
  subst hL
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 4 := ⟨j / 4, by omega⟩
  have hi4 : i * 4 / 4 = i := by omega
  rw [hi4] at hj ⊢
  suffices key : ∀ bs, LTriple stL (memWrite (·.store (.int 32) (.val (a.add (i * 4))) v 4) :
      M Unit)
      (fun _ s _ r => (Φ s ∧ IntsOK m₀ 32 a 4 ys.length .write ∧
        ReadsInts 32 (globOf m₀) a bs ys) ∧ (ownArr a Perm.full bs ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 ys.length .write ∧
        (ownReads m₀ 32 a Perm.full (ys.set i (i32D v)) ∗ F) r) QE D by
    refine (LTriple.exists (A := List Byte) key).pre fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ?_
    obtain ⟨bs, hR, hr⟩ := ownReads_sep.mp hr
    exact ⟨bs, ⟨hΦ, hok, hR⟩, hr⟩
  intro bs
  by_cases hnw : a.off.toNat + bs.length < 2 ^ 64
  · by_cases hlen : bs.length = ys.length * 4
    · have hd : i * 4 + (Ty.int 32).storeSize ≤ bs.length := by
        show i * 4 + 4 ≤ bs.length
        rw [hlen]; omega
      have h := ltripleL_store_ownArr (t := .int 32) (v := v) (d := i * 4) (a := 4)
        (by decide) (by rw [hv]; rfl) hd hnw
        (fun s => Φ s ∧ IntsOK m₀ 32 a 4 ys.length .write ∧ ReadsInts 32 (globOf m₀) a bs ys)
        (fun s h => (h.2.1.kept (.of_blocks (hB s h.1))).2 i hj)
        (fun s m h hg => ⟨hkeep s m h.1 hg, h.2⟩) F QE D
      refine h.post fun _ _ _ _ _ ⟨⟨hΦ, hok, hR⟩, hr⟩ => ⟨hΦ, hok, ownReads_sep.mpr ⟨_, ?_, hr⟩⟩
      have hs := hR.set (by decide) hj (i32D v) hnw
      rw [hv] at hs ⊢
      exact hs
    · exact LTriple.of_false fun _ _ _ _ h => hlen (by have := h.1.2.2.1; simpa using this)
  · exact LTriple.of_false fun _ _ _ _ h => hnw (by
      have h1 := h.1.2.2.1
      have h2 := h.1.2.1.lt
      simp only [Ty.storeSize_int] at h1 h2
      omega)

/-- A pointer with `a`'s block and offset is `a` with its own roots. -/
theorem Ptr.eq_retag {a b : Ptr} (hb : b.blk = a.blk) (ho : b.off = a.off) :
    b = { a with tags := b.tags } := by
  cases a; cases b; simp_all

/-- **The load of the first `i32` of a guarded array by its values, through a pointer with the
array's block and offset and any roots that keep its anchors** (`llvm_lvcgen`'s form): a
parameter's pointer, which the entry rooted (`Ptr.masksKept_argRoot`), reads what the caller's
array holds (`Ptr.eq_retag`, `IntsOK.retag`); two parameters on one array read it alike. As
`ltripleL_loadInt32R` at offset 0. -/
theorem ltripleL_loadInt32At {m₀ : Mem} {a : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    (Φ : St → Prop) (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (ys : List (BitVec 32)) (b : Ptr) (hb : b.blk = a.blk) (ho : b.off = a.off)
    (hm : a.MasksKept b) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (h0 : 0 < ys.length) (hL : ys.length = L) :
    LTriple stL (loadInt 32 (.val b) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L acc ∧ (ownReads m₀ 32 a π ys ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (ys.getD 0 0)) ∧ Φ s ∧
        IntsOK m₀ 32 a 4 L acc ∧ (ownReads m₀ 32 a π ys ∗ F) r) QE D := by
  by_cases hI : IntsOK m₀ 32 a 4 L acc
  · have h := ltripleL_loadInt32R (a := { a with tags := b.tags }) (π := π) (acc := acc) Φ hB ys 0
      F QE D (by simpa using h0) rfl hL
    rw [Ptr.add_zero] at h
    rw [Ptr.eq_retag hb ho]
    exact (h.pre fun _ _ _ _ ⟨hΦ, _, hr⟩ => ⟨hΦ, hI.retag rfl rfl hm, hr⟩).post
      fun _ _ _ _ _ ⟨hv, hΦ, _, hr⟩ => ⟨hv, hΦ, hI, hr⟩
  · exact LTriple.of_false fun _ _ _ _ h => hI h.2.1

/-- **The store of the first `i32` of a guarded array by its values, through a pointer with the
array's block and offset and any roots** (`llvm_lvcgen`'s form): as `ltripleL_storeInt32R` at
offset 0, at `b`'s own roots, which keep the array's anchors (the guards read no other root). -/
theorem ltripleL_storeInt32At {m₀ : Mem} {a : Ptr} {L : Nat} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 32)) (b : Ptr) (hb : b.blk = a.blk) (ho : b.off = a.off)
    (hm : a.MasksKept b) (v : Val)
    (F : LProp) (QE : OwnQE) (D : DivPost Event) (h0 : 0 < ys.length) (hL : ys.length = L)
    (hv : v = .int 32 (.val (i32D v))) :
    LTriple stL (memWrite (·.store (.int 32) (.val b) v 4) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L .write ∧ (ownReads m₀ 32 a Perm.full ys ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L .write ∧
        (ownReads m₀ 32 a Perm.full (ys.set 0 (i32D v)) ∗ F) r) QE D := by
  by_cases hI : IntsOK m₀ 32 a 4 L .write
  · have h := ltripleL_storeInt32R (a := { a with tags := b.tags }) Φ hB hkeep ys 0 v F QE D
      (by simpa using h0) rfl hL hv
    rw [Ptr.add_zero] at h
    rw [Ptr.eq_retag hb ho]
    exact (h.pre fun _ _ _ _ ⟨hΦ, _, hr⟩ => ⟨hΦ, hI.retag rfl rfl hm, hr⟩).post
      fun _ _ _ _ _ ⟨hΦ, _, hr⟩ => ⟨hΦ, hI, hr⟩
  · exact LTriple.of_false fun _ _ _ _ h => hI h.2.1

/-! ## From and back to a whole-state writable array -/

/-- **A non-empty writable array of `iw` integers, owned by its stored bytes**: in a memory where
`q` points to the writable integers `xs` (`IntArrW`, not empty), the bytes stored there are owned in
full, read as `xs`, with the write guards read off the same memory. -/
theorem own_ownReadsG_of_intArrW {m : Mem} {wd al : Nat} {q : Ptr} {xs : List (BitVec wd)}
    (h : IntArrW m wd (Ty.int wd).storeSize al q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * (Ty.int wd).storeSize)))
    (hw : 0 < wd := by decide) : own (ownReadsG m wd q Perm.full .write al xs) m := by
  have ho := own_storedInts_of_intArr hw h.1 hne hf
  exact own_mono (fun _ hr => ⟨IntArrW.intsOK h, _, ho.2, hr⟩) ho.1

/-- **An owned array of `iw` integers by its values, with its write guards, is writable**
(`IntArrW`), in a well-formed memory that keeps the snapshot's global records. -/
theorem intArrW_of_ownReads {m₀ m : Mem} {wd al : Nat} {q : Ptr} {π : Perm}
    {ys : List (BitVec wd)} (hwf : m.Wf) (ho : own (ownReadsG m₀ wd q π .write al ys) m)
    (hB : (globOf m).blocks = (globOf m₀).blocks) (hw : 0 < wd := by decide) :
    IntArrW m wd (Ty.int wd).storeSize al q ys := by
  obtain ⟨b, c, hj, hok, bs, hR, hb⟩ := ho
  exact intArrW_of_own hw hwf ⟨b, c, hj, hb⟩ (hok.kept (.of_blocks hB)) (hR.congr hB)

/-! ## A writer's original statement -/

/-- **A writer's original statement from its native contract over a guarded array of `iw`
integers by its values** (`llvm_from_native`'s writer form for any width). The native contract, at a
caller state `s₀`, from its pure facts `P` owns the array `xs` at `a` by its values in full with its
write guards, both read off `s₀`'s memory (`ownReadsG s₀.mem`), and gives it back holding `ys`, the
caller its stack and records (`KeptG s₀`). Read as a whole-state triple: from each start state of
`Φ`, which is `s₀` and gives `P`, the array as loads see it, writable and not empty (`IntArrW`, its
elements `sz` bytes apart, `sz` the integer's store size), `Mem.Wf` and that the array's stored
bytes hold no fragment of a pointer based on a parameter (`NoArgFrag`), the call returns `v₀`,
writes nothing outside the array's range and keeps the caller's stack (`St.WritesOnlyR`), and the
array holds `ys` (`IntArrW`); these give `Ψ`. -/
theorem triple_of_writerR {α : Type} {x : M α} {P : St → Prop} {wd al : Nat} {a : Ptr}
    {xs ys : List (BitVec wd)} {v₀ : α} {D : DivPost Event} (s₀ : St)
    (h : LTriple stL x (fun _ s _ r => P s ∧ ownReadsG s₀.mem wd a Perm.full .write al xs r)
      (fun v _ s _ r => (v = v₀ ∧ KeptG s₀ s) ∧ ownReadsG s₀.mem wd a Perm.full .write al ys r)
      (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s = s₀ ∧ P s ∧ IntArrW s.mem wd (Ty.int wd).storeSize al a xs ∧
        0 < xs.length ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem a (xs.length * (Ty.int wd).storeSize))) ∧
      ∀ v o s hi, v = v₀ →
        St.WritesOnlyR [(a.blk, a.off.toNat, xs.length * (Ty.int wd).storeSize)] s₀ s →
        IntArrW s.mem wd (Ty.int wd).storeSize al a ys → Ψ v o s hi)
    (hw : 0 < wd := by decide) :
    Triple x Φ Ψ (EΦ, D) := by
  refine triple_of_ltripleL_writerE (q := a)
    (bs := storedBytes s₀.mem a (xs.length * (Ty.int wd).storeSize))
    (A := fun _ s _ => (s = s₀ ∧ P s) ∧ IntsOK s₀.mem wd a al xs.length .write ∧
      ReadsInts wd (globOf s₀.mem) a (storedBytes s₀.mem a (xs.length * (Ty.int wd).storeSize)) xs)
    (B := fun v _ s _ => v = v₀ ∧ KeptG s₀ s)
    (R := ownReadsG s₀.mem wd a Perm.full .write al ys)
    (h.conseq (fun _ _ _ _ ⟨⟨⟨_, hp⟩, hok, hR⟩, hr⟩ => ⟨hp, hok, _, hR, hr⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    (fun _ ⟨_, bs', _, hb⟩ => ⟨bs', hb⟩) ?_ ?_
  · intro o s hi hΦ
    obtain ⟨rfl, hp, hW, hne, hwf, hf⟩ := hPQ.1 o s hi hΦ
    have ho := own_storedInts_of_intArr hw hW.1 hne hf
    exact ⟨hwf, ⟨⟨rfl, hp⟩, IntArrW.intsOK hW, ho.2⟩, ho.1⟩
  · intro o s hi hΦ v o' s' hi' ⟨hv, hk⟩
    obtain ⟨rfl, -⟩ := hPQ.1 o s hi hΦ
    refine ⟨hk.blocks, fun hw' ho hwo => hPQ.2 v o' s' hi' hv
      ⟨by simpa [storedBytes] using hwo, hk.toStackKept⟩ ?_⟩
    exact intArrW_of_ownReads hw' ho hk.blocks hw

/-- **A writer's original statement from its native contract over a guarded `i32` array by its
values** (`triple_of_writerR` at `i32`, alignment 4; `llvm_from_native`'s first writer form). -/
theorem triple_of_writer32R {α : Type} {x : M α} {P : St → Prop} {a : Ptr}
    {xs ys : List (BitVec 32)} {v₀ : α} {D : DivPost Event} (s₀ : St)
    (h : LTriple stL x (fun _ s _ r => P s ∧ ownReadsG s₀.mem 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = v₀ ∧ KeptG s₀ s) ∧ ownReadsG s₀.mem 32 a Perm.full .write 4 ys r)
      (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s = s₀ ∧ P s ∧ IntArrW s.mem 32 4 4 a xs ∧ 0 < xs.length ∧
        s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))) ∧
      ∀ v o s hi, v = v₀ → St.WritesOnlyR [(a.blk, a.off.toNat, xs.length * 4)] s₀ s →
        IntArrW s.mem 32 4 4 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_writerR s₀ h hPQ

/-- **A writer's original statement with a second resource given back**
(`triple_of_writer32R` beside a precise `S`, `triple_of_ltripleL_writerS`): the native contract
owns the array `xs` at `a` by its values in full with its write guards beside `S`, and gives the
array back holding `ys` and `S` as it was, the caller its stack and records (`KeptG s₀`). Read as a
whole-state triple: each start state of `Φ` is `s₀`, gives `P`, `Mem.Wf`, and owns the array beside
`S`; the call returns `v₀`, writes nothing outside the array's range and keeps the caller's stack
(`St.WritesOnlyR`), and the array holds `ys` (`IntArrW`). A caller's own contract that passes a
second array to a reader is of this shape (B2's `add_then_sum`). -/
theorem triple_of_writer32RS {α : Type} {x : M α} {P : St → Prop} {a : Ptr}
    {xs ys : List (BitVec 32)} {v₀ : α} {S : LProp} {D : DivPost Event} (s₀ : St)
    (h : LTriple stL x
      (fun _ s _ r => P s ∧ (ownReadsG s₀.mem 32 a Perm.full .write 4 xs ∗ S) r)
      (fun v _ s _ r => (v = v₀ ∧ KeptG s₀ s) ∧
        (ownReadsG s₀.mem 32 a Perm.full .write 4 ys ∗ S) r)
      (fun _ _ _ _ => False) D)
    (hS : ∀ r r', S r → S r' → r = r')
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s = s₀ ∧ P s ∧ s.mem.Wf ∧
        own (ownReadsG s₀.mem 32 a Perm.full .write 4 xs ∗ S) s.mem) ∧
      ∀ v o s hi, v = v₀ → St.WritesOnlyR [(a.blk, a.off.toNat, xs.length * 4)] s₀ s →
        IntArrW s.mem 32 4 4 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) := by
  refine triple_of_ltripleL_writerS (d := a) (n := xs.length * 4)
    (P := ownReadsG s₀.mem 32 a Perm.full .write 4 xs)
    (A := fun _ s _ => P s) (B := fun v _ s _ => v = v₀ ∧ KeptG s₀ s)
    (R := ownReadsG s₀.mem 32 a Perm.full .write 4 ys) h ?_ hS
    (fun _ ⟨_, _, _, hb⟩ => ⟨Perm.full, hb.2.2.1⟩) ?_ ?_
  · rintro _ ⟨-, bs, hR, hb⟩
    refine ⟨Perm.full, arrCells a bs, ?_⟩
    have hl : bs.length = xs.length * 4 := hR.1
    rw [← hl]; exact hb
  · intro o s hi hΦ
    obtain ⟨-, hp, hwf, ho⟩ := hPQ.1 o s hi hΦ
    exact ⟨hwf, hp, ho⟩
  · intro o s hi hΦ v o' s' hi' ⟨hv, hk⟩
    obtain ⟨rfl, -⟩ := hPQ.1 o s hi hΦ
    exact ⟨hk.blocks, fun hw' ho hwo =>
      hPQ.2 v o' s' hi' hv ⟨hwo, hk.toStackKept⟩ (intArrW_of_ownReads hw' ho hk.blocks)⟩

end

-- a guarded array by its values a block holds: its data bytes, decided on the concrete memory
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  exact own_ownReadsG_of (by decide) (by decide +kernel) (own_ownArr_of_holds (by decide +kernel)))

-- the caller's writable integer array (any width), non-empty by a fact of the context (`using`),
-- owned by its stored bytes with its write guards
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  exact own_ownReadsG_of_intArrW ‹_› ‹_›)

end LLVM2Lean.IR.Own
