import LLVM2Lean.IR.Own.StoredBytes
import LLVM2Lean.IR.Own.Guarded
import LLVM2Lean.IR.Own.LoopInv

/-!
# Stored bytes read as `iN` values

The width-generic counterpart of `ReadsI8` (`IR/Own/StoredBytes.lean`): an array of `iN` integers
owned as the bytes stored there (`ownArr q π bs`: data bytes, or the fragments of a stored pointer
not based on a parameter, `NoArgFrag`), with a fact on the global part that a load of each
element reads them as its value (`ReadsInts`). A contract over these is as wide as a whole-state
contract over the array as loads see it (`IntArr`), which reads a pointer fragment as its address
byte (`Mem.resolveByte`), with `NoArgFrag` of the bytes; one over owned data bytes (`ownInts`) is
narrower.

- **The reading** (`ReadsInts`), its frame (`ReadsInts.congr`: the global part's blocks only), the
  data bytes of `xs` reading as `xs` (`readsInts_intBytes`), and a store of one element, the
  splice of its data bytes, read as the array with that element set (`ReadsInts.set`).
- **The loads**: element `i` (`ltripleL_loadInt_ownArr`), the `i32` form of a reader's walk with
  its guards in the invariant (`ltripleL_loadInt32_ownArr`), and with its guards read off a
  snapshot, in the walk's normal form of `ownStoredG`: element `i` and element `0` at the array's
  own pointer at any width and alignment (`ltripleL_loadIntG_ownArr`,
  `ltripleL_loadIntG_ownArr_base`), and their `i32` and 64-bit forms (`ltripleL_loadInt32G_ownArr`,
  `ltripleL_loadInt64G_ownArr`, `ltripleL_loadInt64G_ownArr_base`).
- **A guarded reader**: the bytes owned with the elements' guards read off a snapshot
  (`ownStoredG`), and what every block of a reader keeps inside its call (`ReadInvG`), the guards
  and the reading carried from the caller's state (`ReadInvG.kept`, `ReadInvG.readsInts`), room to
  an element (`ReadInvG.room`, and its `i32` and 64-bit forms), a read through the array's pointer
  passing the policy (`ReadInvG.reads`, `ReadInvG.reads_base`).
- **From `IntArr`**: the stored bytes of an array as loads see it, owned in full and read as its
  values (`own_storedInts_of_intArr`; with the read guards, `own_storedIntsG_of_intArr`, and the
  reading, `readsInts_of_intArr`, with their `i32` and 64-bit forms; `llvm_native_leaf` finds the
  `i32` ones here, the 64-bit ones through `IR/Own/Arr64.lean`), and the array's read guards
  (`IntArr.intsOK`).
- **Back to `IntArr` and `IntArrW`**: a load inside an owned array of a well-formed memory
  (`load_of_own`); the owned array with its guards, read as its values, is an array as loads see it
  (`intArr_of_own`), and with its write guards a writable one (`intArrW_of_own`).
- **A writer's original statement** from its native contract over a guarded `i32` array
  (`triple_of_writer32`, the `i32` form of `triple_of_ltripleL_writer`): `St.WritesOnlyR` over the
  array's range and `IntArrW` of the result. The start state's array must hold the data bytes of a
  non-empty `xs`: the contract owns data bytes and the block's record, alive.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **The stored bytes `bs` from `q` read as the `iw` values `xs`**: `bs` holds `|xs|` elements of
`(Ty.int w).storeSize` bytes, and element `i` as an integer load sees it over the global part `g`
(`loadAns`: data bytes as they are, a pointer fragment as its address byte) is `xs[i]`; and none
of `bs` is a fragment of a pointer based on a parameter (`NoArgFrag`), so no live `captures`
refuses the load (`intReadOK_of_ownArr`). -/
def ReadsInts (w : Nat) (g : Glob) (q : Ptr) (bs : List Byte) (xs : List (BitVec w)) : Prop :=
  bs.length = xs.length * (Ty.int w).storeSize ∧ (∀ i (h : i < xs.length),
    loadAns g (.int w) (q.add (i * (Ty.int w).storeSize)) (arrCells q bs) .alive =
      .int w (.val xs[i])) ∧ NoArgFrag bs

end

section
variable {w : Who}

/-- The reading depends on the global part through its blocks only. -/
theorem ReadsInts.congr {wd : Nat} {g g' : Glob} {q : Ptr} {bs : List Byte}
    {xs : List (BitVec wd)} (h : ReadsInts wd g q bs xs) (hb : g'.blocks = g.blocks) :
    ReadsInts wd g' q bs xs := by
  have e : g'.toMem.loadBytes = g.toMem.loadBytes := by
    funext t cs
    simp only [Glob.toMem, hb]
    cases t <;> rfl
  refine ⟨h.1, fun i hi => ?_, h.2.2⟩
  have := h.2.1 i hi
  unfold loadAns at this ⊢
  rw [e]; exact this

/-- The data bytes of `xs` read as `xs`. -/
theorem readsInts_intBytes {wd : Nat} (hw : 0 < wd) (g : Glob) (q : Ptr) (xs : List (BitVec wd))
    (hnw : q.off.toNat + xs.length * (Ty.int wd).storeSize < 2 ^ 64) :
    ReadsInts wd g q (intBytes wd xs) xs := by
  have hl := length_intBytes wd xs
  refine ⟨hl, fun i hi => ?_, NoArgFrag.intBytes wd xs⟩
  have hd : i * (Ty.int wd).storeSize + (Ty.int wd).storeSize ≤ (intBytes wd xs).length := by
    rw [hl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  exact loadAns_arr g (by simp [Ty.storable, hw]) (by simp [Ty.admits]) hd (by rw [hl]; exact hnw)
    (take_drop_intBytes xs hi)

/-- **A load of element `i` of an owned array of stored bytes read as `iw` values**: from a fact
`Φ` on the state that gives the element's access guard, the reading (`ReadsInts`) and no offset
past `2⁶⁴`, the load answers `xs[i]`; the bytes, `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadInt_ownArr {wd : Nat} (hw : 0 < wd) {q : Ptr} {π : Perm} {bs : List Byte}
    {xs : List (BitVec wd)} {i a : Nat} (hi : i < xs.length) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add (i * (Ty.int wd).storeSize))
        (Ty.int wd).storeSize a .read ∧ ReadsInts wd (globOf s.mem) q bs xs ∧
      q.off.toNat + bs.length < 2 ^ 64) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadInt wd (.val (q.add (i * (Ty.int wd).storeSize))) a)
      (fun _ s _ r => Φ s ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int wd (.val xs[i]) ∧ Φ s ∧ (ownArr q π bs ∗ F) r) QE D := by
  by_cases hnw : q.off.toNat + bs.length < 2 ^ 64
  · by_cases hlen : bs.length = xs.length * (Ty.int wd).storeSize
    · have hd : i * (Ty.int wd).storeSize + (Ty.int wd).storeSize ≤ bs.length := by
        rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      have hst : (Ty.int wd).storable = true := by simp [Ty.storable, hw]
      refine ltripleL_loadInt_own (fun _ s _ _ hown => own_elim hown fun _ ⟨_, _, _, _, hP⟩ =>
        intReadOK_of_ownArr (own_ownArr_of_frame hown) hd hnw (hΦ s hP.1).2.1.2.2) ?_
      refine (ltripleL_load_ownArr (π := π) (t := .int wd) hst hd hnw Φ
        (fun s hs => (hΦ s hs).1) F QE D
        (fun s hs => LoadOK.of_int_val ((hΦ s hs).2.1.2.1 i hi))).conseq (fun _ _ _ _ h => h)
        (fun v _ s _ _ ⟨⟨hv, hs⟩, hr⟩ => ⟨?_, hs, hr⟩) (fun _ _ _ _ h => h)
      rw [hv]; exact (hΦ s hs).2.1.2.1 i hi
    · exact LTriple.of_false fun _ s _ _ h => hlen (hΦ s h.1).2.1.1
  · exact LTriple.of_false fun _ s _ _ h => hnw (hΦ s h.1).2.2

/-- **The load of element `i` of an `i32` array of stored bytes, readable and aligned**
(`ltripleL_loadInt_ownArr` at `i32`, its guard from the range; a reader's walk with its guards in
the invariant, as `ltripleL_loadInt32_ownInts`). -/
theorem ltripleL_loadInt32_ownArr {q : Ptr} {π : Perm} {bs : List Byte} {xs : List (BitVec 32)}
    (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → (RangeOK (globOf s.mem) q (xs.length * 4) ∧ AlignOK (globOf s.mem) q 4) ∧
      ReadsInts 32 (globOf s.mem) q bs xs)
    (i : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) :
    LTriple stL (loadInt 32 (.val (q.add (i * 4))) 4)
      (fun _ s _ r => Φ s ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD i 0)) ∧ Φ s ∧ (ownArr q π bs ∗ F) r)
      QE D := by
  have h := ltripleL_loadInt_ownArr (wd := 32) (π := π) (a := 4) (by decide) hi Φ (fun s hs => by
    obtain ⟨⟨hr, hal, hoff⟩, hR⟩ := hΦ s hs
    refine ⟨by simpa using hr.accessOK (d := i * 4) (sz := 4) (by omega) hal (by omega), hR, ?_⟩
    rw [hR.1]; simpa using hr.2) F QE D
  simp only [show (Ty.int 32).storeSize = 4 from rfl] at h
  refine h.post fun v _ _ _ _ ⟨hv, hr⟩ => ⟨?_, hr⟩
  rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]


/-- **A store into an array of stored bytes read as values** (the splice): the element `i` written
with the data bytes of `x` reads as `x`, every other element keeps its bytes and its value. -/
theorem ReadsInts.set {wd : Nat} (hw : 0 < wd) {g : Glob} {q : Ptr} {bs : List Byte}
    {ys : List (BitVec wd)} (h : ReadsInts wd g q bs ys) {i : Nat} (hi : i < ys.length)
    (x : BitVec wd) (hnw : q.off.toNat + bs.length < 2 ^ 64) :
    ReadsInts wd g q (bs.take (i * (Ty.int wd).storeSize) ++ encode (.int wd) (.int wd (.val x)) ++
      bs.drop (i * (Ty.int wd).storeSize + (Ty.int wd).storeSize)) (ys.set i x) := by
  have he : (encode (.int wd) (.int wd (.val x))).length = (Ty.int wd).storeSize :=
    length_encode _ _
  have hlb : bs.length = ys.length * (Ty.int wd).storeSize := h.1
  have hd : i * (Ty.int wd).storeSize + (Ty.int wd).storeSize ≤ bs.length := by
    rw [hlb, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hlen : (bs.take (i * (Ty.int wd).storeSize) ++ encode (.int wd) (.int wd (.val x)) ++
      bs.drop (i * (Ty.int wd).storeSize + (Ty.int wd).storeSize)).length = bs.length := by
    simp only [List.length_append, List.length_take, List.length_drop, he]; omega
  have hnf : NoArgFrag (bs.take (i * (Ty.int wd).storeSize) ++
      encode (.int wd) (.int wd (.val x)) ++
      bs.drop (i * (Ty.int wd).storeSize + (Ty.int wd).storeSize)) := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact h.2.2 b (List.mem_of_mem_take hb)
    · exact argFragByte_of_frag (intBytes_noFrag wd [x] b (by simpa [intBytes] using hb))
    · exact h.2.2 b (List.mem_of_mem_drop hb)
  refine ⟨by rw [hlen, hlb, List.length_set], fun j hj => ?_, hnf⟩
  rw [List.length_set] at hj
  have hjd : j * (Ty.int wd).storeSize + (Ty.int wd).storeSize ≤ bs.length := by
    rw [hlb, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  by_cases hji : i = j
  · subst hji
    rw [List.getElem_set_self]
    refine loadAns_arr g (by simp [Ty.storable, hw]) (by simp [Ty.admits]) (by rw [hlen]; exact hd)
      (by rw [hlen]; exact hnw) ?_
    have htl : (bs.take (i * (Ty.int wd).storeSize)).length = i * (Ty.int wd).storeSize := by
      simp only [List.length_take]; omega
    rw [List.append_assoc, List.drop_left' htl, List.take_left' he]
  · rw [List.getElem_set_ne hji, ← h.2.1 j hj]
    unfold loadAns
    congr 2
    unfold readOwned
    simp only [reduceCtorEq, ite_false]
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    have ho : (q.add (j * (Ty.int wd).storeSize)).off.toNat =
        q.off.toNat + j * (Ty.int wd).storeSize := Ptr.add_off_toNat q (by omega)
    have hsp := getElem?_splice bs (encode (.int wd) (.int wd (.val x)))
      (d := i * (Ty.int wd).storeSize) (by rw [he]; exact hd) (j * (Ty.int wd).storeSize + t)
    rw [he] at hsp
    simp only [arrCells, ho]
    rw [show q.off.toNat + j * (Ty.int wd).storeSize + t - q.off.toNat =
      j * (Ty.int wd).storeSize + t by omega, hsp]
    split
    · rename_i hc
      obtain ⟨h1, h2⟩ := hc
      exfalso
      rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · have := Nat.mul_le_mul_right (Ty.int wd).storeSize (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right (Ty.int wd).storeSize (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this
        omega
    · rfl

/-! ## Guarded stored bytes -/

/-- **The load of element `i` of guarded stored bytes read as `iw` values**, any width and
alignment (a reader's walk with its guards read off a snapshot `m₀` whose guards the state keeps,
`GuardsKept`; the reading a fact `Φ` gives): it answers `xs[i]`; the bytes, the guards, `F` and `Φ`
are kept; no error. In the walk's normal form of
`Φ s ∧ (ownStoredG m₀ wd q π acc al L bs ∗ F) r`. -/
theorem ltripleL_loadIntG_ownArr {wd : Nat} (hw : 0 < wd) {m₀ : Mem} {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al L : Nat} {bs : List Byte} {xs : List (BitVec wd)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts wd (globOf s.mem) q bs xs)
    (i : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt wd (.val (q.add (i * (Ty.int wd).storeSize))) al)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ wd q al L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int wd (.val (xs.getD i 0)) ∧ Φ s ∧ IntsOK m₀ wd q al L acc ∧
        (ownArr q π bs ∗ F) r) QE D := by
  subst hL
  have h := ltripleL_loadInt_ownArr (π := π) (a := al) hw hi
    (fun s => Φ s ∧ IntsOK m₀ wd q al xs.length acc) (fun s hs => by
      have hok := hs.2.kept (hK s hs.1)
      refine ⟨AccessOK.toRead' (hok.elem hi), hR s hs.1, ?_⟩
      rw [(hR s hs.1).1]
      have := hok.lt
      omega) F QE D
  refine h.conseq (fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ⟨⟨hΦ, hok⟩, hr⟩)
    (fun v _ _ _ _ ⟨hv, ⟨hΦ, hok⟩, hr⟩ => ⟨?_, hΦ, hok, hr⟩) (fun _ _ _ _ h => h)
  rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The load of element `0` at the array's own pointer** (`ltripleL_loadIntG_ownArr` at `0`): a
reader's load of its first element through its parameter, before any `getelementptr`. -/
theorem ltripleL_loadIntG_ownArr_base {wd : Nat} (hw : 0 < wd) {m₀ : Mem} {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al L : Nat} {bs : List Byte} {xs : List (BitVec wd)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts wd (globOf s.mem) q bs xs)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (h0 : 0 < xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt wd (.val q) al)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ wd q al L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int wd (.val (xs.getD 0 0)) ∧ Φ s ∧ IntsOK m₀ wd q al L acc ∧
        (ownArr q π bs ∗ F) r) QE D := by
  have h := ltripleL_loadIntG_ownArr (π := π) (acc := acc) (al := al) hw Φ hK hR 0 F QE D h0 hL
  rwa [Nat.zero_mul, Ptr.add_zero] at h

/-- **The load of element `i` of a guarded `i32` array at alignment 4**, as the walk meets it
(`ltripleL_loadIntG_ownArr`). -/
theorem ltripleL_loadInt32G_ownArr {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    (i : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt 32 (.val (q.add (i * 4))) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 q 4 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD i 0)) ∧ Φ s ∧ IntsOK m₀ 32 q 4 L acc ∧
        (ownArr q π bs ∗ F) r) QE D :=
  ltripleL_loadIntG_ownArr (by decide) Φ hK hR i F QE D hi hL

/-- **The load of element `i` of a guarded 64-bit array at alignment 8**, as a `load i64` or a
`load double` (`IR/Own/Arr64.lean`) reaches the walk (`ltripleL_loadIntG_ownArr`). -/
theorem ltripleL_loadInt64G_ownArr {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 64)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 64 (globOf s.mem) q bs xs)
    (i : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt 64 (.val (q.add (i * 8))) 8)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 64 q 8 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 64 (.val (xs.getD i 0)) ∧ Φ s ∧ IntsOK m₀ 64 q 8 L acc ∧
        (ownArr q π bs ∗ F) r) QE D :=
  ltripleL_loadIntG_ownArr (by decide) Φ hK hR i F QE D hi hL

/-- **The load of element `0` of a guarded 64-bit array at alignment 8**, at the array's own
pointer (`ltripleL_loadIntG_ownArr_base`). -/
theorem ltripleL_loadInt64G_ownArr_base {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access}
    {L : Nat} {bs : List Byte} {xs : List (BitVec 64)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 64 (globOf s.mem) q bs xs)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (h0 : 0 < xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt 64 (.val q) 8)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 64 q 8 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 64 (.val (xs.getD 0 0)) ∧ Φ s ∧ IntsOK m₀ 64 q 8 L acc ∧
        (ownArr q π bs ∗ F) r) QE D :=
  ltripleL_loadIntG_ownArr_base (by decide) Φ hK hR F QE D h0 hL

end

section
variable [Who]

/-- **Guarded stored bytes of `L` `iw` integers**: the bytes `bs` stored from `q`, whatever they
are, owned at `π` (`ownArr`), with the guards of the `L` elements for the access `acc` at alignment
`al`, read off the snapshot `m₀` (`IntsOK`). What they read as is a fact on the state
(`ReadsInts`). -/
def ownStoredG (m₀ : Mem) (w : Nat) (q : Ptr) (π : Perm) (acc : Mem.Access) (al L : Nat)
    (bs : List Byte) : LProp :=
  fun r => IntsOK m₀ w q al L acc ∧ ownArr q π bs r

/-- **What every block of a reader keeps** inside the call of `g` from `s₀`, its array guarded
(`ownStoredG`): the state inside the call, unchanged (`InCallKept`), and for a non-empty array the
reads through `p` passing the activations (`ArgPassR`). The guards are the resource's; the
caller's state carries them, and what the bytes read as, to the current state (`ReadInvG.kept`,
`ReadInvG.readsInts`). -/
structure ReadInvG (g : FnId) (s₀ : St) (p : Ptr) (L : Nat) (s : St) : Prop where
  inK : InCallKept g s₀ s
  pass : 0 < L → ArgPassR 0 false p s

end

attribute [lvcgen_unfold] ownStoredG

section
variable {w : Who}

variable {g : FnId} {s₀ : St} {p : Ptr} {L : Nat} {s : St}

theorem ReadInvG.top (h : ReadInvG g s₀ p L s) : TopFrameEmpty s.mem := h.inK.frame

theorem ReadInvG.globBlocks (h : ReadInvG g s₀ p L s) :
    (globOf s.mem).blocks = (globOf s₀.mem).blocks :=
  globOf_blocks_congr h.inK.blocks

/-- The guards of a snapshot the caller's state keeps hold inside the call. -/
theorem ReadInvG.kept {m₀ : Mem} (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem) :
    GuardsKept m₀ s.mem :=
  hK₀.trans (.of_blocks h.globBlocks)

/-- What the caller's bytes read as, inside the call. -/
theorem ReadInvG.readsInts {wd : Nat} {q : Ptr} {bs : List Byte} {xs : List (BitVec wd)}
    (h : ReadInvG g s₀ p L s) (hR₀ : ReadsInts wd (globOf s₀.mem) q bs xs) :
    ReadsInts wd (globOf s.mem) q bs xs :=
  hR₀.congr h.globBlocks

/-- Room to element `i` of a guarded array of `iw` integers inside the call (`getelementptr`),
at the stride `(Ty.int wd).storeSize`. -/
theorem ReadInvG.room {m₀ : Mem} {wd : Nat} {q : Ptr} {al L' : Nat} {acc : Mem.Access}
    (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ wd q al L' acc)
    {i : BitVec 64} (hi : i.toNat < L') : Room s.mem q (i.toNat * (Ty.int wd).storeSize) :=
  (h.kept hK₀).room (hA.room (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)))

/-- Room to element `i` of a guarded `i32` array inside the call (`ReadInvG.room`). -/
theorem ReadInvG.room32 {m₀ : Mem} {q : Ptr} {al L' : Nat} {acc : Mem.Access}
    (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 32 q al L' acc)
    {i : BitVec 64} (hi : i.toNat < L') : Room s.mem q (i.toNat * 4) :=
  h.room hK₀ hA hi

/-- Room to element `i` of a guarded 64-bit array inside the call (`ReadInvG.room`). -/
theorem ReadInvG.room64 {m₀ : Mem} {q : Ptr} {al L' : Nat} {acc : Mem.Access}
    (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 64 q al L' acc)
    {i : BitVec 64} (hi : i.toNat < L') : Room s.mem q (i.toNat * 8) :=
  h.room hK₀ hA hi

/-- A read through `p` passes the policy. -/
theorem ReadInvG.reads {i : BitVec 64} (h : ReadInvG g s₀ p L s) (hi : i.toNat < L)
    (k n : Nat) : PolRead s (p.add k) n :=
  polRead_of_passesPtr _ ((h.pass (by omega)).passesPtr rfl rfl)

/-- A read through the array's own pointer passes the policy, for a non-empty array. -/
theorem ReadInvG.reads_base (h : ReadInvG g s₀ p L s) (h0 : 0 < L) (n : Nat) : PolRead s p n :=
  polRead_of_passesPtr _ ((h.pass h0).passesPtr rfl rfl)

/-! ## From an integer array as loads see it -/

/-- A successful access check is the access guard on the global part. -/
theorem AccessOK.of_check_acc {m : Mem} {q : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (h : m.check q n a acc = .ok k) : AccessOK (globOf m) q n a acc := by
  obtain ⟨h0, hk, -, hh, hw, hsz, hal, hoff, -⟩ := Mem.check_eq_ok_iff.mp h
  refine ⟨h0, normLive k, ?_, hh, fun he => (hw he).2, hsz, hal, hoff⟩
  simp only [globOf, Array.getElem?_map]
  rw [show m.blocks[q.blk]? = some k from hk]
  rfl

/-- **The read guards of an integer array as loads see it** (`IntArr`): room and every element's
read guard (its load passed the access check). -/
theorem IntArr.intsOK {m : Mem} {wd al : Nat} {q : Ptr} {xs : List (BitVec wd)}
    (h : IntArr m wd (Ty.int wd).storeSize al q xs) : IntsOK m wd q al xs.length .read :=
  ⟨h.1, fun i hi => by
    obtain ⟨k, hc, -⟩ := load_ok_check (h.load hi)
    exact AccessOK.of_check_acc hc⟩

/-- **The write guards of a writable integer array** (`IntArrW`): room and every element's write
guard (its write check passed). -/
theorem IntArrW.intsOK {m : Mem} {wd al : Nat} {q : Ptr} {xs : List (BitVec wd)}
    (h : IntArrW m wd (Ty.int wd).storeSize al q xs) : IntsOK m wd q al xs.length .write :=
  ⟨h.1.1, fun i hi => let ⟨_, hk⟩ := h.2 i hi; AccessOK.of_check hk⟩

/-- Bytes that decode to defined bits hold no poison byte. -/
theorem poison_not_mem_of_raw {bs : List Byte} {v : Nat} (h : Bytes.raw bs = some (v, 0)) :
    Byte.poison ∉ bs := by
  induction bs generalizing v with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | frag | unspec => simp at h
    | bits x pm =>
      simp only [Bytes.raw_bits, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨r1, r2⟩, hr, -, hpm⟩ := h
      have hp : pm.toNat = 0 := by omega
      have hr2 : r2 = 0 := by omega
      subst hr2
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, ih hr⟩
      simp only [Byte.poison, Byte.bits.injEq] at he
      rw [← he.2] at hp
      simp at hp

/-- An integer load's answer that is a value read no poison byte. -/
theorem poison_not_mem_of_decode {wd : Nat} {bs : List Byte} {x : BitVec wd}
    (h : Val.int wd (.val x) = decode (.int wd) bs) : Byte.poison ∉ bs := by
  simp only [IR.decode, Val.int.injEq, true_and] at h
  unfold PVal.decode at h
  split at h
  · exact poison_not_mem_of_raw ‹_›
  · cases h

/-- The bytes a load of `sz` bytes at `d` reads in the stored bytes of `[q, q + n)`, as the
memory holds them. -/
theorem readOwned_storedBytes (m : Mem) {q : Ptr} {n d sz : Nat} (hd : d + sz ≤ n)
    (ho : (q.add d).off.toNat = q.off.toNat + d) :
    readOwned (q.add d) sz (arrCells q (storedBytes m q n)) .alive =
      m.readBytes q.blk (q.off.toNat + d) sz := by
  unfold readOwned Mem.readBytes
  simp only [reduceCtorEq, ite_false]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  simp only [arrCells, ho, storedBytes]
  rw [show q.off.toNat + d + j - q.off.toNat = d + j by omega, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some, Nat.add_assoc]

/-- **The stored bytes of an integer array, owned in full**: in a memory where `q` points to the
`iw` values `xs` as loads see them (`IntArr`, `w > 0`, not empty), the bytes stored there
(`storedBytes`) are owned at `Perm.full` and read as `xs`: data bytes, or the fragments of a stored
pointer not based on a parameter (`hf`). An integer load of a parameter-based pointer's fragments
may be refused (`IntReadOK`, `IR/Spec/Inst.lean`), so the reading asks `NoArgFrag`, the shortcut
of that obligation that names no activation (`IR/Own/Bytes.lean`). -/
theorem own_storedInts_of_intArr {wd al : Nat} (hw : 0 < wd) {m : Mem} {q : Ptr}
    {xs : List (BitVec wd)} (h : IntArr m wd (Ty.int wd).storeSize al q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * (Ty.int wd).storeSize))) :
    own (ownArr q Perm.full (storedBytes m q (xs.length * (Ty.int wd).storeSize))) m ∧
      ReadsInts wd (globOf m) q (storedBytes m q (xs.length * (Ty.int wd).storeSize)) xs := by
  have hsz : 0 < (Ty.int wd).storeSize := by simp only [Ty.storeSize_int]; omega
  generalize hS : (Ty.int wd).storeSize = sz at h hsz
  obtain ⟨-, k, hk, h1, h2⟩ := h.room (Nat.le_refl _)
  have hoff : ∀ d, d ≤ xs.length * sz → (q.add d).off.toNat = q.off.toNat + d := fun d hd =>
    Ptr.add_off_toNat q (by omega)
  -- each element's load read the stored bytes, alive
  have hval : ∀ i (hi : i < xs.length), k.live ≠ .dead ∧ Val.int wd (.val xs[i]) =
      decode (.int wd) (m.loadBytes (.int wd) (m.readBytes q.blk (q.off.toNat + i * sz) sz)) := by
    intro i hi
    obtain ⟨k', hc, hv⟩ := load_ok_check (h.load hi)
    rw [Mem.check_eq_ok_iff] at hc
    obtain ⟨-, hk', -⟩ := hc
    simp only [Ptr.add_blk, hk] at hk'
    cases hk'
    rw [hS] at hv
    have hio : (q.add (i * sz)).off.toNat = q.off.toNat + i * sz :=
      hoff _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hi))
    by_cases hd : k.live = .dead
    · exfalso
      have := poison_not_mem_of_decode hv
      simp only [Mem.bytesOf, hd, ite_true, Mem.loadBytes, loadBytesBy, List.map_replicate] at this
      exact this (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    · refine ⟨hd, ?_⟩
      simpa only [Mem.bytesOf, hd, ite_false, Ptr.add_blk, hio] using hv
  have hlive : k.live = .alive := by
    obtain ⟨hd, -⟩ := hval 0 hne
    cases hkl : k.live with
    | alive => rfl
    | dead => exact absurd hkl hd
    | freed =>
      obtain ⟨k', hc, -⟩ := load_ok_check (h.load hne)
      rw [Mem.check_eq_ok_iff] at hc
      obtain ⟨-, hk', hfr, -⟩ := hc
      simp only [Ptr.add_blk, hk] at hk'
      cases hk'
      exact absurd hkl hfr
  -- every byte of the range is present
  have hsome : ∀ d (hd : d < xs.length * sz),
      ∃ b, m.contents[(q.blk, q.off.toNat + d)]? = some b := by
    intro d hd
    have hi : d / sz < xs.length := by
      rw [Nat.div_lt_iff_lt_mul hsz]; exact hd
    have hj : d % sz < sz := Nat.mod_lt _ hsz
    have hnp := poison_not_mem_of_decode (hval _ hi).2
    cases hb : m.contents[(q.blk, q.off.toNat + d)]? with
    | some b => exact ⟨b, rfl⟩
    | none =>
      exfalso
      apply hnp
      simp only [Mem.loadBytes, loadBytesBy, Mem.readBytes, List.map_map, List.mem_map, List.mem_range]
      refine ⟨d % sz, hj, ?_⟩
      have e : q.off.toNat + d / sz * sz + d % sz = q.off.toNat + d := by
        have := Nat.div_add_mod d sz
        rw [Nat.mul_comm] at this
        omega
      simp only [Function.comp, e, Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, hb,
        Option.getD_none]
      rfl
  have hlen : (storedBytes m q (xs.length * sz)).length = xs.length * sz := by simp [storedBytes]
  refine ⟨own_ownArr hk hlive (by rw [hlen]; omega) fun d hd => ?_, by rw [hS]; exact hlen,
    fun i hi => ?_, by rw [← hS]; exact hf⟩
  · rw [hlen] at hd
    obtain ⟨b, hb⟩ := hsome d hd
    simp [storedBytes, Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, hb]
  · have hi' : i * sz + sz ≤ xs.length * sz := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [hS, (hval i hi).2]
    unfold loadAns
    rw [hS, loadBytes_toMem, readOwned_storedBytes m hi' (hoff _ (by omega))]


/-! ## Back to an integer array as loads see it -/

/-- **A load inside an owned array** of a well-formed memory, with the element's read guard: it
answers the owned bytes as the load reads them (`load_of_cells` at the array's bytes). -/
theorem load_of_own {m : Mem} {q : Ptr} {π : Perm} {bs : List Byte} {t : Ty} {d a : Nat}
    (ht : t.storable = true) (hwf : m.Wf) (ho : own (ownArr q π bs) m)
    (hd : d + t.storeSize ≤ bs.length) (hnw : q.off.toNat + bs.length < 2 ^ 64)
    (hG : AccessOK (globOf m) (q.add d) t.storeSize a .read) :
    m.load t (.val (q.add d)) a = .ok (loadAns (globOf m) t (q.add d) (arrCells q bs) .alive) :=
  load_of_cells (n := bs.length) (f := arrCells q bs) ht hwf ho hd hnw hG

/-- **An owned array read as `iw` values is an integer array as loads see it** (`IntArr`), in a
well-formed memory with the elements' guards. -/
theorem intArr_of_own {wd al : Nat} (hw : 0 < wd) {m : Mem} {q : Ptr} {π : Perm} {bs : List Byte}
    {acc : Mem.Access} {xs : List (BitVec wd)} (hwf : m.Wf) (ho : own (ownArr q π bs) m)
    (hok : IntsOK m wd q al xs.length acc) (hR : ReadsInts wd (globOf m) q bs xs) :
    IntArr m wd (Ty.int wd).storeSize al q xs := by
  refine ⟨hok.1, fun i hi => ?_⟩
  have hd : i * (Ty.int wd).storeSize + (Ty.int wd).storeSize ≤ bs.length := by
    rw [hR.1, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  rw [load_of_own (by simp [Ty.storable, hw]) hwf ho hd (by have := hok.lt; rw [hR.1]; omega)
    (AccessOK.toRead' (hok.elem hi)), hR.2.1 i hi]

/-- **An owned array with its write guards is a writable integer array** (`IntArrW`): the loads,
and each element's write check (the owned record alive). -/
theorem intArrW_of_own {wd al : Nat} (hw : 0 < wd) {m : Mem} {q : Ptr} {π : Perm}
    {bs : List Byte} {xs : List (BitVec wd)} (hwf : m.Wf) (ho : own (ownArr q π bs) m)
    (hok : IntsOK m wd q al xs.length .write) (hR : ReadsInts wd (globOf m) q bs xs) :
    IntArrW m wd (Ty.int wd).storeSize al q xs := by
  refine ⟨intArr_of_own hw hwf ho hok hR, fun i hi => ?_⟩
  obtain ⟨b, c, hj, hb⟩ := ho
  have hinfo : infoOf m q.blk = some .alive := Res.info_of_join (μ := Mem) hj hb.2.2.1
  obtain ⟨k, -, -, hck⟩ := check_of_guard (hok.elem hi) hinfo (by decide) (fun _ => rfl)
  exact ⟨k, hck⟩

/-- **A writer's original statement from its native contract over a guarded `i32` array**
(`triple_of_ltripleL_writer`; `llvm_from_native`'s writer form). The native contract, at a caller
state `s₀`, from its pure facts `P` owns the array `xs` at `a` in full with its write guards read off
`s₀`'s memory (`ownIntsG s₀.mem`) and gives it back holding `ys`, the caller its stack and records
(`KeptG s₀`). Read as a whole-state triple: from each start state of `Φ`, which is `s₀` and gives
`P`, the array as loads see it, writable (`IntArrW`), and `Mem.Wf`, the call returns `v₀`, writes
nothing outside the array's range and keeps the caller's stack (`St.WritesOnlyR`), and the array
holds `ys` (`IntArrW`); these give `Ψ`. Besides `Mem.Wf`, the reading asks the array's bytes to be
the data bytes of `xs`, not empty: the contract owns data bytes and the block's record, alive, which
`IntArrW` does not give of a stored pointer's fragments or of an empty array. -/
theorem triple_of_writer32 {α : Type} {x : M α} {P : St → Prop} {a : Ptr}
    {xs ys : List (BitVec 32)} {v₀ : α} {D : DivPost Event} (s₀ : St)
    (h : LTriple stL x (fun _ s _ r => P s ∧ ownIntsG s₀.mem 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = v₀ ∧ KeptG s₀ s) ∧ ownIntsG s₀.mem 32 a Perm.full .write 4 ys r)
      (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s = s₀ ∧ P s ∧ IntArrW s.mem 32 4 4 a xs ∧
        (0 < xs.length ∧ storedBytes s.mem a (xs.length * 4) = intBytes 32 xs) ∧ s.mem.Wf) ∧
      ∀ v o s hi, v = v₀ → St.WritesOnlyR [(a.blk, a.off.toNat, xs.length * 4)] s₀ s →
        IntArrW s.mem 32 4 4 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) := by
  refine triple_of_ltripleL_writer (q := a) (bs := intBytes 32 xs) (bs' := intBytes 32 ys)
    (A := fun _ s _ => (s = s₀ ∧ P s) ∧ IntsOK s₀.mem 32 a 4 xs.length .write)
    (B := fun v _ s _ => (v = v₀ ∧ KeptG s₀ s) ∧ IntsOK s₀.mem 32 a 4 ys.length .write)
    (h.conseq (fun _ _ _ _ ⟨⟨⟨_, hp⟩, hok⟩, hr⟩ => ⟨hp, hok, hr⟩)
      (fun _ _ _ _ _ ⟨hB, hok, hr⟩ => ⟨⟨hB, hok⟩, hr⟩) (fun _ _ _ _ h => h)) ?_ ?_
  · intro o s hi hΦ
    obtain ⟨rfl, hp, hW, ⟨hne, hD⟩, hwf⟩ := hPQ.1 o s hi hΦ
    refine ⟨hwf, ⟨⟨rfl, hp⟩, intsOK_iff_arrW.2 (ArrW.of_intArrW hW)⟩, ?_⟩
    have := (own_storedInts_of_intArr (wd := 32) (by decide) hW.1 hne
      (by rw [show (Ty.int 32).storeSize = 4 from rfl, hD]; exact NoArgFrag.intBytes 32 xs)).1
    rwa [show (Ty.int 32).storeSize = 4 from rfl, hD] at this
  · intro o s hi hΦ v o' s' hi' ⟨⟨hv, hk⟩, hok⟩
    obtain ⟨rfl, -⟩ := hPQ.1 o s hi hΦ
    refine ⟨hk.blocks, fun hw' ho hwo => hPQ.2 v o' s' hi' hv
      ⟨by simpa [length_intBytes] using hwo, hk.toStackKept⟩ ?_⟩
    exact intArrW_of_own (wd := 32) (by decide) hw' ho (hok.kept hk.guardsKept)
      (readsInts_intBytes (by decide) _ _ _ (by have := hok.lt; omega))

/-- **The stored bytes of an `iw` array, owned in full with their read guards**, the guards read
off the same memory (`own_storedInts_of_intArr`, `IntArr.intsOK`). -/
theorem own_storedIntsG_of_intArr {wd al : Nat} (hw : 0 < wd) {m : Mem} {q : Ptr}
    {xs : List (BitVec wd)} (h : IntArr m wd (Ty.int wd).storeSize al q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * (Ty.int wd).storeSize))) :
    own (ownStoredG m wd q Perm.full .read al xs.length
      (storedBytes m q (xs.length * (Ty.int wd).storeSize))) m :=
  own_mono (fun _ hr => ⟨IntArr.intsOK h, hr⟩) (own_storedInts_of_intArr hw h hne hf).1

/-- The stored bytes of an `iw` array read as its values. -/
theorem readsInts_of_intArr {wd al : Nat} (hw : 0 < wd) {m : Mem} {q : Ptr}
    {xs : List (BitVec wd)} (h : IntArr m wd (Ty.int wd).storeSize al q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * (Ty.int wd).storeSize))) :
    ReadsInts wd (globOf m) q (storedBytes m q (xs.length * (Ty.int wd).storeSize)) xs :=
  (own_storedInts_of_intArr hw h hne hf).2

/-- `own_storedIntsG_of_intArr` for an `i32` array at alignment 4. -/
theorem own_storedInts32G_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 32)}
    (h : IntArr m 32 4 4 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * 4))) :
    own (ownStoredG m 32 q Perm.full .read 4 xs.length (storedBytes m q (xs.length * 4))) m :=
  own_storedIntsG_of_intArr (by decide) h hne hf

/-- `readsInts_of_intArr` for an `i32` array at alignment 4. -/
theorem readsInts32_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 32)}
    (h : IntArr m 32 4 4 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * 4))) :
    ReadsInts 32 (globOf m) q (storedBytes m q (xs.length * 4)) xs :=
  readsInts_of_intArr (by decide) h hne hf

/-- `own_storedIntsG_of_intArr` for a 64-bit array at alignment 8. -/
theorem own_storedInts64G_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 64)}
    (h : IntArr m 64 8 8 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * 8))) :
    own (ownStoredG m 64 q Perm.full .read 8 xs.length (storedBytes m q (xs.length * 8))) m :=
  own_storedIntsG_of_intArr (by decide) h hne hf

/-- `readsInts_of_intArr` for a 64-bit array at alignment 8. -/
theorem readsInts64_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 64)}
    (h : IntArr m 64 8 8 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q (xs.length * 8))) :
    ReadsInts 64 (globOf m) q (storedBytes m q (xs.length * 8)) xs :=
  readsInts_of_intArr (by decide) h hne hf

end

section
variable {w : Who}

/-- Guarded stored bytes owned: the guards, and the bytes owned. -/
theorem own_ownStoredG_of {m₀ m : Mem} {wd : Nat} {q : Ptr} {π : Perm} {acc : Mem.Access}
    {al L : Nat} {bs : List Byte} (hok : IntsOK m₀ wd q al L acc) (h : own (ownArr q π bs) m) :
    own (ownStoredG m₀ wd q π acc al L bs) m :=
  own_mono (fun _ hr => ⟨hok, hr⟩) h

end

instance [Who] (wd : Nat) (g : Glob) (q : Ptr) (bs : List Byte) (xs : List (BitVec wd)) :
    Decidable (ReadsInts wd g q bs xs) :=
  inferInstanceAs (Decidable (bs.length = xs.length * (Ty.int wd).storeSize ∧
    (∀ i (h : i < xs.length),
    loadAns g (.int wd) (q.add (i * (Ty.int wd).storeSize)) (arrCells q bs) .alive =
      .int wd (.val xs[i])) ∧ NoArgFrag bs))

-- guarded stored bytes a block holds, their guards decided on the concrete memory
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  exact own_ownStoredG_of (by decide +kernel) (own_ownArr_of_holds (by decide +kernel)))

-- an `i32` array's stored bytes owned with their read guards, and read as its values, from the
-- array as loads see it (`IntArr`) and a non-empty fact (`using`); the 64-bit forms' closers are
-- `IR/Own/Arr64.lean`'s
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  first
  | exact own_storedInts32G_of_intArr ‹_› ‹_› ‹_›
  | exact readsInts32_of_intArr ‹_› ‹_› ‹_›)

end LLVM2Lean.IR.Own
