import LLVM2Lean.IR.Own.Bytes
import LLVM2Lean.IR.Memory.Laws

/-!
# Stored bytes, owned and read as integer values

The whole-state contracts state an array of integers as loads see it (`IntArr`,
`IR/Spec/Mem.lean`); the native contracts own the array's bytes (`ownArr`, `IR/Own/Bytes.lean`).
This module goes from the first to the second, for a reader's contract:

- **Owned bytes from stored bytes** (`own_ownArr`): a range of an alive block holding the bytes
  `bs` owns `ownArr q Perm.full bs`; whatever it holds, it owns its cells (`own_ownOut`).
- **An integer array as loads see it** (`IntArr`) gives its stored bytes, owned and read as its
  values (`own_ownArr_of_intArr`, `ReadsI8`), the block alive (`intArr_meta`), the range's guard
  and room (`rangeOK_of_intArr`). The bytes may be data bytes or the fragments of a stored pointer,
  which an integer load reads as their address bytes (`Mem.resolveByte`): a contract over owned
  data bytes (`ownBytes`) is narrower than `IntArr`; one over stored bytes read as values
  (`ltripleL_loadInt8_ownArr`) is not.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-! ## Owned bytes from stored bytes -/

/-- **A part of the view is owned**: the view's cells of `S` and records of `T`. -/
theorem own_part {m : Mem} {P : LProp} (S : BlockId × Nat → Prop) (T : BlockId → Prop)
    [DecidablePred S] [DecidablePred T]
    (h : P ⟨fun l => if S l then Frag.view (cell? m) l else none,
      fun k => if T k then Frag.view (info? m) k else none⟩) : own P m := by
  refine ⟨_, ⟨fun l => if S l then none else Frag.view (cell? m) l,
    fun k => if T k then none else Frag.view (info? m) k⟩, ⟨fun l => ?_, fun k => ?_⟩, h⟩
  · by_cases hl : S l
    · simp only [hl, ite_true]; exact EJoin.none_left.2 rfl
    · simp only [hl, ite_false]; exact EJoin.none_right.2 rfl
  · by_cases hk : T k
    · simp only [hk, ite_true]; exact EJoin.none_left.2 rfl
    · simp only [hk, ite_false]; exact EJoin.none_right.2 rfl

/-- **Stored bytes are owned in full**: in a memory where `q`'s block is alive and holds the bytes
`bs` from `q`, inside its size, the view owns `ownArr q Perm.full bs`. -/
theorem own_ownArr {m : Mem} {q : Ptr} {bs : List Byte} {k : BlockMeta}
    (hk : m.meta? q.blk = some k) (hl : k.live = .alive) (hs : q.off.toNat + bs.length ≤ k.size)
    (hb : ∀ i (h : i < bs.length), m.contents[(q.blk, q.off.toNat + i)]? = some bs[i]) :
    own (ownArr q Perm.full bs) m := by
  classical
  refine own_part (cellsIn q.blk q.off.toNat bs.length) (· = q.blk)
    ⟨fun l hl' => ?_, fun l hl' => ?_, ?_, fun k' hk' => ?_⟩
  · obtain ⟨l1, l2⟩ := l
    obtain ⟨h1, h2, h3⟩ := hl'
    simp only at h1 h2 h3; subst h1
    have hi : l2 - q.off.toNat < bs.length := by omega
    have hc := hb _ hi
    rw [show q.off.toNat + (l2 - q.off.toNat) = l2 by omega] at hc
    show (if cellsIn q.blk q.off.toNat bs.length (q.blk, l2) then
      Frag.view (cell? m) (q.blk, l2) else none) = _
    rw [ite_eq_left (show cellsIn q.blk q.off.toNat bs.length (q.blk, l2) from ⟨rfl, h2, h3⟩)]
    simp only [Frag.view, cell?_eq, cellOf, hk, show l2 < k.size by omega, ite_true, hc,
      Option.map_some, arrCells, List.getElem?_eq_getElem hi]
  · simp only [hl', ite_false]
  · simp only [ite_true, Frag.view, info?_eq, infoOf, hk, hl, Option.map_some]
  · simp only [hk', ite_false]

/-- **A destination a memory holds, owned**: in a memory where `q`'s block is alive and the
cells `[q, q + n)` lie inside it, the view owns them with what the memory stores there (a byte,
or none), and the block's record. -/
theorem own_ownOut {m : Mem} {q : Ptr} {n : Nat} {k : BlockMeta}
    (hk : m.meta? q.blk = some k) (hl : k.live = .alive) (hs : q.off.toNat + n ≤ k.size) :
    own (ownOut q n fun l => m.contents[l]?) m := by
  classical
  refine own_part (cellsIn q.blk q.off.toNat n) (· = q.blk)
    ⟨fun l hl' => ?_, fun l hl' => ?_, ?_, fun k' hk' => ?_⟩
  · obtain ⟨l1, l2⟩ := l
    obtain ⟨h1, h2, h3⟩ := hl'
    simp only at h1 h2 h3; subst h1
    show (if cellsIn q.blk q.off.toNat n (q.blk, l2) then
      Frag.view (cell? m) (q.blk, l2) else none) = _
    rw [ite_eq_left (show cellsIn q.blk q.off.toNat n (q.blk, l2) from ⟨rfl, h2, h3⟩)]
    simp only [Frag.view, cell?_eq, cellOf, hk, show l2 < k.size by omega, ite_true,
      Option.map_some]
  · simp only [hl', ite_false]
  · simp only [ite_true, Frag.view, info?_eq, infoOf, hk, hl, Option.map_some]
  · simp only [hk', ite_false]

/-! ## An integer array as loads see it -/

/-- A load that succeeds passed the access check and read the bytes. -/
theorem load_ok_check {m : Mem} {t : Ty} {q : Ptr} {a : Nat} {v : Val}
    (h : m.load t (.val q) a = .ok v) :
    ∃ k, m.check q t.storeSize a .read = .ok k ∧
      v = decode t (m.loadBytes t (m.bytesOf k q t.storeSize)) := by
  unfold Mem.load at h
  cases ht : t.storable <;> cases hc : m.check q t.storeSize a .read <;>
    simp_all [bind, Except.bind, pure, Except.pure]

/-- **The block of an `i8` array**: its element loads passed the access check, so the block is
visible and aligned, and they read defined bytes, so it is alive. -/
theorem intArr_meta {m : Mem} {q : Ptr} {xs : List (BitVec 8)} (h : IntArr m 8 1 1 q xs)
    (hne : 0 < xs.length) :
    ∃ k, m.meta? q.blk = some k ∧ k.live = .alive ∧ k.hidden = false ∧ 0 < k.align := by
  obtain ⟨k, hc, hv⟩ := load_ok_check (h.load hne)
  rw [Mem.check_eq_ok_iff] at hc
  obtain ⟨-, hk, hfr, hh, -, -, hal, -⟩ := hc
  simp only [Ptr.add_blk] at hk
  refine ⟨k, hk, ?_, hh, hal.1⟩
  cases hkl : k.live with
  | alive => rfl
  | freed => exact absurd hkl hfr
  | dead =>
    simp [Mem.bytesOf, Mem.loadBytes, loadBytesBy, hkl, Byte.poisons, Byte.poison, IR.decode, PVal.decode,
      Bytes.raw] at hv

/-- **The range of an `i8` array is readable, with room for it** (the caller's `ArrOK` of the
native contracts). -/
theorem rangeOK_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 8)} (h : IntArr m 8 1 1 q xs)
    (hne : 0 < xs.length) : RangeOK (globOf m) q xs.length ∧ Room m q xs.length := by
  obtain ⟨k, hk, -, hh, hal⟩ := intArr_meta h hne
  obtain ⟨h0, k', hk', h1, h2⟩ := h.room (Nat.le_refl _)
  rw [hk] at hk'; cases hk'
  simp only [Nat.mul_one] at h1 h2
  refine ⟨⟨⟨h0, normLive k, ?_, ?_, ?_, ?_, ⟨?_, .inl (Nat.mod_one _)⟩, .inl (Nat.mod_one _)⟩, by omega⟩,
    ⟨h0, k, hk, h1, h2⟩⟩
  · simp only [globOf, Array.getElem?_map]; rw [show m.blocks[q.blk]? = some k from hk]; rfl
  · simpa [normLive] using hh
  · intro hw; cases hw
  · simpa [normLive] using h1
  · simpa [normLive] using hal


/-! ## Stored bytes read as `i8` values -/

/-- **The stored bytes `bs` from `q` read as the `i8` values `xs`**: each byte as an integer load
sees it over the global part `g` (`loadAns`: data bytes as they are, a pointer fragment as its
address byte), and none of them is a fragment of a pointer based on a parameter (`NoArgFrag`), so
no live `captures` refuses the load (`intReadOK_of_ownArr`). -/
def ReadsI8 (g : Glob) (q : Ptr) (bs : List Byte) (xs : List (BitVec 8)) : Prop :=
  bs.length = xs.length ∧ (∀ i (h : i < xs.length),
    loadAns g (.int 8) (q.add i) (arrCells q bs) .alive = .int 8 (.val xs[i])) ∧ NoArgFrag bs

/-- The data bytes of `xs` read as `xs`. -/
theorem readsI8_intBytes (g : Glob) (q : Ptr) (xs : List (BitVec 8))
    (hnw : q.off.toNat + xs.length < 2 ^ 64) : ReadsI8 g q (intBytes 8 xs) xs := by
  have hl : (intBytes 8 xs).length = xs.length := by
    rw [length_intBytes, show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one]
  refine ⟨hl, fun i hi => ?_, NoArgFrag.intBytes 8 xs⟩
  have h := loadAns_arr g (t := .int 8) (q := q) (bs := intBytes 8 xs) (d := i)
    (v := .int 8 (.val xs[i])) rfl (by simp [Ty.admits]) (by rw [hl]; exact hi)
    (by rw [hl]; exact hnw) (by simpa using take_drop_intBytes xs hi)
  exact h

/-- The reading depends on the global part through its blocks only. -/
theorem ReadsI8.congr {g g' : Glob} {q : Ptr} {bs : List Byte} {xs : List (BitVec 8)}
    (h : ReadsI8 g q bs xs) (hb : g'.blocks = g.blocks) : ReadsI8 g' q bs xs := by
  have e : g'.toMem.loadBytes = g.toMem.loadBytes := by
    funext t cs
    simp only [Glob.toMem, hb]
    cases t <;> rfl
  refine ⟨h.1, fun i hi => ?_, h.2.2⟩
  have := h.2.1 i hi
  unfold loadAns at this ⊢
  rw [e]; exact this

/-- **A load of byte `i` of an owned array of stored bytes** (`llvm_lvcgen`'s form, keyed on the
byte offset): from a fact `Φ` on the state that makes the range readable and reads the bytes `bs`
as `xs`, the load answers `xs[i]`; the array, `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadInt8_ownArr {q : Ptr} {π : Perm} {bs : List Byte} {xs : List (BitVec 8)}
    (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → RangeOK (globOf s.mem) q xs.length ∧ ReadsI8 (globOf s.mem) q bs xs)
    (i : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) :
    LTriple stL (loadInt 8 (.val (q.add i)) 1)
      (fun _ s _ r => Φ s ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 8 (.val (xs.getD i 0#8)) ∧ Φ s ∧ (ownArr q π bs ∗ F) r)
      QE D := by
  by_cases hnw : q.off.toNat + xs.length < 2 ^ 64
  · by_cases hlen : bs.length = xs.length
    · have h := ltripleL_load_ownArr (π := π) (t := .int 8) (d := i) (a := 1) rfl
        (by rw [hlen]; exact hi) (by rw [hlen]; exact hnw) Φ
        (fun s hs => (hΦ s hs).1.accessOK_byte hi) F QE D
        (fun s hs => LoadOK.of_int_val ((hΦ s hs).2.2.1 i hi))
      refine ltripleL_loadInt_own (fun _ s _ _ hown => own_elim hown fun _ ⟨_, _, _, _, hP⟩ =>
        intReadOK_of_ownArr (own_ownArr_of_frame hown) (by rw [hlen]; exact hi)
          (by rw [hlen]; exact hnw) (hΦ s hP.1).2.2.2) ?_
      refine h.conseq (fun _ _ _ _ h => h) (fun v _ s _ _ ⟨⟨hv, hs⟩, hr⟩ => ⟨?_, hs, hr⟩)
        (fun _ _ _ _ h => h)
      rw [hv, (hΦ s hs).2.2.1 i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
    · exact LTriple.of_false fun _ s _ _ h => hlen (hΦ s h.1).2.1
  · exact LTriple.of_false fun _ s _ _ h => hnw (hΦ s h.1).1.2

/-- The `n` bytes stored from `q` (`Mem.byteAt`). -/
def storedBytes (m : Mem) (q : Ptr) (n : Nat) : List Byte :=
  (List.range n).map fun i => m.byteAt q.blk (q.off.toNat + i)

/-- **The stored bytes of an `i8` array, owned in full**: in a memory where `q` points to the `i8`
values `xs` as loads see them (`IntArr`), the bytes stored there (`storedBytes`) are owned at
`Perm.full` and read as `xs`, whatever they are (data bytes, or the fragments of a stored
pointer), given that none is a fragment of a pointer based on a parameter (`NoArgFrag`, which
`ReadsI8` asks). -/
theorem own_storedBytes_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 8)}
    (h : IntArr m 8 1 1 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q xs.length)) :
    own (ownArr q Perm.full (storedBytes m q xs.length)) m ∧
      ReadsI8 (globOf m) q (storedBytes m q xs.length) xs := by
  obtain ⟨k, hk, hl, -⟩ := intArr_meta h hne
  let bs := storedBytes m q xs.length
  have hlen : bs.length = xs.length := by simp [bs, storedBytes]
  obtain ⟨-, k', hk', h1, h2⟩ := h.room (Nat.le_refl _)
  rw [hk] at hk'; cases hk'
  simp only [Nat.mul_one] at h1 h2
  have hoff : ∀ i, i < xs.length → (q.add i).off.toNat = q.off.toNat + i := fun i hi =>
    Ptr.add_off_toNat q (by omega)
  -- each element's load read the stored byte
  have hval : ∀ i (hi : i < xs.length), Val.int 8 (.val xs[i]) =
      decode (.int 8) (m.loadBytes (.int 8) [m.byteAt q.blk (q.off.toNat + i)]) := by
    intro i hi
    obtain ⟨k', hc, hv⟩ := load_ok_check (h.load hi)
    rw [Mem.check_eq_ok_iff] at hc
    obtain ⟨-, hk', -⟩ := hc
    simp only [Ptr.add_blk, hk] at hk'
    cases hk'
    simpa only [Mem.bytesOf, hl, reduceCtorEq, ite_false, Mem.readBytes, Nat.mul_one, hoff i hi,
      show (Ty.int 8).storeSize = 1 from rfl, Ptr.add_blk, List.range_one, List.map_cons,
      List.map_nil, Nat.add_zero] using hv
  have hsome : ∀ i (hi : i < xs.length), ∃ b, m.contents[(q.blk, q.off.toNat + i)]? = some b := by
    intro i hi
    cases hb : m.contents[(q.blk, q.off.toNat + i)]? with
    | some b => exact ⟨b, rfl⟩
    | none =>
      have e := hval i hi
      simp [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, hb, Mem.loadBytes, loadBytesBy, IR.decode,
        PVal.decode, Byte.poison, Bytes.raw] at e
  refine ⟨own_ownArr hk hl (by rw [hlen]; omega) fun i hi => ?_, hlen, fun i hi => ?_, hf⟩
  · rw [hlen] at hi
    obtain ⟨b, hb⟩ := hsome i hi
    simp [storedBytes, Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, hb]
  · rw [hval i hi]
    unfold loadAns readOwned
    rw [loadBytes_toMem]
    simp [arrCells, hoff i hi, storedBytes, hi]

/-- The stored bytes of an `i8` array, owned in full, read as its values
(`own_storedBytes_of_intArr`, the bytes left unnamed). -/
theorem own_ownArr_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 8)}
    (h : IntArr m 8 1 1 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q xs.length)) :
    ∃ bs, own (ownArr q Perm.full bs) m ∧ ReadsI8 (globOf m) q bs xs :=
  ⟨_, own_storedBytes_of_intArr h hne hf⟩

end

end LLVM2Lean.IR.Own
