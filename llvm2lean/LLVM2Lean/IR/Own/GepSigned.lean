import LLVM2Lean.IR.Own.Arr
import LLVM2Lean.IR.Own.StoredInts

/-!
# `getelementptr` with a signed index, and owned arrays below a pointer

`Spec.gep_val64`, the spec of a one-index `getelementptr`, reads the index unsigned
(`i.toNat · allocSize` under `Room`): a negative index, or Clang's `sext i32 → i64` of a negative
`int`, becomes `2⁶⁴ - |i|` and its `Room` guard cannot hold. The semantics reads the index signed
(`idx64`: `(i.signExtend 64).toInt`, `IR/Sem/Gep.lean`), and an `inbounds` step only has to stay
inside the allocated object (LangRef c46feed:12997-13010), before or after the pointer.

- **Pointer arithmetic by a signed offset**: `ptrAddZ p d`, `p` moved by `d` bytes as
  `getelementptr` computes it, with `ptrAddZ_natCast` (a non-negative offset is `Ptr.add`),
  `ptrAddZ_addZ` (two steps in a row) and `ptrAddZ_eq_add`; `ptrBelow e d`, the pointer `d` bytes
  below `e`.
- **The guard** `RoomZ m p d` of a step by `d` bytes, either way, from the room of an array
  (`RoomZ.of_room`, `RoomZ.addZ_of_room` for a second step from the first one's result, and
  `RoomZ.of_below` for a step back into an array below the pointer).
- **The specification** `Spec.gep_sval64`: `getelementptr` without `nuw` by one defined 64-bit
  index, read signed. It has the key of `Spec.gep_val64`, which `vcgen` and the ownership walk take
  first, so it is tagged with neither `@[spec]` nor `@[lspec_pres]` here: a proof selects it. Over
  owned memory (`llvm_lvcgen`, `llvm_lvcs`), for a declaration,
  ```
  attribute [-lspec_pres] Spec.gep_val64 in
  attribute [local lspec_pres] Spec.gep_sval64 in
  theorem blk … := by llvm_lvcgen …
  ```
  (a label attribute removed or added inside a scope is restored at its end); over the whole state
  (`vcgen`), in the call: `vcgen [Spec.gep_sval64, -Spec.gep_val64]`.
- **An owned array below a pointer** (a loop that reads `e[-k]`, `1 ≤ k ≤ L`, from the `L`
  elements just below `e`): the array is owned from `ptrBelow e (L · 4)` (`ownStoredG`, its read
  guards off a snapshot), the room keeps `e` past it (`ptrBelow_off`), the element `e[-k]` is
  element `L - k` (`ptrAddZ_neg_eq`), its load reads it (`ltripleL_loadInt32G_below`, a signed
  index `j`, `-L ≤ j < 0`; `ltripleL_loadInt32G_negIdx` at Clang's index `0 - k`), and a reader's
  state facts give the step's guard (`ReadInvG.roomZ_negIdx`) and the load's verdict
  (`ReadInvG.readsNeg`).
- **An owned array read at a computed offset**: `ltripleL_loadInt32G_eq`, the load of element `k`
  through a pointer equal to `q.add (k · 4)` (two signed steps, `a[i][j]`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-- **`p` moved by a signed byte offset `d`**, wrapping as `getelementptr` computes it
(`BitVec.ofInt 64 (off + d)`). -/
def ptrAddZ (p : Ptr) (d : Int) : Ptr := { p with off := BitVec.ofInt 64 (p.off.toNat + d) }

/-- **The pointer `d` bytes below `e`**: `e` moved by `-d`. -/
def ptrBelow (e : Ptr) (d : Nat) : Ptr := ptrAddZ e (-(d : Int))

section
variable [Who]

/-- **Room for a signed offset `d` from `p`**: the block exists and is not the null block, `p` and
`p + d` are both inside it (`0 ≤ off + d ≤ size`), and both offsets are below 2⁶³ (no signed offset
overflows). The guard of an `inbounds`/`nusw` `getelementptr` by `d` bytes, `d` of either sign
(`Spec.gep_sval64`). -/
def RoomZ (m : Mem) (p : Ptr) (d : Int) : Prop :=
  p.blk ≠ 0 ∧ ∃ k, m.meta? p.blk = some k ∧ p.off.toNat ≤ k.size ∧ p.off.toNat < 2 ^ 63 ∧
    0 ≤ (p.off.toNat : Int) + d ∧ (p.off.toNat : Int) + d ≤ k.size ∧ (p.off.toNat : Int) + d < 2 ^ 63

end

theorem ptrAddZ_blk (p : Ptr) (d : Int) : (ptrAddZ p d).blk = p.blk := rfl

@[simp] theorem ptrAddZ_tags (p : Ptr) (d : Int) : (ptrAddZ p d).tags = p.tags := rfl

@[simp] theorem ptrBelow_blk (e : Ptr) (d : Nat) : (ptrBelow e d).blk = e.blk := rfl

/-- Without wrapping, the offset of `ptrAddZ p d` is the sum. -/
theorem ptrAddZ_off_toNat (p : Ptr) (d : Int) (h0 : 0 ≤ (p.off.toNat : Int) + d)
    (h1 : (p.off.toNat : Int) + d < 2 ^ 64) : ((ptrAddZ p d).off.toNat : Int) = p.off.toNat + d := by
  simp only [ptrAddZ, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt h0 (by omega), Int.toNat_of_nonneg h0]

/-- A non-negative offset is `Ptr.add`. -/
theorem ptrAddZ_natCast (p : Ptr) (n : Nat) : ptrAddZ p n = p.add n := Logic.ofInt_add p n

/-- An offset equal to a natural number is `Ptr.add` of it. -/
theorem ptrAddZ_eq_add (p : Ptr) {d : Int} {n : Nat} (h : d = n) : ptrAddZ p d = p.add n := by
  subst h; exact ptrAddZ_natCast p n

/-- **Two steps in a row**, the first one not wrapping: one step by the sum. -/
theorem ptrAddZ_addZ (p : Ptr) (d e : Int) (h0 : 0 ≤ (p.off.toNat : Int) + d)
    (h1 : (p.off.toNat : Int) + d < 2 ^ 64) : ptrAddZ (ptrAddZ p d) e = ptrAddZ p (d + e) := by
  have h := ptrAddZ_off_toNat p d h0 h1
  simp only [ptrAddZ] at h ⊢
  rw [h, Int.add_assoc]

section
variable {w : Who}

/-- **Room inside an array's bytes**: a step by `0 ≤ d ≤ n` from `p`, with room for `n` bytes. -/
theorem RoomZ.of_room {m : Mem} {p : Ptr} {n : Nat} (h : Room m p n) {d : Int} (h0 : 0 ≤ d)
    (hd : d ≤ n) : RoomZ m p d := by
  obtain ⟨h0', k, hk, h1, h2⟩ := h
  exact ⟨h0', k, hk, by omega, by omega, by omega, by omega, by omega⟩

/-- **A second step from the first one's result** (`a[i][j]`: by `d`, then by `e`, of either
sign), both inside the `n` bytes from `p`. -/
theorem RoomZ.addZ_of_room {m : Mem} {p : Ptr} {n : Nat} (h : Room m p n) {d e : Int}
    (hd0 : 0 ≤ d) (hd : d ≤ n) (he0 : 0 ≤ d + e) (he : d + e ≤ n) : RoomZ m (ptrAddZ p d) e := by
  obtain ⟨h0', k, hk, h1, h2⟩ := h
  have hoff := ptrAddZ_off_toNat p d (by omega) (by omega)
  exact ⟨h0', k, hk, by omega, by omega, by omega, by omega, by omega⟩

/-- **The room of the `n` bytes below `e` keeps `e` past them**: `n ≤ e`'s offset, and the offset
below is the difference (the room keeps it below 2⁶³, so the signed step does not wrap). -/
theorem ptrBelow_off {m : Mem} {e : Ptr} {n : Nat} (h : Room m (ptrBelow e n) n) :
    n ≤ e.off.toNat ∧ (ptrBelow e n).off.toNat + n = e.off.toNat := by
  obtain ⟨-, K, -, h1, h2⟩ := h
  have hp := e.off.isLt
  have he : ((ptrBelow e n).off.toNat : Int) =
      ((e.off.toNat : Int) + -((n : Nat) : Int)) % 18446744073709551616 := by
    simp only [ptrBelow, ptrAddZ, BitVec.toNat_ofInt]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    rfl
  omega

/-- **A step back into the `n · sz` bytes below `e`**, by `j · sz` bytes, `-n ≤ j ≤ 0`, has room. -/
theorem RoomZ.of_below {m : Mem} {e : Ptr} {n sz : Nat} (h : Room m (ptrBelow e (n * sz)) (n * sz))
    {j : Int} (hj0 : -(n : Int) ≤ j) (hj : j ≤ 0) : RoomZ m e (j * sz) := by
  have ho := ptrBelow_off h
  obtain ⟨hb, K, hK, h1, h2⟩ := h
  have hm : -((n : Int) * sz) ≤ j * sz := by
    have := Int.mul_le_mul_of_nonneg_right hj0 (Int.natCast_nonneg sz)
    simpa [Int.neg_mul] using this
  have hm' : j * sz ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hj (Int.natCast_nonneg sz)
  have hns : ((n * sz : Nat) : Int) = (n : Int) * sz := by push_cast; rfl
  exact ⟨hb, K, hK, by omega, by omega, by omega, by omega, by omega⟩

/-- **Element `n - k` of the `n` elements of `sz` bytes below `e`** is `e` moved by `-k · sz`,
`k ≤ n`, when `e` is past them. -/
theorem ptrAddZ_neg_eq {e : Ptr} {n sz k : Nat} (hn : n * sz ≤ e.off.toNat) (hk : k ≤ n) :
    ptrAddZ e (-(k : Int) * sz) = (ptrBelow e (n * sz)).add ((n - k) * sz) := by
  have hp := e.off.isLt
  have hks : k * sz ≤ n * sz := Nat.mul_le_mul_right sz hk
  rw [ptrBelow, ← ptrAddZ_natCast, ptrAddZ_addZ e _ _ (by omega) (by omega), Nat.sub_mul]
  congr 1
  push_cast
  rw [Int.ofNat_sub hks]
  push_cast
  rw [Int.neg_mul]; omega

/-- The signed reading of a 64-bit index: itself, in range for `trunc nsw` and `trunc nuw`. -/
theorem idx64_self (i : BitVec 64) :
    idx64 i = (i.toInt, true, true) := by
  have hlt := BitVec.toInt_lt (x := i)
  have hge := BitVec.le_toInt (x := i)
  have hn := i.isLt
  simp only [idx64, BitVec.signExtend_eq, inI64, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · simp; omega
  · simp; omega

/-- `getelementptr` without `nuw`, one defined 64-bit index `i` read signed, on a pointer with
provenance, under `RoomZ` for its `i · allocSize` bytes: `ptrAddZ p (i · allocSize)`. -/
theorem wp_gep_sval64 (fl : GepFlags) (hnuw : fl.nuw = false) (t : Ty) (p : Ptr) (i : BitVec 64)
    {as : AddrSpace} (Q : PPtr → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hr : RoomZ s.mem p (i.toInt * t.allocSize))
    (hq : Q (.val (ptrAddZ p (i.toInt * t.allocSize))) o s h) :
    wp (gep fl t (.val p) [⟨64, .val i⟩] as) Q E o s h := by
  obtain ⟨h0, k, hk, hle, hlt, hz, hsz, h63⟩ := hr
  unfold gep
  simp only [List.mapM_cons, List.mapM_nil]
  simp only [show (do let a ← some (idx64 i); let b ← (pure [] : Option _); pure (a :: b) :
    Option _) = some [idx64 i] from rfl]
  simp only [idx64_self]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, Logic.gepTerms_one, pure_bind,
    hnuw, Bool.or_false]
  have hno : gepNoOverflow fl [i.toInt * (t.allocSize : Int)]
      [i.toInt % 2 ^ 64 * (t.allocSize : Int)] = true := by
    simp [gepNoOverflow, partialSums, inI64, hnuw]; omega
  have hps : partialSums [i.toInt * (t.allocSize : Int)] = [i.toInt * (t.allocSize : Int)] := by
    simp [partialSums]
  simp only [hno, hps, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0,
    List.foldl_cons, List.foldl_nil, Int.zero_add]
  split
  · rw [M.wp_pure]; exact hq
  · rw [Logic.wp_blockSize_bind, hk]
    simp only [Option.map_some, List.all_cons, List.all_nil, Bool.and_true]
    have c1 : (decide (0 ≤ (p.off.toNat : Int)) && decide ((p.off.toNat : Int) ≤ (k.size : Int))) =
        true := by
      simp; omega
    have c2 : (decide (0 ≤ (p.off.toNat : Int) + i.toInt * (t.allocSize : Int)) &&
        decide ((p.off.toNat : Int) + i.toInt * (t.allocSize : Int) ≤ (k.size : Int))) = true := by
      simp; omega
    simp only [c1, c2, Bool.or_true, Bool.true_or, Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [M.wp_pure]; exact hq

/-- **`getelementptr` by a signed index** (no `nuw`; Clang's `gep inbounds T, ptr %a, i64
%idxprom` after `sext`, or `end[-k]`): on a pointer with provenance `p` and a defined 64-bit index
`i`, read signed, the result is `ptrAddZ p (i · allocSize)` under `RoomZ` for that signed offset,
the guard. Same key as `Spec.gep_val64`, so a proof selects it: over the whole state with
`vcgen [Spec.gep_sval64, -Spec.gep_val64]`; over owned memory for a declaration, with
`attribute [-lspec_pres] Spec.gep_val64 in attribute [local lspec_pres] Spec.gep_sval64 in` (the
module doc). -/
theorem Spec.gep_sval64 (fl : GepFlags) (t : Ty) (p : Ptr) (i : BitVec 64) {as : AddrSpace}
    (Q : PPtr → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (gep fl t (.val p) [⟨64, .val i⟩] as)
      ((fun _ s _ => fl.nuw = false ∧ RoomZ s.mem p (i.toInt * t.allocSize)) ⊓
        Q (.val (ptrAddZ p (i.toInt * t.allocSize)))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_gep_sval64 fl hp.1.1 t p i Q E o s h hp.1.2 hp.2⟩

/-- `0 - k` read signed is `-k`, for `k < 2⁶³`. -/
theorem toInt_zero_sub (k : BitVec 64) (h : k.toNat < 2 ^ 63) :
    (0#64 - k).toInt = -(k.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> omega

end

end LLVM2Lean.IR

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-! ## An owned `i32` array read at a computed or negative offset -/

/-- **The load of element `k` of guarded stored bytes read as `i32` values, through a pointer equal
to `q.add (k · 4)`** (`ltripleL_loadInt32G_ownArr`): for an address the walk computed another way,
such as two signed steps (`a[i][j]`); the equation is given. -/
theorem ltripleL_loadInt32G_eq {m₀ : Mem} {q r : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    {k : Nat} (hr : r = q.add (k * 4)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hk : k < xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt 32 (.val r) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 q 4 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD k 0)) ∧ Φ s ∧ IntsOK m₀ 32 q 4 L acc ∧
        (ownArr q π bs ∗ F) r) QE D := by
  subst hr
  exact ltripleL_loadInt32G_ownArr Φ hK hR k F QE D hk hL

/-- **The load of `e[j]`, `-L ≤ j < 0`, from the `L` guarded `i32`s owned below `e`**
(`ptrBelow e (L · 4)`, their stored bytes read as `xs`): it answers element `L - |j|`; the bytes,
`F` and `Φ` are kept; no error. The room of the guards keeps `e` past the array (`ptrBelow_off`). -/
theorem ltripleL_loadInt32G_below {m₀ : Mem} {e : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) (ptrBelow e (L * 4)) bs xs)
    (j : Int) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hj0 : -(L : Int) ≤ j) (hj : j < 0) (hL : xs.length = L) :
    LTriple stL (loadInt 32 (.val (ptrAddZ e (j * ((4 : Nat) : Int)))) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 (ptrBelow e (L * 4)) 4 L acc ∧
        (ownArr (ptrBelow e (L * 4)) π bs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD (L - j.natAbs) 0)) ∧ Φ s ∧
        IntsOK m₀ 32 (ptrBelow e (L * 4)) 4 L acc ∧ (ownArr (ptrBelow e (L * 4)) π bs ∗ F) r)
      QE D := by
  by_cases hw : L * 4 ≤ e.off.toNat
  · have hj' : j = -(j.natAbs : Int) := by omega
    have he : ptrAddZ e (j * ((4 : Nat) : Int)) = (ptrBelow e (L * 4)).add ((L - j.natAbs) * 4) := by
      rw [hj']; rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact ptrAddZ_neg_eq hw (by omega)
    exact ltripleL_loadInt32G_eq Φ hK hR he F QE D (by omega) hL
  · exact LTriple.of_false fun _ _ _ _ h => hw (ptrBelow_off (h.2.1.room (Nat.le_refl _))).1

/-- **The load of `e[-k]` at Clang's index `0 - k`** (`sub nsw i64 0, %k`), `1 ≤ k ≤ |xs|`, from the
`|xs|` guarded `i32`s owned below `e` (`ltripleL_loadInt32G_below`): it answers `xs[|xs| - k]`. -/
theorem ltripleL_loadInt32G_negIdx {m₀ : Mem} {e : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) (ptrBelow e (L * 4)) bs xs)
    (k : BitVec 64) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hk0 : 0 < k.toNat) (hk : k.toNat ≤ xs.length) (hL : xs.length = L) :
    LTriple stL (loadInt 32 (.val (ptrAddZ e ((0#64 - k).toInt * ((4 : Nat) : Int)))) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 (ptrBelow e (L * 4)) 4 L acc ∧
        (ownArr (ptrBelow e (L * 4)) π bs ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (xs.getD (xs.length - k.toNat) 0)) ∧ Φ s ∧
        IntsOK m₀ 32 (ptrBelow e (L * 4)) 4 L acc ∧ (ownArr (ptrBelow e (L * 4)) π bs ∗ F) r)
      QE D := by
  subst hL
  by_cases hw : xs.length * 4 ≤ e.off.toNat
  · rw [toInt_zero_sub k (by omega)]
    refine (ltripleL_loadInt32G_below Φ hK hR _ F QE D (by omega) (by omega) rfl).post ?_
    intro v _ _ _ _ h
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at h
    exact h
  · exact LTriple.of_false fun _ _ _ _ h => hw (ptrBelow_off (h.2.1.room (Nat.le_refl _))).1

/-! ## A reader's state facts at a step back -/

variable {g : FnId} {s₀ : St} {p : Ptr} {L : Nat} {s : St}

/-- **The guard of the step back to `e[-k]`** (Clang's index `0 - k`, `k ≤ L'`) inside a reader's
call: the array of `L'` guarded `i32`s below `e`, off a snapshot the caller's state keeps, has room
(`RoomZ.of_below`). -/
theorem ReadInvG.roomZ_negIdx {m₀ : Mem} {e : Ptr} {al L' : Nat} {acc : Mem.Access}
    (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ 32 (ptrBelow e (L' * 4)) al L' acc) {k : BitVec 64} (hk : k.toNat ≤ L') :
    RoomZ s.mem e ((0#64 - k).toInt * ((4 : Nat) : Int)) := by
  have hr : Room s.mem (ptrBelow e (L' * 4)) (L' * 4) :=
    (h.kept hK₀).room (hA.room (Nat.le_refl _))
  have ho := ptrBelow_off hr
  have he := e.off.isLt
  rw [toInt_zero_sub k (by omega)]
  exact RoomZ.of_below hr (by omega) (by omega)

/-- **A read through the received pointer moved by any offset passes the policy**, in a loop whose
counter `1 ≤ k ≤ L` shows the array is not empty. -/
theorem ReadInvG.readsNeg (h : ReadInvG g s₀ p L s) {k : BitVec 64} (hk0 : 0 < k.toNat)
    (hk : k.toNat ≤ L) (d : Int) (n : Nat) : PolRead s (ptrAddZ p d) n :=
  polRead_of_passesPtr _ ((h.pass (by omega)).passesPtr rfl rfl)

/-- **The guard of a signed step inside a reader's array**, by `0 ≤ d ≤ 4 L'` bytes from its
start, inside the reader's call: the array's room, off a snapshot the caller's state keeps. The
bounds come bundled, as a hypothesis of the context gives them. -/
theorem ReadInvG.roomZ {m₀ : Mem} {q : Ptr} {al L' : Nat} {acc : Mem.Access}
    (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 32 q al L' acc)
    {d : Int} (hd : 0 ≤ d ∧ d ≤ (L' : Int) * 4) : RoomZ s.mem q d :=
  RoomZ.of_room ((h.kept hK₀).room (hA.room (Nat.le_refl _)) : Room s.mem q (L' * 4)) hd.1
    (by push_cast; exact hd.2)

/-- **The guard of a second signed step** (`a[i][j]`: by `d`, then by `e`), both inside a reader's
array, inside its call. -/
theorem ReadInvG.roomZ_addZ {m₀ : Mem} {q : Ptr} {al L' : Nat} {acc : Mem.Access}
    (h : ReadInvG g s₀ p L s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 32 q al L' acc)
    {d e : Int} (hd : 0 ≤ d ∧ d ≤ (L' : Int) * 4 ∧ 0 ≤ d + e ∧ d + e ≤ (L' : Int) * 4) :
    RoomZ s.mem (ptrAddZ q d) e :=
  RoomZ.addZ_of_room ((h.kept hK₀).room (hA.room (Nat.le_refl _)) : Room s.mem q (L' * 4)) hd.1
    (by push_cast; exact hd.2.1) hd.2.2.1 (by push_cast; exact hd.2.2.2)

/-- **A read through any pointer into the received pointer's block, with its roots, passes the
policy**, for a non-empty array. -/
theorem ReadInvG.readsAt (h : ReadInvG g s₀ p L s) (hL : 0 < L) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) : PolRead s q n :=
  polRead_of_passesPtr _ ((h.pass hL).passesPtr hq hb)

end

end LLVM2Lean.IR.Own
