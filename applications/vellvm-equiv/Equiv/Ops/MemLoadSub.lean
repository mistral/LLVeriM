import Equiv.Ops.MemLoad
/-!
# `load` of a non-byte-sized integer under `MemRel μ`

A load of `iN` with `N % 8 ≠ 0` (`i1` included) reads `⌈N/8⌉` bytes.
* Vellvm (`memory_bytes_to_int`, `Vellvm/Semantics/MemoryBytes.lean:427`) reads them with
  `concat_bytes_Z_mixed`, which keeps only the low `N % 8` bits of the top byte, "whatever wrote
  it": the excess bits, data or poison, are dropped.
* LLVM2Lean (`PVal.decode`, `LLVM2Lean/IR/Memory/Encode.lean:70`) reads the bytes' raw data and
  mask and gives poison when a poison bit is anywhere among them, or when the data is not below
  `2^N` (`trunc nuw`, LangRef c46feed:12474-12479).

The two agree when the excess bits of the top byte are zero on LLVM2Lean's side, data and mask
(`ExcessZero`), or when a poison bit is set below `N` (both poison). Where they are not, the sides
differ: a non-zero excess data bit is D-0012
(Vellvm truncates, LLVM2Lean poison), an excess poison bit is D-0016 (Vellvm defined, LLVM2Lean
poison). `load_agree_subbyte` is stated under `ExcessZero`; `load_subbyte_excess_poison` shows
that LLVM2Lean gives poison exactly where it fails.
-/
open Vellvm.Semantics.MemoryBytes
open Vellvm.Utils.ListUtil
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Ops
open Equiv.Bridge

/-- Vellvm's `take` is `List.take`. -/
theorem vtake_eq {A : Type} : ∀ (n : N) (l : List A), Vellvm.Utils.ListUtil.take n l = l.take n.toNat
  | _, [] => by unfold Vellvm.Utils.ListUtil.take; simp
  | n, x :: l => by
    unfold Vellvm.Utils.ListUtil.take
    by_cases h : n.toNat = 0
    · have : N.eqb N0 n = true := by
        rw [Equiv.Bridge.Num.N_eqb_toNat]; simp [h]
      simp [this, h]
    · have : N.eqb N0 n = false := by
        rw [Equiv.Bridge.Num.N_eqb_toNat]; simp; show ¬ (0 = n.toNat); omega
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [vtake_eq, Equiv.Bridge.Num.N_pred_toNat]
      obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk]; simp

/-- `x % 2^n = 0` iff the low `n` bits of `x` are clear. -/
theorem mod_two_pow_eq_zero_iff (x n : Nat) :
    x % 2 ^ n = 0 ↔ ∀ j < n, x.testBit j = false := by
  constructor
  · intro h j hj
    have := Nat.testBit_mod_two_pow x n j
    rw [h, Nat.zero_testBit] at this
    simp [hj] at this; exact this.symm ▸ rfl
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < n
    · simp [hj, h j hj]
    · simp [hj]


/-- A Vellvm bit reads as LLVM2Lean's bit `j` of data `v` and mask `pm`: poison where the mask bit
is set, the data bit otherwise. Unlike `BitRel`, it admits a pointer bit (`Bit_ptr`), read as a bit
of the address. -/
def BitVal (b : memory_bit) (v pm : BitVec 8) (j : Nat) : Prop :=
  memory_bit_to_bit b = raise_ret (if pm.getLsbD j then none else some (if v.getLsbD j then (1 : Z) else 0))

theorem bit_mod_two (v : BitVec 8) (j0 : Nat) :
    (v.toNat >>> j0) % 2 = if v.getLsbD j0 then 1 else 0 := by
  have := Nat.mod_two_eq_zero_or_one (v.toNat >>> j0)
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rcases this with h | h <;> simp [h]

/-- `bits_val` for `BitVal`: Vellvm's bits read as an integer against LLVM2Lean's data and mask. -/
theorem bitsv_val (v pm : BitVec 8) : ∀ (bits : List memory_bit) (j0 : Nat),
    (∀ j (h : j < bits.length), BitVal bits[j] v pm (j0 + j)) →
    ((∃ j < bits.length, pm.getLsbD (j0 + j) = true) ∧
        map_monad (m := EOUP) memory_bit_to_bit bits = raise_ret none) ∨
    ((∀ j < bits.length, pm.getLsbD (j0 + j) = false) ∧ ∃ zs,
        map_monad (m := EOUP) memory_bit_to_bit bits = raise_ret (some zs) ∧
        (concat_bits_Z zs).toInt = ((v.toNat >>> j0) % 2 ^ bits.length : Nat))
  | [], j0, _ => .inr ⟨fun _ h => absurd h (Nat.not_lt_zero _), [], rfl, by simp [concat_bits_Z]⟩
  | b :: bs, j0, hrel => by
    have h0 := hrel 0 (by simp)
    have ih := bitsv_val v pm bs (j0 + 1) (fun j h => by
      have := hrel (j + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
      rw [show j0 + (j + 1) = j0 + 1 + j by omega] at this; exact this)
    simp only [List.getElem_cons_zero, Nat.add_zero, BitVal] at h0
    show _ ∨ (_ ∧ ∃ zs, bind (m := EOUP) (memory_bit_to_bit b) (fun x =>
      bind (m := EOUP) (map_monad (m := EOUP) memory_bit_to_bit bs) fun xs => pure (x :: xs)) = _ ∧ _)
    by_cases hp : pm.getLsbD j0 = true
    · refine .inl ⟨⟨0, by simp, by simpa using hp⟩, ?_⟩
      show bind (m := EOUP) (memory_bit_to_bit b) _ = _
      simp only [h0, hp, ↓reduceIte]; rfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h0
      rcases ih with ⟨⟨j, hj, hpj⟩, hr⟩ | ⟨hpa, zs, hr, hz⟩
      · refine .inl ⟨⟨j + 1, by simp; omega, by rw [show j0 + (j+1) = j0 + 1 + j by omega]; exact hpj⟩, ?_⟩
        show bind (m := EOUP) (memory_bit_to_bit b) _ = _
        rw [h0, eoup_bind_some, hr, eoup_bind_none]
      · refine .inr ⟨fun j hj => ?_, _ :: zs, by rw [h0, eoup_bind_some, hr, eoup_bind_some]; rfl, ?_⟩
        · cases j with
          | zero => simpa using hp
          | succ j => rw [show j0 + (j+1) = j0 + 1 + j by omega]; exact hpa j (by simp at hj; omega)
        · show (Z.add _ (Z.shiftl (concat_bits_Z zs) 1)).toInt = _
          rw [Equiv.Bridge.Num.Z_add_toInt, Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by decide), hz]
          rw [show Z.toInt 1 = 1 from rfl, Int.shiftLeft_eq, show ((1:Int).toNat) = 1 from rfl]
          have hb := bit_mod_two v j0
          have hsh : v.toNat >>> (j0 + 1) = (v.toNat >>> j0) / 2 := by
            rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (v.toNat >>> j0) 1]
          rw [hsh, List.length_cons, mod_two_pow_succ]
          generalize v.toNat >>> j0 = X at hb ⊢
          cases hv : v.getLsbD j0 <;> rw [hv] at hb <;> simp at hb ⊢ <;> push_cast <;> omega

/-- `BitRel` gives `BitVal`. -/
theorem BitRel.val {b : memory_bit} {v pm : BitVec 8} {j : Nat} (h : BitRel b v pm j) :
    BitVal b v pm j := by
  cases b with
  | Bit_ptr => exact h.elim
  | Bit_psn => simp only [BitRel] at h; simp only [BitVal, h, ↓reduceIte]; rfl
  | Bit_bit x =>
    simp only [BitRel] at h
    obtain ⟨hp, hv⟩ := h
    simp only [BitVal, hp, hv, Bool.false_eq_true, ↓reduceIte]
    show raise_ret (some (Vellvm.Numeric.Integers.unsigned 1 x)) = _
    rcases bit1_cases x with h | h
    · have : Vellvm.Numeric.Integers.unsigned 1 x ≠ 1 := fun e => by rw [e] at h; cases h
      simp only [this, beq_iff_eq, ↓reduceIte]
      congr 2; exact Z.toInt_inj (by rw [h]; rfl)
    · have : Vellvm.Numeric.Integers.unsigned 1 x = 1 := Z.toInt_inj (by rw [h]; rfl)
      simp [this]

/-- Bit `j < 8` of an integer is bit `j` of its low byte. -/
theorem int_bit_low_byte (Y : Int) (j : Nat) (hj : j < 8) :
    (Y >>> j) % 2 = ((Y % 256) >>> j) % 2 := by
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  have hY := Int.mul_ediv_add_emod Y 256
  have hp : (0:Int) < ((2 ^ j : Nat) : Int) := by exact_mod_cast Nat.pow_pos (n := j) (by decide : 0 < 2)
  have h256 : (256:Int) = ((2 ^ j : Nat) : Int) * (2 * ((2 ^ (7 - j) : Nat) : Int)) := by
    rw [show (256:Int) = ((2 ^ 8 : Nat) : Int) from rfl]
    rw [show 8 = j + 1 + (7 - j) by omega, Nat.pow_add, Nat.pow_succ]; push_cast; rw [Int.mul_assoc]
  conv => lhs; rw [← hY]
  generalize Y % 256 = r
  generalize Y / 256 = q
  rw [h256, Int.add_comm, Int.mul_assoc, Int.add_mul_ediv_left _ _ (by omega), Int.mul_assoc,
    Int.add_mul_emod_self_left]

/-- A pointer byte's bits (`memory_byte_to_memory_bits`): the eight `Bit_ptr`s of byte `i`. -/
theorem ptr_bits_eq (p : Vellvm.Semantics.Interfaces.Pointer.ptr) (i : N) :
    memory_byte_to_memory_bits (BYTE_Pointer p i) =
      (List.range 8).map (fun j => Bit_ptr p (N.ofNat (8 * i.toNat + j))) := by
  show List.reverseAux (N.rev_loop_acc _ (Npos xH.xO.xO.xO) (N.mul (Npos xH.xO.xO.xO) i) []) [] = _
  rw [rev_loop_acc_eq, List.reverseAux_eq, List.append_nil, List.append_nil, List.reverse_reverse,
    Equiv.Bridge.Num.N_mul_toNat]
  rfl

/-- A pointer bit reads as the address's bit (`memory_bit_to_bit`). -/
theorem ptr_bit_val (p : Vellvm.Semantics.Interfaces.Pointer.ptr) (i : N) (hi : i.toNat < 8)
    (j : Nat) (hj : j < 8) :
    BitVal (Bit_ptr p (N.ofNat (8 * i.toNat + j))) (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) 0 j := by
  unfold BitVal
  rw [show (0 : BitVec 8).getLsbD j = false by simp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  show raise_ret (some (Z.modulo (Z.shiftr p.1 (Z.of_N (N.ofNat (8 * i.toNat + j)))) 2)) = _
  congr 2
  apply Z.toInt_inj
  have hb := addr_byte_int p.1.toInt i.toNat hi
  have hv := bit_mod_two (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) j
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide),
    Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _ (by rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega),
    Equiv.Bridge.Num.Z_of_N_toInt, Equiv.Bridge.Num.N_toNat_ofNat, Int.toNat_natCast,
    Int.shiftRight_add, show Z.toInt 2 = 2 from rfl, int_bit_low_byte _ _ hj, hb]
  unfold addrByte at hv ⊢
  generalize (BitVec.extractLsb' (8 * i.toNat) 8 (BitVec.ofInt 64 p.1.toInt)) = B at hv ⊢
  rw [Int.shiftRight_eq_div_pow]; rw [Nat.shiftRight_eq_div_pow] at hv
  have e : ((B.toNat / 2 ^ j % 2 : Nat) : Int) = (B.toNat : Int) / ((2 ^ j : Nat) : Int) % 2 := by
    push_cast; rfl
  cases h : B.getLsbD j <;> rw [h] at hv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
    rw [← e, hv] <;> rfl

/-- `x % 2^n = 0` for a byte's mask, as its low bits. -/
theorem bv_mod_zero_iff (pm : BitVec 8) (n : Nat) :
    pm.toNat % 2 ^ n = 0 ↔ ∀ j < n, pm.getLsbD j = false := by
  rw [mod_two_pow_eq_zero_iff]; rfl

theorem mod_byte_cons (a b K : Nat) (ha : a < 256) :
    (a + 256 * b) % 2 ^ (8 + K) = a + 256 * (b % 2 ^ K) := by
  have hK : 0 < 2 ^ K := Nat.pow_pos (by decide)
  rw [Nat.pow_add, show (2:Nat) ^ 8 = 256 from rfl]
  have hb := Nat.div_add_mod b (2 ^ K)
  conv => lhs; rw [← hb]
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm a, Nat.add_assoc, ← Nat.mul_assoc,
    Nat.add_comm, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt b hK
  have : 256 * (b % 2 ^ K) + 256 ≤ 256 * 2 ^ K := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
  omega

/-- **The last byte of a non-byte-sized integer**: Vellvm keeps its low `e` bits
(`concat_bytes_Z_mixed`'s one-byte cases), poison if one of them is. -/
theorem last_byte_val {ι : PtrMap} {mb : memory_byte} {lb : LLVM2Lean.IR.Byte} (h : ByteRel ι mb lb)
    (hnf : ∀ p i as, lb ≠ .frag p i as) (e : N) (he : e.toNat ≤ 8) :
    ∃ v pm, lb = .bits v pm ∧
      ((pm.toNat % 2 ^ e.toNat = 0 ∧ ∃ z, concat_bytes_Z_mixed e [mb] = raise_ret (some z) ∧
          z.toInt = v.toNat % 2 ^ e.toNat) ∨
       (pm.toNat % 2 ^ e.toNat ≠ 0 ∧ concat_bytes_Z_mixed e [mb] = raise_ret none)) := by
  have bits_case : ∀ (bits : List memory_bit) (v pm : BitVec 8), bits.length = 8 →
      (∀ j (h : j < bits.length), BitVal bits[j] v pm j) →
      (pm.toNat % 2 ^ e.toNat = 0 ∧ ∃ z, memory_bits_to_Z (Pa := ParamsV)
          (Vellvm.Utils.ListUtil.take e bits) = raise_ret (some z) ∧
          z.toInt = v.toNat % 2 ^ e.toNat) ∨
       (pm.toNat % 2 ^ e.toNat ≠ 0 ∧ memory_bits_to_Z (Pa := ParamsV)
          (Vellvm.Utils.ListUtil.take e bits) = raise_ret none) := by
    intro bits v pm hl hb
    rw [vtake_eq]
    have hlt : (bits.take e.toNat).length = e.toNat := by simp [hl]; omega
    rcases bitsv_val v pm (bits.take e.toNat) 0 (fun j hj => by
        rw [List.getElem_take, Nat.zero_add]; exact hb j (by rw [hlt] at hj; omega)) with
      ⟨⟨j, hj, hpj⟩, hr⟩ | ⟨hp, zs, hr, hz⟩
    · refine .inr ⟨fun h0 => ?_, ?_⟩
      · rw [bv_mod_zero_iff] at h0; rw [Nat.zero_add] at hpj
        rw [h0 j (by rw [hlt] at hj; exact hj)] at hpj; cases hpj
      · show bind (m := EOUP) (map_monad (m := EOUP) memory_bit_to_bit _) _ = _
        rw [hr]; rfl
    · refine .inl ⟨(bv_mod_zero_iff _ _).2 fun j hj => by
          simpa using hp j (by rw [hlt]; exact hj), concat_bits_Z zs, ?_, ?_⟩
      · show bind (m := EOUP) (map_monad (m := EOUP) memory_bit_to_bit _) _ = _
        rw [hr]; rfl
      · rw [hz, hlt]; simp
  cases h with
  | int x =>
    refine ⟨_, _, rfl, .inl ⟨by simp, _, rfl, ?_⟩⟩
    show (Z.modulo (Vellvm.Numeric.Integers.unsigned 8 x) (Z.pow 2 (Z.of_N e))).toInt = _
    rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by
        rw [Equiv.Bridge.Num.Z_pow_toInt _ _ (by rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega)]
        exact Int.pow_nonneg (by decide)),
      Equiv.Bridge.Num.Z_pow_toInt _ _ (by rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega),
      Equiv.Bridge.Int.unsigned_toInt 8 x, Equiv.Bridge.Num.Z_of_N_toInt, Int.toNat_natCast]
    rfl
  | frag => exact absurd rfl (hnf _ _ _)
  | noprov p a res sole i hi hp =>
    have ha : a = BitVec.ofInt 64 p.1.toInt := by cases hp <;> rfl
    subst ha
    refine ⟨_, _, rfl, ?_⟩
    show _ ∨ (_ ∧ memory_bits_to_Z (Vellvm.Utils.ListUtil.take e
      (memory_byte_to_memory_bits (BYTE_Pointer p i))) = _)
    have := bits_case (memory_byte_to_memory_bits (BYTE_Pointer p i))
      (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) 0 (by rw [ptr_bits_eq]; simp)
      (fun j hj => by
        have hj' : j < 8 := by rw [ptr_bits_eq] at hj; simpa using hj
        simp only [ptr_bits_eq, List.getElem_map, List.getElem_range]
        exact ptr_bit_val p i hi j hj')
    rcases this with ⟨h1, z, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, z, h2, h3⟩
    · exact .inr ⟨h1, h2⟩
  | mixed bits v pm hl hb =>
    refine ⟨v, pm, rfl, ?_⟩
    exact bits_case bits v pm hl (fun j h => BitRel.val (hb j h))

theorem mixed_cons2 (e : N) (a b : memory_byte) (r : List memory_byte) :
    concat_bytes_Z_mixed e (a :: b :: r) =
      bind (m := EOUP) (memory_byte_to_Z a) (fun z =>
        bind (m := EOUP) (concat_bytes_Z_mixed e (b :: r)) fun r => pure (Z.add z (Z.shiftl r 8))) := by
  cases a <;> rfl

open LLVM2Lean.IR in
/-- **Bytes read as a non-byte-sized integer** (`concat_bytes_Z_mixed`): `ByteRel`-related,
non-empty byte lists without a pointer fragment on LLVM2Lean's side. With `W = 8 (n-1) + e` the
value's width, Vellvm reads LLVM2Lean's raw data modulo `2^W`, or poison iff a mask bit below `W`
is set. The bits at and above `W` (the last byte's excess bits) are not read by Vellvm. -/
theorem mixed_val {ι : PtrMap} (e : N) (he : e.toNat ≤ 8) : ∀ {vbs : List memory_byte} {lbs : List Byte},
    vbs ≠ [] → vbs.length = lbs.length →
    (∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i]) →
    (∀ p i as, Byte.frag p i as ∉ lbs) →
    ∃ d pm, Bytes.raw lbs = some (d, pm) ∧
      ((pm % 2 ^ (8 * (vbs.length - 1) + e.toNat) = 0 ∧ ∃ z,
          concat_bytes_Z_mixed e vbs = raise_ret (some z) ∧
          z.toInt = ((d % 2 ^ (8 * (vbs.length - 1) + e.toNat) : Nat) : Int)) ∨
       (pm % 2 ^ (8 * (vbs.length - 1) + e.toNat) ≠ 0 ∧ concat_bytes_Z_mixed e vbs = raise_ret none))
  | [], _, hne, _, _, _ => absurd rfl hne
  | [mb], [lb], _, _, hr, hnf => by
    obtain ⟨v, pm, rfl, hb⟩ := last_byte_val (mb := mb) (lb := lb) (hr 0 (by simp) (by simp))
      (fun p i as e => hnf p i as (e ▸ List.mem_cons_self)) e he
    refine ⟨v.toNat, pm.toNat, by simp, ?_⟩
    simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    push_cast; exact hb
  | [_], [], _, hl, _, _ => by simp at hl
  | [_], _ :: _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _, _ => by simp at hl
  | ma :: mb :: vbs, la :: lb :: lbs, _, hl, hr, hnf => by
    obtain ⟨v, pm, rfl, hb⟩ := byte_val (mb := ma) (lb := la) (hr 0 (by simp) (by simp))
      (fun p i as e => hnf p i as (e ▸ List.mem_cons_self))
    obtain ⟨d, pm', hraw, hval⟩ := mixed_val e he (vbs := mb :: vbs) (lbs := lb :: lbs) (by simp)
      (by simpa using hl)
      (fun i h1 h2 => hr (i + 1) (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega))
      (fun p i as e => hnf p i as (List.mem_cons_of_mem _ e))
    refine ⟨v.toNat + 256 * d, pm.toNat + 256 * pm', by simp [hraw], ?_⟩
    have hW : 8 * ((ma :: mb :: vbs).length - 1) + e.toNat =
        8 + (8 * ((mb :: vbs).length - 1) + e.toNat) := by simp; omega
    rw [hW, mod_byte_cons _ _ _ pm.isLt, mod_byte_cons _ _ _ v.isLt, mixed_cons2]
    generalize 8 * ((mb :: vbs).length - 1) + e.toNat = W at hval ⊢
    rcases hb with ⟨rfl, z, hz, hzv⟩ | ⟨hpm, hz⟩
    · rw [hz, eoup_bind_some]
      rcases hval with ⟨h0, zs, hzs, hd⟩ | ⟨hpm', hzs⟩
      · refine .inl ⟨by simp [h0], _, by rw [hzs, eoup_bind_some]; rfl, ?_⟩
        show (Z.add z (Z.shiftl zs 8)).toInt = _
        rw [Equiv.Bridge.Num.Z_add_toInt,
          Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by decide), hd, hzv,
          show (Z.toInt 8).toNat = 8 from rfl, Int.shiftLeft_eq]
        rw [show (2:Int) ^ 8 = 256 from rfl, Int.natCast_add, Int.natCast_mul]; omega
      · refine .inr ⟨by simp; omega, by rw [hzs, eoup_bind_none]⟩
    · refine .inr ⟨?_, by rw [hz, eoup_bind_none]⟩
      have : pm.toNat ≠ 0 := fun e => hpm (BitVec.eq_of_toNat_eq e)
      omega

open LLVM2Lean.IR in
/-- **The excess bits are zero where the low bits are defined**, on LLVM2Lean's side: when the
poison mask of the `⌈N/8⌉` bytes of an `iN` (`N % 8 ≠ 0`) has no bit below `N`, the raw data and
the mask have no bit at or above `N`. When a mask bit below `N` is set, both sides read poison
(`mixed_val`, `PVal.decode`), so nothing is required. Every `iN` store writes such bytes: a value
store zero-extends (`PVal.encode`, `Bytes.ofRaw … 0`), and a poison store (`Byte.poisons`) sets
every mask bit below `N`. Where it fails, the low bits are defined and an excess bit is set
(`load_subbyte_excess_cases`): a non-zero excess data bit is D-0012, an excess poison bit is
D-0016. -/
def ExcessZero (w : Nat) (lbs : List Byte) : Prop :=
  ∀ d pm, Bytes.raw lbs = some (d, pm) → pm % 2 ^ w = 0 → d < 2 ^ w ∧ pm < 2 ^ w

open LLVM2Lean.IR in
/-- **An `iN` with `N % 8 ≠ 0` read from related bytes** (no pointer fragment on LLVM2Lean's side,
excess bits zero): Vellvm's `concat_bytes_Z_mixed` and LLVM2Lean's `decode` are `ValRel`-related. -/
theorem int_decode_sub {ι : PtrMap} (sz : positive) (hw : sz.toNat % 8 ≠ 0)
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hlw : lbs.length = (sz.toNat + 7) / 8)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hnf : ∀ p i as, Byte.frag p i as ∉ lbs) (hex : ExcessZero sz.toNat lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_I sz) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base dv) (decode (.int sz.toNat) lbs) := by
  have he : (N.modulo (Npos sz) 8).toNat = sz.toNat % 8 := by
    rw [Equiv.Bridge.Num.N_modulo_toNat]; rfl
  have hne : vbs ≠ [] := by
    intro h; subst h; simp at hlen; omega
  obtain ⟨d, pm, hraw, hv⟩ := mixed_val (ι := ι) (N.modulo (Npos sz) 8) (by rw [he]; omega)
    hne hlen hrel hnf
  have hW : 8 * (vbs.length - 1) + (N.modulo (Npos sz) 8).toNat = sz.toNat := by
    rw [he, hlen, hlw]; omega
  rw [hW] at hv
  have hv : (pm = 0 ∧ ∃ z, concat_bytes_Z_mixed (N.modulo (Npos sz) 8) vbs = raise_ret (some z) ∧
        z.toInt = ((d : Nat) : Int) ∧ d < 2 ^ sz.toNat) ∨
      (pm ≠ 0 ∧ concat_bytes_Z_mixed (N.modulo (Npos sz) 8) vbs = raise_ret none) := by
    rcases hv with ⟨h0, z, hz, hzd⟩ | ⟨hpm0, hz⟩
    · obtain ⟨hd, hpm⟩ := hex d pm hraw h0
      rw [Nat.mod_eq_of_lt hd] at hzd
      rw [Nat.mod_eq_of_lt hpm] at h0
      exact .inl ⟨h0, z, hz, hzd, hd⟩
    · exact .inr ⟨fun h => hpm0 (by rw [h]; exact Nat.zero_mod _), hz⟩
  have hext : (N.modulo (Npos sz) 8).eqb 0 = false := by
    rw [Bool.eq_false_iff]; intro h
    rw [Equiv.Bridge.Num.N_eqb_toNat, he] at h; simp at h; exact hw h
  have hint : memory_bytes_to_int sz vbs = concat_bytes_Z_mixed (N.modulo (Npos sz) 8) vbs := by
    simp only [memory_bytes_to_int, hext, Bool.not_false]; rfl
  rcases hv with ⟨rfl, z, hz, hzd, hd⟩ | ⟨hpm0, hz⟩
  · refine ⟨.DVALUE_I sz (Vellvm.Numeric.Integers.repr sz z), ?_, ?_⟩
    · show absorb_pois (memory_bytes_to_int sz vbs) _ = _
      rw [hint, hz]; rfl
    · simp only [decode, PVal.decode, hraw, hd, ↓reduceIte]
      have : Equiv.Bridge.Int.toBV sz (Vellvm.Numeric.Integers.repr sz z) =
          BitVec.ofNat sz.toNat d := by
        rw [Equiv.Bridge.Int.toBV_repr, hzd]; rfl
      rw [← this]; exact .int _ _
  · refine ⟨.DVALUE_Poison, ?_, ?_⟩
    · show absorb_pois (memory_bytes_to_int sz vbs) _ = _
      rw [hint, hz]; rfl
    · have : decode (.int sz.toNat) lbs = Val.poisonOf (.int sz.toNat) := by
        simp only [decode, PVal.decode, hraw]
        split
        · rename_i h; cases h; exact absurd rfl hpm0
        · rfl
      rw [this]; exact .poison _ _ rfl

/-- Vellvm's and LLVM2Lean's store sizes of `iN` agree, at every width. -/
theorem storeSizeAgree_int (sz : positive) :
    StoreSizeAgree (.DTYPE_Base (.DTYPE_I sz)) (.int sz.toNat) := by
  unfold StoreSizeAgree Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
    Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base
  unfold Vellvm.Semantics.Implementations.Sizeof.round_up_to_eight
  dsimp only
  have hp := sz.toNat_pos
  have : N.eqb 0 (Npos sz) = false := by
    rw [Equiv.Bridge.Num.N_eqb_toNat]; simp; show 0 ≠ sz.toNat; omega
  rw [this]
  simp only [Bool.false_eq_true, ↓reduceIte, LLVM2Lean.IR.Ty.storeSize_int]
  show (N.div (N.mul (N.add (N.div (N.sub (Npos sz) 1) 8) 1) 8) 8).toNat = _
  rw [Equiv.Bridge.Num.N_div_toNat, Equiv.Bridge.Num.N_mul_toNat, Equiv.Bridge.Num.N_add_toNat,
    Equiv.Bridge.Num.N_div_toNat, Equiv.Bridge.Num.N_sub_toNat]
  show ((sz.toNat - 1) / 8 + 1) * 8 / 8 = _
  omega

open LLVM2Lean.IR in
/-- `bytesOf` of a block that is not dead reads the block. -/
theorem bytesOf_of_check {m : Mem} {q : Ptr} {n al : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hc : m.check q n al acc = .ok k) (hnd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) :
    m.bytesOf k q n = m.readBytes q.blk q.off.toNat n := by
  have hk := (Mem.check_eq_ok_iff.1 hc).2.1
  simp [Mem.bytesOf, hnd k hk]

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load` of an `iN` with `N % 8 ≠ 0`** (`i1` included) through an allocation's pointer, when no
byte read is a pointer fragment (`hnf`) and the top byte's excess bits are zero on LLVM2Lean's side
(`hex`, `ExcessZero`): the same UB, or `ValRel`-related values and unchanged states. The other
hypotheses are `load_agree_scalar`'s. Where `hex` fails the two sides differ: a non-zero excess
data bit is **D-0012** (Vellvm truncates, LLVM2Lean gives poison), an excess poison bit is
**D-0016** (Vellvm defined, LLVM2Lean poison; observable as UB under `!noundef`); `load_subbyte_excess_poison` gives LLVM2Lean's side.
A store of an `iN`, of a value or of poison, writes bytes satisfying `ExcessZero`, so `hex` holds
for a load of what an `iN` store of the same width wrote; a load of a stored poison is covered
(both sides poison). -/
theorem load_agree_subbyte (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (sz : positive) (hw : sz.toNat % 8 ≠ 0)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) (Ty.int sz.toNat).storeSize al (μ.size aid) false)
    (hnopad : ∀ i < (Ty.int sz.toNat).storeSize,
      μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉
      m.readBytes b (blockPtr b addr base).off.toNat (Ty.int sz.toNat).storeSize)
    (hex : ExcessZero sz.toNat
      (m.readBytes b (blockPtr b addr base).off.toNat (Ty.int sz.toNat).storeSize)) :
    MemResultRel.Strict
      (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base (.DTYPE_I sz)) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base (.DTYPE_I sz)) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m (.int sz.toNat) (.val (blockPtr b addr base)) al).map (·, m)) := by
  have hssz : (Ty.int sz.toNat).storeSize = (sz.toNat + 7) / 8 := rfl
  have hpos : 0 < (Ty.int sz.toNat).storeSize := by
    rw [hssz]; have := sz.toNat_pos; omega
  have hst : (Ty.int sz.toNat).storable = true := by
    have := sz.toNat_pos; simp [Ty.storable]; omega
  rw [load_run, loadU_val _ _ _ _ hst]
  have hss : StoreSizeAgree (.DTYPE_Base (.DTYPE_I sz)) (.int sz.toNat) := storeSizeAgree_int sz
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base (.DTYPE_I sz)) =
      N.ofNat (Ty.int sz.toNat).storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 _ al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat (Ty.int sz.toNat).storeSize)) s = r
  generalize hc : m.check (blockPtr b addr base) (Ty.int sz.toNat).storeSize al .read = c
  rcases c with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨rfl, -, hlv, hll, hrel, -⟩ := h
    have hbo := bytesOf_of_check hc hacc.notDead
    have hnf' : ∀ p i as, Byte.frag p i as ∉
        m.bytesOf k (blockPtr b addr base) (Ty.int sz.toNat).storeSize := by
      rw [hbo]; exact hnf
    have hall : Bytes.AllBits (m.bytesOf k (blockPtr b addr base) (Ty.int sz.toNat).storeSize) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨v, pm, he, -⟩ := byte_val (hrel i (by omega) hi) (fun p j as h => hnf' p j as (h ▸ hx))
      exact ⟨v, pm, he⟩
    dsimp only [Except.bind]
    rw [Fixed.loadRefusal_of_allBits hall]
    have hlen : vbs.length = (m.bytesOf k (blockPtr b addr base) (Ty.int sz.toNat).storeSize).length := by
      omega
    have htk : take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
        (Vellvm.Syntax.DynamicTypes.DTYPE_Base (.DTYPE_I sz))) vbs = vbs := by
      apply take_all; rw [store_size_base, hn, Equiv.Bridge.Num.N_toNat_ofNat]; omega
    obtain ⟨dv, hdv, hv⟩ := int_decode_sub (ι := μ.ι) sz hw hlen (by rw [hll]; rfl) hrel hnf'
      (by rw [hbo]; exact hex)
    rw [loadBytes_nofrag m _ (.inl ⟨_, rfl⟩) _ hnf']
    have hv' : memory_bytes_to_dvalue vbs (.DTYPE_Base (.DTYPE_I sz)) = raise_ret (DVALUE_Base dv) := by
      unfold memory_bytes_to_dvalue; rw [htk, hdv]; rfl
    show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _)
      (.ok (decode _ (m.bytesOf k (blockPtr b addr base) _), m))
    rw [hv']
    exact .val _ _ ⟨rfl, rfl, hv⟩

open LLVM2Lean.IR in
/-- **LLVM2Lean's side where `ExcessZero` fails**: an `iN` read from bytes whose low bits are
defined but whose top byte has a non-zero excess data bit (D-0012) or an excess poison bit (D-0016)
is poison. This is LLVM2Lean's side only; Vellvm's value there is defined, by `mixed_val` (the mask
below `N` is zero, `load_subbyte_excess_cases`), and is the raw data modulo `2^N`. -/
theorem load_subbyte_excess_poison (w : Nat) (lbs : List Byte) (h : ¬ ExcessZero w lbs) :
    decode (.int w) lbs = Val.poisonOf (.int w) := by
  simp only [decode, PVal.decode]
  split
  · rename_i d hraw
    have hd : ¬ d < 2 ^ w := fun hd => h fun d' pm' h' _ => by
      rw [hraw] at h'; cases h'; exact ⟨hd, Nat.pow_pos (by decide)⟩
    simp [hd]; rfl
  · rfl

open LLVM2Lean.IR in
/-- **What `¬ ExcessZero` means**: the raw view exists, no mask bit below `N` is set (so Vellvm's
`concat_bytes_Z_mixed` is defined, `mixed_val`), and an excess data bit (D-0012) or an excess
poison bit (D-0016) is set. -/
theorem load_subbyte_excess_cases (w : Nat) (lbs : List Byte) (h : ¬ ExcessZero w lbs) :
    ∃ d pm, Bytes.raw lbs = some (d, pm) ∧ pm % 2 ^ w = 0 ∧ (2 ^ w ≤ d ∨ 2 ^ w ≤ pm) := by
  cases hr : Bytes.raw lbs with
  | none => exact absurd (fun d pm h' => by rw [hr] at h'; cases h') h
  | some x =>
    obtain ⟨d, pm⟩ := x
    refine ⟨d, pm, rfl, ?_⟩
    refine Classical.byContradiction fun hn => h fun d' pm' h' h0 => ?_
    rw [hr] at h'; cases h'
    refine Classical.byContradiction fun hn' => hn ⟨h0, ?_⟩
    omega

open LLVM2Lean.IR in
/-- **An `iN` payload's bytes satisfy `ExcessZero`** (`N ≥ 1`): a value zero-extends
(`PVal.encode (.val b) = Bytes.ofRaw ⌈N/8⌉ b.toNat 0`, data below `2^N`, mask zero), and poison
(`Byte.poisons ⌈N/8⌉`, mask `256^⌈N/8⌉ - 1`, odd) sets a mask bit below `N`, so the hypothesis of
`ExcessZero` is vacuous. -/
theorem ExcessZero.pval_encode {w : Nat} (hw : 0 < w) (v : PVal w) : ExcessZero w v.encode := by
  intro d pm hr h0
  cases v with
  | val b =>
    simp only [PVal.encode, Bytes.raw_ofRaw, Nat.zero_mod, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt, Nat.pow_pos (by decide)⟩
  | poison =>
    simp only [PVal.encode, Bytes.raw_poisons, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exfalso
    have hk : 0 < (w + 7) / 8 := by omega
    have h256 : 2 ∣ 256 ^ ((w + 7) / 8) :=
      Nat.dvd_trans (by decide : 2 ∣ 256 ^ 1) (Nat.pow_dvd_pow 256 hk)
    have h2w : 2 ∣ 2 ^ w := Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 hw)
    have hpm : 2 ∣ 256 ^ ((w + 7) / 8) - 1 :=
      Nat.dvd_trans h2w (Nat.dvd_of_mod_eq_zero h0)
    have hpos : 0 < 256 ^ ((w + 7) / 8) := Nat.pow_pos (by decide)
    omega

open LLVM2Lean.IR in
/-- **What a store at `iN` writes satisfies `ExcessZero`**, whatever the value: an `iN` of the
store's width encodes through `PVal.encode` (`ExcessZero.pval_encode`), anything else (rejected by
`Ty.admits` before any write) as `Byte.poisons`, which is `PVal.encode .poison`. -/
theorem ExcessZero.encode_int {w : Nat} (hw : 0 < w) (v : Val) :
    ExcessZero w (encode (.int w) v) := by
  have hp : ExcessZero w (Byte.poisons ((w + 7) / 8)) :=
    ExcessZero.pval_encode hw (PVal.poison : PVal w)
  cases v with
  | int w' x =>
    simp only [encode]
    split
    · subst_vars; exact ExcessZero.pval_encode hw x
    · exact hp
  | _ => exact hp

open LLVM2Lean.IR in
/-- **`ExcessZero` after an `iN` store**: a successful
`Mem.store (.int N)` of any value leaves bytes satisfying `ExcessZero N` at the stored range, so a
later `load iN` of the same range (`load_agree_subbyte`'s `hex`) has its hypothesis discharged. -/
theorem ExcessZero.of_store {m m' : Mem} {w : Nat} (hw : 0 < w) {p : PPtr} {v : Val} {a : Nat}
    (h : m.store (.int w) p v a = .ok m') :
    ∃ q, p = .val q ∧ ExcessZero w (m'.readBytes q.blk q.off.toNat (Ty.int w).storeSize) := by
  obtain ⟨q, _, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok h
  refine ⟨q, rfl, ?_⟩
  have hl := length_encode (.int w) v
  rw [← hl, Mem.readBytes_writeBytes_same]
  exact ExcessZero.encode_int hw v

end Equiv.Ops
