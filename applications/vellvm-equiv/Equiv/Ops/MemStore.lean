import Equiv.Ops.MemRead
/-!
# `store` of a scalar under `MemRel μ`

* `base_to_bytes`: Vellvm's `dvalue_to_memory_bytes` at a scalar type is the list of `baseGen`
  bytes, one per byte of `Store_size_dtyp` (`acc_memory_bytes_of_dvalue_base` in closed form).
* `base_byteRel`: byte `j` of Vellvm's encoding of a scalar is `ByteRel`-related to byte `j` of
  LLVM2Lean's `encode t w`, for related values (`ValRel`): integers, floats, pointers (fragments
  of an allocation's pointer, data bytes of an address without provenance), poison and `void`.
* `write_core`: a write of byte lists related by `ByteRel` through an allocation's pointer,
  Vellvm's `write_bytes` against LLVM2Lean's `check` then `writeBytes` (`memset_core` for lists).
* `runMemE_read_bytes`, `runMemE_read_bytes_ub`: Vellvm's `read_bytes` through an allocation's
  pointer returns the owned bytes, or is UB at the first byte not owned.
* `store_agree_base`: `store_agree` at a scalar type, with the two-sided offset bound and
  `0 < t.storeSize`.
-/
open Vellvm.Semantics.MemoryBytes
open Vellvm.Utils.ListUtil
open Equiv.Bridge.Num (N_add_toNat N_toNat_ofNat N_toNat_inj)
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory
open Equiv.Bridge.Int (toBV)

namespace Equiv.Ops

theorem repeat_step {A : Type} (f : N → A) : ∀ (k : Nat) (i : N) (acc : List A),
    Nat.repeat (fun (rec : N → List A → List A) (i : N) (acc : List A) => rec (N.add (Npos xH) i) (f i :: acc)) k
      (fun _ acc => acc) i acc =
      ((List.range k).map (fun j => f (N.ofNat (i.toNat + j)))).reverse ++ acc := by
  intro k
  induction k with
  | zero => intro i acc; rfl
  | succ k ih =>
    intro i acc
    simp only [Nat.repeat]
    rw [ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_zero, Equiv.Bridge.Num.N_ofNat_toNat]
    congr 3
    funext j
    simp only [Function.comp]
    congr 1
    apply N_toNat_inj
    rw [N_toNat_ofNat, N_toNat_ofNat, N_add_toNat]; simp [N.toNat]; omega

theorem rev_loop_acc_eq {A : Type} (f : N → A) (n : N) (i : N) (acc : List A) :
    N.rev_loop_acc f n i acc =
      ((List.range n.toNat).map (fun j => f (N.ofNat (i.toNat + j)))).reverse ++ acc := by
  cases n with
  | N0 => rfl
  | Npos p =>
    show Pos.peano_rect (fun _ => N → List A → List A) _ (fun _ => _) p i acc = _
    rw [Equiv.Ops.pos_peano_const]
    rw [← repeat_step]
    have := Pos.toNat_pos p
    obtain ⟨k, hk⟩ : ∃ k, p.toNat = k + 1 := ⟨p.toNat - 1, by omega⟩
    simp only [N.toNat, hk, Nat.add_sub_cancel]
    rw [← Equiv.Ops.repeat_shift]

/-- Vellvm's byte `idx` of a scalar value (`acc_memory_bytes_of_dvalue_base`'s `byte_gen`). -/
def baseGen : dvalue_base → N → memory_byte
  | .DVALUE_I _ x => memory_byte_of_dvalue_bv (BYTE_I x)
  | .DVALUE_Iptr x => fun idx => BYTE_I (Vellvm.Semantics.VellvmIntegers.repr
      (extract_byte_Z (Vellvm.Semantics.Interfaces.IPtr.to_Z x) idx))
  | .DVALUE_Pointer ptr => BYTE_Pointer ptr
  | .DVALUE_Float f => fun idx => BYTE_I (Vellvm.Semantics.VellvmIntegers.repr
      (extract_byte_Z (Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Numeric.Floats.Float32.to_bits f)) idx))
  | .DVALUE_Double d => fun idx => BYTE_I (Vellvm.Semantics.VellvmIntegers.repr
      (extract_byte_Z (Vellvm.Semantics.VellvmIntegers.unsigned (Vellvm.Numeric.Floats.Float.to_bits d)) idx))
  | .DVALUE_Poison => fun _ => poison_memory_byte
  | .DVALUE_None => fun _ => poison_memory_byte
  | .DVALUE_B _ bits => memory_byte_of_dvalue_bv bits

theorem base_to_bytes (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (dv : dvalue_base) :
    dvalue_to_memory_bytes (.DTYPE_Base dtb) (.DVALUE_Base dv) none =
      Vellvm.Semantics.EOU.raise_ret
        ((List.range (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb)).toNat).map
          fun j => baseGen dv (N.ofNat j)) := by
  unfold dvalue_to_memory_bytes
  rw [acc_dvalue_to_memory_bytes_h.eq_1]
  unfold acc_memory_bytes_of_dvalue_base
  simp only [accumulate_padding]
  show (pure (List.reverseAux (N.rev_loop_acc _ _ 0 []) []) : Vellvm.Semantics.EOU.EOU _) = _
  rw [rev_loop_acc_eq]
  simp only [List.append_nil, List.reverseAux_eq, List.reverse_reverse,
    show N.toNat 0 = 0 from rfl, Nat.zero_add]
  cases dv <;> rfl

theorem ofRaw_getElem : ∀ (k v pm j : Nat) (h : j < (LLVM2Lean.IR.Bytes.ofRaw k v pm).length),
    (LLVM2Lean.IR.Bytes.ofRaw k v pm)[j] = .bits (BitVec.ofNat 8 (v / 256 ^ j)) (BitVec.ofNat 8 (pm / 256 ^ j))
  | 0, _, _, _, h => by simp at h
  | k + 1, v, pm, 0, _ => by simp [LLVM2Lean.IR.Bytes.ofRaw]
  | k + 1, v, pm, j + 1, h => by
    simp only [LLVM2Lean.IR.Bytes.ofRaw, List.getElem_cons_succ]
    rw [ofRaw_getElem k _ _ j (by simpa [LLVM2Lean.IR.Bytes.ofRaw] using h)]
    simp [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem int_byte (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (j : Nat)
    (hj : j < (sz.toNat + 7) / 8) :
    Equiv.Bridge.byteBits (Vellvm.Semantics.VellvmIntegers.repr (extract_byte_vint x (N.ofNat j))) =
      BitVec.ofNat 8 ((toBV sz x).toNat / 256 ^ j) := by
  unfold extract_byte_vint Equiv.Bridge.byteBits
  show toBV 8 (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned sz
    (Vellvm.Numeric.Integers.modu sz (Vellvm.Numeric.Integers.shru sz x
      (Vellvm.Numeric.Integers.repr sz (Z.of_N (N.ofNat j) * 8))) (Vellvm.Numeric.Integers.repr sz 256)))) = _
  rw [Equiv.Bridge.Int.toBV_repr, Equiv.Bridge.Int.unsigned_toInt, Equiv.Bridge.Int.toBV_modu,
    Equiv.Bridge.Int.toBV_shru, Equiv.Bridge.Int.toBV_repr, Equiv.Bridge.Int.toBV_repr]
  have hpos : (8 : positive).toNat = 8 := rfl
  have hX := (toBV sz x).isLt
  have hsz := Pos.toNat_pos sz
  have h8j : (Z.of_N (N.ofNat j) * 8).toInt = (8 * j : Nat) := by
    rw [show (Z.of_N (N.ofNat j) * 8) = Z.mul (Z.of_N (N.ofNat j)) 8 from rfl,
      Equiv.Bridge.Num.Z_mul_toInt, Equiv.Bridge.Num.Z_of_N_toInt, Equiv.Bridge.Num.N_toNat_ofNat]
    push_cast; rw [show Z.toInt 8 = 8 from rfl]; omega
  rw [h8j, show Z.toInt 256 = ((256 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.umod, BitVec.toNat_ofNatLT, BitVec.toNat_ushiftRight, hpos]
  have hsh : 8 * j % 2 ^ sz.toNat = 8 * j := Nat.mod_eq_of_lt (by
    have : 8 * j < sz.toNat := by omega
    exact Nat.lt_of_lt_of_le this (Nat.le_of_lt (Nat.lt_two_pow_self)))
  rw [hsh, Nat.shiftRight_eq_div_pow, show 2 ^ (8 * j) = 256 ^ j by rw [Nat.pow_mul]]
  by_cases h8 : 8 < sz.toNat
  · rw [Nat.mod_eq_of_lt (show 256 < 2 ^ sz.toNat from
      Nat.lt_of_lt_of_le (by decide : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) h8))]
    change _ = _ % 2 ^ 8
    rw [show (2:Nat) ^ 8 = 256 from rfl, Nat.mod_mod]
  · have hj0 : j = 0 := by omega
    subst hj0
    have : 256 % 2 ^ sz.toNat = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, 8 = sz.toNat + k := ⟨8 - sz.toNat, by omega⟩
      rw [show (256 : Nat) = 2 ^ 8 from rfl, hk, Nat.pow_add]; simp
    rw [this, Nat.mod_zero, Nat.pow_zero, Nat.div_one]
    rfl

open LLVM2Lean.IR (Ty Val encode)

theorem Z_byte (z : Z) (hz : 0 ≤ z.toInt) (j : Nat) :
    Equiv.Bridge.byteBits (Vellvm.Semantics.VellvmIntegers.repr (extract_byte_Z z (N.ofNat j))) =
      BitVec.ofNat 8 (z.toInt.toNat / 256 ^ j) := by
  unfold Equiv.Bridge.byteBits extract_byte_Z
  show toBV 8 (Vellvm.Numeric.Integers.repr 8 _) = _
  rw [Equiv.Bridge.Int.toBV_repr]
  have h8j : (Z.of_N (N.ofNat j) * 8).toInt = (8 * j : Nat) := by
    rw [show (Z.of_N (N.ofNat j) * 8) = Z.mul (Z.of_N (N.ofNat j)) 8 from rfl,
      Equiv.Bridge.Num.Z_mul_toInt, Equiv.Bridge.Num.Z_of_N_toInt, Equiv.Bridge.Num.N_toNat_ofNat]
    push_cast; rw [show Z.toInt 8 = 8 from rfl]; omega
  show BitVec.ofInt _ (Z.modulo _ 256).toInt = _
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide),
    Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _ (by rw [h8j]; omega), h8j]
  obtain ⟨n, hn⟩ : ∃ n : Nat, z.toInt = n := ⟨z.toInt.toNat, by omega⟩
  rw [hn]
  rw [show Z.toInt 256 = 256 from rfl, Int.toNat_natCast, Int.toNat_natCast, Int.shiftRight_eq_div_pow]
  show BitVec.ofInt 8 ((n : Int) / (2 : Int) ^ (8 * j) % 256) = BitVec.ofNat 8 (n / 256 ^ j)
  rw [show (2 : Int) ^ (8 * j) = ((256 ^ j : Nat) : Int) by
      rw [Int.natCast_pow, Int.pow_mul]; rfl]
  rw [show ((n : Int) / ((256 ^ j : Nat) : Int) % 256) = ((n / 256 ^ j % 256 : Nat) : Int) by
      rw [Int.natCast_emod, Int.natCast_ediv]; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show (2:Nat) ^ 8 = 256 from rfl, Nat.mod_mod]

theorem ofRaw_length (k v pm : Nat) : (LLVM2Lean.IR.Bytes.ofRaw k v pm).length = k := by
  induction k generalizing v pm <;> simp_all [LLVM2Lean.IR.Bytes.ofRaw]

theorem addrByte_eq (a : BitVec 64) (j : Nat) : Equiv.Bridge.addrByte a j = BitVec.ofNat 8 (a.toNat / 256 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  simp [Equiv.Bridge.addrByte, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem getElem_poisons (n j : Nat) (h : j < (LLVM2Lean.IR.Byte.poisons n).length) :
    (LLVM2Lean.IR.Byte.poisons n)[j] = LLVM2Lean.IR.Byte.poison := by
  simp [LLVM2Lean.IR.Byte.poisons]

/-- **Vellvm's bytes of a scalar against LLVM2Lean's**, byte by byte. -/
theorem base_byteRel (ι : Equiv.Bridge.PtrMap) (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty)
    (hty : Equiv.Bridge.TyRel (.DTYPE_Base dtb) t) (hst : t.storable = true)
    (dv : dvalue_base) (w : Val) (hv : Equiv.Bridge.ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w)
    (j : Nat) (hj : j < t.storeSize) :
    Equiv.Bridge.ByteRel ι (baseGen dv (N.ofNat j))
      ((encode t w)[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj)) := by
  generalize hdt : Vellvm.Syntax.DynamicTypes.dtyp.DTYPE_Base dtb = dt at hty hv
  generalize hdv : dvalue.DVALUE_Base dv = v at hv
  cases hv with
  | int sz x =>
    cases hdv; cases hdt; cases hty
    have e : (encode (.int sz.toNat) (.int sz.toNat (.val (toBV sz x))))[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj) =
        .bits (BitVec.ofNat 8 ((toBV sz x).toNat / 256 ^ j)) 0 := by
      simp only [encode, LLVM2Lean.IR.PVal.encode, ite_true]
      rw [ofRaw_getElem]; simp
    rw [e, ← int_byte sz x j hj]
    exact .int _
  | float f =>
    cases hdv; cases hdt
    cases hty with
    | fp v ft hf =>
      cases hf
      have e : (encode (.fp .float) (.int 32 (.val (Equiv.Bridge.Float.toBits32 f))))[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj) =
          .bits (BitVec.ofNat 8 ((Equiv.Bridge.Float.toBits32 f).toNat / 256 ^ j)) 0 := by
        simp only [encode, LLVM2Lean.IR.PVal.encode, show LLVM2Lean.IR.FTy.float.width = 32 from rfl,
          show LLVM2Lean.IR.FTy.double.width = 64 from rfl, ite_true]
        rw [ofRaw_getElem]; simp
      rw [e]
      show Equiv.Bridge.ByteRel ι (.BYTE_I _) _
      have hz := Equiv.Bridge.Int.unsigned_toInt 32 (Vellvm.Numeric.Floats.Float32.to_bits f)
      rw [Equiv.Bridge.Float.toBV_Float32_to_bits] at hz
      have := Z_byte _ (by rw [hz]; omega) j
      rw [hz, Int.toNat_natCast] at this
      have h2 := Equiv.Bridge.ByteRel.int (ι := ι) (Vellvm.Semantics.VellvmIntegers.repr
        (extract_byte_Z (Vellvm.Numeric.Integers.unsigned 32 (Vellvm.Numeric.Floats.Float32.to_bits f)) (N.ofNat j)))
      rw [this] at h2; exact h2
  | double f =>
    cases hdv; cases hdt
    cases hty with
    | fp v ft hf =>
      cases hf
      have e : (encode (.fp .double) (.int 64 (.val (Equiv.Bridge.Float.toBits64 f))))[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj) =
          .bits (BitVec.ofNat 8 ((Equiv.Bridge.Float.toBits64 f).toNat / 256 ^ j)) 0 := by
        simp only [encode, LLVM2Lean.IR.PVal.encode, show LLVM2Lean.IR.FTy.float.width = 32 from rfl,
          show LLVM2Lean.IR.FTy.double.width = 64 from rfl, ite_true]
        rw [ofRaw_getElem]; simp
      rw [e]
      show Equiv.Bridge.ByteRel ι (.BYTE_I _) _
      have hz := Equiv.Bridge.Int.unsigned_toInt 64 (Vellvm.Numeric.Floats.Float.to_bits f)
      rw [Equiv.Bridge.Float.toBV_Float_to_bits] at hz
      have := Z_byte _ (by rw [hz]; omega) j
      rw [hz, Int.toNat_natCast] at this
      have h2 := Equiv.Bridge.ByteRel.int (ι := ι) (Vellvm.Semantics.VellvmIntegers.repr
        (extract_byte_Z (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Floats.Float.to_bits f)) (N.ofNat j)))
      rw [this] at h2; exact h2
  | ptr p q hp =>
    cases hdv; cases hdt; cases hty
    show Equiv.Bridge.ByteRel ι (BYTE_Pointer p (N.ofNat j)) _
    have hjn : (N.ofNat j).toNat = j := N_toNat_ofNat j
    have hj8 : j < 8 := by
      have h8 : (Ty.ptr 0).storeSize = 8 := by decide
      omega
    cases q with
    | val q =>
      have e : (encode (.ptr 0) (.ptr (.val q)))[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj) =
          .frag q ⟨j, hj8⟩ 0 := by
        simp [encode, LLVM2Lean.IR.PPtr.encode, LLVM2Lean.IR.Ptr.frags]
      rw [e]
      have := Equiv.Bridge.ByteRel.frag (ι := ι) p q (N.ofNat j) (by omega) hp
      simpa [hjn] using this
    | noprov a res sole st =>
      replace hp := hp.noprov_st none
      have e : (encode (.ptr 0) (.ptr (.noprov a res sole st)))[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj) =
          .bits (BitVec.ofNat 8 (a.toNat / 256 ^ j)) 0 := by
        simp only [encode, LLVM2Lean.IR.PPtr.encode]
        rw [ofRaw_getElem]; simp
      rw [e]
      have := Equiv.Bridge.ByteRel.noprov (ι := ι) p a res sole (N.ofNat j) (by omega) hp
      rw [hjn, addrByte_eq] at this; exact this
    | poison => cases hp
  | none => cases hdt; cases hty; simp [LLVM2Lean.IR.Ty.storable] at hst
  | poison dt t' ht =>
    cases hdv; subst hdt
    have := Equiv.Bridge.TyRel.unique (Equiv.Bridge.toTy?_sound ht) hty
    subst this
    show Equiv.Bridge.ByteRel ι poison_memory_byte _
    have e : (encode t' (LLVM2Lean.IR.Val.poisonOf t'))[j]'(by rw [LLVM2Lean.IR.length_encode]; exact hj) =
        LLVM2Lean.IR.Byte.poison := by
      cases hty <;> (try simp [LLVM2Lean.IR.Ty.storable] at hst) <;>
        simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill, encode, LLVM2Lean.IR.PVal.encode,
          LLVM2Lean.IR.PPtr.encode, getElem_poisons]
    rw [e]; exact Equiv.Bridge.ByteRel.poison ι 0
  | struct => cases hdt
  | arr => cases hdt
  | vec => cases hdt

end Equiv.Ops

open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] MemoryModelPrimitivesV
namespace Equiv.Ops
open Equiv.Bridge
open LLVM2Lean.IR (Mem) in
/-- **A write of related byte lists through an allocation's pointer** (`store`'s core;
`memset_core` for lists). -/
theorem write_core (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64) (n al : Nat) (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte)
    (hvl : vbs.length = n) (hll : lbs.length = n)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel μ.ι vbs[i] lbs[i])
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n al (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (write_bytes (addr, some [aid]) vbs) s)
      ((if n = 0 then (Except.ok m : Except LLVM2Lean.IR.Outcome Mem) else do
        let _ ← m.check (blockPtr b addr base) n al .write
        return m.writeBytes b (blockPtr b addr base).off.toNat lbs).map ((), ·)) := by
  have hb0 : b ≠ 0 := hmem.inj.1 _ _ _ hι
  obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hι
  have hofn := blockPtr_off_toNat b addr base (by omega) hoff
  generalize ho : (addr.toInt - base.toInt).toNat = o at hofn
  have hao : addr = Z.ofInt (base.toInt + o) := by
    rw [← Equiv.Bridge.Num.Z_ofInt_toInt addr]; congr 1; omega
  have hown := hmem.owned_or_not aid
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    have hv0 : vbs = [] := List.eq_nil_of_length_eq_zero hvl
    subst hv0
    have := runMemE_write_bytes s addr aid [] (fun i h => absurd h (Nat.not_lt_zero _))
    rw [this]
    simp only [setRange, setMem_memV]
    exact .val _ _ hmem
  rw [if_neg hn]
  have hA := hacc (Nat.pos_of_ne_zero hn)
  -- Vellvm is UB when a byte of the range is not one of `aid`
  have vub : ∀ i < n, NotOwned (memV s) aid (Z.ofInt (addr.toInt + i)) →
      ∃ e, runMemE (write_bytes (addr, some [aid]) (vbs)) s = .raise_ub e :=
    fun i hi hno => runMemE_write_bytes_ub s addr aid _ (fun j _ => hown _)
      ⟨i, by rw [hvl]; exact hi, hno⟩
  -- the byte at offset `o + i` from `base` is `addr + i`
  have hoffs : ∀ i : Nat, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) →
      o + i < μ.size aid ∧ k.live ≠ .freed ∧ (k.live = .alive → k.kind ≠ .func → o + i < k.size) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hmem.owned_offset hι hk hi
    rw [Z.toInt_ofInt] at h1 h2 h4
    have e : (addr.toInt + ↑i - base.toInt).toNat = o + i := by omega
    rw [e] at h2 h4
    exact ⟨h2, h3, h4⟩
  have ubL : ∀ (why : String) (x : Except LLVM2Lean.IR.Outcome Mem), x = .error (.ub why) →
      (∃ i < n, NotOwned (memV s) aid (Z.ofInt (addr.toInt + i))) →
      MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
        (runMemE (write_bytes (addr, some [aid]) (vbs)) s) (x.map ((), ·)) := by
    rintro why x rfl ⟨i, hi, hno⟩
    obtain ⟨e, he⟩ := vub i hi hno
    rw [he]; exact .ub e why
  unfold LLVM2Lean.IR.Mem.check
  simp only [if_neg hb0, hk]
  rw [if_neg hn]
  -- the liveness
  by_cases hfr : k.live = .freed
  · rw [if_pos hfr]
    refine ubL _ _ rfl ⟨0, Nat.pos_of_ne_zero hn, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((0 : Nat) : Int))) with h | h
    · exact absurd hfr (hoffs 0 h).2.1
    · exact h
  rw [if_neg hfr]
  have hdead : k.live ≠ .dead := hA.notDead k hk
  have hal : k.live = .alive := by cases h : k.live <;> simp_all
  have hhid := hA.notHidden k hk hal
  have hro := hA.writable k hk hal rfl
  have hfn := hA.notFunc k hk
  have hali := hA.aligned k hk hal
  simp only [hhid, hro, hal, Bool.false_eq_true, and_false, if_false]
  simp only [reduceCtorEq, and_false, if_false, false_and]
  by_cases hsz : k.size < (blockPtr b addr base).off.toNat + n
  · rw [if_pos hsz]
    rw [hofn] at hsz
    refine ubL _ _ rfl ⟨k.size - o, by omega, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((k.size - o : Nat) : Int))) with h | h
    · have := (hoffs _ h).2.2 hal hfn; omega
    · exact h
  rw [if_neg hsz]
  have hali1' : k.alignsAt (BitVec.ofInt 64 (addr.toInt - base.toInt)) al := hali
  rw [if_neg (fun h => h ⟨hali1'.1, .inl hali1'.2.1, .inl hali1'.2.2⟩)]
  have hofn' : (BitVec.ofInt 64 (addr.toInt - base.toInt)).toNat = o := hofn
  rw [hofn']
  rw [hofn] at hsz
  have hle : o + n ≤ μ.size aid := by have := hA.size k hk (by rw [hofn]; omega); rwa [hofn] at this
  have hown' := hmem.own_range hι hk hal o n hle
  have hwr := runMemE_write_bytes s addr aid (vbs) (by
    intro i hi
    have := hown' i (by omega); rw [← hao] at this; exact this)
  rw [hwr]
  refine .val _ _ ?_
  have := hmem.writeRange hι hk hal o (vbs) (lbs) (by omega)
    (by omega) (by omega) (fun i h => .inl (hrel i (by omega) h))
  have e : addr.toInt = base.toInt + o := by omega
  rw [e]; exact this


open LLVM2Lean.IR (Mem Ty Val encode) in
open Vellvm.Semantics.LLVMEvents (Store) in
/-- **`store` of a scalar** through an allocation's pointer. -/
theorem store_agree_base (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t) (hpos : 0 < t.storeSize)
    (dv : dvalue_base) (w : Val) (hv : ValRel μ.ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w)
    (hadm : t.admits w = true)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memoryM (Store (.DTYPE_Base dtb) (vptr (addr, some [aid])) (.DVALUE_Base dv))) s)
      ((Mem.store m t (.val (blockPtr b addr base)) w al).map ((), ·)) := by
  have e1 : runMemE (handle_memoryM (Store (.DTYPE_Base dtb) (vptr (addr, some [aid])) (.DVALUE_Base dv))) s =
      runMemE (write_bytes (addr, some [aid])
        ((List.range t.storeSize).map fun j => baseGen dv (N.ofNat j))) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift,
      base_to_bytes]
    rw [← hss]; rfl
  have e2 : Mem.store m t (.val (blockPtr b addr base)) w al =
      (do let _ ← m.check (blockPtr b addr base) t.storeSize al .write
          return m.writeBytes b (blockPtr b addr base).off.toNat (encode t w)) := by
    simp only [Mem.store, Mem.deref, hst, hadm]; rfl
  rw [e1, e2]
  have := write_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al
    ((List.range t.storeSize).map fun j => baseGen dv (N.ofNat j)) (encode t w) (by simp)
    (LLVM2Lean.IR.length_encode t w)
    (fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_range]
      exact base_byteRel μ.ι dtb t hty hst dv w hv i (by simpa using h1))
    (fun _ => hacc)
  rwa [if_neg (by omega)] at this

end Equiv.Ops
