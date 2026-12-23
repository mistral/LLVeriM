import Equiv.Ops.MemStore
/-!
# `load` under `MemRel μ`

* `load_agree_scalar`, `load_agree_ptr`: scalar and pointer loads (`PtrRun` for fragments).
* `read_core`: Vellvm's `read_bytes` through an allocation's pointer against LLVM2Lean's `check`
  (read) then `bytesOf`: the same UB, or byte lists related position by position by `ByteRel`,
  states unchanged (`write_core` for reads).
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

open LLVM2Lean.IR (Mem) in
/-- **A read of `n` bytes through an allocation's pointer** (`load`'s core): Vellvm's `read_bytes`
against LLVM2Lean's read `check` and the bytes it reads (`bytesOf`). Away from padding (`hnopad`),
the bytes are `ByteRel`-related one by one. -/
theorem read_core (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64) (n al : Nat) (hn : 0 < n)
    (hacc : AccessOk m (blockPtr b addr base) n al (μ.size aid) false)
    (hnopad : ∀ i < n, μ.pad b ((blockPtr b addr base).off.toNat + i) = false) :
    MemResultRel.Strict
      (fun (s', vbs) (lbs, m') => s' = s ∧ m' = m ∧ vbs.length = n ∧ lbs.length = n ∧
        (∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel μ.ι vbs[i] lbs[i]) ∧
        ∀ i (h : i < vbs.length),
          read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + i)) = some (vbs[i], some aid))
      (runMemE (read_bytes (addr, some [aid]) (N.ofNat n)) s)
      ((m.check (blockPtr b addr base) n al .read).map
        fun k => (m.bytesOf k (blockPtr b addr base) n, m)) := by
  have hb0 : b ≠ 0 := hmem.inj.1 _ _ _ hι
  obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hι
  have hofn := blockPtr_off_toNat b addr base (by omega) hoff
  generalize ho : (addr.toInt - base.toInt).toNat = o at hofn
  have hao : addr = Z.ofInt (base.toInt + o) := by
    rw [← Equiv.Bridge.Num.Z_ofInt_toInt addr]; congr 1; omega
  have hown := hmem.owned_or_not aid
  have hnN : (N.ofNat n).toNat = n := Equiv.Bridge.Num.N_toNat_ofNat n
  have hoffs : ∀ i : Nat, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) →
      o + i < μ.size aid ∧ k.live ≠ .freed ∧ (k.live = .alive → k.kind ≠ .func → o + i < k.size) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hmem.owned_offset hι hk hi
    rw [Z.toInt_ofInt] at h1 h2 h4
    have e : (addr.toInt + ↑i - base.toInt).toNat = o + i := by omega
    rw [e] at h2 h4
    exact ⟨h2, h3, h4⟩
  have ubL : ∀ (why : String) (x : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.BlockMeta),
      x = .error (.ub why) →
      (∃ i < n, NotOwned (memV s) aid (Z.ofInt (addr.toInt + i))) →
      MemResultRel.Strict
        (fun (s', vbs) (lbs, m') => s' = s ∧ m' = m ∧ vbs.length = n ∧ lbs.length = n ∧
          (∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel μ.ι vbs[i] lbs[i]) ∧
          ∀ i (h : i < vbs.length),
            read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + i)) = some (vbs[i], some aid))
        (runMemE (read_bytes (addr, some [aid]) (N.ofNat n)) s)
        (x.map fun k => (m.bytesOf k (blockPtr b addr base) n, m)) := by
    rintro why x rfl ⟨i, hi, hno⟩
    obtain ⟨e, he⟩ := runMemE_read_bytes_ub s addr aid (N.ofNat n) (fun j _ => hown _)
      ⟨i, by rw [hnN]; exact hi, hno⟩
    rw [he]; exact .ub e why
  unfold LLVM2Lean.IR.Mem.check
  simp only [if_neg hb0, hk]
  rw [if_neg (Nat.pos_iff_ne_zero.mp hn)]
  by_cases hfr : k.live = .freed
  · rw [if_pos hfr]
    refine ubL _ _ rfl ⟨0, hn, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((0 : Nat) : Int))) with h | h
    · exact absurd hfr (hoffs 0 h).2.1
    · exact h
  rw [if_neg hfr]
  have hdead : k.live ≠ .dead := hacc.notDead k hk
  have hal : k.live = .alive := by cases h : k.live <;> simp_all
  have hhid := hacc.notHidden k hk hal
  have hfn := hacc.notFunc k hk
  have hali := hacc.aligned k hk hal
  simp only [hhid, Bool.false_eq_true, and_false, if_false]
  simp only [reduceCtorEq, false_and, if_false]
  by_cases hsz : k.size < (blockPtr b addr base).off.toNat + n
  · rw [if_pos hsz]
    rw [hofn] at hsz
    refine ubL _ _ rfl ⟨k.size - o, by omega, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((k.size - o : Nat) : Int))) with h | h
    · have := (hoffs _ h).2.2 hal hfn; omega
    · exact h
  rw [if_neg hsz]
  rw [if_neg (fun h => h ⟨hali.1, .inl hali.2.1, .inl hali.2.2⟩)]
  have hre : m.reused k = false := LLVM2Lean.IR.Mem.reused_of_live_ne hdead
  simp only [hre, Bool.false_eq_true, and_false, if_false]
  have hle : o + n ≤ μ.size aid := by
    have := hacc.size k hk (by omega); rwa [hofn] at this
  have hown' := hmem.own_range hι hk hal o n hle
  obtain ⟨vbs, hl, hb, hr⟩ := runMemE_read_bytes s addr aid (N.ofNat n) (by
    intro i hi; rw [hnN] at hi
    have := hown' i hi; rw [← hao] at this; exact this)
  rw [hr]
  refine .val _ _ ⟨rfl, rfl, by show vbs.length = n; omega, ?_, ?_⟩
  · simp [LLVM2Lean.IR.Mem.bytesOf, hal]
  refine ⟨?_, fun i h => hb i (hl ▸ h)⟩
  · intro i h1 h2
    have hbi := hb i (hl ▸ h1)
    obtain ⟨aid', b', base', k', e1, e2, e3, -, -, e6, -, -⟩ := hmem.bytesV' _ _ _ hbi (VOnly.not_mapped hι)
    cases e1; rw [hι] at e2; cases e2; rw [hk] at e3; cases e3
    have hoi : ((Z.ofInt (addr.toInt + i)).toInt - base.toInt).toNat = o + i := by
      rw [Z.toInt_ofInt]; omega
    have := e6 hal
    rw [hoi, if_pos (by rw [hl, hnN] at h1; omega)] at this
    have hlb : (m.bytesOf k (blockPtr b addr base) n)[i] = m.byteAt b (o + i) := by
      simp [LLVM2Lean.IR.Mem.bytesOf, hal, LLVM2Lean.IR.Mem.readBytes, hofn]
    rw [hlb]
    rcases this with h | ⟨hp, -⟩
    · exact h
    · have := hnopad i (by rw [hl, hnN] at h1; exact h1)
      rw [hofn] at this; rw [this] at hp; cases hp

end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge

theorem bit1_cases (x : Vellvm.Numeric.Integers.bit_int 1) :
    (Vellvm.Numeric.Integers.unsigned 1 x).toInt = 0 ∨ (Vellvm.Numeric.Integers.unsigned 1 x).toInt = 1 := by
  have := Equiv.Bridge.Int.unsigned_toInt 1 x
  have h2 : (Equiv.Bridge.Int.toBV 1 x).toNat < 2 := (Equiv.Bridge.Int.toBV 1 x).isLt
  rw [this]; omega

theorem mod_two_pow_succ (X n : Nat) : X % 2 ^ (n + 1) = X % 2 + 2 * (X / 2 % 2 ^ n) := by
  rw [Nat.pow_succ', Nat.mod_mul]

theorem eoup_bind_some {A B : Type} (a : A) (k : A → EOUP B) :
    (bind (m := EOUP) (raise_ret (some a) : EOU (Option A)) k) = k a := rfl
theorem eoup_bind_none {A B : Type} (k : A → EOUP B) :
    (bind (m := EOUP) (raise_ret none : EOU (Option A)) k) = raise_ret none := rfl

/-- Vellvm's bits of a byte read as an integer, against LLVM2Lean's data `v` and mask `pm`. -/
theorem bits_val (v pm : BitVec 8) : ∀ (bits : List memory_bit) (j0 : Nat),
    (∀ j (h : j < bits.length), BitRel bits[j] v pm (j0 + j)) →
    ((∃ j < bits.length, pm.getLsbD (j0 + j) = true) ∧
        map_monad (m := EOUP) memory_bit_to_bit bits = raise_ret none) ∨
    ((∀ j < bits.length, pm.getLsbD (j0 + j) = false) ∧ ∃ zs,
        map_monad (m := EOUP) memory_bit_to_bit bits = raise_ret (some zs) ∧
        (concat_bits_Z zs).toInt = ((v.toNat >>> j0) % 2 ^ bits.length : Nat))
  | [], j0, _ => .inr ⟨fun _ h => absurd h (Nat.not_lt_zero _), [], rfl, by simp [concat_bits_Z]⟩
  | b :: bs, j0, hrel => by
    have h0 := hrel 0 (by simp)
    have ih := bits_val v pm bs (j0 + 1) (fun j h => by
      have := hrel (j + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
      rw [show j0 + (j + 1) = j0 + 1 + j by omega] at this; exact this)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    cases b with
    | Bit_ptr p i => exact absurd h0 id
    | Bit_psn =>
      exact .inl ⟨⟨0, by simp, by simpa [BitRel] using h0⟩, rfl⟩
    | Bit_bit x =>
      simp only [BitRel] at h0
      obtain ⟨hp0, hv0⟩ := h0
      show _ ∨ _
      rcases ih with ⟨⟨j, hj, hpj⟩, hr⟩ | ⟨hp, zs, hr, hz⟩
      · refine .inl ⟨⟨j + 1, by simp; omega, by rw [show j0 + (j+1) = j0 + 1 + j by omega]; exact hpj⟩, ?_⟩
        simp only [map_monad, memory_bit_to_bit]
        show bind (m := EOUP) (raise_ret (some _)) _ = _
        rw [eoup_bind_some, hr, eoup_bind_none]
      · refine .inr ⟨fun j hj => ?_, Vellvm.Numeric.Integers.unsigned 1 x :: zs, ?_, ?_⟩
        · cases j with
          | zero => simpa using hp0
          | succ j => rw [show j0 + (j+1) = j0 + 1 + j by omega]; exact hp j (by simp at hj; omega)
        · simp only [map_monad, memory_bit_to_bit]
          show bind (m := EOUP) (raise_ret (some _)) _ = _
          rw [eoup_bind_some, hr, eoup_bind_some]; rfl
        · show (Z.add (Vellvm.Numeric.Integers.unsigned 1 x) (Z.shiftl (concat_bits_Z zs) 1)).toInt = _
          rw [Equiv.Bridge.Num.Z_add_toInt, Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by decide), hz]
          rw [show Z.toInt 1 = 1 from rfl, Int.shiftLeft_eq, show ((1:Int).toNat) = 1 from rfl]
          have hb : (v.toNat >>> j0) % 2 = if v.getLsbD j0 then 1 else 0 := by
            have := Nat.mod_two_eq_zero_or_one (v.toNat >>> j0)
            rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
            rcases this with h | h <;> simp [h]
          rw [hv0] at hb
          have hsh : v.toNat >>> (j0 + 1) = (v.toNat >>> j0) / 2 := by
            rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (v.toNat >>> j0) 1]
          rw [hsh, List.length_cons, mod_two_pow_succ]
          generalize v.toNat >>> j0 = X at hb ⊢
          have hx : (Vellvm.Numeric.Integers.unsigned 1 x == 1) = decide ((Vellvm.Numeric.Integers.unsigned 1 x).toInt = 1) := by
            rcases bit1_cases x with h | h
            · have : Vellvm.Numeric.Integers.unsigned 1 x ≠ 1 := fun e => by rw [e] at h; cases h
              simp [this, h]
            · have : Vellvm.Numeric.Integers.unsigned 1 x = 1 := Z.toInt_inj (by rw [h]; rfl)
              simp [this]
          rw [hx] at hb
          rcases bit1_cases x with h | h <;> rw [h] <;> simp at hb <;> rw [h] at hb <;> simp at hb <;> push_cast <;> omega
end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.LLVMEvents (Load) in
theorem load_run (dt : Vellvm.Syntax.DynamicTypes.dtyp) (addr : Z) (aid : N) (s : VState) :
    runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s =
      bind (runMemE (read_bytes (addr, some [aid]) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt)) s)
        (fun r => (fun v => (r.1, v)) <$> memory_bytes_to_dvalue r.2 dt) := by
  simp only [handle_memoryM, read_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift]
  rfl
end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge

/-- Byte `i` of an address, as Vellvm's `extract_byte_Z` computes it, is LLVM2Lean's `addrByte`. -/
theorem addr_byte_int (a : Int) (i : Nat) (hi : i < 8) :
    (a >>> (8 * i)) % 256 = ((BitVec.ofInt 64 a).extractLsb' (8 * i) 8 |>.toNat : Int) := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Int.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have hn : (0:Int) ≤ a % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg hn]
  rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl, Int.natCast_pow, Int.natCast_pow]
  have hpos : (0:Int) < (2:Nat) ^ (8 * i) := Int.pow_pos (by decide)
  have hk : ((2:Nat):Int) ^ 64 = 256 * ((2:Nat):Int) ^ (56 - 8 * i) * ((2:Nat):Int) ^ (8 * i) := by
    rw [show (256:Int) = ((2:Nat):Int) ^ 8 from rfl, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have ha := Int.emod_add_ediv_mul a (((2:Nat):Int) ^ 64)
  generalize a % ((2:Nat):Int) ^ 64 = r at ha
  generalize a / ((2:Nat):Int) ^ 64 = q at ha
  subst ha
  rw [hk, ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by omega), Int.mul_comm q, Int.mul_assoc,
    Int.add_mul_emod_self_left]

theorem extract_byte_toInt (x : Z) (i : N) (hi : i.toNat < 8) :
    (extract_byte_Z x i).toInt = (addrByte (BitVec.ofInt 64 x.toInt) i.toNat).toNat := by
  unfold extract_byte_Z addrByte
  show (Z.modulo (Z.shiftr x (Z.mul (Z.of_N i) 8)) 256).toInt = _
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide),
    Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _ (by
      rw [Z.toInt_mul, Equiv.Bridge.Num.Z_of_N_toInt, show Z.toInt 8 = 8 from rfl]; omega)]
  rw [Z.toInt_mul, Equiv.Bridge.Num.Z_of_N_toInt, show Z.toInt 8 = 8 from rfl,
    show Z.toInt 256 = 256 from rfl]
  rw [show ((i.toNat : Int) * 8).toNat = 8 * i.toNat by omega]
  exact addr_byte_int _ _ hi

/-- **One byte read as an integer**: a byte related to a byte other than a pointer fragment on
LLVM2Lean's side is data bits; Vellvm reads their value when no bit is poison, poison otherwise. -/
theorem byte_val {ι : PtrMap} {mb : memory_byte} {lb : LLVM2Lean.IR.Byte} (h : ByteRel ι mb lb)
    (hnf : ∀ p i as, lb ≠ .frag p i as) :
    ∃ v pm, lb = .bits v pm ∧
      ((pm = 0 ∧ ∃ z, memory_byte_to_Z mb = raise_ret (some z) ∧ z.toInt = v.toNat) ∨
       (pm ≠ 0 ∧ memory_byte_to_Z mb = raise_ret none)) := by
  cases h with
  | int x =>
    refine ⟨_, _, rfl, .inl ⟨rfl, _, rfl, ?_⟩⟩
    exact Equiv.Bridge.Int.unsigned_toInt 8 x
  | frag => exact absurd rfl (hnf _ _ _)
  | noprov p a res sole i hi hp =>
    refine ⟨_, _, rfl, .inl ⟨rfl, _, rfl, ?_⟩⟩
    have ha : a = BitVec.ofInt 64 p.1.toInt := by cases hp <;> rfl
    subst ha
    exact extract_byte_toInt p.1 i hi
  | mixed bits v pm hl hb =>
    refine ⟨v, pm, rfl, ?_⟩
    have := bits_val v pm bits 0 (fun j h => by simpa using hb j h)
    rcases this with ⟨⟨j, hj, hpj⟩, hr⟩ | ⟨hp, zs, hr, hz⟩
    · refine .inr ⟨fun e => by subst e; simp at hpj, ?_⟩
      show bind (m := EOUP) (map_monad (m := EOUP) memory_bit_to_bit bits) _ = _
      rw [hr]; rfl
    · refine .inl ⟨?_, concat_bits_Z zs, ?_, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro j hj
        have := hp j (by rw [hl]; exact hj); simpa using this
      · show bind (m := EOUP) (map_monad (m := EOUP) memory_bit_to_bit bits) _ = _
        rw [hr]; rfl
      · rw [hz, hl]; simp only [Nat.shiftRight_zero]
        rw [Nat.mod_eq_of_lt v.isLt]

open LLVM2Lean.IR in
/-- **What Vellvm and LLVM2Lean read from one byte as an integer** (`byte_val`'s conclusion): data
bits `v` with poison mask `pm`; with no poison bit Vellvm reads their value, with one it reads
poison. -/
def ByteVal (mb : memory_byte) (lb : Byte) : Prop :=
  ∃ v pm, lb = .bits v pm ∧
    ((pm = 0 ∧ ∃ z, memory_byte_to_Z mb = raise_ret (some z) ∧ z.toInt = v.toNat) ∨
     (pm ≠ 0 ∧ memory_byte_to_Z mb = raise_ret none))

open LLVM2Lean.IR in
/-- **What Vellvm and LLVM2Lean read from byte lists as an integer** (`bytes_val`'s conclusion):
LLVM2Lean's raw view exists; with no poison bit Vellvm reads the raw data, with one it reads
poison. -/
def BytesVal (vbs : List memory_byte) (lbs : List Byte) : Prop :=
  ∃ d pm, Bytes.raw lbs = some (d, pm) ∧
    ((pm = 0 ∧ ∃ zs, map_monad (m := EOUP) memory_byte_to_Z vbs = raise_ret (some zs) ∧
        (concat_bytes_Z zs).toInt = d) ∨
     (pm ≠ 0 ∧ map_monad (m := EOUP) memory_byte_to_Z vbs = raise_ret none))

open LLVM2Lean.IR in
/-- `BytesVal` from `ByteVal` byte by byte. -/
theorem bytes_val_of : ∀ {vbs : List memory_byte} {lbs : List Byte},
    vbs.length = lbs.length →
    (∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteVal vbs[i] lbs[i]) →
    BytesVal vbs lbs
  | [], [], _, _ => ⟨0, 0, rfl, .inl ⟨rfl, [], rfl, rfl⟩⟩
  | mb :: vbs, lb :: lbs, hl, hr => by
    obtain ⟨v, pm, rfl, hb⟩ : ByteVal mb lb := hr 0 (by simp) (by simp)
    obtain ⟨d, pm', hraw, hval⟩ := bytes_val_of (vbs := vbs) (lbs := lbs) (by simpa using hl)
      (fun i h1 h2 => hr (i + 1) (by simp; omega) (by simp; omega))
    refine ⟨v.toNat + 256 * d, pm.toNat + 256 * pm', by simp [hraw], ?_⟩
    show (pm.toNat + 256 * pm' = 0 ∧ ∃ zs, bind (m := EOUP) (memory_byte_to_Z mb) (fun b =>
        bind (m := EOUP) (map_monad (m := EOUP) memory_byte_to_Z vbs) (fun bs => pure (b :: bs)))
        = raise_ret (some zs) ∧ _) ∨ (_ ∧ bind (m := EOUP) (memory_byte_to_Z mb) (fun b =>
        bind (m := EOUP) (map_monad (m := EOUP) memory_byte_to_Z vbs) (fun bs => pure (b :: bs)))
        = raise_ret none)
    rcases hb with ⟨rfl, z, hz, hzv⟩ | ⟨hpm, hz⟩
    · rw [hz, eoup_bind_some]
      rcases hval with ⟨rfl, zs, hzs, hd⟩ | ⟨hpm', hzs⟩
      · refine .inl ⟨by simp, z :: zs, by rw [hzs, eoup_bind_some]; rfl, ?_⟩
        show (Z.add z (Z.shiftl (concat_bytes_Z zs) 8)).toInt = _
        rw [Equiv.Bridge.Num.Z_add_toInt,
          Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by decide), hd, hzv,
          show (Z.toInt 8).toNat = 8 from rfl, Int.shiftLeft_eq]
        rw [show (2:Int) ^ 8 = 256 from rfl]; omega
      · refine .inr ⟨by omega, by rw [hzs, eoup_bind_none]⟩
    · refine .inr ⟨?_, by rw [hz, eoup_bind_none]⟩
      have : pm.toNat ≠ 0 := fun e => hpm (BitVec.eq_of_toNat_eq e)
      omega

open LLVM2Lean.IR in
/-- **Bytes read as an integer**: `ByteRel`-related byte lists without a pointer fragment on
LLVM2Lean's side are `BytesVal`. -/
theorem bytes_val {ι : PtrMap} {vbs : List memory_byte} {lbs : List Byte}
    (hl : vbs.length = lbs.length)
    (hr : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hnf : ∀ p i as, Byte.frag p i as ∉ lbs) : BytesVal vbs lbs :=
  bytes_val_of hl fun i h1 h2 =>
    byte_val (hr i h1 h2) (fun p j as e => hnf p j as (e ▸ List.getElem_mem h2))

open LLVM2Lean.IR in
/-- **An integer read from bytes whose integer reads agree** (`BytesVal`, whole bytes): Vellvm's
value and LLVM2Lean's `decode` are `ValRel`-related. -/
theorem int_decode_of {ι : PtrMap} (sz : positive) (hw : sz.toNat % 8 = 0)
    {vbs : List memory_byte} {lbs : List Byte}
    (hlw : lbs.length = sz.toNat / 8) (hbv : BytesVal vbs lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_I sz) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base dv) (decode (.int sz.toNat) lbs) := by
  obtain ⟨d, pm, hraw, hv⟩ := hbv
  have hext : (N.modulo (Npos sz) 8).eqb 0 = true := by
    rw [Equiv.Bridge.Num.N_eqb_toNat, Equiv.Bridge.Num.N_modulo_toNat]; simpa using hw
  have hint : memory_bytes_to_int sz vbs =
      bind (m := EOUP) (map_monad (m := EOUP) memory_byte_to_Z vbs) (fun v => pure (concat_bytes_Z v)) := by
    simp only [memory_bytes_to_int, hext, Bool.not_true]; rfl
  have hlt := (Bytes.raw_lt hraw).1
  rw [hlw, show (256:Nat) ^ (sz.toNat / 8) = 2 ^ sz.toNat by
    rw [show (256:Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega] at hlt
  rcases hv with ⟨rfl, zs, hzs, hd⟩ | ⟨hpm, hzs⟩
  · refine ⟨.DVALUE_I sz (Vellvm.Numeric.Integers.repr sz (concat_bytes_Z zs)), ?_, ?_⟩
    · show absorb_pois (memory_bytes_to_int sz vbs) _ = _
      rw [hint, hzs, eoup_bind_some]; rfl
    · simp only [decode, PVal.decode, hraw, hlt, ↓reduceIte]
      have : Equiv.Bridge.Int.toBV sz (Vellvm.Numeric.Integers.repr sz (concat_bytes_Z zs)) =
          BitVec.ofNat sz.toNat d := by
        rw [Equiv.Bridge.Int.toBV_repr, hd]; rfl
      rw [← this]; exact .int _ _
  · refine ⟨.DVALUE_Poison, ?_, ?_⟩
    · show absorb_pois (memory_bytes_to_int sz vbs) _ = _
      rw [hint, hzs, eoup_bind_none]; rfl
    · have : decode (.int sz.toNat) lbs = Val.poisonOf (.int sz.toNat) := by
        simp only [decode, PVal.decode, hraw]
        split
        · rename_i h; cases h; exact absurd rfl hpm
        · rfl
      rw [this]; exact .poison _ _ rfl

open Vellvm.Numeric in
open Equiv.Bridge.Int in
/-- Vellvm's byte concatenation at a fixed width is the unbounded one, truncated. -/
theorem toBV_concat_bytes_vint (sz : positive) (hsz : 4 ≤ sz.toNat) : ∀ zs : List Z,
    toBV sz (concat_bytes_vint (I := Integers.bit_int sz) (zs.map (Integers.repr sz))) =
      BitVec.ofInt sz.toNat (concat_bytes_Z zs).toInt
  | [] => by
    show toBV sz (Integers.repr sz 0) = _
    rw [toBV_repr]; rfl
  | z :: zs => by
    show toBV sz (Integers.add sz (Integers.repr sz z)
      (Integers.shl sz (concat_bytes_vint (zs.map (Integers.repr sz))) (Integers.repr sz 8))) = _
    rw [toBV_add, toBV_shl, toBV_repr, toBV_repr, toBV_concat_bytes_vint sz hsz zs]
    have h8 : (BitVec.ofInt sz.toNat (Z.toInt 8)).toNat = 8 := by
      rw [BitVec.toNat_ofInt, show Z.toInt 8 = 8 from rfl]
      have : (8:Int) < 2 ^ sz.toNat := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hsz
        have : (8:Nat) < 2 ^ sz.toNat := by simp at this; omega
        exact_mod_cast this
      rw [Int.emod_eq_of_lt (by decide) (by exact_mod_cast this)]; rfl
    rw [h8]
    show _ = BitVec.ofInt sz.toNat (Z.add z (Z.shiftl (concat_bytes_Z zs) 8)).toInt
    rw [Equiv.Bridge.Num.Z_add_toInt, Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by decide),
      show (Z.toInt 8).toNat = 8 from rfl, BitVec.ofInt_add]
    congr 1
    rw [Int.shiftLeft_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
    have hp : (0:Int) < 2 ^ sz.toNat := Int.pow_pos (by decide)
    have hpM : 0 < 2 ^ sz.toNat := Nat.pow_pos (by decide)
    generalize (concat_bytes_Z zs).toInt = c
    generalize 2 ^ sz.toNat = M at hpM ⊢
    apply Int.ofNat_inj.1
    have h1 : (0:Int) ≤ c % (M:Int) := Int.emod_nonneg _ (by omega)
    have h2 : (0:Int) ≤ c * 2 ^ 8 % (M:Int) := Int.emod_nonneg _ (by omega)
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
      Int.natCast_pow, show ((2:Nat):Int) = 2 from rfl, Int.mul_emod, Int.emod_emod,
      ← Int.mul_emod]

open LLVM2Lean.IR in
/-- Bytes with no poison bit read as the value `d` at a width `8 * length`: `PVal.decode` gives it. -/
theorem pval_decode_val {lbs : List Byte} {d : Nat} (w : Nat) (hw : lbs.length = w / 8) (h8 : w % 8 = 0)
    (hraw : Bytes.raw lbs = some (d, 0)) : PVal.decode w lbs = .val (BitVec.ofNat w d) := by
  have hlt := (Bytes.raw_lt hraw).1
  rw [hw, show (256:Nat) ^ (w / 8) = 2 ^ w by
    rw [show (256:Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega] at hlt
  simp only [PVal.decode, hraw, hlt, ↓reduceIte]

open LLVM2Lean.IR in
theorem pval_decode_poison {lbs : List Byte} {d pm : Nat} (w : Nat) (hpm : pm ≠ 0)
    (hraw : Bytes.raw lbs = some (d, pm)) : PVal.decode w lbs = .poison := by
  simp only [PVal.decode, hraw]
  split
  · rename_i h; cases h; exact absurd rfl hpm
  · rfl

open LLVM2Lean.IR in
open Vellvm.Numeric Equiv.Bridge.Int Equiv.Bridge.Float in
/-- **A `float` read from bytes whose integer reads agree** (`BytesVal`). -/
theorem float_decode_of {ι : PtrMap}
    {vbs : List memory_byte} {lbs : List Byte}
    (hlw : lbs.length = 4) (hbv : BytesVal vbs lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_FP .FP_float) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_FP .FP_float)) (.DVALUE_Base dv) (decode (.fp .float) lbs) := by
  obtain ⟨d, pm, hraw, hv⟩ := hbv
  rcases hv with ⟨rfl, zs, hzs, hd⟩ | ⟨hpm, hzs⟩
  · refine ⟨.DVALUE_Float (Floats.Float32.of_bits (concat_bytes_Z_vint zs)), ?_, ?_⟩
    · show absorb_pois (map_monad memory_byte_to_Z vbs) _ = _
      rw [absorb_pois, catch_pois, hzs]; rfl
    · show ValRel ι _ _ (.int 32 (PVal.decode 32 lbs))
      rw [pval_decode_val 32 (by omega) (by decide) hraw]
      have hb : toBV 32 (concat_bytes_Z_vint (I := Integers.bit_int 32) zs) = BitVec.ofNat 32 d := by
        have := toBV_concat_bytes_vint 32 (by decide) zs
        rw [hd] at this
        exact this
      have : Floats.Float32.of_bits (concat_bytes_Z_vint zs) =
          ofBits32 (BitVec.ofNat 32 d) := by
        have e := Float32_of_bits_ofBV (toBV 32 (concat_bytes_Z_vint (I := Integers.bit_int 32) zs))
        rw [ofBV_toBV] at e
        exact e.trans (congrArg ofBits32 hb)
      rw [this]
      have := ValRel.float (ι := ι) (ofBits32 (BitVec.ofNat 32 d))
      rwa [toBits32_ofBits32] at this
  · refine ⟨.DVALUE_Poison, ?_, ?_⟩
    · show absorb_pois (map_monad memory_byte_to_Z vbs) _ = _
      rw [absorb_pois, catch_pois, hzs]; rfl
    · show ValRel ι _ _ (.int 32 (PVal.decode 32 lbs))
      rw [pval_decode_poison 32 hpm hraw]
      exact .poison _ (.fp .float) rfl

open LLVM2Lean.IR in
open Vellvm.Numeric Equiv.Bridge.Int Equiv.Bridge.Float in
/-- **A `double` read from bytes whose integer reads agree** (`BytesVal`). -/
theorem double_decode_of {ι : PtrMap}
    {vbs : List memory_byte} {lbs : List Byte}
    (hlw : lbs.length = 8) (hbv : BytesVal vbs lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_FP .FP_double) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_FP .FP_double)) (.DVALUE_Base dv) (decode (.fp .double) lbs) := by
  obtain ⟨d, pm, hraw, hv⟩ := hbv
  rcases hv with ⟨rfl, zs, hzs, hd⟩ | ⟨hpm, hzs⟩
  · refine ⟨.DVALUE_Double (Floats.Float.of_bits (concat_bytes_Z_vint zs)), ?_, ?_⟩
    · show absorb_pois (map_monad memory_byte_to_Z vbs) _ = _
      rw [absorb_pois, catch_pois, hzs]; rfl
    · show ValRel ι _ _ (.int 64 (PVal.decode 64 lbs))
      rw [pval_decode_val 64 (by omega) (by decide) hraw]
      have hb : toBV 64 (concat_bytes_Z_vint (I := Integers.bit_int 64) zs) = BitVec.ofNat 64 d := by
        have := toBV_concat_bytes_vint 64 (by decide) zs
        rw [hd] at this
        exact this
      have : Floats.Float.of_bits (concat_bytes_Z_vint zs) =
          ofBits64 (BitVec.ofNat 64 d) := by
        have e := Float_of_bits_ofBV (toBV 64 (concat_bytes_Z_vint (I := Integers.bit_int 64) zs))
        rw [ofBV_toBV] at e
        exact e.trans (congrArg ofBits64 hb)
      rw [this]
      have := ValRel.double (ι := ι) (ofBits64 (BitVec.ofNat 64 d))
      rwa [toBits64_ofBits64] at this
  · refine ⟨.DVALUE_Poison, ?_, ?_⟩
    · show absorb_pois (map_monad memory_byte_to_Z vbs) _ = _
      rw [absorb_pois, catch_pois, hzs]; rfl
    · show ValRel ι _ _ (.int 64 (PVal.decode 64 lbs))
      rw [pval_decode_poison 64 hpm hraw]
      exact .poison _ (.fp .double) rfl

open LLVM2Lean.IR in
/-- **An integer read from related bytes** (whole bytes, no pointer fragment on LLVM2Lean's side):
Vellvm's value and LLVM2Lean's `decode` are `ValRel`-related. -/
theorem int_decode {ι : PtrMap} (sz : positive) (hw : sz.toNat % 8 = 0)
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hlw : lbs.length = sz.toNat / 8)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hnf : ∀ p i as, Byte.frag p i as ∉ lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_I sz) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base dv) (decode (.int sz.toNat) lbs) :=
  int_decode_of sz hw hlw (bytes_val hlen hrel hnf)

open LLVM2Lean.IR in
/-- **A `float` read from related bytes** (no pointer fragment on LLVM2Lean's side). -/
theorem float_decode {ι : PtrMap}
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hlw : lbs.length = 4)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hnf : ∀ p i as, Byte.frag p i as ∉ lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_FP .FP_float) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_FP .FP_float)) (.DVALUE_Base dv) (decode (.fp .float) lbs) :=
  float_decode_of hlw (bytes_val hlen hrel hnf)

open LLVM2Lean.IR in
/-- **A `double` read from related bytes** (no pointer fragment on LLVM2Lean's side). -/
theorem double_decode {ι : PtrMap}
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hlw : lbs.length = 8)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hnf : ∀ p i as, Byte.frag p i as ∉ lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs (.DTYPE_FP .FP_double) = raise_ret dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_FP .FP_double)) (.DVALUE_Base dv) (decode (.fp .double) lbs) :=
  double_decode_of hlw (bytes_val hlen hrel hnf)

end Equiv.Ops

/-! ## Scalar `load`

`load_agree_scalar`: an integer, `float`, `double` or `ptr` load with no pointer fragment among the
bytes read (a pointer then reads as an address without provenance, or poison, on both sides); `LoadAgreeScalarAddr`: the same with fragments, under `AddrAgree` (proved in `MemLoadAddr.lean`). -/

namespace Equiv.Ops
open Equiv.Bridge

/-- Vellvm's `take` of at least the list's length is the list. -/
theorem take_all {A : Type} : ∀ (l : List A) (n : N), l.length ≤ n.toNat →
    Vellvm.Utils.ListUtil.take n l = l
  | [], _, _ => by unfold Vellvm.Utils.ListUtil.take; rfl
  | x :: l, n, h => by
    unfold Vellvm.Utils.ListUtil.take
    have hn : N.eqb N0 n = false := by
      rw [Equiv.Bridge.Num.N_eqb_toNat]; simp at h ⊢; show ¬ (0 = n.toNat); omega
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rw [take_all l _ (by rw [Equiv.Bridge.Num.N_pred_toNat]; simp at h; omega)]
set_option pp.explicit false in

/-- The `Sizeof` instance's store size of a base type is `Store_size_dtyp`'s. -/
theorem store_size_base (dtb) :
    Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (Vellvm.Syntax.DynamicTypes.DTYPE_Base dtb) =
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb) := rfl

/-- `valid_pointer_bits` returns a value (no error). -/
theorem vpbits_ret (p : VPtr) (base : N) : ∀ (bits : List memory_bit) (off : N),
    ∃ c, valid_pointer_bits (Pa := ParamsV) p base off bits = raise_ret c
  | [], _ => ⟨_, rfl⟩
  | .Bit_psn :: _, _ => ⟨_, rfl⟩
  | .Bit_bit _ :: _, _ => ⟨_, rfl⟩
  | .Bit_ptr q j :: rest, off => by
    unfold valid_pointer_bits
    split
    · split
      · exact vpbits_ret p base rest _
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem vpbyte_ret (p : VPtr) (idx : N) (mb : memory_byte) :
    ∃ c, valid_pointer_byte (Pa := ParamsV) p idx mb = raise_ret c := by
  cases mb with
  | BYTE_I x => exact ⟨_, rfl⟩
  | BYTE_Pointer q i =>
    simp only [valid_pointer_byte]
    split <;> exact ⟨_, rfl⟩
  | BYTE_Mixed bits => exact vpbits_ret p _ bits 0

theorem vpbytes_ret (p : VPtr) : ∀ (vbs : List memory_byte) (idx : N),
    ∃ c, valid_pointer_bytes (Pa := ParamsV) p idx vbs = raise_ret c
  | [], _ => ⟨_, rfl⟩
  | mb :: rest, idx => by
    obtain ⟨c, hc⟩ := vpbyte_ret p idx mb
    show ∃ c, bind (m := EOUP) (valid_pointer_byte p idx mb) _ = _
    rw [hc]
    rcases c with _ | _ | _
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact vpbytes_ret p rest _

/-- A byte with no first pointer bit that `valid_pointer_byte` accepts is a pointer byte of `p`
at `idx`. -/
theorem vpbyte_true (p : VPtr) (idx : N) (mb : memory_byte)
    (hm : ∀ q i rest, mb ≠ .BYTE_Mixed (.Bit_ptr q i :: rest))
    (h : valid_pointer_byte (Pa := ParamsV) p idx mb = raise_ret (some true)) :
    mb = .BYTE_Pointer p idx := by
  cases mb with
  | BYTE_I x => cases h
  | BYTE_Pointer q i =>
    simp only [valid_pointer_byte] at h
    split at h
    · rename_i hpq
      have e : N.eqb idx i = true := by injection h with h; injection h
      rw [Equiv.Bridge.Num.N_eqb_toNat] at e
      have := Equiv.Bridge.Num.N_toNat_inj (by simpa using e)
      simp at hpq; subst hpq; subst this; rfl
    · cases h
  | BYTE_Mixed bits =>
    rcases bits with _ | ⟨b, rest⟩
    · change raise_ret (some (N.eqb 0 8)) = _ at h; cases h
    · cases b with
      | Bit_ptr q i => exact absurd rfl (hm q i rest)
      | Bit_psn => change raise_ret none = _ at h; cases h
      | Bit_bit _ => change raise_ret (some false) = _ at h; cases h

theorem vpbytes_true (p : VPtr) : ∀ (vbs : List memory_byte) (idx : N),
    (∀ mb ∈ vbs, ∀ q i rest, mb ≠ .BYTE_Mixed (.Bit_ptr q i :: rest)) →
    valid_pointer_bytes (Pa := ParamsV) p idx vbs = raise_ret (some true) →
    ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat (idx.toNat + k))
  | [], _, _, _, k, hk => absurd hk (by simp)
  | mb :: rest, idx, hm, h, k, hk => by
    obtain ⟨c, hc⟩ := vpbyte_ret p idx mb
    change bind (m := EOUP) (valid_pointer_byte p idx mb) _ = _ at h
    rw [hc] at h
    rcases c with _ | _ | _
    · cases h
    · cases h
    · have h0 := vpbyte_true p idx mb (hm mb List.mem_cons_self) hc
      cases k with
      | zero => simpa [Equiv.Bridge.Num.N_ofNat_toNat] using h0
      | succ k =>
        have := vpbytes_true p rest (1 + idx) (fun mb h => hm mb (List.mem_cons_of_mem _ h)) h k
          (by simpa using hk)
        simp only [List.getElem_cons_succ]
        rw [this]; congr 2
        rw [show (1 + idx : N) = N.add 1 idx from rfl, Equiv.Bridge.Num.N_add_toNat]
        simp; omega

theorem ptrRel_noprov_addr {ι : PtrMap} {p : VPtr} {a : BitVec 64} {r s}
    (h : PtrRel ι p (.noprov a r s)) : a = BitVec.ofInt 64 p.1.toInt ∧ (p.2 = some [] ∨ p.2 = none) := by
  cases h <;> simp

theorem ptrRel_noprov_of {ι : PtrMap} {p : VPtr} {a : BitVec 64} {r s}
    (h : PtrRel ι p (.noprov a r s)) (r' s') : PtrRel ι p (.noprov a r' s') := by
  cases h
  · exact .noprovNil _ _ _ _
  · exact .noprovWild _ _ _ _

/-- A byte related to a defined data byte is accepted or refused by `valid_pointer_byte`, never
poison. -/
theorem vpbyte_some {ι : PtrMap} (p : VPtr) (idx : N) {mb : memory_byte} {v : BitVec 8}
    (h : ByteRel ι mb (.bits v 0)) : ∃ c, valid_pointer_byte (Pa := ParamsV) p idx mb = raise_ret (some c) := by
  cases h with
  | int x => exact ⟨_, rfl⟩
  | noprov q a res sole i hi hp =>
    simp only [valid_pointer_byte]; split <;> exact ⟨_, rfl⟩
  | mixed bits _ _ hl hb =>
    rcases bits with _ | ⟨b, rest⟩
    · cases hl
    · have := hb 0 (by simp)
      cases b with
      | Bit_ptr q i => exact this.elim
      | Bit_psn => simp [BitRel] at this
      | Bit_bit _ => exact ⟨_, rfl⟩

open LLVM2Lean.IR in
theorem vpbytes_some {ι : PtrMap} (p : VPtr) : ∀ (vbs : List memory_byte) (lbs : List Byte) (idx : N),
    vbs.length = lbs.length →
    (∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i]) →
    (∀ lb ∈ lbs, ∃ v, lb = .bits v 0) →
    ∃ c, valid_pointer_bytes (Pa := ParamsV) p idx vbs = raise_ret (some c)
  | [], _, _, _, _, _ => ⟨_, rfl⟩
  | mb :: rest, [], _, hl, _, _ => absurd hl (by simp)
  | mb :: rest, lb :: lbs, idx, hl, hr, hz => by
    obtain ⟨v, rfl⟩ := hz lb List.mem_cons_self
    obtain ⟨c, hc⟩ := vpbyte_some (mb := mb) p idx (hr 0 (by simp) (by simp))
    show ∃ c, bind (m := EOUP) (valid_pointer_byte p idx mb) _ = raise_ret (some c)
    rw [hc, eoup_bind_some]
    cases c
    · exact ⟨_, rfl⟩
    · exact vpbytes_some p rest lbs _ (by simpa using hl)
        (fun i h1 h2 => hr (i + 1) (by simp; omega) (by simp; omega))
        (fun lb h => hz lb (List.mem_cons_of_mem _ h))

open LLVM2Lean.IR in
theorem raw_addrBytes (a : BitVec 64) (lbs : List Byte) (hl : lbs.length = 8)
    (h : ∀ j (hj : j < lbs.length), lbs[j] = .bits (addrByte a j) 0) :
    Bytes.raw lbs = some (a.toNat, 0) := by
  have e : lbs = Bytes.ofRaw 8 a.toNat 0 := by
    apply List.ext_getElem (by rw [hl, ofRaw_length])
    intro j h1 h2
    rw [h j h1, ofRaw_getElem, addrByte_eq]; simp
  rw [e]; exact Bytes.raw_ofRaw_of_lt (by have := a.isLt; omega) (by decide)

open LLVM2Lean.IR in
/-- What `memory_bytes_to_pointer` does with bytes related to LLVM2Lean bytes: the address read
(`memory_bytes_to_address_ptr`), or the pointer `p` of eight `BYTE_Pointer p k` in order, or
poison from `valid_pointer_bytes`. -/
theorem mbtp_cases {ι : PtrMap} {vbs : List memory_byte} {lbs : List Byte}
    (hlen : vbs.length = lbs.length) (hne : 0 < vbs.length)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i]) :
    memory_bytes_to_pointer (Pa := ParamsV) vbs = memory_bytes_to_address_ptr vbs ∨
    (∃ p, (∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat k)) ∧
      memory_bytes_to_pointer (Pa := ParamsV) vbs = raise_ret (some p)) ∨
    (∃ p, valid_pointer_bytes (Pa := ParamsV) p 0 vbs = raise_ret none ∧
      memory_bytes_to_pointer (Pa := ParamsV) vbs = raise_ret none) := by
  have hnm : ∀ mb ∈ vbs, ∀ q i rest, mb ≠ .BYTE_Mixed (.Bit_ptr q i :: rest) := by
    intro mb hmb q i rest e
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmb
    have h := hrel k hk (by omega)
    rw [e] at h
    generalize lbs[k] = lb at h
    cases h with
    | mixed _ _ _ _ hb => exact (hb 0 (by simp)).elim
  match vbs, hne, hnm with
  | .BYTE_I x :: rest, _, _ => exact .inl rfl
  | .BYTE_Mixed [] :: rest, _, _ => exact .inl rfl
  | .BYTE_Mixed (.Bit_psn :: bs) :: rest, _, _ => exact .inl rfl
  | .BYTE_Mixed (.Bit_bit x :: bs) :: rest, _, _ => exact .inl rfl
  | .BYTE_Mixed (.Bit_ptr q i :: bs) :: rest, _, hnm => exact absurd rfl (hnm _ List.mem_cons_self q i bs)
  | .BYTE_Pointer p i :: rest, _, hnm =>
    have e : memory_bytes_to_pointer (Pa := ParamsV) (.BYTE_Pointer p i :: rest) =
        bind (m := EOUP) (valid_pointer_bytes p 0 (.BYTE_Pointer p i :: rest))
          (fun v => if v then pure p else memory_bytes_to_address_ptr (.BYTE_Pointer p i :: rest)) := rfl
    obtain ⟨c, hc⟩ := vpbytes_ret p (.BYTE_Pointer p i :: rest) 0
    rw [e, hc]
    rcases c with _ | _ | _
    · exact .inr (.inr ⟨p, hc, rfl⟩)
    · exact .inl rfl
    · refine .inr (.inl ⟨p, ?_, rfl⟩)
      intro k hk
      have := vpbytes_true p _ 0 hnm hc k hk
      simpa using this

open LLVM2Lean.IR in
/-- A byte related to `BYTE_Pointer p i` that is no fragment is the address byte `i` of `p`. -/
theorem ptrbyte_noprov {ι : PtrMap} {p : VPtr} {i : N} {lb : Byte}
    (h : ByteRel ι (.BYTE_Pointer p i) lb) (hnf : ∀ q j as, lb ≠ .frag q j as) :
    lb = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) 0 ∧
      PtrRel ι p (.noprov (BitVec.ofInt 64 p.1.toInt) none false) := by
  generalize hm : (.BYTE_Pointer p i : memory_byte) = mb at h
  cases h with
  | int => cases hm
  | mixed => cases hm
  | frag => exact absurd rfl (hnf _ _ _)
  | noprov p' a res sole i' hi hp =>
    cases hm
    obtain ⟨rfl, -⟩ := ptrRel_noprov_addr hp
    exact ⟨rfl, ptrRel_noprov_of hp _ _⟩

open LLVM2Lean.IR in
/-- **A pointer read from related bytes** (no pointer fragment on LLVM2Lean's side): an address
without provenance, or poison, on both sides. -/
theorem ptr_decode {ι : PtrMap}
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hlw : lbs.length = 8)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hnf : ∀ p i as, Byte.frag p i as ∉ lbs) :
    ∃ dv, memory_bytes_to_dvalue_base vbs .DTYPE_Pointer = raise_ret dv ∧
      ValRel ι (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base dv) (decode (.ptr 0) lbs) := by
  obtain ⟨d, pm, hraw, hv⟩ := bytes_val hlen hrel hnf
  have hdec : decode (.ptr 0) lbs = .ptr (if pm = 0 then .noprov (BitVec.ofNat 64 d) else .poison) := by
    show Val.ptr (PPtr.decode lbs 0) = _
    rw [PPtr.decode_of_raw hraw]
  have e : memory_bytes_to_dvalue_base vbs .DTYPE_Pointer =
      absorb_pois (memory_bytes_to_pointer vbs) (fun p => pure (DVALUE_Pointer p)) := rfl
  have hpois : ValRel ι (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base .DVALUE_Poison) (.ptr .poison) :=
    .poison _ (.ptr 0) rfl
  rcases mbtp_cases hlen (by omega) hrel with hp | ⟨p, hall, hp⟩ | ⟨p, hvp, hp⟩
  · rcases hv with ⟨rfl, zs, hzs, hd⟩ | ⟨hpm, hzs⟩
    · refine ⟨_, by rw [e, hp]; unfold memory_bytes_to_address_ptr; rw [hzs]; rfl, ?_⟩
      rw [hdec, if_pos rfl]
      have : BitVec.ofNat 64 d = BitVec.ofInt 64 (concat_bytes_Z zs).toInt := by
        rw [hd]; simp
      rw [this]
      exact .ptr _ _ (.noprovNil _ _ _)
    · refine ⟨_, by rw [e, hp]; unfold memory_bytes_to_address_ptr; rw [hzs]; rfl, ?_⟩
      rw [hdec, if_neg hpm]; exact hpois
  · have hb : ∀ k (hk : k < lbs.length), lbs[k] =
        .bits (addrByte (BitVec.ofInt 64 p.1.toInt) k) 0 := by
      intro k hk
      have h := hrel k (by omega) hk
      rw [hall k (by omega)] at h
      have := (ptrbyte_noprov h (fun q j as e => hnf q j as (e ▸ List.getElem_mem hk))).1
      rwa [Equiv.Bridge.Num.N_toNat_ofNat] at this
    have hr2 := raw_addrBytes _ lbs hlw hb
    rw [hraw] at hr2; cases hr2
    have hpr := (ptrbyte_noprov (hall 0 (by omega) ▸ hrel 0 (by omega) (by omega))
      (fun q j as e => hnf q j as (e ▸ List.getElem_mem (by omega)))).2
    refine ⟨_, by rw [e, hp]; rfl, ?_⟩
    rw [hdec, if_pos rfl]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .ptr _ _ hpr
  · have hpm : pm ≠ 0 := by
      rintro rfl
      obtain ⟨c, hc⟩ := vpbytes_some p vbs lbs 0 hlen hrel (Bytes.raw_zero_mem hraw)
      rw [hc] at hvp; cases hvp
    refine ⟨_, by rw [e, hp]; rfl, ?_⟩
    rw [hdec, if_neg hpm]; exact hpois

open LLVM2Lean.IR in
/-- An integer or floating-point load with no pointer fragment decodes the bytes as stored. -/
theorem loadBytes_nofrag (m : Mem) (t : Ty) (ht : (∃ w, t = .int w) ∨ (∃ f, t = .fp f) ∨ t = .ptr 0) (bs : List Byte)
    (hnf : ∀ p i as, Byte.frag p i as ∉ bs) : m.loadBytes t bs = bs := by
  have : bs.map m.resolveByte = bs := by
    have h : ∀ x ∈ bs, m.resolveByte x = id x := by
      intro x hx
      cases x with
      | frag p i as => exact absurd hx (hnf p i as)
      | _ => rfl
    rw [List.map_congr_left h, List.map_id]
  -- a `ptr` load maps `argFrag` bytes to poison unless `ptrInOrder`
  -- (llvm2lean IR/Memory/Mem.lean:1174-1176); with no fragment, both branches give `bs`.
  have hp : bs.map (fun b => if b.argFrag then Byte.poison else m.resolveByte b) = bs := by
    have h : ∀ x ∈ bs, (if x.argFrag then Byte.poison else m.resolveByte x) = id x := by
      intro x hx
      cases x with
      | frag p i as => exact absurd hx (hnf p i as)
      | _ => rfl
    rw [List.map_congr_left h, List.map_id]
  rcases ht with ⟨w, rfl⟩ | ⟨f, rfl⟩ | rfl <;> simp only [Mem.loadBytes, loadBytesBy]
  · exact this
  · exact this
  · split
    · rfl
    · exact hp

open LLVM2Lean.IR in
/-- `loadU` through a pointer with provenance, at a storable type. -/
theorem loadU_val (m : Mem) (t : Ty) (q : Ptr) (al : Nat) (hst : t.storable = true) :
    m.loadU t (.val q) al = (m.check q t.storeSize al .read).bind fun k =>
      match Fixed.loadRefusal m.fixedOf t (m.bytesOf k q t.storeSize) with
      | some e => .error e
      | none => .ok (decode t (m.loadBytes t (m.bytesOf k q t.storeSize))) := by
  simp only [Mem.loadU, Mem.deref, hst, bind, Except.bind, ite_true]
  rcases m.check q t.storeSize al .read with e | k
  · rfl
  · dsimp only
    rcases Fixed.loadRefusal m.fixedOf t (m.bytesOf k q t.storeSize) with _ | e <;> rfl

open LLVM2Lean.IR in
/-- `bytesOf` adds no pointer fragment: a dead block reads as poison. -/
theorem frag_not_mem_bytesOf (m : Mem) (k : BlockMeta) (q : Ptr) (n : Nat)
    (hnf : ∀ p i as, Byte.frag p i as ∉ m.readBytes q.blk q.off.toNat n) :
    ∀ p i as, Byte.frag p i as ∉ m.bytesOf k q n := by
  intro p i as h
  unfold Mem.bytesOf at h
  split at h
  · simp [Byte.poison] at h
  · exact hnf p i as h

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load` of an integer (whole bytes), `float`, `double` or `ptr`** through an allocation's
pointer, when no byte read is a pointer fragment on LLVM2Lean's side (`hnf`; no `AddrAgree` needed):
the same UB, or `ValRel`-related values and unchanged states. LLVM2Lean does not refuse such a load
(`Fixed.loadRefusal_of_allBits`). Hypotheses as `store_agree_base`'s; at these types `hst`, `hss`
and `hpos` hold outright, so no D-entry is cited for them.

Integers whose width is not a multiple of 8 (`i1` included) are not covered (`hsc`): a proof gap,
to be compared on the top byte's excess bits. -/
theorem load_agree_scalar (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hsc : (∃ sz : positive, dtb = .DTYPE_I sz ∧ sz.toNat % 8 = 0) ∨
      dtb = .DTYPE_FP .FP_float ∨ dtb = .DTYPE_FP .FP_double ∨ dtb = .DTYPE_Pointer)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t) (hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉
      m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb) =
      N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rcases m.check (blockPtr b addr base) t.storeSize al .read with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨rfl, -, hlv, hll, hrel, -⟩ := h
    have hnf' := frag_not_mem_bytesOf m k (blockPtr b addr base) t.storeSize hnf
    have hall : Bytes.AllBits (m.bytesOf k (blockPtr b addr base) t.storeSize) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨v, pm, he, -⟩ := byte_val (hrel i (by omega) hi) (fun p j as h => hnf' p j as (h ▸ hx))
      exact ⟨v, pm, he⟩
    dsimp only [Except.bind]
    rw [Fixed.loadRefusal_of_allBits hall]
    have hlen : vbs.length = (m.bytesOf k (blockPtr b addr base) t.storeSize).length := by omega
    have htk : take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
        (Vellvm.Syntax.DynamicTypes.DTYPE_Base dtb)) vbs = vbs := by
      apply take_all; rw [store_size_base, hn, Equiv.Bridge.Num.N_toNat_ofNat]; omega
    have hdec : ∃ dv, memory_bytes_to_dvalue_base vbs dtb = raise_ret dv ∧
        ValRel μ.ι (.DTYPE_Base dtb) (.DVALUE_Base dv)
          (decode t (m.bytesOf k (blockPtr b addr base) t.storeSize)) := by
      rcases hsc with ⟨sz, rfl, hw⟩ | rfl | rfl | rfl
      · cases hty
        exact int_decode sz hw hlen (by rw [hll]; show (sz.toNat + 7) / 8 = _; omega) hrel hnf'
      · cases hty with | fp _ f hf => cases hf
                                      exact float_decode hlen (by rw [hll]; rfl) hrel hnf'
      · cases hty with | fp _ f hf => cases hf
                                      exact double_decode hlen (by rw [hll]; rfl) hrel hnf'
      · cases hty
        exact ptr_decode hlen (by rw [hll]; rfl) hrel hnf'
    obtain ⟨dv, hdv, hv⟩ := hdec
    have ht : (∃ w, t = .int w) ∨ (∃ f, t = .fp f) ∨ t = .ptr 0 := by
      rcases hsc with ⟨sz, rfl, -⟩ | rfl | rfl | rfl <;> cases hty <;> simp
    rw [loadBytes_nofrag m t ht _ hnf']
    show MemResultRel.Strict _ (bind (raise_ret (s', vbs)) _) _
    have hv' : memory_bytes_to_dvalue vbs (.DTYPE_Base dtb) = raise_ret (DVALUE_Base dv) := by
      unfold memory_bytes_to_dvalue; rw [htk, hdv]; rfl
    show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _)
      (.ok (decode t (m.bytesOf k (blockPtr b addr base) t.storeSize), m))
    rw [hv']
    exact .val _ _ ⟨rfl, rfl, hv⟩

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load_agree_scalar` with pointer fragments**: the bytes read may be pointer fragments,
which an integer or floating-point read sees as their address bytes; under `AddrAgree` those are
Vellvm's (`ptr_to_int`). Without `AddrAgree` the address read is the oracle's choice, which differs
from Vellvm's allocator (**D-0020**, values computed from addresses; E3). The form for every oracle
is `load_agree_scalar` (`hnf`: no fragment read), and a `ptr` load of fragments is
`load_agree_ptr` (`PtrRun`), which needs neither. LLVM2Lean's refusals (`Fixed.loadRefusal`: an
`unnamed_addr` or label block's address, an `inrange` pointer) are excluded by `href`: no-claims
of LLVM2Lean (`ptrtoint`, `inttoptr`, address comparisons). Stated as a `Prop` here; it is proved
as `load_agree_scalar_addr` in `Equiv/Ops/MemLoadAddr.lean`. `_hw` (`m.Wf`) puts the null block at
address 0 (`Mem.Placed.null`): a fragment of a pointer into the null block (`PtrRel.nullBlock`)
reads as address bits of that block, which `MemRel` and `AddrAgree` do not constrain. -/
def LoadAgreeScalarAddr : Prop :=
  ∀ (μ : MemMap) (s : VState) (m : Mem) (_hmem : MemRel μ s m) (_hw : m.Wf)
    (_haddr : AddrAgree μ.ι m)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (_hty : TyRel (.DTYPE_Base dtb) t)
    (_hsc : (∃ sz : positive, dtb = .DTYPE_I sz ∧ sz.toNat % 8 = 0) ∨
      dtb = .DTYPE_FP .FP_float ∨ dtb = .DTYPE_FP .FP_double)
    (_hst : t.storable = true) (_hss : StoreSizeAgree (.DTYPE_Base dtb) t) (_hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (_hι : μ.ι.blockOf aid = some (b, base))
    (_hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (_hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (_hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (_href : Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none),
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m))

/-! ### Pointer load from fragments (`PtrRun`) -/

section PtrLoad
open LLVM2Lean.IR

/-- `PtrRel` relates a Vellvm pointer to at most one LLVM2Lean pointer with provenance. -/
theorem ptrRel_val_func {ι : PtrMap} {p : VPtr} {q1 q2 : Ptr}
    (h1 : PtrRel ι p (.val q1)) (h2 : PtrRel ι p (.val q2)) : q1 = q2 := by
  cases h1 <;> cases h2 <;> simp_all


/-- A byte related to `BYTE_Pointer p j`: `p`'s fragment `j`, or a defined data byte. -/
theorem ptrbyte_cases {ι : PtrMap} {p : VPtr} {j : N} {lb : Byte}
    (h : ByteRel ι (.BYTE_Pointer p j) lb) :
    (∃ q, ∃ hj : j.toNat < 8, PtrRel ι p (.val q) ∧ lb = .frag q ⟨j.toNat, hj⟩ 0) ∨ ∃ v, lb = .bits v 0 := by
  generalize hm : (.BYTE_Pointer p j : memory_byte) = mb at h
  cases h with
  | int => cases hm
  | mixed => cases hm
  | frag p' q i hi hp => cases hm; exact .inl ⟨q, hi, hp, rfl⟩
  | noprov => cases hm; exact .inr ⟨_, rfl⟩

/-- A pointer leaf with no poison bit, holding a fragment, not one pointer's eight fragments in
order: LLVM2Lean refuses it (`Fixed.leafHidesAddr`). -/
theorem ptrleaf_hides (fx : BlockId → Option Fixed) (lbs : List Byte)
    (hpb : ∀ b ∈ lbs, (∃ v, b = .bits v 0) ∨ ∃ q i as, b = .frag q i as)
    (hf : ∃ q i as, Byte.frag q i as ∈ lbs) (hne : ∀ q : Ptr, lbs ≠ q.frags 0) :
    Fixed.leafHidesAddr fx (.ptr 0) lbs = true := by
  obtain ⟨q0, i0, as0, hf⟩ := hf
  unfold Fixed.leafHidesAddr
  dsimp only
  split
  · rename_i h
    obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    rcases hpb b hb with ⟨v, rfl⟩ | ⟨q, i, as, rfl⟩ <;> simp at h
  rcases lbs with _ | ⟨lb0, rest⟩
  · simp at hf
  · cases lb0 with
    | frag q1 i1 as1 => simpa [decide_eq_false_iff_not] using hne q1
    | bits => simp only; rw [List.any_eq_true]; exact ⟨_, hf, rfl⟩
    | unspec => simp only; rw [List.any_eq_true]; exact ⟨_, hf, rfl⟩

/-- A `PtrRel`-related pointer with an empty or wildcard provenance (`nullBlock`, `nullBlockWild`) is
the null block's pointer at `p`'s address. -/
theorem ptrRel_val_null {ι : PtrMap} {p : VPtr} {q : Ptr} (h : PtrRel ι p (.val q))
    (hp : p.2 = some [] ∨ p.2 = none) : q = ⟨0, BitVec.ofInt 64 p.1.toInt, []⟩ := by
  cases h <;> simp_all

/-- **A run of `p`'s eight bytes mixing null-block fragments with address bytes**: `p` has an empty
or wildcard provenance (`PtrRel.nullBlock`/`noprovNil`, `nullBlockWild`/`noprovWild`),
each byte `k` is fragment `k` of the null block's pointer at `p`'s address or byte `k` of that
address, and at least one byte is data, so the run is not one pointer's fragments in order.
LLVM2Lean does not refuse such a run (`Fixed.ptrHidesAddr`,
llvm2lean IR/Memory/Mem.lean:1248-1258) unless the null block's fragment resolves to poison;
it decodes `.noprov` of the address (`loadBytesBy`, :1166-1173). -/
def MixedNullRun (p : VPtr) (lbs : List Byte) : Prop :=
  (p.2 = some [] ∨ p.2 = none) ∧ lbs.length = 8 ∧
  (∀ k (hk : k < 8), lbs[k]? = some (.frag ⟨0, BitVec.ofInt 64 p.1.toInt, []⟩ ⟨k, hk⟩ 0) ∨
    lbs[k]? = some (.bits (addrByte (BitVec.ofInt 64 p.1.toInt) k) 0)) ∧
  ∃ (k : Nat) (v : BitVec 8), lbs[k]? = some (Byte.bits v 0)

/-- **Eight bytes of one Vellvm pointer `p`, in order, related to LLVM2Lean bytes with a
fragment**: the fragments of one pointer `q` related to `p`; or bytes LLVM2Lean refuses to read as
a pointer (`Fixed.loadHidesAddr`); or a run mixing the null block's fragments with
`p`'s address bytes (`MixedNullRun`), which LLVM2Lean may decode as an address without
provenance. The proof gives the first or the third case. -/
theorem ptr_run_bytes {ι : PtrMap} (fx : BlockId → Option Fixed) {p : VPtr}
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hlw : lbs.length = 8)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (hrun : ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat k))
    (hf : ∃ q i as, Byte.frag q i as ∈ lbs) :
    (∃ q, PtrRel ι p (.val q) ∧ lbs = q.frags 0) ∨ Fixed.loadHidesAddr fx (.ptr 0) lbs = true ∨
      MixedNullRun p lbs := by
  have hc : ∀ k (hk : k < lbs.length),
      (∃ q, PtrRel ι p (.val q) ∧ lbs[k] = .frag q ⟨k, by omega⟩ 0) ∨ ∃ v, lbs[k] = .bits v 0 := by
    intro k hk
    have h := hrel k (by omega) hk
    rw [hrun k (by omega)] at h
    rcases ptrbyte_cases h with ⟨q, hj, hp, e⟩ | hv
    · left; refine ⟨q, hp, ?_⟩; rw [e]; congr 2; simp [Equiv.Bridge.Num.N_toNat_ofNat]
    · exact .inr hv
  by_cases hall : ∀ k (hk : k < lbs.length), ∃ q, PtrRel ι p (.val q) ∧ lbs[k] = .frag q ⟨k, by omega⟩ 0
  · obtain ⟨q, hq, -⟩ := hall 0 (by omega)
    left; refine ⟨q, hq, ?_⟩
    apply List.ext_getElem (by simp [hlw])
    intro k h1 h2
    obtain ⟨q', hq', e⟩ := hall k h1
    rw [e, ptrRel_val_func hq' hq]
    simp [Ptr.frags]
  · right; right
    obtain ⟨k, hall⟩ := Classical.not_forall.mp hall
    obtain ⟨hk, hall⟩ := Classical.not_forall.mp hall
    obtain ⟨v, hv⟩ : ∃ v, lbs[k] = .bits v 0 := by
      rcases hc k hk with h | h
      · exact absurd h hall
      · exact h
    -- The data byte makes `p` an address without provenance (`ByteRel.noprov`).
    have hbk : ByteRel ι (.BYTE_Pointer p (N.ofNat k)) (.bits v 0) := by
      have h := hrel k (by rw [hlen]; exact hk) hk
      rw [hrun k (by rw [hlen]; exact hk)] at h
      rwa [hv] at h
    obtain ⟨-, hpn⟩ := ptrbyte_noprov hbk (by intro q j as e; cases e)
    have hp2 := (ptrRel_noprov_addr hpn).2
    refine ⟨hp2, hlw, ?_, ⟨k, v, by rw [List.getElem?_eq_getElem hk, hv]⟩⟩
    intro j hj
    have hj' : j < lbs.length := by omega
    rw [List.getElem?_eq_getElem hj']
    rcases hc j hj' with ⟨q, hq, e⟩ | ⟨w, e⟩
    · left; rw [e, ptrRel_val_null hq hp2]
    · right
      have hbj : ByteRel ι (.BYTE_Pointer p (N.ofNat j)) (.bits w 0) := by
        have h := hrel j (by rw [hlen]; exact hj') hj'
        rw [hrun j (by rw [hlen]; exact hj')] at h
        rwa [e] at h
      obtain ⟨e', -⟩ := ptrbyte_noprov hbj (by intro q i as e; cases e)
      rw [e, e']; simp [Equiv.Bridge.Num.N_toNat_ofNat]

/-- `valid_pointer_bytes` of a run of `p`'s bytes from `idx`. -/
theorem vpbytes_run (p : VPtr) : ∀ (vbs : List memory_byte) (idx : N),
    (∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat (idx.toNat + k))) →
    valid_pointer_bytes (Pa := ParamsV) p idx vbs = raise_ret (some
      (N.eqb (N.ofNat (idx.toNat + vbs.length))
        (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Base .DTYPE_Pointer))))
  | [], idx, _ => by simp [valid_pointer_bytes, Equiv.Bridge.Num.N_ofNat_toNat]; rfl
  | mb :: rest, idx, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, Equiv.Bridge.Num.N_ofNat_toNat] at h0
    subst h0
    have hb : valid_pointer_byte (Pa := ParamsV) p idx (.BYTE_Pointer p idx) = raise_ret (some true) := by
      simp only [valid_pointer_byte]
      rw [if_pos (by simp)]
      rw [Equiv.Bridge.Num.N_eqb_toNat]; simp; rfl
    show bind (m := EOUP) (valid_pointer_byte p idx _) _ = _
    rw [hb, eoup_bind_some, if_pos rfl]
    have e1 : (1 + idx : N).toNat = idx.toNat + 1 := by
      rw [show (1 + idx : N) = N.add 1 idx from rfl, Equiv.Bridge.Num.N_add_toNat]; simp; omega
    rw [vpbytes_run p rest (1 + idx) (fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this, e1]; congr 2; omega)]
    rw [e1]; simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
    rfl

/-- **Vellvm's memory holds one pointer `p`'s eight bytes, in order, at `addr`** (`PtrRun`): the
hypothesis of a pointer load that reads fragments. `MemRel` relates each byte to a fragment of an
LLVM2Lean pointer through `PtrRel`, which does not fix `p` from the fragment, so `MemRel` alone
allows bytes of distinct Vellvm pointers under one LLVM2Lean pointer's fragments. No program builds
such a memory (a store writes all eight bytes of one pointer on both sides): the simulation
discharges `PtrRun` from the invariant `PtrRunsCoherent`. -/
def PtrRun (vm : @memory ParamsV) (addr : Z) (p : VPtr) : Prop :=
  ∀ j : Nat, j < 8 → ∃ o, read_byte_raw_mem vm (Z.ofInt (addr.toInt + j)) = some (.BYTE_Pointer p (N.ofNat j), o)

/-- LLVM2Lean does not refuse one pointer's eight fragments. -/
theorem ptr_frags_refusal (fx : BlockId → Option Fixed) (q : Ptr) :
    Fixed.loadRefusal fx (.ptr 0) (q.frags 0) = none := by
  simp [Fixed.loadRefusal, Bytes.unspecHit, Ty.leaves, Bytes.leafUnspec, Byte.isUnspec,
    Fixed.loadHidesAddr, Fixed.ptrHidesAddr, Bytes.ptrInOrder, Ptr.frags_eq]

/-- A load LLVM2Lean finds hiding address bits is refused. -/
theorem ptr_hides_refusal (fx : BlockId → Option Fixed) (bs : List Byte)
    (h : Fixed.loadHidesAddr fx (.ptr 0) bs = true) : Fixed.loadRefusal fx (.ptr 0) bs ≠ none := by
  unfold Fixed.loadRefusal; split <;> simp_all

/-- Vellvm decodes a run of `p`'s eight bytes as `p`. -/
theorem ptr_run_decode {ι : PtrMap} {p : VPtr} {q : Ptr} (hq : PtrRel ι p (.val q))
    (vbs : List memory_byte) (hl : vbs.length = 8)
    (hrun : ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat k))
    (hss : StoreSizeAgree (.DTYPE_Base .DTYPE_Pointer) (.ptr 0)) :
    memory_bytes_to_dvalue vbs (.DTYPE_Base .DTYPE_Pointer) = raise_ret (.DVALUE_Base (.DVALUE_Pointer p)) := by
  have htk : take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
      (Vellvm.Syntax.DynamicTypes.DTYPE_Base .DTYPE_Pointer)) vbs = vbs := by
    apply take_all; rw [hl, store_size_base, hss]; decide
  have h8 : N.ofNat 8 = Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
      (Vellvm.Syntax.DynamicTypes.DTYPE_Base .DTYPE_Pointer) := by
    rw [store_size_base, ← Equiv.Bridge.Num.N_ofNat_toNat (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp _), hss]; rfl
  unfold memory_bytes_to_dvalue; rw [htk]
  have hv := vpbytes_run p vbs 0 (by intro k hk; rw [hrun k hk]; simp)
  rw [hl] at hv
  match vbs, hl, hrun, hv with
  | mb :: rest, hl, hrun, hv =>
    have h0 := hrun 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    subst h0
    have e : memory_bytes_to_dvalue_base (.BYTE_Pointer p (N.ofNat 0) :: rest) .DTYPE_Pointer =
        absorb_pois (memory_bytes_to_pointer (.BYTE_Pointer p (N.ofNat 0) :: rest))
          (fun p => pure (DVALUE_Pointer p)) := rfl
    have e2 : memory_bytes_to_pointer (Pa := ParamsV) (.BYTE_Pointer p (N.ofNat 0) :: rest) =
        bind (m := EOUP) (valid_pointer_bytes p 0 (.BYTE_Pointer p (N.ofNat 0) :: rest))
          (fun v => if v then pure p else memory_bytes_to_address_ptr (.BYTE_Pointer p (N.ofNat 0) :: rest)) := rfl
    rw [e, e2, hv, eoup_bind_some]
    simp only [show N.toNat 0 + 8 = 8 from rfl, h8, Equiv.Bridge.Num.N_eqb_toNat, beq_self_eq_true, if_true]
    rfl

/-- `Fixed.loadRefusal`'s outcomes are no-claims (`unsupported`). -/
theorem loadRefusal_noClaim {fx : BlockId → Option Fixed} {t : Ty} {bs : List Byte} {e : Outcome}
    (h : Fixed.loadRefusal fx t bs = some e) : Outcome.NoClaim e := by
  unfold Fixed.loadRefusal at h
  split at h
  · cases h; trivial
  · split at h
    · cases h; trivial
    · cases h

/-- Bytes holding a data byte are not one pointer's fragments in order. -/
theorem ptrInOrder_of_bits {lbs : List Byte} {k : Nat} {v : BitVec 8}
    (h : lbs[k]? = some (Byte.bits v 0)) : Bytes.ptrInOrder 0 lbs = false := by
  unfold Bytes.ptrInOrder
  split
  · rename_i q _ _ _
    simp only [decide_eq_false_iff_not]
    intro e
    rw [e] at h
    simp [Ptr.frags] at h
  · rfl

/-- A null-block fragment whose address LLVM2Lean gives (no poison) reads as the address byte, the
null block sitting at address 0 (`hnull`). -/
theorem nullFrag_resolve (m : Mem) (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0) (a : BitVec 64)
    (i : Fin 8) (hne : m.resolveByte (.frag ⟨0, a, []⟩ i 0) ≠ Byte.poison) :
    m.resolveByte (.frag ⟨0, a, []⟩ i 0) = .bits (addrByte a i.val) 0 := by
  rw [Mem.resolveByte_frag] at hne ⊢
  split
  · rename_i hc; simp only [hc, if_true] at hne; exact absurd rfl hne
  · rename_i hc
    simp only [hc] at hne
    unfold Mem.addrOf at hne ⊢
    cases hk : m.meta? (0 : BlockId) with
    | none => simp [hk] at hne
    | some k =>
      simp only [hk, Option.map_some]
      show Byte.ofBits _ = _
      unfold addrByte
      rw [hnull k hk]; simp

/-- **A mixed null run LLVM2Lean does not find hiding address bits**: the load is not
refused and decodes the address without provenance (`loadBytesBy`'s `.ptr` case, llvm2lean
IR/Memory/Mem.lean:1174-1176; `PPtr.decode`, Encode.lean:121-127). -/
theorem mixedNull_load (m : Mem) (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0) {p : VPtr}
    {lbs : List Byte} (hmx : MixedNullRun p lbs)
    (hh : Fixed.loadHidesAddr m.fixedOf (.ptr 0) lbs = false) :
    Fixed.loadRefusal m.fixedOf (.ptr 0) lbs = none ∧
      decode (.ptr 0) (m.loadBytes (.ptr 0) lbs) = .ptr (.noprov (BitVec.ofInt 64 p.1.toInt)) := by
  obtain ⟨-, hl, hb, k0, v0, hk0⟩ := hmx
  have hio := ptrInOrder_of_bits hk0
  have hform : ∀ b ∈ lbs, (∃ i : Fin 8, b = .frag ⟨0, BitVec.ofInt 64 p.1.toInt, []⟩ i 0) ∨
      ∃ j, b = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) j) 0 := by
    intro b hbm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
    rcases hb j (by omega) with e | e <;> rw [List.getElem?_eq_getElem hj] at e <;>
      injection e with e
    · exact .inl ⟨_, e⟩
    · exact .inr ⟨_, e⟩
  have hlost : ∀ i : Fin 8, Byte.frag ⟨0, BitVec.ofInt 64 p.1.toInt, []⟩ i 0 ∈ lbs →
      m.resolveByte (.frag ⟨0, BitVec.ofInt 64 p.1.toInt, []⟩ i 0) ≠ Byte.poison := by
    simp only [Fixed.loadHidesAddr, Fixed.ptrHidesAddr, hio, Bool.not_false, Bool.true_and,
      Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true, List.any_eq_false] at hh
    intro i hi
    rcases hh with ⟨b, hbm, hb'⟩ | hh
    · exfalso
      rcases hform b hbm with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> simp at hb'
    · have := hh _ hi
      simpa [Byte.argFrag, Mem.resolveByte] using this
  refine ⟨?_, ?_⟩
  · have hu : ∀ b ∈ lbs, b.isUnspec = false := by
      intro b hbm; rcases hform b hbm with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    have hu' : Bytes.unspecHit (.ptr 0) lbs = false := by
      simp only [Bytes.unspecHit, Ty.leaves, List.any_cons, List.any_nil, Bool.or_false,
        Bytes.leafUnspec, List.drop_zero]
      rw [show (lbs.take (Ty.ptr 0).storeSize).any Byte.isUnspec = false from
        List.any_eq_false.mpr fun b hbm => by simp [hu b (List.mem_of_mem_take hbm)]]
      rfl
    simp [Fixed.loadRefusal, hu', hh]
  · have hm : m.loadBytes (.ptr 0) lbs = lbs.map fun b => if b.argFrag then Byte.poison else m.resolveByte b := by
      simp [Mem.loadBytes, loadBytesBy, hio]
    have hraw : Bytes.raw (m.loadBytes (.ptr 0) lbs) = some ((BitVec.ofInt 64 p.1.toInt).toNat, 0) := by
      rw [hm]
      apply raw_addrBytes _ _ (by simp [hl])
      intro j hj
      simp only [List.getElem_map]
      have hj' : j < 8 := by simp at hj; omega
      have hjl : j < lbs.length := by omega
      rcases hb j hj' with e | e <;> rw [List.getElem?_eq_getElem hjl] at e <;> injection e with e <;>
        rw [e]
      · have hlj := hlost ⟨j, hj'⟩ (e ▸ List.getElem_mem hjl)
        simp only [Byte.argFrag, List.any_nil, Bool.false_eq_true, ite_false]
        exact nullFrag_resolve m hnull _ ⟨j, hj'⟩ hlj
      · rfl
    simp only [decode, PPtr.decode_of_raw hraw, if_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **An aggregate's pointer leaf still refuses a mixed null run** (`Fixed.leafHidesAddr`'s `.ptr`
case, llvm2lean IR/Memory/Mem.lean:1224-1227): with a fragment among them, the bytes are not one
pointer's fragments in order. -/
theorem mixedNull_leafHides (fx : BlockId → Option Fixed) {p : VPtr} {lbs : List Byte}
    (hmx : MixedNullRun p lbs) (hf : ∃ q i as, Byte.frag q i as ∈ lbs) :
    Fixed.leafHidesAddr fx (.ptr 0) lbs = true := by
  obtain ⟨-, hl, hb, k0, v0, hk0⟩ := hmx
  have hio := ptrInOrder_of_bits hk0
  have hnp : ∀ b ∈ lbs, ∀ v pm, b = Byte.bits v pm → pm = 0 := by
    intro b hbm v pm e
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
    rcases hb j (by omega) with h | h <;> rw [List.getElem?_eq_getElem hj, e] at h <;>
      injection h with h <;> injection h
  obtain ⟨q, i, as, hq⟩ := hf
  unfold Fixed.leafHidesAddr
  dsimp only
  have hpb : (lbs.any fun b => match b with | .bits _ pm => pm != 0 | .frag .. | .unspec => false)
      = false := by
    rw [List.any_eq_false]; intro b hbm
    cases b with
    | bits v pm => simp [hnp _ hbm v pm rfl]
    | frag => simp
    | unspec => simp
  have hany : (lbs.any fun b => match b with | .frag .. => true | .bits .. | .unspec => false)
      = true := List.any_eq_true.mpr ⟨_, hq, rfl⟩
  unfold Bytes.ptrInOrder at hio
  cases lbs with
  | nil => simp at hl
  | cons b t =>
    cases b with
    | frag r j bs =>
      rw [if_neg (fun h => by
        obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
        cases c with
        | bits v pm => simp [hnp _ hcm v pm rfl] at hc
        | frag => simp at hc
        | unspec => simp at hc)]
      simpa using hio
    | bits =>
      rw [if_neg (fun h => by
        obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
        cases c with
        | bits v pm => simp [hnp _ hcm v pm rfl] at hc
        | frag => simp at hc
        | unspec => simp at hc)]
      exact hany
    | unspec =>
      rw [if_neg (fun h => by
        obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
        cases c with
        | bits v pm => simp [hnp _ hcm v pm rfl] at hc
        | frag => simp at hc
        | unspec => simp at hc)]
      exact hany

open Vellvm.Semantics.LLVMEvents (Load) in
/-- **`load ptr` of one Vellvm pointer's eight bytes** (`PtrRun`) through an allocation's pointer:
the same UB, or related values and unchanged states; LLVM2Lean's refusal (`Fixed.loadHidesAddr`) is
a no-claim. With `hnull` (the null block, if it has a record, sits at address 0), a run mixing the
null block's fragments with `p`'s address bytes (`MixedNullRun`) that LLVM2Lean does not
refuse decodes to `.noprov` of `p`'s address, which is related to `p` (`mixedNull_load`). -/
theorem load_agree_ptr_core (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
    (hss : StoreSizeAgree (.DTYPE_Base .DTYPE_Pointer) (.ptr 0))
    (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) (Ty.ptr 0).storeSize al (μ.size aid) false)
    (hnopad : ∀ i < (Ty.ptr 0).storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (p : VPtr) (hrun : PtrRun (memV s) addr p) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m (.ptr 0) (.val (blockPtr b addr base)) al).map (·, m)) ∨
    Fixed.loadRefusal m.fixedOf (.ptr 0)
      (m.readBytes b (blockPtr b addr base).off.toNat (Ty.ptr 0).storeSize) ≠ none ∧
    MemResultRel (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m (.ptr 0) (.val (blockPtr b addr base)) al).map (·, m)) := by
  by_cases hnf : ∀ q i as, Byte.frag q i as ∉
      m.readBytes b (blockPtr b addr base).off.toNat (Ty.ptr 0).storeSize
  · exact .inl (load_agree_scalar μ s m hmem .DTYPE_Pointer (.ptr 0) .ptr (.inr (.inr (.inr rfl))) rfl
      hss (by decide) addr aid b base hι hoff al hacc hnopad hnf)
  have hf : ∃ q i as, Byte.frag q i as ∈
      m.readBytes b (blockPtr b addr base).off.toNat (Ty.ptr 0).storeSize := by
    apply Classical.byContradiction; intro h; apply hnf; intro q i as hm; exact h ⟨q, i, as, hm⟩
  rw [load_run, loadU_val _ _ _ _ rfl]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base .DTYPE_Pointer) =
      N.ofNat (Ty.ptr 0).storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 (Ty.ptr 0).storeSize al
    (by decide) hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat (Ty.ptr 0).storeSize)) s = r
  cases hck : m.check (blockPtr b addr base) (Ty.ptr 0).storeSize al .read with
  | error e =>
    intro hr
    left
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  | ok k =>
    intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨rfl, -, hlv, hll, hrel, hraw⟩ := h
    have hk := (Mem.check_eq_ok_iff.mp hck).2.1
    have hbo : m.bytesOf k (blockPtr b addr base) (Ty.ptr 0).storeSize =
        m.readBytes b (blockPtr b addr base).off.toNat (Ty.ptr 0).storeSize := by
      simp [Mem.bytesOf, hacc.notDead k hk]
    rw [hbo] at hll hrel
    simp only [Except.bind, Except.map, hbo]
    have hrun' : ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat k) := by
      intro j hj
      obtain ⟨o, ho⟩ := hrun j (by rw [hlv] at hj; exact hj)
      rw [hraw j hj] at ho
      injection ho with ho; injection ho
    rcases ptr_run_bytes m.fixedOf (by omega) hll hrel hrun' hf with ⟨q, hq, he⟩ | hh | hmx
    · left
      rw [he, ptr_frags_refusal]
      show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _) _
      rw [ptr_run_decode hq vbs (by rw [hlv]; rfl) hrun' hss]
      refine .val _ _ ⟨rfl, rfl, ?_⟩
      show ValRel _ _ _ (decode (Ty.ptr 0) (m.loadBytes (Ty.ptr 0) (q.frags 0)))
      simp only [Mem.loadBytes, loadBytesBy, Bytes.ptrInOrder_frags, if_true, decode, PPtr.decode_frags]
      exact .ptr _ _ hq
    · right
      have hne := ptr_hides_refusal _ _ hh
      refine ⟨hne, ?_⟩
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne
      rw [he]
      exact .noClaimL _ _ (loadRefusal_noClaim he)
    · by_cases hH : Fixed.loadHidesAddr m.fixedOf (.ptr 0)
          (m.readBytes b (blockPtr b addr base).off.toNat (Ty.ptr 0).storeSize) = true
      · right
        have hne := ptr_hides_refusal _ _ hH
        refine ⟨hne, ?_⟩
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne
        rw [he]
        exact .noClaimL _ _ (loadRefusal_noClaim he)
      · obtain ⟨hrf, hdec⟩ := mixedNull_load m hnull hmx (by simpa using hH)
        left
        rw [hrf]
        show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _) _
        have hpv := hmx.1
        obtain ⟨a, pv⟩ := p
        have hq : PtrRel μ.ι (a, pv) (.val ⟨0, BitVec.ofInt 64 (a, pv).1.toInt, []⟩) := by
          rcases hpv with h | h <;> simp only at h <;> subst h
          · exact .nullBlock a
          · exact .nullBlockWild a
        rw [ptr_run_decode hq vbs (by rw [hlv]; rfl) hrun' hss]
        refine .val _ _ ⟨rfl, rfl, ?_⟩
        show ValRel _ _ _ (decode (Ty.ptr 0) (m.loadBytes (Ty.ptr 0) _))
        rw [hdec]
        rcases hpv with h | h <;> simp only at h <;> subst h
        · exact .ptr _ _ (.noprovNil _ _ _)
        · exact .ptr _ _ (.noprovWild _ _ _)

open Vellvm.Semantics.LLVMEvents (Load) in
/-- **`load ptr`, both sides in scope** (`href`: LLVM2Lean does not refuse the bytes), from one
Vellvm pointer's eight bytes (`PtrRun`), the null block at address 0 (`hnull`; a mixed
null run decodes to an address, `MixedNullRun`): the same UB, or `ValRel`-related values and
unchanged states. With `load_agree_scalar`'s no-fragment case this covers every pointer load whose Vellvm
bytes are one pointer's run. -/
theorem load_agree_ptr (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
    (hss : StoreSizeAgree (.DTYPE_Base .DTYPE_Pointer) (.ptr 0))
    (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) (Ty.ptr 0).storeSize al (μ.size aid) false)
    (hnopad : ∀ i < (Ty.ptr 0).storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (p : VPtr) (hrun : PtrRun (memV s) addr p)
    (href : Fixed.loadRefusal m.fixedOf (.ptr 0)
      (m.readBytes b (blockPtr b addr base).off.toNat (Ty.ptr 0).storeSize) = none) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m (.ptr 0) (.val (blockPtr b addr base)) al).map (·, m)) := by
  rcases load_agree_ptr_core μ s m hmem hnull hss addr aid b base hι hoff al hacc hnopad p hrun with h | ⟨h, -⟩
  · exact h
  · exact absurd href h

end PtrLoad
end Equiv.Ops
