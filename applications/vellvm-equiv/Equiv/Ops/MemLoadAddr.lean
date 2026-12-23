import Equiv.Ops.MemLoad
/-!
# Integer and floating-point `load` of pointer fragments under `AddrAgree`

`load_agree_scalar_addr` proves `LoadAgreeScalarAddr` (`Equiv/Ops/MemLoad.lean`): an integer
(whole bytes), `float` or `double` load whose bytes may include pointer fragments.
* Vellvm reads a byte `BYTE_Pointer p i` as byte `i` of `ptr_to_int p` (`memory_byte_to_Z`).
* LLVM2Lean reads a fragment `frag q i 0` as byte `i` of its address, `addrOf q`
  (`Mem.resolveByte_frag`), or as poison when the model does not give that address
  (`unnamed_addr`, label, `inrange`, no block).

Under `AddrAgree` the addresses agree (`frag_resolve`): `addrOf q` is Vellvm's
address modulo `2^64`. A fragment whose address the model does not give is "lost". LLVM2Lean then
refuses the load (`Fixed.loadRefusal`, excluded by `href`), unless one of the bytes read has a poison
bit, and then both sides read poison (`bytes_val_poison`).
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

open LLVM2Lean.IR in
/-- **A fragment's address under `AddrAgree`**: LLVM2Lean reads a fragment of a pointer related to
Vellvm's `p` as byte `i` of `p`'s address, or as poison (an address the model does not give). The
null block sits at address 0 (`hnull`, `Mem.Wf`). -/
theorem frag_resolve {ι : PtrMap} {m : Mem} (hA : AddrAgree ι m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0) {p : VPtr} {q : Ptr}
    (hp : PtrRel ι p (.val q)) (i : Fin 8) :
    m.resolveByte (.frag q i 0) = Byte.poison ∨
      m.resolveByte (.frag q i 0) = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) i.val) 0 := by
  rw [Mem.resolveByte_frag]
  split
  · exact .inl rfl
  · unfold Mem.addrOf
    cases hk : m.meta? q.blk with
    | none => exact .inl rfl
    | some k =>
      right
      show Byte.ofBits _ = _
      unfold addrByte
      congr 2
      cases hp with
      | alloc a aid b base hι =>
        have := hA aid b base k hι hk
        simp only [this, ← BitVec.ofInt_add]
        congr 1; omega
      | nullBlock a =>
        have := hnull k hk
        simp only [this]; exact BitVec.zero_add _
      | nullBlockWild a =>
        have := hnull k hk
        simp only [this]; exact BitVec.zero_add _

open LLVM2Lean.IR in
/-- **One related byte read as an integer under `AddrAgree`**: LLVM2Lean's resolved byte is data
bits, Vellvm's read returns (no error), and either they agree (`ByteVal`) or the byte is a fragment
LLVM2Lean resolves to poison (a lost address). -/
theorem byte_resolve_val {ι : PtrMap} {m : Mem} (hA : AddrAgree ι m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0) {mb : memory_byte} {lb : Byte}
    (h : ByteRel ι mb lb) :
    (∃ v pm, m.resolveByte lb = .bits v pm) ∧ (∃ o, memory_byte_to_Z mb = raise_ret o) ∧
      (ByteVal mb (m.resolveByte lb) ∨
        (m.resolveByte lb = Byte.poison ∧ ∃ q i as, lb = .frag q i as)) := by
  cases h with
  | frag p q i hi hp =>
    refine ⟨?_, ⟨_, rfl⟩, ?_⟩ <;>
      rcases frag_resolve hA hnull hp ⟨i.toNat, hi⟩ with e | e <;> rw [e]
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact .inr ⟨rfl, _, _, _, rfl⟩
    · exact .inl ⟨_, _, rfl, .inl ⟨rfl, _, rfl, extract_byte_toInt p.1 i hi⟩⟩
  | int x =>
    obtain ⟨v, pm, e, hb⟩ := byte_val (ι := ι) (.int x) (fun _ _ _ h => by cases h)
    refine ⟨⟨v, pm, e⟩, ?_, .inl ⟨v, pm, e, hb⟩⟩
    rcases hb with ⟨-, z, hz, -⟩ | ⟨-, hz⟩ <;> exact ⟨_, hz⟩
  | noprov p a res sole i hi hp =>
    obtain ⟨v, pm, e, hb⟩ := byte_val (ι := ι) (.noprov p a res sole i hi hp) (fun _ _ _ h => by cases h)
    refine ⟨⟨v, pm, e⟩, ?_, .inl ⟨v, pm, e, hb⟩⟩
    rcases hb with ⟨-, z, hz, -⟩ | ⟨-, hz⟩ <;> exact ⟨_, hz⟩
  | mixed bits v pm hl hb' =>
    obtain ⟨v', pm', e, hb⟩ := byte_val (ι := ι) (.mixed bits v pm hl hb') (fun _ _ _ h => by cases h)
    refine ⟨⟨v', pm', e⟩, ?_, .inl ⟨v', pm', e, hb⟩⟩
    rcases hb with ⟨-, z, hz, -⟩ | ⟨-, hz⟩ <;> exact ⟨_, hz⟩

open LLVM2Lean.IR in
/-- Bytes that are all data bits have a raw view. -/
theorem raw_some_of_bits : ∀ {lbs : List Byte}, (∀ b ∈ lbs, ∃ v pm, b = .bits v pm) →
    ∃ d pm, Bytes.raw lbs = some (d, pm)
  | [], _ => ⟨0, 0, rfl⟩
  | b :: lbs, h => by
    obtain ⟨v, pm, rfl⟩ := h b List.mem_cons_self
    obtain ⟨d, pm', hr⟩ := raw_some_of_bits (lbs := lbs) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨v.toNat + 256 * d, pm.toNat + 256 * pm', by simp [hr]⟩

open LLVM2Lean.IR in
/-- A poison bit in one byte makes the raw view's mask nonzero. -/
theorem raw_mask_ne_zero : ∀ {lbs : List Byte} {d pm : Nat}, Bytes.raw lbs = some (d, pm) →
    ∀ j (hj : j < lbs.length) {v pj : BitVec 8}, lbs[j] = .bits v pj → pj ≠ 0 → pm ≠ 0
  | [], _, _, _, j, hj, _, _, _, _ => by simp at hj
  | b :: lbs, d, pm, hr, j, hj, v, pj, e, hpj => by
    cases b with
    | frag => simp at hr
    | unspec => simp at hr
    | bits v0 pm0 =>
      simp only [Bytes.raw_bits, Option.map_eq_some_iff] at hr
      obtain ⟨⟨d', pm'⟩, hr', he⟩ := hr
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Byte.bits.injEq] at e
        obtain ⟨-, h⟩ := e
        subst h
        have : pm0.toNat ≠ 0 := fun h => hpj (BitVec.eq_of_toNat_eq h)
        omega
      | succ j =>
        have := raw_mask_ne_zero hr' j (by simp at hj; omega) e hpj
        omega

/-- Vellvm's integer read of bytes that all return is poison when one of them is. -/
theorem map_byte_none : ∀ {vbs : List memory_byte},
    (∀ i (h : i < vbs.length), ∃ o, memory_byte_to_Z vbs[i] = raise_ret o) →
    (∃ j, ∃ hj : j < vbs.length, memory_byte_to_Z vbs[j] = raise_ret none) →
    map_monad (m := EOUP) memory_byte_to_Z vbs = raise_ret none
  | [], _, ⟨j, hj, _⟩ => by simp at hj
  | mb :: vbs, hall, ⟨j, hj, hn⟩ => by
    show bind (m := EOUP) (memory_byte_to_Z mb) (fun b =>
      bind (m := EOUP) (map_monad (m := EOUP) memory_byte_to_Z vbs) (fun bs => pure (b :: bs))) = _
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hn
      rw [hn, eoup_bind_none]
    | succ j =>
      obtain ⟨o, ho⟩ := hall 0 (by simp)
      simp only [List.getElem_cons_zero] at ho
      rw [ho]
      cases o with
      | none => rfl
      | some z =>
        rw [eoup_bind_some]
        rw [map_byte_none (vbs := vbs) (fun i h => hall (i + 1) (by simp; omega))
          ⟨j, by simp at hj; omega, hn⟩]
        rfl

open LLVM2Lean.IR in
/-- **Both sides read poison**: LLVM2Lean's bytes are all data bits and Vellvm's reads all return,
and one byte has a poison bit on LLVM2Lean's side and reads poison on Vellvm's. -/
theorem bytes_val_poison {vbs : List memory_byte} {lbs : List Byte}
    (hall : ∀ i (h1 : i < vbs.length), ∃ o, memory_byte_to_Z vbs[i] = raise_ret o)
    (hbits : ∀ b ∈ lbs, ∃ v pm, b = .bits v pm)
    (hj : ∃ j, ∃ h1 : j < vbs.length, ∃ h2 : j < lbs.length, ∃ v pj, lbs[j] = .bits v pj ∧ pj ≠ 0 ∧
      memory_byte_to_Z vbs[j] = raise_ret none) :
    BytesVal vbs lbs := by
  obtain ⟨d, pm, hr⟩ := raw_some_of_bits hbits
  obtain ⟨j, h1, h2, v, pj, e, hpj, hn⟩ := hj
  exact ⟨d, pm, hr, .inr ⟨raw_mask_ne_zero hr j h2 e hpj, map_byte_none hall ⟨j, h1, hn⟩⟩⟩

end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge

open LLVM2Lean.IR in
/-- **What `href` gives at an integer (whole bytes) or floating-point type**: no refusal means
some byte read has a poison bit, or no fragment's address is lost (`Fixed.leafHidesAddr`). -/
theorem refusal_none_cases (fx : BlockId → Option Fixed) (t : Ty)
    (ht : (∃ w, t = .int w ∧ w % 8 = 0) ∨ ∃ f, t = .fp f) (lbs : List Byte)
    (hl : lbs.length = t.storeSize) (h : Fixed.loadRefusal fx t lbs = none) :
    (∃ b ∈ lbs, ∃ v pm, b = .bits v pm ∧ pm ≠ 0) ∨
      ∀ b ∈ lbs, Fixed.resolveByte fx b ≠ Byte.poison ∨ ∀ q i as, b ≠ .frag q i as := by
  have hh : Fixed.loadHidesAddr fx t lbs = false := by
    unfold Fixed.loadRefusal at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h2; simpa using h2
  have hleaf : Fixed.leafHidesAddr fx t lbs = false := by
    have e : Fixed.loadHidesAddr fx t lbs = Fixed.leafHidesAddr fx t lbs := by
      rcases ht with ⟨w, rfl, -⟩ | ⟨f, rfl⟩ <;>
        simp [Fixed.loadHidesAddr, Ty.leaves, List.take_of_length_le, hl]
    rw [← e]; exact hh
  by_cases hp : ∃ b ∈ lbs, ∃ v pm, b = .bits v pm ∧ pm ≠ 0
  · exact .inl hp
  right
  have hlost : ∀ b ∈ lbs, (match b with
      | .frag .. => Fixed.resolveByte fx b == Byte.poison
      | .bits .. | .unspec => false) = false := by
    have hpb : ∀ x ∈ lbs, ∀ v pm, x = .bits v pm → pm = 0 := fun x hx v pm e =>
      Classical.byContradiction fun hne => hp ⟨x, hx, v, pm, e, hne⟩
    rcases ht with ⟨w, rfl, hw⟩ | ⟨f, rfl⟩
    all_goals
      unfold Fixed.leafHidesAddr at hleaf
      dsimp only at hleaf
      split at hleaf
      · rename_i hc
        obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp hc
        cases x with
        | bits v pm => exact absurd (hpb _ hx v pm rfl) (by simpa using hc)
        | frag => simp at hc
        | unspec => simp at hc
    · have hw' : (w % 8 != 0) = false := by simp [hw]
      simp only [hw', Bool.false_and, Bool.not_false, Bool.and_true] at hleaf
      exact fun b hb => Bool.eq_false_iff.mpr (List.any_eq_false.mp hleaf b hb)
    · exact fun b hb => Bool.eq_false_iff.mpr (List.any_eq_false.mp hleaf b hb)
  intro b hb
  cases b with
  | frag q i as =>
    left
    have := hlost _ hb
    simpa using this
  | bits => exact .inr fun _ _ _ h => by cases h
  | unspec => exact .inr fun _ _ _ h => by cases h

end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge

open LLVM2Lean.IR in
/-- `bytesOf` of a block that is not dead reads the block. -/
theorem bytesOf_of_check' {m : Mem} {q : Ptr} {n al : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hc : m.check q n al acc = .ok k) (hnd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) :
    m.bytesOf k q n = m.readBytes q.blk q.off.toNat n := by
  have hk := (Mem.check_eq_ok_iff.1 hc).2.1
  simp [Mem.bytesOf, hnd k hk]

open LLVM2Lean.IR in
/-- `resolveByte` keeps data bits. -/
theorem resolveByte_bits (m : Mem) (v pm : BitVec 8) : m.resolveByte (.bits v pm) = .bits v pm := rfl

open LLVM2Lean.IR in
/-- **Related bytes read as an integer under `AddrAgree`**, given that `loadRefusal` does not
refuse them (`href`): `BytesVal` against LLVM2Lean's resolved bytes. -/
theorem bytes_val_addr {ι : PtrMap} {m : Mem} (hA : AddrAgree ι m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0) (t : Ty)
    (ht : (∃ w, t = .int w ∧ w % 8 = 0) ∨ ∃ f, t = .fp f)
    {vbs : List memory_byte} {lbs : List Byte} (hlen : vbs.length = lbs.length)
    (hl : lbs.length = t.storeSize)
    (hrel : ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length), ByteRel ι vbs[i] lbs[i])
    (href : Fixed.loadRefusal m.fixedOf t lbs = none) :
    BytesVal vbs (lbs.map m.resolveByte) := by
  have hbr := fun i (h1 : i < vbs.length) (h2 : i < lbs.length) =>
    byte_resolve_val hA hnull (hrel i h1 h2)
  rcases refusal_none_cases m.fixedOf t ht lbs hl href with ⟨b, hb, v, pj, rfl, hpj⟩ | hok
  · obtain ⟨j, h2, hj⟩ := List.getElem_of_mem hb
    have h1 : j < vbs.length := by omega
    apply bytes_val_poison
    · intro i hi; exact (hbr i hi (by omega)).2.1
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_map] at hi
      simpa using (hbr i (by omega) hi).1
    · refine ⟨j, h1, by simpa using h2, v, pj, by simp [hj], hpj, ?_⟩
      obtain ⟨v', pm', e, hv⟩ := byte_val (hrel j h1 h2) (fun q i as e => by rw [hj] at e; cases e)
      rw [hj] at e; cases e
      rcases hv with ⟨h0, -⟩ | ⟨-, hn⟩
      · exact absurd h0 hpj
      · exact hn
  · apply bytes_val_of (by simpa using hlen)
    intro i h1 h2
    simp only [List.length_map] at h2
    simp only [List.getElem_map]
    rcases (hbr i h1 h2).2.2 with h | ⟨hp, q, j, as, hf⟩
    · exact h
    · rcases hok _ (List.getElem_mem h2) with h | h
      · exact absurd hp h
      · exact absurd hf (h q j as)

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`LoadAgreeScalarAddr` holds**. -/
theorem load_agree_scalar_addr : LoadAgreeScalarAddr := by
  intro μ s m hmem hw hA dtb t hty hsc hst hss hpos addr aid b base hι hoff al hacc hnopad href
  have hnull : ∀ k, m.meta? 0 = some k → k.addr = 0 := fun k hk => (hw.placed.null k hk).1
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb) =
      N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rcases hc : m.check (blockPtr b addr base) t.storeSize al .read with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨rfl, -, hlv, hll, hrel, -⟩ := h
    have hbo := bytesOf_of_check' hc hacc.notDead
    have hblk : (blockPtr b addr base).blk = b := rfl
    rw [hblk] at hbo
    rw [hbo] at hll hrel
    dsimp only [Except.bind]
    rw [hbo, href]
    have ht : (∃ w, t = .int w ∧ w % 8 = 0) ∨ ∃ f, t = .fp f := by
      rcases hsc with ⟨sz, rfl, hw8⟩ | rfl | rfl <;> cases hty
      · exact .inl ⟨_, rfl, hw8⟩
      · rename_i f hf; exact .inr ⟨_, rfl⟩
      · rename_i f hf; exact .inr ⟨_, rfl⟩
    have hlen : vbs.length = (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).length := by
      omega
    have hbv := bytes_val_addr hA hnull t ht hlen hll hrel href
    have hlb : m.loadBytes t (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) =
        (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).map m.resolveByte := by
      rcases ht with ⟨w, rfl, -⟩ | ⟨f, rfl⟩ <;> rfl
    rw [hlb]
    have htk : take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
        (Vellvm.Syntax.DynamicTypes.DTYPE_Base dtb)) vbs = vbs := by
      apply take_all; rw [store_size_base, hn, Equiv.Bridge.Num.N_toNat_ofNat]; omega
    have hdec : ∃ dv, memory_bytes_to_dvalue_base vbs dtb = raise_ret dv ∧
        ValRel μ.ι (.DTYPE_Base dtb) (.DVALUE_Base dv)
          (decode t ((m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).map
            m.resolveByte)) := by
      rcases hsc with ⟨sz, rfl, hw8⟩ | rfl | rfl
      · cases hty
        exact int_decode_of sz hw8 (by simp only [List.length_map]; rw [hll]; show (sz.toNat + 7) / 8 = _; omega) hbv
      · cases hty with | fp _ f hf => cases hf
                                      exact float_decode_of (by simp only [List.length_map]; rw [hll]; rfl) hbv
      · cases hty with | fp _ f hf => cases hf
                                      exact double_decode_of (by simp only [List.length_map]; rw [hll]; rfl) hbv
    obtain ⟨dv, hdv, hv⟩ := hdec
    show MemResultRel.Strict _ (bind (raise_ret (s', vbs)) _) _
    have hv' : memory_bytes_to_dvalue vbs (.DTYPE_Base dtb) = raise_ret (DVALUE_Base dv) := by
      unfold memory_bytes_to_dvalue; rw [htk, hdv]; rfl
    show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _) _
    rw [hv']
    exact .val _ _ ⟨rfl, rfl, hv⟩

end Equiv.Ops
