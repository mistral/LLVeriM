import Equiv.Ops.MemAgg
/-!
# Aggregate `load` under `MemRel μ`

`load_agree_leaves` relates Vellvm's `handle_memoryM (Load dt …)` to LLVM2Lean's `Mem.loadU` at
every type whose leaves are whole-byte integers, `float`, `double` or `ptr` (`LoadLeaves`),
aggregates included. Scope: `LayoutAgree dt t` (D-0006), `PsnTy t` (byte-sized vector elements, no
byte type, so all-poison bytes decode to `poisonOf`), `hnopad` (no global-initialiser padding in the
window, D-0027's domain through `PadOf`), and `hnf`: no LLVM2Lean pointer fragment among the bytes
read. Because of `hnf`, an aggregate holding a stored pointer (e.g. `{i32, ptr}` after a `store`) is
outside this lemma: it needs `PtrRun` per pointer field (`load_agree_ptr`). Sub-byte integers (`iN`,
`N % 8 ≠ 0`) and fragment reads as integers under `AddrAgree` are not covered.
-/
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open LLVM2Lean.IR (Ty Val Byte decode decodeFields alignTo)
open Equiv.Bridge

namespace Equiv.Ops

theorem lu_take {A : Type} : ∀ (n : N) (l : List A), Vellvm.Utils.ListUtil.take n l = l.take n.toNat
  | _, [] => by unfold Vellvm.Utils.ListUtil.take; simp
  | n, x :: l => by
    unfold Vellvm.Utils.ListUtil.take
    by_cases h : n.toNat = 0
    · have hn : N.eqb N0 n = true := by rw [Num.N_eqb_toNat]; simp [h]
      simp [hn, h]
    · have hn : N.eqb N0 n = false := by
        rw [Num.N_eqb_toNat]; simp; show ¬ (0 = n.toNat); omega
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      rw [lu_take, Num.N_pred_toNat]
      obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk]; simp

theorem lu_drop {A : Type} : ∀ (n : N) (l : List A), Vellvm.Utils.ListUtil.drop n l = l.drop n.toNat
  | _, [] => by unfold Vellvm.Utils.ListUtil.drop; simp
  | n, x :: l => by
    unfold Vellvm.Utils.ListUtil.drop
    by_cases h : n.toNat = 0
    · have hn : N.eqb N0 n = true := by rw [Num.N_eqb_toNat]; simp [h]
      simp [hn, h]
    · have hn : N.eqb N0 n = false := by
        rw [Num.N_eqb_toNat]; simp; show ¬ (0 = n.toNat); omega
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      rw [lu_drop, Num.N_pred_toNat]
      obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk]; simp

theorem BytesRel.take {ι : PtrMap} : ∀ {a b} (n : Nat), BytesRel ι a b → BytesRel ι (a.take n) (b.take n)
  | _, _, 0, _ => by simpa using BytesRel.nil
  | _, _, _ + 1, .nil => by simpa using BytesRel.nil
  | _, _, n + 1, .cons x hs => by simpa using BytesRel.cons x (BytesRel.take n hs)

theorem BytesRel.drop {ι : PtrMap} : ∀ {a b} (n : Nat), BytesRel ι a b → BytesRel ι (a.drop n) (b.drop n)
  | _, _, 0, h => by simpa using h
  | _, _, _ + 1, .nil => by simpa using BytesRel.nil
  | _, _, n + 1, .cons _ hs => by simpa using BytesRel.drop n hs

theorem poison_byte_of_rel {ι : PtrMap} {mb : memory_byte} {lb : Byte} (h : ByteRel ι mb lb)
    (hp : is_all_poison_byte mb = true) : mb = poison_memory_byte := by
  cases h with
  | int => simp [is_all_poison_byte] at hp
  | frag => simp [is_all_poison_byte] at hp
  | noprov => simp [is_all_poison_byte] at hp
  | mixed bits v pm hl _ =>
    simp only [is_all_poison_byte, all_poison_bits, List.all_eq_true] at hp
    unfold poison_memory_byte; congr
    rw [List.eq_replicate_iff]; refine ⟨hl, fun b hb => ?_⟩
    have := hp b hb; cases b <;> simp_all [is_poison_bit]

theorem N_one_add (k : N) : (1 + k : N).toNat = 1 + k.toNat := Num.N_add_toNat 1 k

/-- `poison_split dbs = (np, rest)`: `rest` is `dbs` after its first `np` bytes, all of them
all-poison. -/
theorem poison_split_spec : ∀ (dbs : List memory_byte),
    (poison_split dbs).2 = dbs.drop (poison_split dbs).1.toNat ∧
    (∀ i (h : i < dbs.length), i < (poison_split dbs).1.toNat → is_all_poison_byte dbs[i] = true)
  | [] => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | b :: rest => by
    unfold poison_split
    by_cases hb : is_all_poison_byte b = true
    · simp only [hb, ite_true]
      obtain ⟨h1, h2⟩ := poison_split_spec rest
      refine ⟨?_, ?_⟩
      · show (poison_split rest).2 = _
        rw [h1, N_one_add, Nat.add_comm]; simp
      · intro i hi hlt
        rw [N_one_add] at hlt
        cases i with
        | zero => exact hb
        | succ i => exact h2 i (by simpa using hi) (by omega)
    · simp only [hb, Bool.false_eq_true, ite_false]
      exact ⟨rfl, fun i _ h => absurd h (by show ¬ i < N.toNat 0; simp)⟩

theorem poison_split_replicate : ∀ n, (poison_split (List.replicate n poison_memory_byte)).2 = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]; unfold poison_split
    have : is_all_poison_byte poison_memory_byte = true := rfl
    simp only [this, ite_true]
    exact poison_split_replicate n


/-! ## All-poison bytes: LLVM2Lean's `decode` gives `poisonOf`, Vellvm's `poison_of_dtyp` -/

section
open LLVM2Lean.IR
/-- Bytes each with a poison bit: what Vellvm's all-poison bytes relate to (`ByteRel.mixed`). -/
def PsnBytes (bs : List Byte) : Prop := ∀ b ∈ bs, ∃ v pm, b = .bits v pm ∧ pm ≠ 0

theorem PsnBytes.drop {bs : List Byte} (h : PsnBytes bs) (n : Nat) : PsnBytes (bs.drop n) :=
  fun b hb => h b (List.mem_of_mem_drop hb)
theorem PsnBytes.take {bs : List Byte} (h : PsnBytes bs) (n : Nat) : PsnBytes (bs.take n) :=
  fun b hb => h b (List.mem_of_mem_take hb)

theorem raw_psn : ∀ (bs : List Byte), PsnBytes bs →
    ∃ d pm, Bytes.raw bs = some (d, pm) ∧ (bs ≠ [] → pm ≠ 0)
  | [], _ => ⟨0, 0, rfl, fun h => absurd rfl h⟩
  | b :: bs, h => by
    obtain ⟨v, pm, rfl, hpm⟩ := h b (by simp)
    obtain ⟨d, pm', hr, -⟩ := raw_psn bs (fun x hx => h x (by simp [hx]))
    refine ⟨_, _, by rw [Bytes.raw_bits, hr]; rfl, fun _ => ?_⟩
    have : pm.toNat ≠ 0 := fun e => hpm (BitVec.eq_of_toNat_eq e)
    omega

theorem pdecode_psn {bs : List Byte} (h : PsnBytes bs) (hne : bs ≠ []) (w : Nat) :
    PVal.decode w bs = .poison := by
  obtain ⟨d, pm, hr, hpm⟩ := raw_psn bs h
  exact pval_decode_poison w (hpm hne) hr

theorem chunks_map_const {A : Type} (s : Nat) (f : List Byte → A) (x : A)
    (hf : ∀ c, PsnBytes c → c.length = s → f c = x) :
    ∀ (n : Nat) (bs : List Byte), PsnBytes bs → n * s ≤ bs.length →
      (Bytes.chunks s n bs).map f = List.replicate n x
  | 0, _, _, _ => rfl
  | n + 1, bs, h, hl => by
    simp only [Bytes.chunks, List.map_cons, List.replicate_succ]
    rw [hf _ (h.take s) (by simp; rw [Nat.succ_mul] at hl; omega),
      chunks_map_const s f x hf n _ (h.drop s) (by simp; rw [Nat.succ_mul] at hl; omega)]

theorem layoutFields_al (p : Bool) : ∀ (ts : List Ty) (off al al' : Nat),
    (Ty.layoutFields p ts off al).1 = (Ty.layoutFields p ts off al').1
  | [], _, _, _ => rfl
  | _ :: ts, _, _, _ => by simp only [Ty.layoutFields]; exact layoutFields_al p ts _ _ _

theorem layoutFields_ge (p : Bool) : ∀ (ts : List Ty) (off al : Nat),
    off ≤ (Ty.layoutFields p ts off al).1
  | [], _, _ => by simp [Ty.layoutFields]
  | t :: ts, off, al => by
    simp only [Ty.layoutFields]
    have := layoutFields_ge p ts (alignTo off (if p then 1 else (Ty.layout t).align) + (Ty.layout t).allocSize)
      (max al (if p then 1 else (Ty.layout t).align))
    have := le_alignTo off (if p then 1 else (Ty.layout t).align)
    omega

mutual
/-- The types whose all-poison decode is `poisonOf` (no byte type: `decode` keeps a `bN`'s bytes). -/
def PsnTy : Ty → Prop
  | .void | .fp _ | .ptr _ => True
  | .int w => 0 < w
  | .byte _ => False
  | .vec _ e => e.bits % 8 = 0 ∧ PsnTy e
  | .arr _ e => PsnTy e
  | .struct _ ts => PsnTyList ts
def PsnTyList : List Ty → Prop
  | [] => True
  | t :: ts => PsnTy t ∧ PsnTyList ts
end

mutual
/-- **Lemma A**: bytes each with a poison bit, at least `t.storeSize` of them, decode to `poisonOf t`. -/
theorem decode_psn : ∀ (t : Ty), PsnTy t → ∀ bs, PsnBytes bs → t.storeSize ≤ bs.length →
    decode t bs = Val.poisonOf t
  | .void, _, _, _, _ => rfl
  | .int w, hw, bs, h, hl => by
    simp only [PsnTy] at hw
    have : bs ≠ [] := by rintro rfl; simp at hl; omega
    simp only [decode, Val.poisonOf, Val.fill, pdecode_psn h this]
  | .fp f, _, bs, h, hl => by
    have : bs ≠ [] := by rintro rfl; cases f <;> simp [FTy.width] at hl
    simp only [decode, Val.poisonOf, Val.fill, pdecode_psn h this]
  | .ptr as, _, bs, h, hl => by
    obtain ⟨d, pm, hr, hpm⟩ := raw_psn bs h
    have : bs ≠ [] := by rintro rfl; simp at hl
    simp only [decode, Val.poisonOf, Val.fill, PPtr.decode_of_raw hr, ite_eq_right_iff.mpr (fun e => absurd e (hpm this))]
  | .byte _, hb, _, _, _ => hb.elim
  | .vec n e, ⟨hb, he⟩, bs, h, hl => by
    simp only [decode, hb, ite_true, Val.poisonOf, Val.fill]
    congr 1
    have hs : e.storeSize * 8 = e.bits := by
      simp only [Ty.storeSize, Layout.storeSize, Ty.bits] at hb ⊢; omega
    refine chunks_map_const _ _ _ (fun c hc hcl => decode_psn e he c hc (by omega)) n bs h ?_
    simp only [Ty.storeSize_vec] at hl
    have : n * e.bits = n * e.storeSize * 8 := by rw [← hs, Nat.mul_assoc]
    omega
  | .arr n e, he, bs, h, hl => by
    simp only [PsnTy] at he
    simp only [decode, Val.poisonOf, Val.fill]
    congr 1
    refine chunks_map_const _ _ _ (fun c hc hcl => decode_psn e he _ (hc.take _) ?_) n bs h ?_
    · have := Ty.storeSize_le_allocSize e; simp; omega
    · simpa using hl
  | .struct p ts, hts, bs, h, hl => by
    simp only [PsnTy] at hts
    simp only [decode, Val.poisonOf, Val.fill]
    congr 1
    refine decodeFields_psn p ts hts 0 bs h ?_
    rw [Ty.storeSize_struct] at hl
    have := le_alignTo (Ty.layoutFields p ts 0 1).1 (Ty.layoutFields p ts 0 1).2
    omega
theorem decodeFields_psn (p : Bool) : ∀ (ts : List Ty), PsnTyList ts → ∀ off bs, PsnBytes bs →
    (Ty.layoutFields p ts off 1).1 ≤ off + bs.length →
    decodeFields p ts bs off = Val.fillList ⟨fun _ => .poison, .poison⟩ ts
  | [], _, _, _, _, _ => rfl
  | t :: ts, ⟨ht, hts⟩, off, bs, h, hl => by
    simp only [decodeFields, Val.fillList]
    have e1 : Ty.fieldAlign p t = (if p then 1 else (Ty.layout t).align) := rfl
    simp only [Ty.layoutFields] at hl
    rw [layoutFields_al p ts _ _ 1] at hl
    have hge := layoutFields_ge p ts (alignTo off (if p then 1 else (Ty.layout t).align) + (Ty.layout t).allocSize) 1
    have hal := le_alignTo off (if p then 1 else (Ty.layout t).align)
    have hsa := Ty.storeSize_le_allocSize t
    have hA : (Ty.layout t).allocSize = t.allocSize := rfl
    rw [hA] at hl hge
    rw [e1]
    congr 1
    · exact decode_psn t ht _ ((h.drop _).take _) (by simp; omega)
    · refine decodeFields_psn p ts hts _ _ ((h.drop _).drop _) ?_
      simp; omega
end
end


theorem elts_replicate {ι : PtrMap} (e : dtyp) (x : dvalue) (y : Val) (h : ValRel ι e x y) :
    ∀ k, ValRelElts ι e (List.replicate k x) (List.replicate k y)
  | 0 => .nil e
  | k + 1 => .cons h (elts_replicate e x y h k)

mutual
theorem empty_rel {ι : PtrMap} : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t → dtyp_is_empty dt = true →
    ValRel ι dt (empty_dvalue_of_dtyp dt) (Val.poisonOf t)
  | .DTYPE_Base b, _, _, he => by rw [dtyp_is_empty.eq_def] at he; simp at he
  | .DTYPE_Struct p dts, t, ht, he => by
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨ts, hts, rfl⟩ := ht
    rw [dtyp_is_empty.eq_def] at he; simp only [List.all_eq_true] at he
    rw [empty_dvalue_of_dtyp.eq_def]
    exact .struct p dts _ _ (empty_rel_list dts ts hts he)
  | .DTYPE_Array v n e, t, ht, he => by
    rw [dtyp_is_empty.eq_def] at he; simp only [Bool.or_eq_true] at he
    rw [empty_dvalue_of_dtyp.eq_def]; simp only
    have hn : N.to_nat n = n.toNat := Num.N_to_nat_eq n
    rw [hn]
    have hel : ∀ te, toTy? e = some te →
        ValRelElts ι e (List.replicate n.toNat (empty_dvalue_of_dtyp e))
          (List.replicate n.toNat (Val.poisonOf te)) := by
      intro te hte
      rcases he with h0 | he
      · have : n.toNat = 0 := by rw [Num.N_eqb_toNat] at h0; simpa using h0
        rw [this]; exact .nil e
      · exact elts_replicate e _ _ (empty_rel e te hte he) _
    cases v
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨te, hte, rfl⟩ := ht
      exact .arr n e te _ _ (toTy?_sound hte) (by simp) (hel te hte)
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨te, hte, rfl⟩ := ht
      exact .vec n e te _ _ (toTy?_sound hte) (by simp) (hel te hte)
theorem empty_rel_list {ι : PtrMap} : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts →
    (∀ d ∈ dts, dtyp_is_empty d = true) →
    ValRelFields ι dts (dts.map empty_dvalue_of_dtyp) (Val.fillList ⟨fun _ => .poison, .poison⟩ ts)
  | [], ts, hts, _ => by simp [toTyList?] at hts; subst hts; exact .nil
  | d :: ds, ts, hts, he => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    exact .cons (empty_rel d t ht (he d (by simp))) (empty_rel_list ds ts' hts' fun x hx => he x (by simp [hx]))
end

theorem poison_of_dtyp_rel {ι : PtrMap} {dt : dtyp} {t : Ty} (ht : toTy? dt = some t) :
    ValRel ι dt (poison_of_dtyp dt) (Val.poisonOf t) := by
  unfold poison_of_dtyp
  split
  · exact empty_rel dt t ht (by assumption)
  · exact .poison dt t ht


/-! ## Related bytes: Vellvm's reader against `decode` -/

open Vellvm.Semantics.Interfaces.Sizeof (pad_to_align alloc_size_dtyp store_size_dtyp dtyp_alignment)

theorem psn_of_poison_rel {ι : PtrMap} {lb : Byte} (h : ByteRel ι poison_memory_byte lb) :
    ∃ v pm, lb = .bits v pm ∧ pm ≠ 0 := by
  unfold poison_memory_byte at h
  cases h with
  | mixed bits v pm hl hb =>
    refine ⟨v, pm, rfl, fun e => ?_⟩
    have := hb 0 (by simp)
    simp [BitRel, e] at this

theorem psn_window {ι : PtrMap} {whole : List memory_byte} {wl : List Byte} (hrel : BytesRel ι whole wl)
    {np : N} (hnp : ∀ i (h : i < whole.length), i < np.toNat → is_all_poison_byte whole[i] = true)
    (a n : Nat) (han : a + n ≤ np.toNat) : PsnBytes ((wl.drop a).take n) := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  simp only [List.length_take, List.length_drop] at hj
  have hl := hrel.length
  have hi : a + j < whole.length := by omega
  have hp := poison_byte_of_rel (hrel.get (a + j) hi (by omega)) (hnp _ hi (by omega))
  have := hrel.get (a + j) hi (by omega)
  rw [hp] at this
  simpa [List.getElem_take, List.getElem_drop] using psn_of_poison_rel this

theorem L_cons (np : N) (pad : Option N) (off : N) (d : dtyp) (dts : List dtyp) (dbs : List memory_byte)
    (P : N) (hP : (match pad with
      | some _ => Vellvm.Semantics.Interfaces.Sizeof.pad_amount (dtyp_alignment d).preferred_alignment off
      | none => 0) = P) :
    memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off (d :: dts) dbs =
      (do
        let f ← (if N.leb ((off + P) + store_size_dtyp d) np then pure (poison_of_dtyp d)
          else memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take (store_size_dtyp d)
            (Vellvm.Utils.ListUtil.drop P dbs)) d)
        let rest ← memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad ((off + P) + alloc_size_dtyp d)
          dts (Vellvm.Utils.ListUtil.drop (alloc_size_dtyp d) (Vellvm.Utils.ListUtil.drop P dbs))
        pure (f :: rest)) := by
  subst hP; rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def]; rfl

theorem E_succ (np s : N) (d : dtyp) (ssz : N) (n : Nat) (off : N) (dbs : List memory_byte) :
    memory_bytes_to_dvalue.array_elts_to_dvalue_go np s d ssz (n+1) off dbs =
      (do
        let e ← (if (off + ssz).leb np then pure (poison_of_dtyp d)
          else memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take ssz dbs) d)
        let rest ← memory_bytes_to_dvalue.array_elts_to_dvalue_go np s d ssz n (off + s)
          (Vellvm.Utils.ListUtil.drop s dbs)
        pure (e :: rest)) := by
  rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def]


theorem N_add' (a b : N) : (a + b : N).toNat = a.toNat + b.toNat := Num.N_add_toNat a b

theorem nofrag_take {bs : List Byte} (h : ∀ p i as, Byte.frag p i as ∉ bs) (n : Nat) :
    ∀ p i as, Byte.frag p i as ∉ bs.take n := fun p i as hm => h p i as (List.mem_of_mem_take hm)
theorem nofrag_drop {bs : List Byte} (h : ∀ p i as, Byte.frag p i as ∉ bs) (n : Nat) :
    ∀ p i as, Byte.frag p i as ∉ bs.drop n := fun p i as hm => h p i as (List.mem_of_mem_drop hm)

/-- What a load reads at `dt`/`t` from related bytes, exactly `t.storeSize` of them, with no pointer
fragment on LLVM2Lean's side: Vellvm returns a value related to LLVM2Lean's `decode`. -/
def DecOk (ι : PtrMap) (dt : dtyp) (t : Ty) : Prop :=
  ∀ vbs lbs, BytesRel ι vbs lbs → lbs.length = t.storeSize → (∀ p i as, Byte.frag p i as ∉ lbs) →
    ∃ v, memory_bytes_to_dvalue vbs dt = raise_ret v ∧ ValRel ι dt v (decode t lbs)

/-- The all-poison prefix of a read: a window below `np` decodes to `poisonOf`, which `poison_of_dtyp`
relates to. -/
theorem window_psn {ι : PtrMap} {whole : List memory_byte} {wl : List Byte} (hrel : BytesRel ι whole wl)
    {np : N} (hnp : ∀ i (h : i < whole.length), i < np.toNat → is_all_poison_byte whole[i] = true)
    {e : dtyp} {te : Ty} (hte : toTy? e = some te) (hpt : PsnTy te) (a : Nat)
    (han : a + te.storeSize ≤ np.toNat) (hlen : a + te.storeSize ≤ wl.length) :
    ValRel ι e (poison_of_dtyp e) (decode te ((wl.drop a).take te.storeSize)) := by
  rw [decode_psn te hpt _ (psn_window hrel hnp a _ han) (by simp; omega)]
  exact poison_of_dtyp_rel hte

theorem elts_dec {ι : PtrMap} (e : dtyp) (te : Ty) (hd : DecOk ι e te) (hpt : PsnTy te)
    (hte : toTy? e = some te) (ssz stride : N) (hs : ssz.toNat = te.storeSize)
    (hst : te.storeSize ≤ stride.toNat)
    {whole : List memory_byte} {wl : List Byte} (hrel : BytesRel ι whole wl)
    (hnf : ∀ p i as, Byte.frag p i as ∉ wl) {np : N}
    (hnp : ∀ i (h : i < whole.length), i < np.toNat → is_all_poison_byte whole[i] = true) :
    ∀ (n : Nat) (off : N), off.toNat + n * stride.toNat ≤ whole.length →
      ∃ vs, memory_bytes_to_dvalue.array_elts_to_dvalue_go np stride e ssz n off
          (whole.drop off.toNat) = raise_ret vs ∧ vs.length = n ∧
        ValRelElts ι e vs ((LLVM2Lean.IR.Bytes.chunks stride.toNat n (wl.drop off.toNat)).map
          fun c => decode te (c.take te.storeSize))
  | 0, off, _ => ⟨[], by rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def]; rfl, rfl, .nil e⟩
  | n + 1, off, hl => by
    have hwl := hrel.length
    rw [Nat.succ_mul] at hl
    obtain ⟨vs, hvs, hvl, hvr⟩ := elts_dec e te hd hpt hte ssz stride hs hst hrel hnf hnp n (off + stride)
      (by rw [N_add']; omega)
    have hhead : ∃ x, (if (off + ssz).leb np then pure (poison_of_dtyp e)
          else memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take ssz (whole.drop off.toNat)) e) =
          raise_ret x ∧ ValRel ι e x (decode te ((wl.drop off.toNat).take te.storeSize)) := by
      by_cases hc : (off + ssz).leb np = true
      · simp only [hc, ↓reduceIte]
        rw [Num.N_leb_toNat, N_add'] at hc; simp only [decide_eq_true_eq] at hc
        exact ⟨_, rfl, window_psn hrel hnp hte hpt off.toNat (by omega) (by omega)⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [lu_take, hs]
        exact hd _ _ ((hrel.drop _).take _) (by simp; omega) (nofrag_take (nofrag_drop hnf _) _)
    obtain ⟨x, hx, hxr⟩ := hhead
    refine ⟨x :: vs, ?_, by simp [hvl], ?_⟩
    · rw [E_succ, hx, lu_drop, List.drop_drop, ← N_add', hvs]; rfl
    · simp only [LLVM2Lean.IR.Bytes.chunks, List.map_cons, List.take_take, List.drop_drop]
      rw [Nat.min_eq_left hst, ← N_add']
      exact .cons hxr hvr


/-- `DecOk` field by field. -/
def DecOkList (ι : PtrMap) : List dtyp → List Ty → Prop
  | [], [] => True
  | d :: ds, t :: ts => DecOk ι d t ∧ DecOkList ι ds ts
  | _, _ => False

theorem vEnd_ge (p : Bool) : ∀ (ds : List dtyp) (o : N), o.toNat ≤ (vEnd p ds o).toNat
  | [], _ => Nat.le_refl _
  | d :: ds, o => by
    have := vEnd_ge p ds (vAlign p d o + alloc_size_dtyp d)
    simp only [vEnd]
    have h2 : o.toNat ≤ (vAlign p d o).toNat := by
      unfold vAlign; split
      · exact Nat.le_refl _
      · show _ ≤ (N.add _ _).toNat; rw [Num.N_add_toNat]; omega
    rw [N_add'] at this; omega

theorem fields_dec {ι : PtrMap} (p : Bool) (m : N) {whole : List memory_byte} {wl : List Byte}
    (hrel : BytesRel ι whole wl) (hnf : ∀ p i as, Byte.frag p i as ∉ wl) {np : N}
    (hnp : ∀ i (h : i < whole.length), i < np.toNat → is_all_poison_byte whole[i] = true) :
    ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts → layoutOkList? dts = true →
      PsnTyList ts → DecOkList ι dts ts →
      ∀ off : N, Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
        (vEnd p dts off).toNat ≤ whole.length →
        ∃ vs, memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np (if p then none else some m) off dts
            (whole.drop off.toNat) = raise_ret vs ∧
          ValRelFields ι dts vs (decodeFields p ts (wl.drop off.toNat) off.toNat)
  | [], ts, hts, _, _, _, off, _, _ => by
    simp [toTyList?] at hts; subst hts
    exact ⟨[], by rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def]; rfl, .nil⟩
  | d :: dts, ts, hts, hl, hpt, hd, off, hoff, hend => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [layoutOkList?, Bool.and_eq_true] at hl
    obtain ⟨hpt1, hpt2⟩ := hpt
    obtain ⟨hd1, hd2⟩ := hd
    have hsz := nodeOk_sizes d t ht (layoutOk_node d hl.1)
    have hle := LLVM2Lean.IR.Ty.storeSize_le_allocSize t
    simp only [Ty.fieldOffsetsFrom, vOffs, List.map_cons, List.cons.injEq] at hoff
    obtain ⟨h1, h2⟩ := hoff
    have hwl := hrel.length
    -- the field's start
    obtain ⟨P, hP, hPeq⟩ : ∃ P, (match (if p then none else some m) with
        | some _ => Vellvm.Semantics.Interfaces.Sizeof.pad_amount (dtyp_alignment d).preferred_alignment off
        | none => 0) = P ∧ off + P = vAlign p d off := by
      cases p
      · exact ⟨_, rfl, rfl⟩
      · refine ⟨0, rfl, Num.N_toNat_inj ?_⟩
        rw [N_add']; simp [vAlign]
    generalize ho : alignTo off.toNat (LLVM2Lean.IR.Ty.fieldAlign p t) = o at h1 h2
    have hoN : (vAlign p d off).toNat = o := h1.symm
    have hge : off.toNat ≤ o := ho ▸ LLVM2Lean.IR.le_alignTo _ _
    have hend' : o + t.allocSize ≤ whole.length := by
      have := vEnd_ge p dts (vAlign p d off + alloc_size_dtyp d)
      simp only [vEnd] at hend; rw [N_add', hoN, hsz.1] at this; omega
    have h2' : Ty.fieldOffsetsFrom p ts' (vAlign p d off + alloc_size_dtyp d).toNat =
        (vOffs p dts (vAlign p d off + alloc_size_dtyp d)).map N.toNat := by
      rw [← h2, N_add', hoN, hsz.1]
    obtain ⟨vs, hvs, hvr⟩ := fields_dec p m hrel hnf hnp dts ts' hts' hl.2 hpt2 hd2
      (vAlign p d off + alloc_size_dtyp d) h2' (by simpa [vEnd] using hend)
    have hdropP : Vellvm.Utils.ListUtil.drop P (whole.drop off.toNat) = whole.drop o := by
      rw [lu_drop, List.drop_drop]; congr 1; rw [← hoN, ← hPeq, N_add']
    have hhead : ∃ x, (if N.leb ((off + P) + store_size_dtyp d) np then pure (poison_of_dtyp d)
          else memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take (store_size_dtyp d)
            (Vellvm.Utils.ListUtil.drop P (whole.drop off.toNat))) d) = raise_ret x ∧
          ValRel ι d x (decode t ((wl.drop o).take t.storeSize)) := by
      by_cases hc : N.leb ((off + P) + store_size_dtyp d) np = true
      · simp only [hc, ↓reduceIte]
        rw [Num.N_leb_toNat, N_add', hPeq, hoN, hsz.2] at hc; simp only [decide_eq_true_eq] at hc
        exact ⟨_, rfl, window_psn hrel hnp ht hpt1 o hc (by omega)⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [hdropP, lu_take, hsz.2]
        exact hd1 _ _ ((hrel.drop _).take _) (by simp; omega) (nofrag_take (nofrag_drop hnf _) _)
    obtain ⟨x, hx, hxr⟩ := hhead
    refine ⟨x :: vs, ?_, ?_⟩
    · rw [L_cons np _ off d dts _ P hP, hx]
      show (bind (raise_ret x) _ : EOU _) = _
      simp only [bind]
      rw [lu_drop, hdropP, List.drop_drop, hPeq]
      have : (vAlign p d off + alloc_size_dtyp d).toNat = o + (alloc_size_dtyp d).toNat := by rw [N_add', hoN]
      rw [← this, hvs]; rfl
    · simp only [decodeFields]
      rw [ho, List.drop_drop, Nat.add_sub_cancel' hge, List.drop_drop]
      have : (vAlign p d off + alloc_size_dtyp d).toNat = o + t.allocSize := by rw [N_add', hoN, hsz.1]
      rw [this] at hvr
      exact .cons hxr hvr


mutual
/-- The leaves Vellvm's reader decodes without an error: whole-byte integers,
`float`, `double`, `ptr`. Vellvm raises an error on `void`, `half`, `bfloat`, `x86_fp80`, `fp128`;
sub-byte integers and byte types (`bN`) are not covered. -/
def LoadLeaves : dtyp → Prop
  | .DTYPE_Base b => match b with
    | .DTYPE_I sz => sz.toNat % 8 = 0
    | .DTYPE_FP .FP_float | .DTYPE_FP .FP_double | .DTYPE_Pointer => True
    | _ => False
  | .DTYPE_Struct _ dts => LoadLeavesList dts
  | .DTYPE_Array _ _ e => LoadLeaves e
def LoadLeavesList : List dtyp → Prop
  | [] => True
  | d :: ds => LoadLeaves d ∧ LoadLeavesList ds
end

theorem allpsn_rel {ι : PtrMap} {dt : dtyp} {t : Ty} (ht : toTy? dt = some t) (hpt : PsnTy t)
    {vbs : List memory_byte} {lbs : List Byte} (hrel : BytesRel ι vbs lbs)
    (hlen : lbs.length = t.storeSize) (hps : (poison_split vbs).2 = []) :
    ValRel ι dt (poison_of_dtyp dt) (decode t lbs) := by
  obtain ⟨h1, h2⟩ := poison_split_spec vbs
  rw [hps] at h1
  have hle : vbs.length ≤ (poison_split vbs).1.toNat := by
    have := congrArg List.length h1; simp at this; omega
  have hwl := hrel.length
  have := window_psn hrel h2 ht hpt 0 (by omega) (by omega)
  simpa [List.take_of_length_le (show lbs.length ≤ t.storeSize by omega)] using this

theorem base_dec {ι : PtrMap} (dtb : dtyp_base) (t : Ty) (ht : toTy? (.DTYPE_Base dtb) = some t)
    (hl : layoutOk? (.DTYPE_Base dtb) = true) (hll : LoadLeaves (.DTYPE_Base dtb)) :
    DecOk ι (.DTYPE_Base dtb) t := by
  intro vbs lbs hrel hlen hnf
  have hsz := nodeOk_sizes _ t ht (layoutOk_node _ hl)
  have hvl : vbs.length = lbs.length := hrel.length
  have htk : Vellvm.Utils.ListUtil.take (store_size_dtyp (.DTYPE_Base dtb)) vbs = vbs :=
    take_all _ _ (by rw [hsz.2]; omega)
  have hr := hrel.get
  have hdec : ∃ dv, memory_bytes_to_dvalue_base vbs dtb = raise_ret dv ∧
      ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) (decode t lbs) := by
    cases dtb with
    | DTYPE_I sz =>
      simp only [toTy?, Option.some.injEq] at ht; subst ht
      have hw : sz.toNat % 8 = 0 := by simpa only [LoadLeaves] using hll
      exact int_decode sz hw hvl (by rw [hlen]; show (sz.toNat + 7) / 8 = _; omega) hr hnf
    | DTYPE_Pointer =>
      simp only [toTy?, Option.some.injEq] at ht; subst ht
      exact ptr_decode hvl (by rw [hlen]; rfl) hr hnf
    | DTYPE_FP f =>
      cases f <;> simp only [LoadLeaves] at hll <;> simp [toTy?, fpTy?] at ht <;> subst ht
      · exact float_decode hvl (by rw [hlen]; rfl) hr hnf
      · exact double_decode hvl (by rw [hlen]; rfl) hr hnf
    | _ => simp only [LoadLeaves] at hll
  obtain ⟨dv, hdv, hv⟩ := hdec
  refine ⟨_, ?_, hv⟩
  unfold memory_bytes_to_dvalue; rw [htk, hdv]; rfl

theorem chunks_take_self {A : Type} (k : Nat) (f : List Byte → A) : ∀ (n : Nat) (bs : List Byte),
    (LLVM2Lean.IR.Bytes.chunks k n bs).map (fun c => f (c.take k)) = (LLVM2Lean.IR.Bytes.chunks k n bs).map f
  | 0, _ => rfl
  | n + 1, bs => by simp [LLVM2Lean.IR.Bytes.chunks, chunks_take_self k f n, List.take_take]

mutual
theorem dec_ok {ι : PtrMap} : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t → layoutOk? dt = true →
    LoadLeaves dt → PsnTy t → DecOk ι dt t
  | .DTYPE_Base b, t, ht, hl, hll, _ => base_dec b t ht hl hll
  | .DTYPE_Struct p dts, t, ht, hl, hll, hpt => by
    intro vbs lbs hrel hlen hnf
    have ht0 := ht
    have hpt0 := hpt
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨ts, hts, rfl⟩ := ht
    have hl' := hl
    simp only [layoutOk?, Bool.and_eq_true] at hl'
    obtain ⟨⟨hn, hfo⟩, hlls⟩ := hl'
    simp only [PsnTy] at hpt
    simp only [LoadLeaves] at hll
    rw [memory_bytes_to_dvalue.eq_def]; simp only
    cases hps : (poison_split vbs).snd with
    | nil => exact ⟨_, rfl, allpsn_rel ht0 hpt0 hrel hlen hps⟩
    | cons _ _ =>
      simp only
      have hsz := nodeOk_sizes _ _ ht0 hn
      have hend : (vEnd p dts 0).toNat ≤ vbs.length := by
        rw [hrel.length, hlen, ← hsz.2, store_size_struct]
        split
        · exact Nat.le_refl _
        · rw [pad_to_toNat]; exact LLVM2Lean.IR.le_alignTo _ _
      obtain ⟨vs, hvs, hvr⟩ := fields_dec p _ hrel hnf (poison_split_spec vbs).2 dts ts hts hlls hpt
        (dec_list dts ts hts hlls hll hpt) 0 (fieldOffsets_vOffs p dts ts hts hfo) hend
      simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at hvs hvr
      refine ⟨_, ?_, ValRel.canonicalize_agg (.struct p dts vs _ hvr)⟩
      have : (if p then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts)) =
        (if p = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts)) := rfl
      rw [hvs]; rfl
  | .DTYPE_Array v n e, t, ht, hl, hll, hpt => by
    intro vbs lbs hrel hlen hnf
    have ht0 := ht
    have hpt0 := hpt
    have hl' := hl
    simp only [layoutOk?, Bool.and_eq_true] at hl'
    obtain ⟨⟨hn, _⟩, hle⟩ := hl'
    simp only [LoadLeaves] at hll
    have hwl := hrel.length
    have hnn : N.to_nat n = n.toNat := Num.N_to_nat_eq n
    cases v with
    | false =>
      simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨te, hte, rfl⟩ := ht
      simp only [PsnTy] at hpt
      have hsz := nodeOk_sizes e te hte (layoutOk_node e hle)
      rw [memory_bytes_to_dvalue.eq_def]; simp only
      cases hps : (poison_split vbs).snd with
      | nil => exact ⟨_, rfl, allpsn_rel ht0 hpt0 hrel hlen hps⟩
      | cons _ _ =>
        simp only [packed_vector_type, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨vs, hvs, hvl, hvr⟩ := elts_dec e te (dec_ok e te hte hle hll hpt) hpt hte
          (store_size_dtyp e) (alloc_size_dtyp e) hsz.2 (by rw [hsz.1]; exact LLVM2Lean.IR.Ty.storeSize_le_allocSize te)
          hrel hnf (poison_split_spec vbs).2 n.toNat 0
          (by rw [hsz.1, hwl, hlen]; simp)
        simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at hvs hvr
        rw [hsz.1] at hvr
        refine ⟨_, ?_, ValRel.canonicalize_agg (.arr n e te vs _ (toTy?_sound hte) hvl hvr)⟩
        rw [hnn]
        show (bind (memory_bytes_to_dvalue.array_elts_to_dvalue _ _ e n.toNat 0 vbs) _ : EOU _) = _
        unfold memory_bytes_to_dvalue.array_elts_to_dvalue
        rw [hvs]; rfl
    | true =>
      simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨te, hte, rfl⟩ := ht
      simp only [PsnTy] at hpt
      obtain ⟨hb8, hpt⟩ := hpt
      have hsz := nodeOk_sizes e te hte (layoutOk_node e hle)
      rw [memory_bytes_to_dvalue.eq_def]; simp only
      cases hps : (poison_split vbs).snd with
      | nil => exact ⟨_, rfl, allpsn_rel ht0 hpt0 hrel hlen hps⟩
      | cons _ _ =>
        simp only [packed_none n e te hte hb8]
        have hs8 : te.storeSize * 8 = te.bits := by
          simp only [LLVM2Lean.IR.Ty.storeSize, LLVM2Lean.IR.Layout.storeSize, LLVM2Lean.IR.Ty.bits] at hb8 ⊢; omega
        obtain ⟨vs, hvs, hvl, hvr⟩ := elts_dec e te (dec_ok e te hte hle hll hpt) hpt hte
          (store_size_dtyp e) (store_size_dtyp e) hsz.2 (by rw [hsz.2]; exact Nat.le_refl _)
          hrel hnf (poison_split_spec vbs).2 n.toNat 0
          (by
            rw [hsz.2, hwl, hlen, LLVM2Lean.IR.Ty.storeSize_vec]
            have : n.toNat * te.bits = n.toNat * te.storeSize * 8 := by rw [← hs8, Nat.mul_assoc]
            simp only [show N.toNat 0 = 0 from rfl]; omega)
        simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at hvs hvr
        rw [hsz.2, chunks_take_self] at hvr
        refine ⟨canonicalize_agg (.DTYPE_Array true n e) vs, ?_, ?_⟩
        · rw [hnn]
          simp only [ite_true]
          show (bind (memory_bytes_to_dvalue.array_elts_to_dvalue _ _ e n.toNat 0 vbs) _ : EOU _) = _
          unfold memory_bytes_to_dvalue.array_elts_to_dvalue
          rw [hvs]; rfl
        · apply ValRel.canonicalize_agg
          simp only [decode, hb8, ↓reduceIte]
          exact .vec n e te vs _ (toTy?_sound hte) hvl hvr
theorem dec_list {ι : PtrMap} : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts →
    layoutOkList? dts = true → LoadLeavesList dts → PsnTyList ts → DecOkList ι dts ts
  | [], ts, hts, _, _, _ => by simp [toTyList?] at hts; subst hts; trivial
  | d :: ds, ts, hts, hl, hll, hpt => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [layoutOkList?, Bool.and_eq_true] at hl
    exact ⟨dec_ok d t ht hl.1 hll.1 hpt.1, dec_list ds ts' hts' hl.2 hll.2 hpt.2⟩
end


open LLVM2Lean.IR in
theorem resolveMask_id (r : Byte → Byte) (hr : ∀ b, (∀ p i as, b ≠ Byte.frag p i as) → r b = b) :
    ∀ (ks : List Bool) (bs : List Byte), (∀ p i as, Byte.frag p i as ∉ bs) → resolveMask r ks bs = bs
  | k :: ks, b :: bs, h => by
    simp only [resolveMask]
    rw [resolveMask_id r hr ks bs (fun p i as hm => h p i as (by simp [hm]))]
    have : r b = b := hr b (fun p i as e => h p i as (by simp [e]))
    cases k <;> simp [this]
  | [], bs, _ => by simp
  | _ :: _, [], _ => rfl

open LLVM2Lean.IR in
/-- With no pointer fragment, the bytes a load decodes are the bytes read, at any type. -/
theorem loadBytes_nofrag_any (m : Mem) (t : Ty) (bs : List Byte)
    (hnf : ∀ p i as, Byte.frag p i as ∉ bs) : m.loadBytes t bs = bs := by
  have hr : ∀ b, (∀ p i as, b ≠ Byte.frag p i as) → m.resolveByte b = b := by
    intro b hb; cases b with
    | frag p i as => exact absurd rfl (hb p i as)
    | _ => rfl
  have hmap : bs.map m.resolveByte = bs := by
    conv => rhs; rw [← List.map_id bs]
    exact List.map_congr_left fun x hx => hr x fun p i as e => hnf p i as (e ▸ hx)
  -- a `ptr` load maps `argFrag` bytes to poison unless `ptrInOrder`
  -- (llvm2lean IR/Memory/Mem.lean:1174-1176); with no fragment, both branches give `bs`.
  have hmapA : bs.map (fun b => if b.argFrag then Byte.poison else m.resolveByte b) = bs := by
    conv => rhs; rw [← List.map_id bs]
    refine List.map_congr_left fun x hx => ?_
    cases x with
    | frag p i as => exact absurd hx (hnf p i as)
    | _ => rfl
  cases t <;> simp only [Mem.loadBytes, loadBytesBy, hmap, hmapA, ite_self] <;>
    exact resolveMask_id _ hr _ _ hnf

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load` at any type whose leaves are whole-byte integers, `float`, `double` or `ptr`**
(`LoadLeaves`; aggregates included), through an allocation's pointer, when no byte read is a pointer
fragment on LLVM2Lean's side: the same UB, or `ValRel`-related values and unchanged states.
Scope: `LayoutAgree dt t` (sizes and field offsets agree at every node, D-0006; it includes every
scalar, and its `gep_indexable` clause, which rejects `<4 x i1>`, excludes nothing a load of
whole-byte leaves could reach), `PsnTy t` (every vector has byte-sized elements, no byte type),
the offset into the block in `[0, 2^64)` (`hoff`: Vellvm's addresses are `Z`, LLVM2Lean's
offsets 64-bit; see `PtrRel`'s docstring), and `0 < t.storeSize`: a zero-size load
through a freed, dead, out-of-bounds or null pointer reads no byte in Vellvm and is UB in LLVM2Lean
(**D-0044**). `hnf` excludes every pointer fragment in the window, so a `ptr` leaf is covered only
when its bytes are not fragments; an aggregate holding a stored pointer needs `PtrRun` per field. -/
theorem load_agree_leaves (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hll : LoadLeaves dt) (hpt : PsnTy t)
    (hst : t.storable = true) (hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉
      m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι dt v w)
      (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hsz := nodeOk_sizes dt t hlay.1 (layoutOk_node dt hlay.2)
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt = N.ofNat t.storeSize := by
    apply Num.N_toNat_inj; rw [Num.N_toNat_ofNat]; exact hsz.2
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
    obtain ⟨rfl, -, hlv, hll', hrel, -⟩ := h
    have hnf' := frag_not_mem_bytesOf m k (blockPtr b addr base) t.storeSize hnf
    have hall : Bytes.AllBits (m.bytesOf k (blockPtr b addr base) t.storeSize) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨v, pm, he, -⟩ := byte_val (hrel i (by omega) hi) (fun p j as h => hnf' p j as (h ▸ hx))
      exact ⟨v, pm, he⟩
    dsimp only [Except.bind]
    rw [Fixed.loadRefusal_of_allBits hall, loadBytes_nofrag_any m t _ hnf']
    obtain ⟨v, hv, hvr⟩ := dec_ok dt t hlay.1 hlay.2 hll hpt vbs _
      (BytesRel.of_get (by omega) hrel) hll' hnf'
    show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs dt)
      (.ok (decode t (m.bytesOf k (blockPtr b addr base) t.storeSize), m))
    rw [hv]
    exact .val _ _ ⟨rfl, rfl, hvr⟩

end Equiv.Ops
