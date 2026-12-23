import Equiv.Ops.MemInvInit

/-!
# A global's initialiser store under `MemRel` and `MemInv`

Vellvm's `initialize_globals` (TopLevel.lean:234-256) writes each global's initialiser with
`store dt a uv`; LLVM2Lean's `initModule` writes it with `Mem.initGlobal b t w`, which writes
`encodeInit t w k.size` over the whole block: the value with **zero** padding and zero past the
type's store size, or poison everywhere for an all-poison initialiser.

* `init_store_agree`: both writes succeed and `MemRel` holds after them. Padding that LLVM2Lean
  writes as zero and Vellvm as poison is `CellRel`'s slack for a global's padding table
  (`μ.pad`, D-0027); the zero tail lies past Vellvm's allocation (`hsz`, `MemRel.write_past`).
* `MemInv.init_store`: the same, carrying the side invariants (`MemInv.store`'s pattern).
-/
namespace Equiv.Ops
open LLVM2Lean.IR (Ty Val Byte encode encodeFields alignTo)

theorem getD_append' {α} (l1 l2 : List α) (i : Nat) (d : α) :
    (l1 ++ l2).getD i d = if i < l1.length then l1.getD i d else l2.getD (i - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_poisons (n i : Nat) : (Byte.poisons n).getD i Byte.poison = Byte.poison := by
  simp only [List.getD_eq_getElem?_getD, Byte.poisons, List.getElem?_replicate]
  split <;> rfl

theorem getD_flatten_const {k : Nat} (hk : 0 < k) : ∀ (l : List (List Byte)), (∀ x ∈ l, x.length = k) →
    ∀ i, l.flatten.getD i Byte.poison = (l.getD (i / k) []).getD (i % k) Byte.poison
  | [], _, i => by simp
  | x :: l, h, i => by
    rw [List.flatten_cons, getD_append', h x (by simp)]
    by_cases hi : i < k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), getD_flatten_const hk l (fun y hy => h y (by simp [hy])) (i - k)]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ hk, Nat.add_mod_right]
      simp

mutual
/-- **`encode` is poison at padding**: at every offset `Ty.isPad` marks, `store t v` writes poison
(the struct's alignment gaps and tail, an array element's tail). -/
theorem encode_isPad : ∀ (t : Ty) (v : Val) (i : Nat), t.isPad i = true →
    (encode t v).getD i Byte.poison = Byte.poison
  | .arr n t, v, i, hp => by
    cases v with
    | agg vs =>
      simp only [encode]
      split
      · rename_i hn
        have hlen : ∀ x ∈ vs.map (fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize)),
            x.length = t.allocSize := by
          intro x hx; simp only [List.mem_map] at hx
          obtain ⟨v, -, rfl⟩ := hx
          simp only [List.length_append, LLVM2Lean.IR.length_encode, LLVM2Lean.IR.length_poisons]
          have := LLVM2Lean.IR.Ty.storeSize_le_allocSize (t := t); omega
        by_cases hi : i < (vs.map (fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize))).flatten.length
        · rw [LLVM2Lean.IR.length_flatten_const hlen, List.length_map] at hi
          have hk : 0 < t.allocSize := Nat.pos_of_ne_zero fun h => by rw [h] at hi; simp at hi
          rw [getD_flatten_const hk _ hlen]
          have hj : i / t.allocSize < vs.length := by
            rw [Nat.div_lt_iff_lt_mul hk]; exact hi
          have e : (vs.map (fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize))).getD
              (i / t.allocSize) [] = encode t vs[i / t.allocSize] ++
                Byte.poisons (t.allocSize - t.storeSize) := by
            simp [List.getD_eq_getElem?_getD, hj]
          rw [e]
          rw [getD_append', LLVM2Lean.IR.length_encode]
          simp only [LLVM2Lean.IR.Ty.isPad, Bool.or_eq_true, decide_eq_true_eq] at hp
          split
          · rename_i hlt
            exact encode_isPad t _ _ (hp.resolve_left (by omega))
          · exact getD_poisons _ _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · exact getD_poisons _ _
    | _ => simp only [encode]; exact getD_poisons _ _
  | .struct packed fs, v, i, hp => by
    cases v with
    | agg vs =>
      simp only [encode]
      split
      · rw [getD_append']
        split
        · have := encodeFields_isPad packed fs vs 0 i (Nat.zero_le _) hp
          simpa using this
        · exact getD_poisons _ _
      · exact getD_poisons _ _
    | _ => simp only [encode]; exact getD_poisons _ _
  | .void, _, _, hp | .int _, _, _, hp | .byte _, _, _, hp | .fp _, _, _, hp | .ptr _, _, _, hp
  | .vec _ _, _, _, hp => by simp [LLVM2Lean.IR.Ty.isPad] at hp
/-- `encode_isPad` over struct fields from offset `off`. -/
theorem encodeFields_isPad (packed : Bool) : ∀ (fs : List Ty) (vs : List Val) (off i : Nat),
    off ≤ i → Ty.isPadFields packed fs off i = true →
    (encodeFields packed fs vs off).getD (i - off) Byte.poison = Byte.poison
  | [], _, _, _, _, _ => by simp [encodeFields]
  | t :: ts, vs, off, i, hle, hp => by
    simp only [encodeFields, List.append_assoc]
    have ho := LLVM2Lean.IR.le_alignTo off (t.fieldAlign packed)
    have hsa := LLVM2Lean.IR.Ty.storeSize_le_allocSize (t := t)
    simp only [LLVM2Lean.IR.Ty.isPadFields] at hp
    generalize alignTo off (t.fieldAlign packed) = o at ho hp ⊢
    rw [getD_append', LLVM2Lean.IR.length_poisons]
    split
    · exact getD_poisons _ _
    rw [getD_append', LLVM2Lean.IR.length_encode]
    split
    · rename_i h1 h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hp
      have e : i - off - (o - off) = i - o := by omega
      rw [e]; exact encode_isPad t _ _ hp
    rw [getD_append', LLVM2Lean.IR.length_poisons]
    split
    · exact getD_poisons _ _
    rename_i h1 h2 h3
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hp
    have e : i - off - (o - off) - t.storeSize - (t.allocSize - t.storeSize) = i - (o + t.allocSize) := by
      omega
    rw [e]; exact encodeFields_isPad packed ts _ _ _ (by omega) hp
end

open Equiv.Bridge
open LLVM2Lean.IR (Mem)

theorem writeBytes_append (m : Mem) (b : LLVM2Lean.IR.BlockId) (o : Nat) (l1 l2 : List Byte) :
    m.writeBytes b o (l1 ++ l2) = (m.writeBytes b o l1).writeBytes b (o + l1.length) l2 := by
  simp only [Mem.writeBytes]
  congr 1
  induction l1 generalizing m o with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, Mem.writeList, List.length_cons]
    have := ih { m with contents := m.contents.insert (b, o) x } (o + 1)
    simp only at this
    rw [this, show o + 1 + xs.length = o + (xs.length + 1) by omega]

/-- **A write past Vellvm's bytes of the allocation**: LLVM2Lean bytes of `b` from offset
`μ.size aid` on are related to nothing, so writing them keeps `MemRel` (a global's zero tail past
its type's store size, `encodeInit`). -/
theorem MemRel.write_past {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    (o : Nat) (ho : μ.size aid ≤ o) (lbs : List Byte) : MemRel μ s (m.writeBytes b o lbs) := by
  have hm : ∀ b', (m.writeBytes b o lbs).meta? b' = m.meta? b' := fun _ => rfl
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  refine ⟨h1, h2, fun a mb aid' hr => ?_, h4, h5, ⟨fs, g, h6a, ListRel_frames_congr hm h6b rfl, h6c⟩,
    h7.congr hm⟩
  rcases h3 a mb aid' hr with hv | ⟨aid0, b0, base0, k0, e1, e2, e3, e4, e5, e6, e7, e8⟩
  · exact .inl hv
  refine .inr ⟨aid0, b0, base0, k0, e1, e2, e3, e4, e5, fun hl => ?_, e7, e8⟩
  have := e6 hl
  split at this
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))]
    rw [LLVM2Lean.IR.Mem.byteAt_writeBytes, dif_neg]
    · exact this
    · rintro ⟨rfl, ha1, -⟩
      have : aid0 = aid := h1.2 _ _ _ _ _ e2 hι
      subst this
      omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by assumption))]; exact this

open Vellvm.Semantics.LLVMEvents (Store)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory MemoryModelPrimitivesV

/-- **A global's initialiser store** (`initialize_global`'s `store dt a uv` against
`Mem.initGlobal b t w`), at the start of the global's allocation. Vellvm writes the serialised
value (poison padding) over its `Store_size` bytes; LLVM2Lean writes `encodeInit` over the whole
block: the value with zero padding (D-0027, `CellRel`'s slack: `hpad` says the map's padding table
covers the type's padding) and zero past the store size, where Vellvm has no byte (`hsz`), or poison
everywhere for an all-poison initialiser. Both succeed, and the map is unchanged. -/
theorem init_store_agree (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t)
    (hst : t.storable = true)
    (v : Vellvm.Semantics.DynamicValues.dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (hadm : t.admits w = true)
    (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hkind : k.kind = .global ∨ k.kind = .const)
    (hsz : μ.size aid = t.storeSize) (hksz : t.storeSize ≤ k.size)
    (hpad : ∀ i < t.storeSize, t.isPad i = true → μ.pad b i = true) :
    ∃ s' m', runMemE (handle_memoryM (Store dt (vptr (base, some [aid])) v)) s = .raise_ret (s', ()) ∧
      m.initGlobal b t w = .ok m' ∧ MemRel μ s' m' := by
  obtain ⟨vbs, c, hser, -, hbr⟩ := ser_ok μ.ι hv t hlay.1 hlay.2 hbv hst []
  have e1 : runMemE (handle_memoryM (Store dt (vptr (base, some [aid])) v)) s =
      runMemE (write_bytes (base, some [aid]) vbs) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift,
      Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show runMemE _ s = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have hl := hbr.length
  rw [LLVM2Lean.IR.length_encode] at hl
  have hown := hmem.own_range hι hk hal 0 vbs.length (by omega)
  have hwr := runMemE_write_bytes s base aid vbs (by
    intro i hi
    have := hown i hi
    rw [Z.toInt_ofInt] at this; simpa using this)
  rw [e1, hwr]
  have hinit : m.initGlobal b t w = .ok (m.writeBytes b 0 (LLVM2Lean.IR.encodeInit t w k.size)) := by
    simp [Mem.initGlobal, hst, hk, hadm, hksz]
  refine ⟨_, _, rfl, hinit, ?_⟩
  have hsk : μ.size aid ≤ k.size := by omega
  -- the bytes of the value: `CellRel` byte by byte
  have hcell : ∀ (lbs : List Byte), lbs.length = t.storeSize →
      (∀ i (h : i < lbs.length), lbs[i] = (encode t w).getD i Byte.poison ∨
        (t.isPad i = true ∧ lbs[i] = .bits 0 0)) →
      MemRel μ (VState.setMem s (setRange (memV s) aid base.toInt vbs)) (m.writeBytes b 0 lbs) := by
    intro lbs hll hlb
    have := hmem.writeRange hι hk hal 0 vbs lbs (by omega) (by omega) (by omega) (fun i h => by
      have hi : i < t.storeSize := by omega
      rcases hlb i h with e | ⟨hp, e⟩
      · simp only [Nat.zero_add]; rw [e]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by rw [LLVM2Lean.IR.length_encode]; exact hi), Option.getD_some]
        exact .inl (hbr.get i (by omega) _)
      · simp only [Nat.zero_add]; rw [e]
        refine .inr ⟨hpad i hi hp, hkind, ?_, rfl⟩
        have hb := hbr.get i (by omega) (by rw [LLVM2Lean.IR.length_encode]; exact hi)
        have hpz := encode_isPad t w i hp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by rw [LLVM2Lean.IR.length_encode]; exact hi), Option.getD_some] at hpz
        rw [hpz] at hb; exact hb)
    simpa using this
  unfold LLVM2Lean.IR.encodeInit
  split
  · -- an all-poison initialiser: poison over the whole block
    rename_i hall
    have he : ∀ i (h : i < t.storeSize), (encode t w)[i]'(by rw [LLVM2Lean.IR.length_encode]; exact h) =
        Byte.poison := by
      intro i h
      have := List.all_eq_true.1 hall _ (List.getElem_mem (by rw [LLVM2Lean.IR.length_encode]; exact h))
      simpa using this
    rw [show Byte.poisons k.size = Byte.poisons t.storeSize ++ Byte.poisons (k.size - t.storeSize) by
      rw [Byte.poisons, Byte.poisons, Byte.poisons, List.replicate_append_replicate]; congr 1; omega, writeBytes_append]
    refine MemRel.write_past (hcell _ (by simp) fun i h => .inl ?_) hι _ (by simp; omega) _
    have hi : i < t.storeSize := by simpa using h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (by rw [LLVM2Lean.IR.length_encode]; exact hi), Option.getD_some, he i hi]; simp
  · rw [writeBytes_append]
    refine MemRel.write_past (hcell _ (by simp [LLVM2Lean.IR.length_encode]) fun i h => ?_) hι _
      (by simp [LLVM2Lean.IR.length_encode]; omega) _
    simp only [List.getElem_mapIdx]
    split
    · exact .inr ⟨by assumption, rfl⟩
    · refine .inl ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h), Option.getD_some]

/-- **A global's initialiser store keeps `MemInv`** (`init_store_agree` with the side invariants
carried, as in `MemInv.store`): Vellvm's store is a `write_bytes` through `aid`, which keeps
`VFrameBytes`, `VHeapBytes`, `GlobalsNotHeap` and the provenance counter; LLVM2Lean's
`initGlobal` keeps `Wf` and changes no block metadata, so `HeapNotDead` holds. -/
theorem MemInv.init_store (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t)
    (hst : t.storable = true)
    (v : Vellvm.Semantics.DynamicValues.dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (hadm : t.admits w = true)
    (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hkind : k.kind = .global ∨ k.kind = .const)
    (hsz : μ.size aid = t.storeSize) (hksz : t.storeSize ≤ k.size)
    (hpad : ∀ i < t.storeSize, t.isPad i = true → μ.pad b i = true) :
    ∃ s' m', runMemE (handle_memoryM (Store dt (vptr (base, some [aid])) v)) s = .raise_ret (s', ()) ∧
      m.initGlobal b t w = .ok m' ∧ MemInv μ s' m' := by
  obtain ⟨s', m', hr, hL, hrel⟩ := init_store_agree μ s m h.rel dt t hlay hbv hst v w hv hadm aid b
    base hι hk hal hkind hsz hksz hpad
  refine ⟨s', m', hr, hL, ?_⟩
  obtain ⟨bs, hw⟩ := runMemE_store_write s dt base aid v hr
  obtain ⟨hvf, hpr⟩ := write_bytes_inv h.rel base aid bs hw h.vframes
  have hm' : m' = m.writeBytes b 0 (LLVM2Lean.IR.encodeInit t w k.size) := by
    have : m.initGlobal b t w = .ok (m.writeBytes b 0 (LLVM2Lean.IR.encodeInit t w k.size)) := by
      simp [Mem.initGlobal, hst, hk, hadm, hksz]
    rw [this] at hL; cases hL; rfl
  exact ⟨hrel, h.prov.of_prov hpr, hvf, h.vheap.of_write_bytes h.rel base aid bs hw,
    h.wf.initGlobal hL, by rw [hm']; exact h.heapNotDead.writeBytes _ _ _,
    write_bytes_globs h.rel base aid bs hw h.globs, h.copyStack.initGlobal hL⟩

end Equiv.Ops
