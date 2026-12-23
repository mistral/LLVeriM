import Equiv.Whole.UBFreeOracleIndepBShares

/-!
# Oracle independence (B), M3 share H: the memory leaves

Proofs of the statements in
`UBFreeOracleIndepBShares`:

* `loadLeaf : LoadLeafStmt`: a masked `loadViaU` through a pointer that avoids `A` is blind
  (`loadViaU_ren`: the masked memories stay renamed and keep `MemJ A`, so the read block has no
  fragment byte), and a value decoded at a memory type of F4 holds no pointer (`vavoid_decode`).
* `storeLeaf : StoreLeafStmt`: `storeVia_ren`, and the bytes a store of a memory type of F4 writes
  are never fragments (`notFrag_encode`), so `MemJ A` holds after it (`MemJ.writeBytes`).
* `frameLeaf : FrameLeafStmt` and `bulkLeaf : BulkLeafStmt`.
-/
namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

theorem placed_of_blocks {m m1 : Mem} (hb : m1.blocks = m.blocks) (hk : m1.mark = m.mark)
    (hp : m.Placed) : m1.Placed where
  null k h := hp.null k (by simpa [Mem.meta?, hb] using h)
  base b k h := hp.base b k (by simpa [Mem.meta?, hb] using h)
  disjoint b b' k k' hne h h' :=
    hp.disjoint b b' k k' hne (by simpa [Mem.meta?, hb] using h) (by simpa [Mem.meta?, hb] using h')
  marked b k h hs := by
    rw [hk]; exact hp.marked b k (by simpa [Mem.meta?, hb] using h) (by rw [hb] at hs; exact hs)

theorem MemJ.writeBytes {A : List BlockId} {m : Mem} (hJ : MemJ A m) (b : BlockId) (o : Nat)
    {bs : List Byte} (hbs : ∀ x ∈ bs, NotFrag x) : MemJ A (m.writeBytes b o bs) where
  inv := ⟨placed_of_blocks (m := m) rfl rfl hJ.inv.placed, fun b k h => hJ.inv.alive b k h⟩
  noFrag b' hb' o' := by
    rw [Mem.byteAt_writeBytes]
    split
    · exact hbs _ (List.getElem_mem _)
    · exact hJ.noFrag b' hb' o'
  noFrame := hJ.noFrame
  noHeap := noHeap_of_blocks rfl hJ.noHeap

theorem notFrag_poison : NotFrag Byte.poison := trivial

theorem notFrag_poisons (n : Nat) : ∀ x ∈ Byte.poisons n, NotFrag x := by
  intro x hx; simp only [Byte.poisons, List.mem_replicate] at hx; rw [hx.2]; trivial

theorem notFrag_ofRaw : ∀ (k v pm : Nat), ∀ x ∈ Bytes.ofRaw k v pm, NotFrag x
  | 0, _, _ => by simp [Bytes.ofRaw]
  | k + 1, v, pm => by
    intro x hx
    simp only [Bytes.ofRaw, List.mem_cons] at hx
    rcases hx with rfl | hx
    · trivial
    · exact notFrag_ofRaw k _ _ x hx

/-! ## Masking -/

theorem foldl_inv {β : Type} (P : Mem → Prop) (g : Mem → β → Mem) (hg : ∀ m y, P m → P (g m y)) :
    ∀ (l : List β) (m : Mem), P m → P (l.foldl g m)
  | [], _, h => h
  | y :: ys, m, h => foldl_inv P g hg ys (g m y) (hg m y h)

theorem foldl_inv2 {β : Type} (P : Mem → Mem → Prop) (g : Mem → β → Mem)
    (hg : ∀ m m' y, P m m' → P (g m y) (g m' y)) :
    ∀ (l : List β) (m m' : Mem), P m m' → P (l.foldl g m) (l.foldl g m')
  | [], _, _, h => h
  | y :: ys, m, m', h => foldl_inv2 P g hg ys (g m y) (g m' y) (hg m m' y h)

theorem MemJ.maskUnread {A : List BlockId} {m : Mem} (hJ : MemJ A m) (p : PPtr) (ur : List Nat) :
    MemJ A (m.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact hJ
  · split
    · exact foldl_inv (MemJ A) _ (fun m y h => h.writeBytes _ _ (by simp [NotFrag, Byte.poison])) _ _ hJ
    · exact hJ

theorem AddrRen.maskUnread {m m' : Mem} (h : AddrRen m m') (p : PPtr) (ur : List Nat) :
    AddrRen (m.maskUnread p ur) (m'.maskUnread p ur) := by
  cases ur with
  | nil => exact h
  | cons y ys =>
    cases p with
    | val q =>
      exact foldl_inv2 AddrRen (fun mm y => mm.writeBytes q.blk y [Byte.poison])
        (fun m m' y h => h.writeBytes q.blk y _) _ _ _ h
    | noprov => exact h
    | poison => exact h

/-! ## Values of memory types hold no pointer -/

theorem unpackLanes_int (w : Nat) : ∀ (n d k : Nat), ∀ v ∈ unpackLanes w n d k, ∃ x, v = .int w x
  | 0, _, _ => by simp [unpackLanes]
  | n + 1, d, k => by
    intro v hv
    simp only [unpackLanes, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨_, rfl⟩
    · exact unpackLanes_int w n _ _ v hv

mutual
theorem vavoid_decode (A : List BlockId) : ∀ (t : Ty), Equiv.Corr.memTyL t = true →
    ∀ bs, VAvoid A (IR.decode t bs)
  | .int w, _, bs => by simp only [IR.decode]; exact .int _ _
  | .vec n (.int w), _, bs => by
    simp only [IR.decode]
    split
    · refine .vec _ fun v hv => ?_
      simp only [List.mem_map] at hv
      obtain ⟨c, -, rfl⟩ := hv
      exact .int _ _
    · split
      · refine .vec _ fun v hv => ?_
        obtain ⟨x, rfl⟩ := unpackLanes_int w _ _ _ v hv
        exact .int _ _
      · refine .vec _ fun v hv => ?_
        simp only [List.mem_replicate] at hv
        rw [hv.2]; exact .int _ _
  | .arr n e, ht, bs => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at ht
    simp only [IR.decode]
    refine .agg _ fun v hv => ?_
    simp only [List.mem_map] at hv
    obtain ⟨c, -, rfl⟩ := hv
    exact vavoid_decode A e ht.2 _
  | .struct false ts, ht, bs => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at ht
    simp only [IR.decode]
    exact .agg _ (vavoid_decodeFields A ts ht.2 bs 0)
theorem vavoid_decodeFields (A : List BlockId) : ∀ (ts : List Ty), Equiv.Corr.memTyLL ts = true →
    ∀ bs off, ∀ v ∈ IR.decodeFields false ts bs off, VAvoid A v
  | [], _, _, _ => by simp [IR.decodeFields]
  | t :: ts, ht, bs, off => by
    simp only [Equiv.Corr.memTyLL, Bool.and_eq_true] at ht
    intro v hv
    simp only [IR.decodeFields, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact vavoid_decode A t ht.1 _
    · exact vavoid_decodeFields A ts ht.2 _ _ v hv
end


/-! ## Load -/

theorem loadU_ok_decode {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadU t p a = .ok v) : ∃ bs, v = IR.decode t bs := by
  simp only [Mem.loadU, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try (first | cases h | skip))
  all_goals first
    | exact ⟨_, (Except.ok.inj h).symm⟩
    | exact ⟨_, rfl⟩
    | (simp only [throw, throwThe, MonadExceptOf.throw] at *; done)
    | skip

theorem loadViaU_ok_decode {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadViaU sp t p a = .ok v) : ∃ bs, v = IR.decode t bs := by
  unfold Mem.loadViaU at h
  split at h
  · exact loadU_ok_decode h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    exact loadU_ok_decode h

theorem loadLeaf : LoadLeafStmt := by
  intro A sp t p a ur ht hp
  refine ⟨?_, ?_⟩
  · intro m m' hr hJ hJ'
    have hr1 := hr.maskUnread p ur
    have hJ1 := hJ.maskUnread p ur
    show ResRelU Eq ((m.maskUnread p ur).loadViaU sp t p a) ((m'.maskUnread p ur).loadViaU sp t p a)
    rw [loadViaU_ren hr1 hJ1.inv.alive sp t p a fun q hq o => hJ1.noFrag q.blk (hp.1 q hq) o]
    exact ResRelU.refl _
  · intro mm v hv
    obtain ⟨bs, rfl⟩ := loadViaU_ok_decode hv
    exact vavoid_decode A t ht bs


/-! ## Store -/

theorem notFrag_pval_encode {w : Nat} (x : PVal w) : ∀ b ∈ x.encode, NotFrag b := by
  cases x with
  | val b => exact notFrag_ofRaw _ _ _
  | poison => exact notFrag_poisons _

theorem notFrag_append {l1 l2 : List Byte} (h1 : ∀ b ∈ l1, NotFrag b) (h2 : ∀ b ∈ l2, NotFrag b) :
    ∀ b ∈ l1 ++ l2, NotFrag b := by
  intro b hb; rcases List.mem_append.mp hb with hb | hb
  · exact h1 b hb
  · exact h2 b hb

mutual
theorem notFrag_encode : ∀ (t : Ty), Equiv.Corr.memTyL t = true →
    ∀ v, ∀ b ∈ IR.encode t v, NotFrag b
  | .int w, _, v => by
    cases v <;> simp only [IR.encode] <;> (try split) <;>
      first | exact notFrag_pval_encode _ | exact notFrag_poisons _
  | .vec n (.int w), _, v => by
    cases v with
    | vec vs =>
      simp only [IR.encode]
      split
      · split
        · intro b hb
          simp only [List.mem_flatten, List.mem_map] at hb
          obtain ⟨l, ⟨x, -, rfl⟩, hb⟩ := hb
          cases x <;> simp only [IR.encode] at hb <;> (try split at hb) <;>
            first | exact notFrag_pval_encode _ b hb | exact notFrag_poisons _ b hb
        · exact notFrag_ofRaw _ _ _
      · exact notFrag_poisons _
    | _ => simp only [IR.encode]; exact notFrag_poisons _
  | .arr n e, ht, v => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at ht
    cases v with
    | agg vs =>
      simp only [IR.encode]
      split
      · intro b hb
        simp only [List.mem_flatten, List.mem_map] at hb
        obtain ⟨l, ⟨x, -, rfl⟩, hb⟩ := hb
        exact notFrag_append (notFrag_encode e ht.2 x) (notFrag_poisons _) b hb
      · exact notFrag_poisons _
    | _ => simp only [IR.encode]; exact notFrag_poisons _
  | .struct false ts, ht, v => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at ht
    cases v with
    | agg vs =>
      simp only [IR.encode]
      split
      · exact notFrag_append (notFrag_encodeFields ts ht.2 vs 0) (notFrag_poisons _)
      · exact notFrag_poisons _
    | _ => simp only [IR.encode]; exact notFrag_poisons _
theorem notFrag_encodeFields : ∀ (ts : List Ty), Equiv.Corr.memTyLL ts = true →
    ∀ vs off, ∀ b ∈ IR.encodeFields false ts vs off, NotFrag b
  | [], _, _, _ => by simp [IR.encodeFields]
  | t :: ts, ht, vs, off => by
    simp only [Equiv.Corr.memTyLL, Bool.and_eq_true] at ht
    simp only [IR.encodeFields]
    exact notFrag_append (notFrag_append (notFrag_append (notFrag_poisons _)
      (notFrag_encode t ht.1 _)) (notFrag_poisons _)) (notFrag_encodeFields ts ht.2 _ _)
end

theorem store_ok_write {m m1 : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.store t p v a = .ok m1) : ∃ b o, m1 = m.writeBytes b o (IR.encode t v) := by
  simp only [Mem.store, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try (first | cases h | skip))
  all_goals first
    | exact ⟨_, _, (Except.ok.inj h).symm⟩
    | exact ⟨_, _, rfl⟩
    | skip

theorem storeVia_ok_write {m m1 : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.storeVia sp t p v a = .ok m1) : ∃ b o, m1 = m.writeBytes b o (IR.encode t v) := by
  unfold Mem.storeVia at h
  split at h
  · exact store_ok_write h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    exact store_ok_write h

theorem storeLeaf : StoreLeafStmt := by
  intro A sp t p v a ht _hp m m' hr hJ hJ'
  have hJw : ∀ {mm m1 : Mem}, MemJ A mm → mm.storeVia sp t p v a = .ok m1 → MemJ A m1 := by
    intro mm m1 hJm h
    obtain ⟨b, o, rfl⟩ := storeVia_ok_write h
    exact hJm.writeBytes b o (notFrag_encode t ht v)
  rcases storeVia_ren hr hJ.inv.alive sp t p v a with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, hr1⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp [h1, Except.map], by simp [h2, Except.map], OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp [h1, Except.map], by simp [h2, Except.map], hr1,
      hJw hJ h1, hJw hJ' h2⟩))


/-! ## Frames -/

theorem AddrRen.used {m m' : Mem} (h : AddrRen m m') : m.used = m'.used := by
  simpa [Mem.blind] using congrArg (fun m : Mem => m.used) (show Mem.blind m = Mem.blind m' from h)

theorem AddrRen.peak {m m' : Mem} (h : AddrRen m m') : m.peak = m'.peak := by
  simpa [Mem.blind] using congrArg (fun m : Mem => m.peak) (show Mem.blind m = Mem.blind m' from h)

/-- Renaming survives a change of the frames and the stack counters. -/
theorem AddrRen.stack {m m' : Mem} (h : AddrRen m m') (fs : List Frame) (u pk : Nat) :
    AddrRen { m with frames := fs, used := u, peak := pk }
      { m' with frames := fs, used := u, peak := pk } := by
  have := congrArg (fun z : Mem => { z with frames := fs, used := u, peak := pk })
    (show Mem.blind m = Mem.blind m' from h)
  exact this

theorem MemJ.stack {A : List BlockId} {m : Mem} (hJ : MemJ A m) (fs : List Frame) (u pk : Nat)
    (hfs : ∀ fr ∈ fs, fr.blks = []) : MemJ A { m with frames := fs, used := u, peak := pk } where
  inv := ⟨placed_of_blocks (m := m) rfl rfl hJ.inv.placed, fun b k h => hJ.inv.alive b k h⟩
  noFrag b hb o := hJ.noFrag b hb o
  noFrame := hfs
  noHeap := noHeap_of_blocks rfl hJ.noHeap

theorem pushFrameB_eq (cfg : SemCfg) (m : Mem) (f : Nat) :
    m.pushFrameB cfg f =
      if cfg.budget.all (fun b => m.used + cfg.cost.push f ≤ b) then
        .ok { m with
          frames := Frame.mk [] m.used [] :: m.frames
          used := m.used + cfg.cost.push f
          peak := max m.peak (m.used + cfg.cost.push f) }
      else .error .stackOverflow := rfl

theorem popFrame_nil {m : Mem} (hf : m.frames = []) :
    m.popFrame = .error (.illFormed "return with no frame") := by
  unfold Mem.popFrame; rw [hf]

theorem popFrame_cons {m : Mem} {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (h0 : fr.blks = []) : m.popFrame = .ok { m with frames := frs, used := fr.usedAt } := by
  unfold Mem.popFrame; rw [hf]; simp only [h0]; rfl

theorem frameLeaf : FrameLeafStmt := by
  intro A cfg f
  refine ⟨?_, ?_⟩
  · intro m m' hr hJ hJ'
    simp only [pushFrameB_eq, ← hr.used, ← hr.peak, ← hr.frames]
    split
    · refine .inr (.inr (.inr ⟨(), _, _, rfl, rfl, hr.stack _ _ _, ?_, ?_⟩))
      · refine hJ.stack _ _ _ fun fr hfr => ?_
        rcases List.mem_cons.mp hfr with rfl | hfr
        · rfl
        · exact hJ.noFrame fr hfr
      · refine hJ'.stack _ _ _ fun fr hfr => ?_
        rcases List.mem_cons.mp hfr with rfl | hfr
        · rfl
        · exact hJ'.noFrame fr (by rw [← hr.frames]; exact hfr)
    · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, OutRel.refl _⟩))
  · intro m m' hr hJ hJ'
    simp only []
    cases hf : m.frames with
    | nil =>
      have hf' : m'.frames = [] := by rw [← hr.frames, hf]
      rw [popFrame_nil hf, popFrame_nil hf']
      exact .inr (.inr (.inl ⟨_, _, rfl, rfl, OutRel.refl _⟩))
    | cons fr frs =>
      have hf' : m'.frames = fr :: frs := by rw [← hr.frames, hf]
      have h0 : fr.blks = [] := hJ.noFrame fr (by rw [hf]; exact List.mem_cons_self)
      rw [popFrame_cons hf h0, popFrame_cons hf' h0]
      refine .inr (.inr (.inr ⟨(), _, _, rfl, rfl, ?_, ?_, ?_⟩))
      · have := hr.stack frs fr.usedAt m.peak
        rw [hr.peak] at this ⊢
        exact this
      · exact hJ.stack frs fr.usedAt m.peak fun g hg =>
          hJ.noFrame g (by rw [hf]; exact List.mem_cons_of_mem _ hg)
      · exact hJ'.stack frs fr.usedAt m'.peak fun g hg =>
          hJ'.noFrame g (by rw [hf']; exact List.mem_cons_of_mem _ hg)

/-! ## Bulk operations -/

/-- Two runs of a memory write at renamed memories: the same outcome, or renamed results that keep
`MemJ A`. -/
def SameW (A : List BlockId) (r r' : Except Outcome Mem) : Prop :=
  (∃ e, r = .error e ∧ r' = .error e) ∨
    ∃ m1 m1', r = .ok m1 ∧ r' = .ok m1' ∧ AddrRen m1 m1' ∧ MemJ A m1 ∧ MemJ A m1'

theorem writeBlind_of_sameW {A : List BlockId} {g : Mem → Except Outcome Mem}
    (h : ∀ m m', AddrRen m m' → MemJ A m → MemJ A m' → SameW A (g m) (g m')) :
    WriteBlind (MemJ A) (fun mm => (g mm).map fun m1 => ((), m1)) := by
  intro m m' hr hJ hJ'
  rcases h m m' hr hJ hJ' with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, hr1, hJ1, hJ1'⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp [h1, Except.map], by simp [h2, Except.map], OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp [h1, Except.map], by simp [h2, Except.map], hr1,
      hJ1, hJ1'⟩))

theorem SameW.err {A : List BlockId} (e : Outcome) : SameW A (.error e) (.error e) :=
  .inl ⟨e, rfl, rfl⟩

theorem SameW.write {A : List BlockId} {m m' : Mem} (hr : AddrRen m m') (hJ : MemJ A m)
    (hJ' : MemJ A m') (b : BlockId) (o : Nat) {bs : List Byte} (hbs : ∀ x ∈ bs, NotFrag x) :
    SameW A (.ok (m.writeBytes b o bs)) (.ok (m'.writeBytes b o bs)) :=
  .inr ⟨_, _, rfl, rfl, hr.writeBytes b o bs, hJ.writeBytes b o hbs, hJ'.writeBytes b o hbs⟩

/-- `check` under renaming, through a bind: an error is the same on both sides, a success gives
the same record up to its address. -/
theorem check_bind_ren {β : Type} {m m' : Mem} (hr : AddrRen m m') (ha : AllAlive m) (q : Ptr)
    (n a : Nat) (acc : Mem.Access) (P : Except Outcome β → Except Outcome β → Prop)
    (herr : ∀ e, P (.error e) (.error e)) (f f' : BlockMeta → Except Outcome β)
    (hok : ∀ k ad, m.check q n a acc = .ok k → m'.check q n a acc = .ok { k with addr := ad } →
      P (f k) (f' { k with addr := ad })) :
    P (m.check q n a acc >>= f) (m'.check q n a acc >>= f') := by
  obtain ⟨ad, hc⟩ := check_ren hr ha q n a acc
  rw [hc]
  cases hk : m.check q n a acc with
  | error e => exact herr e
  | ok k => exact hok k ad hk (by rw [hc, hk]; rfl)

theorem bytesOf_ren {m m' : Mem} (hr : AddrRen m m') (k : BlockMeta) (ad : BitVec 64) (q : Ptr)
    (n : Nat) : m'.bytesOf { k with addr := ad } q n = m.bytesOf k q n := by
  simp only [Mem.bytesOf, hr.readBytes]

theorem notFrag_bytesOf {A : List BlockId} {m : Mem} (hJ : MemJ A m) (k : BlockMeta) (q : Ptr)
    (n : Nat) (hq : q.blk ∉ A) : ∀ x ∈ m.bytesOf k q n, NotFrag x := by
  intro x hx
  simp only [Mem.bytesOf] at hx
  split at hx
  · exact notFrag_poisons n x hx
  · simp only [Mem.readBytes, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hJ.noFrag _ hq _

/-! ## Load with the address-capture bar (v0.3.1)

`Inst.load` runs `loadViaUB bar` (the bar `StG.addrBarSet` when the type reads address bits, else
`[]`). Under `MemJ A`, a load through a pointer that avoids `A` reads no pointer fragment, so the bar
refuses nothing and the load is `loadViaU` (`loadViaUB_eq_of_memJ`): `LoadLeafStmt` covers it. -/

theorem leafAddrBarred_notFrag (bar : List (Nat × Nat)) (lt : Ty) {lb : List Byte}
    (h : ∀ b ∈ lb, NotFrag b) : Fixed.leafAddrBarred bar lt lb = false := by
  have hb : ∀ b ∈ lb, (match b with
      | .frag p _ _ => p.barredBy bar
      | .bits .. | .unspec => false) = false := by
    intro b hb; have := h b hb; cases b <;> simp_all [NotFrag]
  unfold Fixed.leafAddrBarred
  split
  all_goals simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_false, Bool.not_eq_true]
  all_goals first | rfl | exact hb | exact Or.inr hb

theorem loadAddrBarred_notFrag (bar : List (Nat × Nat)) (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, NotFrag b) : Fixed.loadAddrBarred bar t bs = false := by
  unfold Fixed.loadAddrBarred
  simp only [Bool.and_eq_false_iff, List.any_eq_false]
  right
  intro x _
  rw [leafAddrBarred_notFrag bar _ fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))]
  simp

theorem loadUB_eq_of_memJ {A : List BlockId} {m : Mem} (hJ : MemJ A m) {p : PPtr} (hp : PAvoid A p)
    (bar : List (Nat × Nat)) (t : Ty) (a : Nat) : m.loadUB bar t p a = m.loadU t p a := by
  apply Mem.loadUB_of_unbarred
  intro q k hd _
  cases p with
  | val q' =>
    simp only [Mem.deref, Except.ok.injEq] at hd
    subst hd
    exact loadAddrBarred_notFrag bar t (notFrag_bytesOf hJ k q' _ (hp.1 q' rfl))
  | noprov => simp [Mem.deref] at hd
  | poison => simp [Mem.deref] at hd

theorem loadViaUB_eq_of_memJ {A : List BlockId} {m : Mem} (hJ : MemJ A m) {p : PPtr}
    (hp : PAvoid A p) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (a : Nat) :
    m.loadViaUB bar sp t p a = m.loadViaU sp t p a := by
  unfold Mem.loadViaUB Mem.loadViaU
  split <;> simp only [loadUB_eq_of_memJ hJ hp]

theorem loadUB_ok_decode {m : Mem} {bar : List (Nat × Nat)} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadUB bar t p a = .ok v) : ∃ bs, v = IR.decode t bs := by
  simp only [Mem.loadUB, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try (first | cases h | skip))
  all_goals first
    | exact ⟨_, (Except.ok.inj h).symm⟩
    | exact ⟨_, rfl⟩
    | (simp only [throw, throwThe, MonadExceptOf.throw] at *; done)
    | skip

theorem loadViaUB_ok_decode {m : Mem} {bar : List (Nat × Nat)} {sp : AccSpace} {t : Ty}
    {p : PPtr} {a : Nat} {v : Val} (h : m.loadViaUB bar sp t p a = .ok v) :
    ∃ bs, v = IR.decode t bs := by
  unfold Mem.loadViaUB at h
  split at h
  · exact loadUB_ok_decode h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    exact loadUB_ok_decode h

theorem loadU_of_loadUB_ok {m : Mem} {bar : List (Nat × Nat)} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadUB bar t p a = .ok v) : m.loadU t p a = .ok v := by
  by_cases hb : ∀ q k, Mem.deref p t.storeSize a = .ok q → m.check q t.storeSize a .read = .ok k →
      Fixed.loadAddrBarred bar t (m.bytesOf k q t.storeSize) = false
  · rw [← Mem.loadUB_of_unbarred hb]; exact h
  · exfalso
    simp only [Classical.not_forall, Bool.not_eq_false] at hb
    obtain ⟨q, k, hd, hc, hbar⟩ := hb
    simp only [Mem.loadUB, hd, hc, bind, Except.bind, hbar, ↓reduceIte, throw, throwThe,
      MonadExceptOf.throw] at h
    repeat' (split at h <;> try (first | cases h | skip))
    all_goals simp_all

theorem loadViaU_of_loadViaUB_ok {m : Mem} {bar : List (Nat × Nat)} {sp : AccSpace} {t : Ty}
    {p : PPtr} {a : Nat} {v : Val} (h : m.loadViaUB bar sp t p a = .ok v) :
    m.loadViaU sp t p a = .ok v := by
  unfold Mem.loadViaUB at h; unfold Mem.loadViaU
  split
  · exact loadU_of_loadUB_ok h
  · simp only [bind, Except.bind] at h ⊢
    split at h
    · cases h
    · rename_i hs; first | exact loadU_of_loadUB_ok h | (rw [hs]; exact loadU_of_loadUB_ok h)

theorem bulkRefusal_map {α β : Type} (e : Outcome) (r : Except Outcome α) (f : α → α) :
    (Mem.bulkRefusal e (r.map f) : Except Outcome β) = Mem.bulkRefusal e r := by
  cases r <;> cases e <;> rfl

theorem memset_sameW {A : List BlockId} {m m' : Mem} (hr : AddrRen m m') (hJ : MemJ A m)
    (hJ' : MemJ A m') (d : PPtr) (x : PVal 8) (n : Nat) :
    SameW A (m.memset d x n) (m'.memset d x n) := by
  unfold Mem.memset
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, pure, Except.pure]
    exact .inr ⟨m, m', rfl, rfl, hr, hJ, hJ'⟩
  simp only [hn, ↓reduceIte, bind, Except.bind]
  cases Mem.deref d n 1 with
  | error e => exact SameW.err e
  | ok q =>
    dsimp only
    obtain ⟨ad, hc⟩ := check_ren hr hJ.inv.alive q n 1 .write
    rw [hc]
    cases m.check q n 1 .write with
    | error e => exact SameW.err e
    | ok k =>
      refine SameW.write hr hJ hJ' _ _ fun y hy => ?_
      rw [List.mem_replicate] at hy; rw [hy.2]; cases x <;> trivial


theorem bulkRefusal_check_ren {β : Type} {m m' : Mem} (hr : AddrRen m m') (ha : AllAlive m)
    (e : Outcome) (q : Ptr) (n a : Nat) (acc : Mem.Access) :
    (Mem.bulkRefusal e (m'.check q n a acc) : Except Outcome β) =
      Mem.bulkRefusal e (m.check q n a acc) := by
  obtain ⟨ad, hc⟩ := check_ren hr ha q n a acc
  rw [hc, bulkRefusal_map]

theorem SameW.bulk {α : Type} {A : List BlockId} (e : Outcome) (r : Except Outcome α) :
    SameW A (Mem.bulkRefusal e r) (Mem.bulkRefusal e r) := by
  unfold Mem.bulkRefusal; split <;> exact SameW.err _

theorem memmove_sameW {A : List BlockId} {m m' : Mem} (hr : AddrRen m m') (hJ : MemJ A m)
    (hJ' : MemJ A m') (d s : PPtr) (n : Nat) (hs : PAvoid A s) :
    SameW A (m.memmove d s n) (m'.memmove d s n) := by
  unfold Mem.memmove
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact .inr ⟨m, m', rfl, rfl, hr, hJ, hJ'⟩
  simp only [hn, ↓reduceIte]
  have ha := hJ.inv.alive
  cases hdq : Mem.deref d n 1 with
  | error e₁ =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ => exact SameW.err _
    | ok sq => dsimp only; rw [bulkRefusal_check_ren hr ha]; exact SameW.bulk _ _
  | ok dq =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ => dsimp only; rw [bulkRefusal_check_ren hr ha]; exact SameW.bulk _ _
    | ok sq =>
      have hsA : sq.blk ∉ A := by
        cases s with
        | val q => simp only [Mem.deref, Except.ok.injEq] at hsq; subst hsq; exact hs.1 _ rfl
        | noprov => simp [Mem.deref] at hsq
        | poison => simp [Mem.deref] at hsq
      dsimp only
      simp only [bind, Except.bind]
      obtain ⟨ad, hc⟩ := check_ren hr ha dq n 1 .write
      rw [hc]
      cases m.check dq n 1 .write with
      | error e => exact SameW.err e
      | ok kd =>
        dsimp only [Except.map]
        obtain ⟨as, hc'⟩ := check_ren hr ha sq n 1 .read
        rw [hc']
        cases m.check sq n 1 .read with
        | error e => exact SameW.err e
        | ok ks =>
          dsimp only [Except.map, pure, Except.pure]
          rw [bytesOf_ren hr]
          exact SameW.write hr hJ hJ' _ _ (notFrag_bytesOf hJ ks sq n hsA)

/-- Under the invariant no block is reused (non-null blocks are alive, the null block is empty), so
`copySrc` is the read check. -/
theorem copySrc_eq {m : Mem} (hm : MemInv m) (kd : BlockMeta) (d s : Ptr) (len : Nat) :
    m.copySrc kd d s len = m.check s len 1 .read := by
  unfold Mem.copySrc
  cases hc : m.check s len 1 .read with
  | ok ks => rfl
  | error e =>
    dsimp only
    cases hk : m.meta? s.blk with
    | none => rfl
    | some ks =>
      dsimp only
      have hr : m.reused ks = false := by
        by_cases h0 : s.blk = 0
        · rw [h0] at hk
          have hz := (hm.placed.null ks hk).2
          unfold Mem.reused
          simp [Layout.Disjoint, hz]
        · exact Mem.reused_of_live_ne (by rw [hm.alive _ _ hk h0]; decide)
      simp [hr]

/-- After `memcpy`'s same-block test fails, the address-overlap test is false at every placed
memory: one block cancels its base, two alive blocks are disjoint (`MemInv.no_overlap`). -/
theorem addrOverlap_false {m : Mem} (hm : MemInv m) {d s : Ptr} {len : Nat} {kd ks : BlockMeta}
    (hd : m.check d len 1 .write = .ok kd) (hs : m.check s len 1 .read = .ok ks)
    (hn : ¬(d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
      s.off.toNat < d.off.toNat + len)) :
    ¬ Mem.addrOverlap ks kd d s len := by
  obtain ⟨hd0, hdk, -, -, -, hdb, -⟩ := Mem.check_eq_ok_iff.mp hd
  obtain ⟨hs0, hsk, -, -, -, hsb, -⟩ := Mem.check_eq_ok_iff.mp hs
  by_cases hb : d.blk = s.blk
  · rw [hb, hsk, Option.some.injEq] at hdk
    subst hdk
    intro ho
    apply hn
    simp only [Mem.addrOverlap] at ho
    refine ⟨hb, fun he => ?_, by omega, by omega⟩
    rw [he] at ho; omega
  · exact hm.no_overlap (Ne.symm hb) hs0 hd0 hsk hdk d s len hsb hdb

theorem memcpy_sameW {A : List BlockId} {m m' : Mem} (hr : AddrRen m m') (hJ : MemJ A m)
    (hJ' : MemJ A m') (d s : PPtr) (n : Nat) (hs : PAvoid A s) :
    SameW A (m.memcpy d s n) (m'.memcpy d s n) := by
  unfold Mem.memcpy
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact .inr ⟨m, m', rfl, rfl, hr, hJ, hJ'⟩
  simp only [hn, ↓reduceIte]
  have ha := hJ.inv.alive
  cases hdq : Mem.deref d n 1 with
  | error e₁ =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ => exact SameW.err _
    | ok sq => dsimp only; rw [bulkRefusal_check_ren hr ha]; exact SameW.bulk _ _
  | ok dq =>
    cases hsq : Mem.deref s n 1 with
    | error e₂ => dsimp only; rw [bulkRefusal_check_ren hr ha]; exact SameW.bulk _ _
    | ok sq =>
      have hsA : sq.blk ∉ A := by
        cases s with
        | val q => simp only [Mem.deref, Except.ok.injEq] at hsq; subst hsq; exact hs.1 _ rfl
        | noprov => simp [Mem.deref] at hsq
        | poison => simp [Mem.deref] at hsq
      dsimp only
      simp only [copySrc_eq hJ.inv, copySrc_eq hJ'.inv, bind, Except.bind]
      obtain ⟨ad, hc⟩ := check_ren hr ha dq n 1 .write
      obtain ⟨as, hc'⟩ := check_ren hr ha sq n 1 .read
      cases hkd : m.check dq n 1 .write with
      | error e => rw [hc, hkd]; exact SameW.err e
      | ok kd =>
        rw [hkd] at hc
        simp only [Except.map] at hc
        rw [hc]
        dsimp only
        cases hks : m.check sq n 1 .read with
        | error e => rw [hc', hks]; exact SameW.err e
        | ok ks =>
          rw [hks] at hc'
          simp only [Except.map] at hc'
          rw [hc']
          dsimp only
          by_cases h1 : dq.blk = sq.blk ∧ dq.off ≠ sq.off ∧ dq.off.toNat < sq.off.toNat + n ∧
              sq.off.toNat < dq.off.toNat + n
          · simp only [h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            exact SameW.err _
          · have h2 := addrOverlap_false hJ.inv hkd hks h1
            have h2' := addrOverlap_false hJ'.inv hc hc' h1
            simp only [h1, h2, h2', ↓reduceIte, pure, Except.pure]
            rw [bytesOf_ren hr]
            exact SameW.write hr hJ hJ' _ _ (notFrag_bytesOf hJ ks sq n hsA)

theorem bulkLeaf : BulkLeafStmt := by
  intro A d s n x _hd hs
  refine ⟨?_, ?_, ?_⟩
  · exact writeBlind_of_sameW fun m m' hr hJ hJ' => memcpy_sameW hr hJ hJ' d s n hs
  · exact writeBlind_of_sameW fun m m' hr hJ hJ' => memmove_sameW hr hJ hJ' d s n hs
  · exact writeBlind_of_sameW fun m m' hr hJ hJ' => memset_sameW hr hJ hJ' d x n

end Equiv.Whole.UBFreeOracleIndepB
