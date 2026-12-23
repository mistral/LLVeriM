import LLVM2Lean.IR.Own.ListSeg
import LLVM2Lean.IR.Own.Store
import LLVM2Lean.IR.Own.Initializes
import LLVM2Lean.IR.Spec.Modifies

/-!
# Owned structs: fields read as values, stores into fields

A C struct, or any range of one block a function reads and writes field by field, is owned as its
cells whatever they hold (`ownOut q n f`, `IR/Own/Bytes.lean`): the value function `f` gives each
cell's byte, poison, or nothing. An owned array of bytes (`ownArr q π bs`) does not fit: the bytes
of a struct's padding may be absent, and the free slots of a buffer may hold poison or nothing.

- **A field read as a value**: a load of `t` at `q + d` over a snapshot `g₀` of the global part
  whose blocks the state keeps answers `loadAns g₀ t (q.add d) f .alive` (`ltripleL_load_ownOut`;
  the walk's forms `ltripleL_loadInt_ownOut`, and `ltripleL_loadPtr_ownOut_base` for a pointer at
  the cells' own pointer, decoded with its roots, `ptrAns`), a term a field's fact rewrites;
  `loadAns_congr` moves the answer between global parts with the same blocks.
- **A store into a field** updates the values to `storeCells r t v f` (`IR/Own/Initializes.lean`):
  one proof for a store anywhere inside the cells (`ltripleL_storeCells_ownOutAt`), the walk's
  forms at `q + d` and at `q` its instances (`ltripleL_storeCells_ownOut(_base)`). The stored field
  reads as the stored value (`loadAns_storeCells_same`), every field outside the store as before
  (`loadAns_storeCells_disj`, `ptrAns_storeCells_disj`).
- **Fields a call does not write keep their values** (`KeepsOut`, `KeepsOut.store`), so the call's
  write set narrows to the fields it stores (`Mem.WritesOnly.narrow_out`).
- **To and from the memory**: a successful load of an alive block reads the cells the memory holds
  (`loadAns_of_load`); owned cells answer a load as their values (`load_of_cells`,
  `IR/Own/Bytes.lean`), pass the memory's check (`check_of_cells`) and are its contents
  (`contents_of_cells`); a write check passes only in an alive block (`alive_of_check_write`).
- **Parts and their shapes**: the cells and blocks an owned part may hold (`OwnsIn`, what
  `triple_of_ltripleL_writerP` asks of a writer's part), owned cells of several blocks split by
  block (`ownCells_split`, `ownOut_of_ownCells`), two owners of different blocks apart
  (`blockPt_sep_parts`), the right part of an owned separating conjunction (`own_sep_right`; the
  left one is `own_weaken`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **`f'` keeps `f` on the cells `[q, q + n)` outside `[q + a, q + a + k)`**: the fields a call
does not write hold what they held. -/
def KeepsOut (q : Ptr) (n a k : Nat) (f f' : BlockId × Nat → Option Byte) : Prop :=
  ∀ i < n, (i < a ∨ a + k ≤ i) → f' (q.blk, q.off.toNat + i) = f (q.blk, q.off.toNat + i)

end

section
variable {w : Who}

/-- **A load's answer depends on the global part through its blocks only.** -/
theorem loadAns_congr {g g' : Glob} (hb : g'.blocks = g.blocks) (t : Ty) (r : Ptr)
    (f : BlockId × Nat → Option Byte) (lv : Live) : loadAns g' t r f lv = loadAns g t r f lv := by
  have e : g'.toMem.loadBytes = g.toMem.loadBytes := by
    funext t cs
    simp only [Glob.toMem, hb]
    cases t <;> rfl
  unfold loadAns; rw [e]

/-- **Two owned values agreeing on the bytes a load reads give the same answer.** -/
theorem loadAns_congr_cells {g : Glob} {t : Ty} {r : Ptr} {f f' : BlockId × Nat → Option Byte}
    {lv : Live} (h : ∀ i < t.storeSize, f' (r.blk, r.off.toNat + i) = f (r.blk, r.off.toNat + i)) :
    loadAns g t r f' lv = loadAns g t r f lv := by
  unfold loadAns readOwned
  split
  · rfl
  · congr 2
    apply List.map_congr_left
    intro i hi
    rw [h i (List.mem_range.mp hi)]

/-- **A field outside a store reads as before.** -/
theorem loadAns_storeCells_disj {g : Glob} {t t' : Ty} {p r : Ptr} {v : Val}
    {f : BlockId × Nat → Option Byte} {lv : Live}
    (hd : p.blk ≠ r.blk ∨ p.off.toNat + t'.storeSize ≤ r.off.toNat ∨
      r.off.toNat + t.storeSize ≤ p.off.toNat) :
    loadAns g t' p (storeCells r t v f) lv = loadAns g t' p f lv :=
  loadAns_congr_cells fun i hi => by
    unfold storeCells
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    rcases hd with hd | hd | hd
    · exact hd h1
    · omega
    · omega

/-- **A pointer field outside a store reads as before.** -/
theorem ptrAns_storeCells_disj {g : Glob} {t : Ty} {p r : Ptr} {v : Val}
    {f : BlockId × Nat → Option Byte}
    (hd : p.blk ≠ r.blk ∨ p.off.toNat + 8 ≤ r.off.toNat ∨ r.off.toNat + t.storeSize ≤ p.off.toNat) :
    ptrAns g p (storeCells r t v f) = ptrAns g p f :=
  Val.ptr.inj (by rw [← loadAns_ptr, ← loadAns_ptr]; exact loadAns_storeCells_disj (t' := .ptr) hd)

/-- **The stored field reads as the stored value.** -/
theorem loadAns_storeCells_same {g : Glob} {t : Ty} {r : Ptr} {v : Val}
    {f : BlockId × Nat → Option Byte} (ht : t.storable = true) (hv : t.admits v = true)
    (hr : v.resFree = true := by first | rfl | simp [Val.resFree, Val.resFreeList, PPtr.resFree]) :
    loadAns g t r (storeCells r t v f) .alive = v := by
  refine (loadAns_congr_cells fun i hi => ?_).trans (loadAns_encode g t r v ht hv hr)
  unfold storeCells
  rw [ite_eq_left ⟨rfl, Nat.le_add_right _ _, by simpa using hi⟩]

/-- **A load inside owned cells over a snapshot** (`llvm_lvcgen`'s form): `ltripleL_load_cells` at
cells owned in full whatever they hold (`ownOut`), with the bytes needing no refusal (`LoadOK`), the
answer over the global part `g₀` whose blocks the state keeps, so that it is a term a field's fact
rewrites. -/
theorem ltripleL_load_ownOut {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte} {t : Ty}
    {d a : Nat} (ht : t.storable = true) (Φ : St → Prop) (g₀ : Glob)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add d) t.storeSize a .read ∧
      (globOf s.mem).blocks = g₀.blocks) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hd : d + t.storeSize ≤ n) (hnw : q.off.toNat + n < 2 ^ 64)
    (hR : ∀ s, Φ s → LoadOK (globOf s.mem) t (q.add d) f .alive) :
    LTriple stL (memRead (·.loadU t (.val (q.add d)) a) : M Val)
      (fun _ s _ r => Φ s ∧ (ownOut q n f ∗ F) r)
      (fun v _ s _ r => v = loadAns g₀ t (q.add d) f .alive ∧ Φ s ∧ (ownOut q n f ∗ F) r) QE D :=
  (ltripleL_load_cells (π := Perm.full) (f := f) (a := a) ht hd hnw Φ (fun s h => (hG s h).1) F
    QE D hR).conseq (fun _ _ _ _ h => h)
    (fun v _ s _ _ ⟨⟨hv, hΦ⟩, hr⟩ => ⟨by rw [hv, loadAns_congr (hG s hΦ).2], hΦ, hr⟩)
    (fun _ _ _ _ h => h)

/-- **An integer field of owned cells** (`loadInt`, the walk's form of an integer load), whose value
is defined (`hx`, the field's fact; so the bytes need no refusal, `LoadOK.of_int_val`) and whose
cells hold no fragment of a pointer based on a parameter (`hb`; so no live `captures` refuses the
load, `intReadOK_of_cellsAt`). -/
theorem ltripleL_loadInt_ownOut {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    {wd d a : Nat} (hw : 0 < wd) (Φ : St → Prop) (g₀ : Glob)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add d) (Ty.int wd).storeSize a .read ∧
      (globOf s.mem).blocks = g₀.blocks) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hd : d + (Ty.int wd).storeSize ≤ n) (hnw : q.off.toNat + n < 2 ^ 64)
    {x : BitVec wd} (hx : loadAns g₀ (.int wd) (q.add d) f .alive = .int wd (.val x))
    (hb : ∀ i < (Ty.int wd).storeSize, ∀ b, f ((q.add d).blk, (q.add d).off.toNat + i) = some b →
      argFragByte b = false) :
    LTriple stL (loadInt wd (.val (q.add d)) a)
      (fun _ s _ r => Φ s ∧ (ownOut q n f ∗ F) r)
      (fun v _ s _ r => v = loadAns g₀ (.int wd) (q.add d) f .alive ∧ Φ s ∧ (ownOut q n f ∗ F) r)
      QE D :=
  have ho' : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  ltripleL_loadInt_own (fun _ s _ _ hown => intReadOK_of_cellsAt (π := Perm.full)
    (own_ownArr_of_frame (F := ownOut q n f) (G := F) (φ := Φ s) hown) (Ptr.add_blk q d)
    (by rw [ho']; omega) fun i hi b h => barredByte_of_argFrag _ (hb i hi b h)) <|
  ltripleL_load_ownOut (by simp [Ty.storable, hw]) Φ g₀ hG F QE D hd hnw
    (fun s hs => LoadOK.of_int_val (by rw [loadAns_congr (hG s hs).2]; exact hx))

/-- **A pointer field at the cells' own pointer** (`loadPtr`, a struct's first field, read before
any `getelementptr`): the answer is the pointer the bytes decode to, with the roots it was stored
with (`ptrAns`, over any global part: `ptrAns_indep`), from the access guard and the pointer having
provenance (so one pointer's fragments in order, `ptrAns_inOrder`, which need no refusal:
`LoadOK.of_ptr`). -/
theorem ltripleL_loadPtr_ownOut_base {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    {a : Nat} (Φ : St → Prop) (g₀ : Glob) (hG : ∀ s, Φ s → AccessOK (globOf s.mem) q 8 a .read)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hd : 8 ≤ n) (hnw : q.off.toNat + n < 2 ^ 64)
    (hp : ∀ s, Φ s → ∃ p, ptrAns g₀ q f = .val p) :
    LTriple stL (loadPtr (.val q) a)
      (fun _ s _ r => Φ s ∧ (ownOut q n f ∗ F) r)
      (fun v _ s _ r => v = .ptr (ptrAns g₀ q f) ∧ Φ s ∧ (ownOut q n f ∗ F) r) QE D := by
  have h := ltripleL_load_cells (q := q) (n := n) (π := Perm.full) (f := f) (t := .ptr) (d := 0)
    (a := a) rfl (by simpa using hd) hnw Φ (fun s hs => by rw [Ptr.add_zero]; exact hG s hs) F QE D
    (fun s hs => LoadOK.of_ptr fun h => by
      obtain ⟨p, e⟩ := hp s hs
      rw [Ptr.add_zero, loadAns_ptr, ptrAns_indep g₀ _ _ _ (.inl (ptrAns_inOrder e)), e] at h
      cases h)
  rw [Ptr.add_zero] at h
  exact h.conseq (fun _ _ _ _ h => h)
    (fun v _ s _ _ ⟨⟨hv, hΦ⟩, hr⟩ => ⟨by
      obtain ⟨p, e⟩ := hp s hΦ
      rw [hv, loadAns_ptr, ptrAns_indep g₀ _ _ _ (.inl (ptrAns_inOrder e))], hΦ, hr⟩)
    (fun _ _ _ _ h => h)

/-- **A store inside owned cells** (full permission): a store of `v : t` at `r`, whose cells lie
in `[q, q + n)`, leaves them holding its bytes (`storeCells`), the other cells as they were; `F`
and the fact `Φ` on the state, which gives the store's guard and which a write keeping the global
part keeps, are kept; no error. `ltripleL_store_ownOutAt` (`IR/Own/Initializes.lean`) is this
store with a destination's guards carried beside. -/
theorem ltripleL_storeCells_ownOutAt {q r : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    {t : Ty} {a : Nat} {v : Val} (ht : t.storable = true) (hv : t.admits v = true)
    (hr : r.blk = q.blk)
    (hin : q.off.toNat ≤ r.off.toNat ∧ r.off.toNat + t.storeSize ≤ q.off.toNat + n)
    (Φ : St → Prop) (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) r t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val r) v a) : M Unit)
      (fun _ s _ res => Φ s ∧ (ownOut q n f ∗ F) res)
      (fun _ _ s _ res => Φ s ∧ (ownOut q n (storeCells r t v f) ∗ F) res) QE D := by
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (store_localG_sub t r v a ht hv (cellsIn r.blk q.off.toNat n)
      (fun l ⟨h1, h2, h3⟩ => ⟨h1, by omega, by omega⟩) Perm.full f)
    (fun _ s _ => Φ s) (fun _ _ s _ => Φ s) (fun _ s _ h => hG s h)
    (fun _ _ s _ m' h hg => hkeep s m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    refine ⟨b, a, hj.comm, hb, hg, ?_⟩
    unfold ownOut at ha; rw [← hr] at ha; exact ha
  · rintro _ o s hi res ⟨a, b, hj, ha, hg, hb⟩
    refine ⟨hg, b, a, hj.comm, ?_, ha⟩
    unfold ownOut storeCells; rw [← hr]; exact hb
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- **A store into a field** (`llvm_lvcgen`'s form): `ltripleL_storeCells_ownOutAt` at `q + d`. -/
theorem ltripleL_storeCells_ownOut {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte} {t : Ty}
    {d a : Nat} {v : Val} (ht : t.storable = true) (hv : t.admits v = true)
    (hd : d + t.storeSize ≤ n) (hnw : q.off.toNat + n < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) (q.add d) t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val (q.add d)) v a) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownOut q n f ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownOut q n (storeCells (q.add d) t v f) ∗ F) r) QE D := by
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  exact ltripleL_storeCells_ownOutAt ht hv (Ptr.add_blk q d) (by rw [ho]; omega) Φ hG hkeep F QE D

/-- **A store at the cells' own pointer** (`ltripleL_storeCells_ownOutAt` at `q`, without a bound
on the offset): an out-parameter's first write. -/
theorem ltripleL_storeCells_ownOut_base {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    {t : Ty} {a : Nat} {v : Val} (ht : t.storable = true) (hv : t.admits v = true)
    (hd : t.storeSize ≤ n) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) q t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val q) v a) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownOut q n f ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownOut q n (storeCells q t v f) ∗ F) r) QE D :=
  ltripleL_storeCells_ownOutAt ht hv rfl ⟨Nat.le_refl _, by omega⟩ Φ hG hkeep F QE D

theorem KeepsOut.refl (q : Ptr) (n a k : Nat) (f : BlockId × Nat → Option Byte) :
    KeepsOut q n a k f f := fun _ _ _ => rfl

/-- **A store inside the written range keeps the rest.** -/
theorem KeepsOut.store {q : Ptr} {n a k : Nat} {f f' : BlockId × Nat → Option Byte}
    (h : KeepsOut q n a k f f') {d : Nat} {t : Ty} {v : Val} (hd : a ≤ d)
    (hk : d + t.storeSize ≤ a + k) (hnw : q.off.toNat + n < 2 ^ 64) (hdn : d ≤ n) :
    KeepsOut q n a k f (storeCells (q.add d) t v f') := by
  intro i hi hout
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  unfold storeCells
  rw [ite_eq_right]
  · exact h i hi hout
  · rintro ⟨-, h2, h3⟩
    simp only [ho] at h2 h3
    omega

/-! ## From and back to the memory -/

/-- **A write check passes only in an alive block.** -/
theorem alive_of_check_write {m : Mem} {p : Ptr} {n a : Nat} {k : BlockMeta}
    (h : m.check p n a .write = .ok k) : ∀ kb, m.meta? p.blk = some kb → kb.live = .alive := by
  intro kb hkb
  obtain ⟨-, hk', -, -, hw, -⟩ := Mem.check_eq_ok_iff.mp h
  rw [hkb] at hk'; cases hk'; exact (hw rfl).1

/-- **A successful load of an alive block reads the bytes the memory holds**: its answer is
`loadAns` of the memory's contents. -/
theorem loadAns_of_load {m : Mem} {t : Ty} {r : Ptr} {al : Nat} {v : Val}
    (h : m.load t (.val r) al = .ok v) (hl : ∀ k, m.meta? r.blk = some k → k.live = .alive) :
    loadAns (globOf m) t r (fun l => m.contents[l]?) .alive = v := by
  obtain ⟨k, hc, hv⟩ := load_ok_check h
  obtain ⟨-, hk, -, -⟩ := Mem.check_eq_ok_iff.mp hc
  rw [hv]
  unfold loadAns
  rw [loadBytes_toMem]
  congr 2
  simp only [Mem.bytesOf, readOwned, hl k hk, reduceCtorEq, ite_false, Mem.readBytes]
  apply List.map_congr_left
  intro i _
  simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?]

/-- **An access inside an owned alive block passes the memory's check**, given its guard. -/
theorem check_of_cells {m : Mem} {S : BlockId × Nat → Prop} {π π' : Perm}
    {f : BlockId × Nat → Option Byte} {k₀ : BlockId} (ho : own (blockPt S π f k₀ π' .alive) m)
    {p : Ptr} {sz a : Nat} {acc : Mem.Access} (hG : AccessOK (globOf m) p sz a acc)
    (hb : p.blk = k₀) : ∃ k, m.check p sz a acc = .ok k := by
  obtain ⟨b, c, hj, hp⟩ := ho
  have hinfo : infoOf m p.blk = some .alive := by
    rw [hb]; exact Res.info_of_join (μ := Mem) hj hp.2.2.1
  obtain ⟨k, -, -, hck⟩ := check_of_guard hG hinfo (by decide) (fun _ => rfl)
  exact ⟨k, hck⟩

/-- **An owned cell holds its value in the memory.** -/
theorem contents_of_cells {m : Mem} {S : BlockId × Nat → Prop} {π π' : Perm}
    {f : BlockId × Nat → Option Byte} {k₀ : BlockId} {lv : Live}
    (ho : own (blockPt S π f k₀ π' lv) m) {l : BlockId × Nat} (hl : S l) :
    m.contents[l]? = f l := by
  obtain ⟨b, c, hj, hp⟩ := ho
  exact contents_of_cellOf (Res.cell_of_join (μ := Mem) hj (hp.1 l hl))

/-- **An owned part's shape**: its cells lie among `S`, its records are those of the blocks `K`,
each alive (what a writer's reading asks of the part it writes, `triple_of_ltripleL_writerP`). -/
def OwnsIn (S : BlockId × Nat → Prop) (K : BlockId → Prop) (r : MemInst.LRes) : Prop :=
  (∀ l, ¬ S l → r.cells l = none) ∧ (∀ k, ¬ K k → r.recs k = none) ∧
    ∀ k, K k → ∃ π, r.recs k = some (π, .alive)

/-- Cells of one block owned whatever they hold have that shape. -/
theorem OwnsIn.ownOut {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte} {r : MemInst.LRes}
    (h : ownOut q n f r) : OwnsIn (cellsIn q.blk q.off.toNat n) (· = q.blk) r :=
  ⟨h.2.1, h.2.2.2, fun _ hk => ⟨Perm.full, hk ▸ h.2.2.1⟩⟩

/-- **Two parts of disjoint blocks, together**: their shapes join. -/
theorem OwnsIn.sep {S₁ S₂ : BlockId × Nat → Prop} {K₁ K₂ : BlockId → Prop} {P Q : LProp}
    (hK : ∀ k, K₁ k → ¬ K₂ k) (h₁ : ∀ r, P r → OwnsIn S₁ K₁ r) (h₂ : ∀ r, Q r → OwnsIn S₂ K₂ r)
    {r : MemInst.LRes} (h : (P ∗ Q) r) : OwnsIn (fun l => S₁ l ∨ S₂ l) (fun k => K₁ k ∨ K₂ k) r := by
  obtain ⟨a, b, hJ, ha, hb⟩ := h
  obtain ⟨a1, a2, a3⟩ := h₁ a ha
  obtain ⟨b1, b2, b3⟩ := h₂ b hb
  refine ⟨fun l hl => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have e := hJ.1 l
    rw [a1 l (fun h => hl (.inl h)), b1 l (fun h => hl (.inr h))] at e
    exact EJoin.none_left.mp e
  · have e := hJ.2 k
    rw [a2 k (fun h => hk (.inl h)), b2 k (fun h => hk (.inr h))] at e
    exact EJoin.none_left.mp e
  · rcases hk with hk | hk
    · obtain ⟨π, hπ⟩ := a3 k hk
      have e := hJ.2 k
      rw [hπ, b2 k (hK k hk)] at e
      exact ⟨π, EJoin.none_right.mp e⟩
    · obtain ⟨π, hπ⟩ := b3 k hk
      have e := hJ.2 k
      rw [a2 k (fun h => hK k h hk), hπ] at e
      exact ⟨π, EJoin.none_left.mp e⟩

/-- **Owned cells of several blocks, split**: cells among `S₁ ∨ S₂` and records of `K₁ ∨ K₂`
(`ownCells`), the two sides disjoint, are the two sides' cells and records apart. -/
theorem ownCells_split {S₁ S₂ : BlockId × Nat → Prop} {K₁ K₂ : BlockId → Prop} {π : Perm}
    {f : BlockId × Nat → Option Byte} (hS : ∀ l, S₁ l → ¬ S₂ l) (hK : ∀ k, K₁ k → ¬ K₂ k)
    {r : MemInst.LRes} (h : ownCells (fun l => S₁ l ∨ S₂ l) (fun k => K₁ k ∨ K₂ k) π f r) :
    (ownCells S₁ K₁ π f ∗ ownCells S₂ K₂ π f) r := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨fun l => if S₁ l then r.cells l else none, fun k => if K₁ k then r.recs k else none⟩,
    ⟨fun l => if S₂ l then r.cells l else none, fun k => if K₂ k then r.recs k else none⟩,
    ⟨fun l => ?_, fun k => ?_⟩, ⟨fun l hl => ?_, fun l hl => ?_, fun k hk => ?_, fun k hk => ?_⟩,
    ⟨fun l hl => ?_, fun l hl => ?_, fun k hk => ?_, fun k hk => ?_⟩⟩
  · by_cases a : S₁ l
    · simp only [a, hS l a, ite_true, ite_false]; exact EJoin.none_right.2 rfl
    · by_cases b : S₂ l
      · simp only [a, b, ite_true, ite_false]; exact EJoin.none_left.2 rfl
      · simp only [a, b, ite_false]
        rw [h2 l (fun h => h.elim a b)]; exact EJoin.none_left.2 rfl
  · by_cases a : K₁ k
    · simp only [a, hK k a, ite_true, ite_false]; exact EJoin.none_right.2 rfl
    · by_cases b : K₂ k
      · simp only [a, b, ite_true, ite_false]; exact EJoin.none_left.2 rfl
      · simp only [a, b, ite_false]
        rw [h4 k (fun h => h.elim a b)]; exact EJoin.none_left.2 rfl
  · simp only [hl, ite_true]; exact h1 l (.inl hl)
  · simp only [hl, ite_false]
  · simp only [hk, ite_true]; exact h3 k (.inl hk)
  · simp only [hk, ite_false]
  · simp only [hl, ite_true]; exact h1 l (.inr hl)
  · simp only [hl, ite_false]
  · simp only [hk, ite_true]; exact h3 k (.inr hk)
  · simp only [hk, ite_false]

/-- **Cells of one block, in full, are owned cells of that block** (`ownOut` as `ownCells`). -/
theorem ownOut_of_ownCells {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    {r : MemInst.LRes} (h : ownCells (cellsIn q.blk q.off.toNat n) (· = q.blk) Perm.full f r) :
    ownOut q n f r :=
  ⟨h.1, h.2.1, h.2.2.1 q.blk rfl, fun k hk => h.2.2.2 k hk⟩

/-- **The right part of an owned separating conjunction is owned** (`own_weaken` after
`sep_comm`; the left part is `own_weaken`). -/
theorem own_sep_right {P Q : LProp} {m : Mem} (h : own (P ∗ Q) m) : own Q m :=
  own_weaken (by rwa [MProp.sep_comm] at h)

/-- **Two owners of different blocks, apart**: their cells lie among theirs, their records are
the two blocks', with the owners' values. -/
theorem blockPt_sep_parts {S₁ S₂ : BlockId × Nat → Prop} {p₁ p₂ q₁ q₂ : Perm}
    {f₁ f₂ : BlockId × Nat → Option Byte} {k₁ k₂ : BlockId} {lv₁ lv₂ : Live} (hk : k₁ ≠ k₂)
    {r : MemInst.LRes}
    (h : (blockPt S₁ p₁ f₁ k₁ q₁ lv₁ ∗ blockPt S₂ p₂ f₂ k₂ q₂ lv₂) r) :
    (∀ l, ¬ S₁ l → ¬ S₂ l → r.cells l = none) ∧ (∀ k, k ≠ k₁ → k ≠ k₂ → r.recs k = none) ∧
      r.recs k₁ = some (q₁, lv₁) ∧ r.recs k₂ = some (q₂, lv₂) := by
  obtain ⟨a, b, hJ, ha, hb⟩ := h
  refine ⟨fun l h1 h2 => ?_, fun k h1 h2 => ?_, ?_, ?_⟩
  · have e := hJ.1 l
    rw [ha.2.1 l h1, hb.2.1 l h2] at e
    exact EJoin.none_left.mp e
  · have e := hJ.2 k
    rw [ha.2.2.2 k h1, hb.2.2.2 k h2] at e
    exact EJoin.none_left.mp e
  · have e := hJ.2 k₁
    rw [ha.2.2.1, hb.2.2.2 k₁ hk] at e
    exact EJoin.none_right.mp e
  · have e := hJ.2 k₂
    rw [ha.2.2.2 k₂ (Ne.symm hk), hb.2.2.1] at e
    exact EJoin.none_left.mp e

/-- **A write set narrowed to the written fields**: a call that wrote only inside
`[q, q + n) ∪ W`, where the owned cells `[q, q + n)` hold at the end what they held at the start
outside `[q + a, q + a + k)` (`KeepsOut`), wrote only inside `[q + a, q + a + k) ∪ W`. -/
theorem Mem.WritesOnly.narrow_out {W : WSet} {m m' : Mem} {q : Ptr} {n a k : Nat}
    {f f' : BlockId × Nat → Option Byte}
    (h : Mem.WritesOnly ((q.blk, q.off.toNat, n) :: W) m m')
    (ho : own (ownOut q n f) m) (ho' : own (ownOut q n f') m') (hk : KeepsOut q n a k f f') :
    Mem.WritesOnly ((q.blk, q.off.toNat + a, k) :: W) m m' := by
  refine ⟨h.blocks, fun bk o hb hc => ?_⟩
  simp only [WSet.covers_cons, Bool.or_eq_false_iff] at hc
  obtain ⟨hc1, hc2⟩ := hc
  by_cases hin : bk = q.blk ∧ q.off.toNat ≤ o ∧ o < q.off.toNat + n
  · obtain ⟨rfl, h1, h2⟩ := hin
    have hcl : cellsIn q.blk q.off.toNat n (q.blk, o) := ⟨rfl, h1, h2⟩
    have e1 := contents_of_cells ho hcl
    have e2 := contents_of_cells ho' hcl
    have hout : o - q.off.toNat < a ∨ a + k ≤ o - q.off.toNat := by
      apply Classical.byContradiction
      intro hh
      have ht : (q.blk == q.blk && decide (q.off.toNat + a ≤ o) && decide (o < q.off.toNat + a + k)) =
          true := by
        simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hc1; cases hc1
    have e := hk (o - q.off.toNat) (by omega) hout
    rw [show q.off.toNat + (o - q.off.toNat) = o by omega] at e
    simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, e1, e2, e]
  · refine h.bytes bk o hb ?_
    rw [WSet.covers_cons, hc2, Bool.or_false]
    cases ht : (q.blk == bk && decide (q.off.toNat ≤ o) && decide (o < q.off.toNat + n))
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      exact absurd ⟨ht.1.1.symm, ht.1.2, ht.2⟩ hin

end

end LLVM2Lean.IR.Own
