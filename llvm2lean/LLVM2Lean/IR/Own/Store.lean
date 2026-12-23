import LLVM2Lean.IR.Own.Policy
import LLVM2Lean.IR.Own.Bytes
import LLVM2Lean.IR.Own.StoreSteps
import LLVM2Lean.IR.Spec.MemModel.Policy
import LLVM2Lean.IR.Spec.MemModel.Ops
import LLVM2Lean.IR.Spec.MemModel.ToOp

/-!
# Owned specifications of a store

A plain `store` (not volatile, not atomic) runs, after `llvm_bm_flat`, as its effect check
(`checkInstEffect`), then the instruction (`Inst.exec`: its operands, then the memory's write),
then `poisonInits none` (nothing). This module gives each step a local
triple through `stL`, built on the access policy's steps (`IR/Spec/MemModel/Policy.lean`):

* **the write check** (`ltripleL_checkEffect_write`): `checkEffect … true` is the policy step of
  the request `access` (`checkEffect_eq_policy`), read through the stored block's fixed fields.
  In the policy logic's `K` form (`LTriple.policedStore`, `IR/Spec/MemModel/Policy.lean`), a
  predicate `Inv` on the policy state and `K` on the block's fixed fields fix a passing verdict to
  a state where `Inv'` holds (`hpass`). Off the fast path the check may change
  the policy state (an `initializes` mark, an exact `noalias` shadow, a `writeonly` note); on it,
  `hpass` holds with `Inv' = Inv` (`pol_access_free`). The owned memory and any fact `Fs` on the
  state that writing the policy state keeps pass unchanged;
* **the instruction's check** (`lspec_checkInstEffect_store`, passed in `specs […]`, not in the
  `@[lspec]` table: the table's store check is the fast path's, `Own.StoreSteps`): the check of a store
  through an operand that holds `.ptr (.val r)` is the write check at `r`
  (`checkInstEffect_store_eq`), answering `([], none)`: nothing masked, nothing to poison;
* **the memory's write** (`lspec_store`, `@[lspec]`): the typed store `Mem.store t (.val r) v a`
  of a storable type `t` admitting `v` (an integer, a pointer, a float), from the store's
  locality (`store_localG`): full ownership of the stored cells, which then hold `encode t v`.
  The global part is unchanged, so a fact `φ` on it and a fact `Fs` on the other fields pass;
* **the landing pad's write** (`lspec_setField`, `@[lspec]`): the personality's write of the
  adjusted pointer into the exception header (`Eh.setField`, an 8-aligned typed store at an
  absolute offset of the header's block), the typed store's specification at that field;
* **the check and the write as one policed step** (`ltripleL_store_policed`): the policy
  logic's `LTriple.policedStore`, with the semantics' write (`memWrite`) and a frame.
* **a store inside an owned array** (`ltripleL_store_ownArr`, `ltripleL_storeInt_ownInts`): the
  typed store over an owner of more cells than it writes (`store_localG_sub`), here an owned
  array (`ownArr`, `ownInts`) in full, which then holds the store's bytes in place
  (`intBytes_set`: the bytes of an integer array with one element set; `updI32`: the bytes of an
  `i32` array with one element replaced, read through `getElem?_splice`).

The instruction itself (`Inst.exec` of the store) is `Spec.exec_store`'s program, which the walk
takes through `@[lspec_pres]` (tagged in `Own.StoreSteps`): the operands, then the memory's write.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory LLVM2Lean.Memory MemModel MemInst MProp

/-- An owned resource of LLVM's memory instance. -/
abbrev OwnP := MProp BlockId (BlockId × Nat) (Option Byte) Live

/-- An error assertion over LLVM's memory instance. -/
abbrev OwnQE := SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event

section
variable {w : Who}

theorem run_get_bind {α : Type} (f : St → M α) (o : Orc) (s : St) :
    (get >>= f).run o s = (f s).run o s := by
  rw [SemM.run_bind]
  show (T.ret [] (Except.ok s, s) >>= _) = _
  simp

/-- The block an access guard names exists. -/
theorem accessOK_fixedOf {g : Glob} {r : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK g r n a acc) : ∃ k, g.fixedOf r.blk = some k := by
  obtain ⟨-, k, hk, -⟩ := h
  exact ⟨k.fixed, by simp only [Glob.fixedOf, hk, Option.map_some]⟩

/-- The innermost frame owning no block is a fact on the global part. -/
theorem topFrameEmpty_of_glob {m m₀ : Mem} (hg : glob m = glob m₀) (h : TopFrameEmpty m₀) :
    TopFrameEmpty m :=
  h.of_frames (congrArg Glob.frames hg)

/-! ## The write check -/

/-- **The effect check is the policy step**, at LLVM's policy read through the fixed fields of the
block the pointer names. -/
theorem checkEffect_eq_step (ptr : PPtr) (n : Nat) (write : Bool) :
    (checkEffect ptr n write : M (List Nat)) =
      policyStep stL polA id (Policy.comap (pol := pol) fun g : Glob => g.fixedOf (ptrBlk ptr))
        (.access ptr n write) := by
  rw [checkEffect_eq_policy]
  exact policyStepObs_eq_comap (run_obs _)

/-- **The policed write check** of `n` bytes through `r`, in the policy logic's `K` form: from a policy state
in `Inv` and a global fact `φ` that gives the block's fixed fields in `K`, the check passes to a
policy state in `Inv'`; the owned memory `F`, `φ` and any fact `Fs` that writing the policy state
keeps pass unchanged. Never UB under `hpass`. -/
theorem ltripleL_checkEffect_write {r : Ptr} {n : Nat} {Inv Inv' : PolSt → Prop}
    {K : Fixed → Prop}
    (hpass : ∀ p k, Inv p → K k → ∃ p' d, Inv' p' ∧
      pol p (some k) (.access (.val r) n true) = .ok (p', d))
    {φ : Glob → Prop} (hφ : ∀ g, φ g → ∃ k, g.fixedOf r.blk = some k ∧ K k)
    {Fs : SemM.Assn St Event} (hFs : ∀ p o s hi, Fs o s hi → Fs o (polA.set p s) hi)
    (F : OwnP) {QE : OwnQE} {D : DivPost Event} :
    LTriple stL (checkEffect (.val r) n true : M (List Nat))
      (fun o s hi res => (Inv (polA.get s) ∧ φ (glob (stL.get s)) ∧ Fs o s hi) ∧ F res)
      (fun _ o s hi res => (Inv' (polA.get s) ∧ φ (glob (stL.get s)) ∧ Fs o s hi) ∧ F res)
      QE D := by
  rw [checkEffect_eq_step]
  refine LTriple.policy polA_disj _
    (fun _ o s hi => Inv' (polA.get s) ∧ φ (glob (stL.get s)) ∧ Fs o s hi) F ?_ ?_
  · rintro o s hi p' d ⟨hI, hg, hF⟩ hp
    obtain ⟨k, hk, hK⟩ := hφ _ hg
    obtain ⟨p'', d', hI', hp'⟩ := hpass _ k hI hK
    simp only [Policy.comap, ptrBlk, hk] at hp
    rw [hp'] at hp
    cases hp
    exact ⟨hI', hg, hFs _ _ _ _ hF⟩
  · rintro o s hi e res ⟨hI, hg, -⟩ hp -
    obtain ⟨k, hk, hK⟩ := hφ _ hg
    obtain ⟨p'', d', -, hp'⟩ := hpass _ k hI hK
    simp only [Policy.comap, ptrBlk, hk] at hp
    rw [hp'] at hp
    cases hp

/-- The effect check on the fast path answers nothing masked and keeps the state. -/
theorem run_checkEffect_fast {ptr : PPtr} {n : Nat} {write : Bool} {o : Orc} {s : St}
    (h : s.accessFree = true) :
    (checkEffect ptr n write : M (List Nat)).run o s = T.ret [] (.ok [], s) := by
  unfold checkEffect
  rw [run_get_bind]
  simp only [h, ↓reduceIte]
  rfl

/-- **A plain store's effect check** (not atomic) through an operand that evaluates to
`.ptr (.val r)` is the write check at `r`, answering `([], none)`. -/
theorem checkInstEffect_store_eq {ρ : Env} {t : Ty} {v p : Opd} {al : Nat}
    {sp : AccSpace} {r : Ptr} (hp : (p.eval ρ : M Val) = pure (.ptr (.val r))) :
    (checkInstEffect ρ (.store t v p al false none sp) : M (List Nat × Option InitPz)) =
      (checkEffect (.val r) t.storeSize true >>= fun _ => pure ([], none)) := by
  apply SemM.ext
  intro o s
  simp only [checkInstEffect, checkWrite, hp, pure_bind, Val.asPtr_ptr, PPtr.resolveR_val]
  rw [run_get_bind]
  cases h : s.accessFree with
  | true =>
    simp only [↓reduceIte]
    rw [SemM.run_bind, run_checkEffect_fast h]
    simp
  | false => simp only [Bool.false_eq_true, ↓reduceIte]

/-- **The effect check of a plain store**, in the policy logic's `K` form: through the operand at level `lvl`,
which holds `.ptr (.val r)`, the policed write check (`ltripleL_checkEffect_write`), answering
`([], none)`. -/
theorem ltripleL_checkInstEffect_store {ρ : Env} {t : Ty} {v : Opd} {lvl al : Nat}
    {sp : AccSpace} {r : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val r)))
    {Inv Inv' : PolSt → Prop} {K : Fixed → Prop}
    (hpass : ∀ p k, Inv p → K k → ∃ p' d, Inv' p' ∧
      pol p (some k) (.access (.val r) t.storeSize true) = .ok (p', d))
    {φ : Glob → Prop} (hφ : ∀ g, φ g → ∃ k, g.fixedOf r.blk = some k ∧ K k)
    {Fs : SemM.Assn St Event} (hFs : ∀ p o s hi, Fs o s hi → Fs o (polA.set p s) hi)
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.store t v (.loc lvl) al false none sp) :
        M (List Nat × Option InitPz))
      (fun o s hi res => (Inv (polA.get s) ∧ φ (glob (stL.get s)) ∧ Fs o s hi) ∧ F res)
      (fun x o s hi res => x = ([], none) ∧
        (Inv' (polA.get s) ∧ φ (glob (stL.get s)) ∧ Fs o s hi) ∧ F res) QE D := by
  rw [checkInstEffect_store_eq (Opd.eval_loc hρ)]
  exact (ltripleL_checkEffect_write hpass hφ hFs F).bind fun _ =>
    LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩

/-! ## The memory's write -/

/-- The semantics' typed store is the instance's store through the lens. -/
theorem memWrite_store_eq (t : Ty) (r : Ptr) (v : Val) (a : Nat) :
    (memWrite (·.store t (.val r) v a) : M Unit) = memOp stL id (Op.store {} t (.val r) v a) :=
  memWrite_eq _ _ fun _ => rfl

/-- **The typed store**: a store of `v` at a storable type `t` that admits it, through
`r`, from full ownership of the stored cells (any contents `f`) to the cells holding `encode t v`.
The global part is unchanged: a fact `φ` on it that gives the access guard, and a fact `Fs` on the
other fields, pass; so does the frame `F`. Never fails under the guard. -/
theorem ltripleL_store {t : Ty} {r : Ptr} {v : Val} {a : Nat} (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte) {φ : Glob → Prop}
    (hφ : ∀ g, φ g → AccessOK g r t.storeSize a .write) {Fs : SemM.Assn St Event}
    (hFs : MemIndep stL Fs) (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val r) v a) : M Unit)
      (fun o s hi res => (φ (glob (stL.get s)) ∧ Fs o s hi) ∧
        (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive ∗ F) res)
      (fun _ o s hi res => (φ (glob (stL.get s)) ∧ Fs o s hi) ∧
        (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive ∗ F) res) QE D := by
  rw [memWrite_store_eq]
  refine ((LTriple.memOpF (QE := fun _ _ _ _ => False) (ψ := fun _ g => φ g) (store_localG t r v a ht hv q f) hFs hφ
    (fun _ _ _ h hg => hg ▸ h) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o s hi res ⟨a, b, hj, ha, hg, hb⟩
    exact ⟨hg, b, a, hj.comm, hb, ha⟩
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-! ## The walk's specifications: one fact `Φ` on the state

`lvcgen` frames the owned memory, not the facts on the state. Its specifications
for the steps that change the state take one predicate `Φ` on the state, which the caller names
(`specs [lspec_store … (Φ := I)]`), with the conditions under which the step keeps it. -/

/-- **A plain store's effect check, for `lvcgen`**: through the operand at level `lvl`, holding
`.ptr (.val r)`. `Φ` gives a passing verdict of the policy at the stored block's fixed fields and
holds again at the policy state the verdict leaves (`hpass`); on the fast path that is `Φ` itself
(`pass_fast`). The answer is `([], none)`; the owned memory passes. The uniform check
(`ltripleL_checkStore_policed`, `IR/Own/Policy.lean`) at the pointer `r`. -/
theorem lspec_checkInstEffect_store {ρ : Env} {t : Ty} {v : Opd} {lvl al : Nat}
    {sp : AccSpace} {r : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val r)))
    (Φ : St → Prop)
    (hpass : ∀ s, Φ s → ∃ p' d, pol (polA.get s) ((glob (stL.get s)).fixedOf r.blk)
      (.access (.val r) t.storeSize true) = .ok (p', d) ∧ Φ (polA.set p' s))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.store t v (.loc lvl) al false none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ res => Φ s ∧ F res) (fun x _ s _ res => x = ([], none) ∧ Φ s ∧ F res) QE D :=
  (ltripleL_checkStore_policed ρ t v lvl al sp Φ F QE D).pre fun _ s _ _ ⟨hΦ, hF⟩ => by
    obtain ⟨p', d, hp, hΦ'⟩ := hpass s hΦ
    exact ⟨⟨hΦ, r, hρ, p', d,
      by rwa [show (glob (stL.get s)).fixedOf r.blk = s.mem.fixedOf r.blk from glob_fixedOf _ _]
        at hp, (fun h => nomatch h), hΦ'⟩, hF⟩

/-- **The fast path passes the check and keeps `Φ`** (`hpass` of `lspec_checkInstEffect_store`). -/
theorem pass_fast {Φ : St → Prop} (hf : ∀ s, Φ s → s.accessFree = true) (r : Ptr) (n : Nat) :
    ∀ s, Φ s → ∃ p' d, pol (polA.get s) ((glob (stL.get s)).fixedOf r.blk)
      (.access (.val r) n true) = .ok (p', d) ∧ Φ (polA.set p' s) := fun s h =>
  ⟨polA.get s, [], pol_access_free (by rw [← St.accessFree_eq]; exact hf s h) _ _ _ _,
    by rw [polA.set_get]; exact h⟩

/-- **The typed store, for `lvcgen`**: `ltripleL_store` with one fact `Φ` on the state, which gives
the access guard and is kept by a write that keeps the global part (`hkeep`). -/
@[lspec] theorem lspec_store {t : Ty} {r : Ptr} {v : Val} {a : Nat} (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte) (Φ : St → Prop)
    (hφ : ∀ s, Φ s → AccessOK (glob (stL.get s)) r t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val r) v a) : M Unit)
      (fun _ s _ res => Φ s ∧
        (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive ∗ F) res)
      (fun _ _ s _ res => Φ s ∧
        (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive ∗ F) res) QE D := by
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False) (store_localG t r v a ht hv q f)
    (fun _ s _ => Φ s) (fun _ _ s _ => Φ s) (fun _ s _ h => hφ s h)
    (fun _ _ s _ m' h hg => hkeep s m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o s hi res ⟨a, b, hj, ha, hg, hb⟩
    exact ⟨hg, b, a, hj.comm, hb, ha⟩
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-! ## The landing pad's write -/

/-- **A header field's write is a typed store** at the field (`Eh.offPtr`: an absolute offset of
the header's block), aligned to 8 (`CReq.toOp`, `access_toOp`). -/
theorem setField_eq (p : Ptr) (o : Nat) (t : Ty) (v : Val) :
    (Eh.setField p o t v : M Unit) =
      memWrite (·.store t (.val { p with off := BitVec.ofNat 64 o }) v 8) := by
  rw [memWrite_store_eq]
  exact access_toOp rfl

/-- **The exception header's field write, for `lvcgen`** (`Eh.setField`, the landing pad's write
of the adjusted pointer, `Eh.landing?`): the typed store's specification at the field
`{ p with off := o }`, alignment 8. -/
@[lspec] theorem lspec_setField {p : Ptr} {o : Nat} {t : Ty} {v : Val} (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte) (Φ : St → Prop)
    (hφ : ∀ s, Φ s →
      AccessOK (glob (stL.get s)) { p with off := BitVec.ofNat 64 o } t.storeSize 8 .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (Eh.setField p o t v : M Unit)
      (fun _ s _ res => Φ s ∧ (blockPt (cellsIn p.blk (BitVec.ofNat 64 o).toNat t.storeSize)
        Perm.full f p.blk q .alive ∗ F) res)
      (fun _ _ s _ res => Φ s ∧ (blockPt (cellsIn p.blk (BitVec.ofNat 64 o).toNat t.storeSize)
        Perm.full (fun l => (encode t v)[l.2 - (BitVec.ofNat 64 o).toNat]?) p.blk q .alive ∗ F)
          res) QE D := by
  rw [setField_eq]
  exact lspec_store (r := { p with off := BitVec.ofNat 64 o }) ht hv q f Φ hφ hkeep F QE D

/-! ## The check and the write as one policed step -/

/-- **A policed typed store** (the policy logic's `LTriple.policedStore` with the semantics' write and a
frame `F`): the write check, then the store, from a policy state in `Inv` and the stored block's
fixed fields in `K`, to `Inv'` and the stored cells holding `encode t v`. -/
theorem ltripleL_store_policed {t : Ty} {r : Ptr} {v : Val} {a : Nat} (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte)
    {Inv Inv' : PolSt → Prop} {K : Fixed → Prop}
    (hpass : ∀ p k, Inv p → K k → ∃ p' d, Inv' p' ∧
      pol p (some k) (.access (.val r) t.storeSize true) = .ok (p', d))
    (F : OwnP) {QE : OwnQE} {D : DivPost Event} :
    LTriple stL (checkEffect (.val r) t.storeSize true >>= fun _ =>
        (memWrite (·.store t (.val r) v a) : M Unit))
      (fun _ s _ res => (Inv (polA.get s) ∧ AccessOK (glob (stL.get s)) r t.storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf r.blk = some k → K k) ∧
        (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive ∗ F) res)
      (fun _ _ s _ res => (Inv' (polA.get s) ∧ AccessOK (glob (stL.get s)) r t.storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf r.blk = some k → K k) ∧
        (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive ∗ F) res) QE D := by
  simp only [memWrite_store_eq]
  refine ((LTriple.policedStore (QE := fun _ _ _ _ => False) ht hv q f hpass).frame F).conseq
    ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o s hi res ⟨a, b, hj, ha, hg, hb⟩
    exact ⟨hg, b, a, hj.comm, hb, ha⟩
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-! ## A store inside an owned array -/

/-- **`store` over an owner of more cells**: `store_localG` with the cells `S` of `r`'s block
in full (values `f`), `S` containing the cells written; after, the written cells hold the stored
value's bytes and the others keep theirs. -/
theorem store_localG_sub (t : Ty) (r : Ptr) (v : Val) (a : Nat) (ht : t.storable = true)
    (hv : t.admits v = true) (S : BlockId × Nat → Prop)
    (hS : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → S l) (q : Perm)
    (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.store {} t (.val r) v a) (fun g => AccessOK g r t.storeSize a .write)
      (blockPt S Perm.full f r.blk q .alive)
      (fun _ => blockPt S Perm.full (fun l => if cellsIn r.blk r.off.toNat t.storeSize l then
        (encode t v)[l.2 - r.off.toNat]? else f l) r.blk q .alive)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, S l → cellOf m l = some (f l) := fun l hl => Res.cell_of_join hj (hb.1 l hl)
  obtain ⟨k, -, -, hck⟩ := check_of_guard hG hi (by decide) (fun _ => rfl)
  have hrun : MemModel.run (μ := Mem) (Op.store {} t (.val r) v a) m =
      .ok ((), m.writeBytes r.blk r.off.toNat (encode t v)) := by
    show unitAns (m.store t (.val r) v a) = _
    simp [Mem.store, ht, hv, hck, bind, Except.bind, pure, Except.pure, unitAns]
  refine ⟨⟨fun _ h => h.elim, fun l hl => ⟨f l, hb.1 l (hS l hl.1)⟩, fun k' hk' => ?_,
    fun _ h => h.elim⟩, ?_⟩
  · rw [hk'.1, hb.2.2.1]; rfl
  · rw [hrun]
    refine ⟨rfl, blockPt_after hb (fun l => cellOf_writeBytes_isSome _ _ _ _ l)
      (fun _ => rfl) (fun l hl => ?_) hi⟩
    by_cases hin : cellsIn r.blk r.off.toNat t.storeSize l
    · rw [ite_eq_left hin]
      exact cellOf_writeBytes_in (by rw [length_encode]; exact hin) (by rw [hc l hl]; rfl)
    · rw [ite_eq_right hin, cellOf_writeBytes_of_not _ _ _ _ _ (by rwa [length_encode]), hc l hl]

/-- A `blockPt` owner with other values outside its cells. -/
theorem blockPt_congr {S : BlockId × Nat → Prop} {p q : Perm} {f f' : BlockId × Nat → Option Byte}
    {b : BlockId} {lv : Live} {r : LRes} (h : blockPt S p f b q lv r) (hf : ∀ l, S l → f l = f' l) :
    blockPt S p f' b q lv r :=
  ⟨fun l hl => by rw [h.1 l hl, hf l hl], h.2⟩

/-- **A full owner of a block's cells and record in the view is the view there**. -/
theorem blockPt_view {m : Mem} {b c : MemInst.LRes} {S : BlockId × Nat → Prop}
    [DecidablePred S] {f : BlockId × Nat → Option Byte} {k : BlockId} {lv : Live}
    (hj : InView c b m) (hb : blockPt S Perm.full f k Perm.full lv b) :
    b = ⟨fun l => if S l then Frag.view (cell? m) l else none,
      fun k' => if k' = k then Frag.view (info? m) k' else none⟩ := by
  obtain ⟨cs, rs⟩ := b
  have e1 : cs = fun l => if S l then Frag.view (cell? m) l else none := funext fun l => by
    by_cases hl : S l
    · rw [ite_eq_left hl]
      have hv := Frag.val_of_join hj.1 (hb.1 l hl)
      have h1 : cs l = some (Perm.full, f l) := hb.1 l hl
      simp only [Frag.view, hv, Option.map_some, h1]
    · rw [ite_eq_right hl]; exact hb.2.1 l hl
  have e2 : rs = fun k' => if k' = k then Frag.view (info? m) k' else none := funext fun k' => by
    by_cases hk : k' = k
    · subst hk
      rw [ite_eq_left rfl]
      have hv := Frag.val_of_join hj.2 hb.2.2.1
      have h1 : rs k' = some (Perm.full, lv) := hb.2.2.1
      simp only [Frag.view, hv, Option.map_some, h1]
    · rw [ite_eq_right hk]; exact hb.2.2.2 k' hk
  rw [e1, e2]

/-- **A block's cells and record owner is precise**: it determines the resource. -/
theorem blockPt_unique {S : BlockId × Nat → Prop} {p : Perm} {f : BlockId × Nat → Option Byte}
    {b : BlockId} {q : Perm} {lv : Live} {r r' : MemInst.LRes} (h : blockPt S p f b q lv r)
    (h' : blockPt S p f b q lv r') : r = r' := by
  obtain ⟨c, rs⟩ := r
  obtain ⟨c', rs'⟩ := r'
  have e1 : c = c' := funext fun l => by
    by_cases hl : S l
    · exact (h.1 l hl).trans (h'.1 l hl).symm
    · exact (h.2.1 l hl).trans (h'.2.1 l hl).symm
  have e2 : rs = rs' := funext fun k => by
    by_cases hk : k = b
    · subst hk; exact h.2.2.1.trans h'.2.2.1.symm
    · exact (h.2.2.2 k hk).trans (h'.2.2.2 k hk).symm
  rw [e1, e2]

/-- **A cells owner is precise**: it determines the resource. -/
theorem ownPt_unique {S : BlockId × Nat → Prop} {P : BlockId × Nat → Perm}
    {f : BlockId × Nat → Option Byte} {r r' : MemInst.LRes} (h : (ownPt S P f : OwnP) r)
    (h' : (ownPt S P f : OwnP) r') : r = r' := by
  obtain ⟨c, rs⟩ := r
  obtain ⟨c', rs'⟩ := r'
  have e1 : c = c' := funext fun l => by
    by_cases hl : S l
    · exact (h.1 l hl).trans (h'.1 l hl).symm
    · exact (h.2.1 l hl).trans (h'.2.1 l hl).symm
  have e2 : rs = rs' := funext fun k => (h.2.2 k).trans (h'.2.2 k).symm
  rw [e1, e2]

/-- The bytes of a list with `e` written from `d`. -/
theorem getElem?_splice {α : Type} (bs e : List α) {d : Nat} (hd : d + e.length ≤ bs.length)
    (j : Nat) : (bs.take d ++ e ++ bs.drop (d + e.length))[j]? =
      if d ≤ j ∧ j < d + e.length then e[j - d]? else bs[j]? := by
  have htl : (bs.take d).length = d := by simp; omega
  split
  · rename_i h
    rw [List.append_assoc, List.getElem?_append_right (by omega), htl,
      List.getElem?_append_left (by omega)]
  · rename_i h
    by_cases hj : j < d
    · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj]
    · rw [List.append_assoc, List.getElem?_append_right (by omega), htl,
        List.getElem?_append_right (by omega), List.getElem?_drop]
      congr 1; omega

/-- **The bytes `bs` of an `i32` array with element `j` replaced** by the data bytes of `x`: the
splice of `getElem?_splice` at `d = j * 4` (`updI32_eq_splice`), the bytes a store of `x` into
element `j` leaves (`ltripleL_store_ownArr`). -/
def updI32 (bs : List Byte) (j : Nat) (x : BitVec 32) : List Byte :=
  bs.take (j * 4) ++ encode (.int 32) (.int 32 (.val x)) ++ bs.drop (j * 4 + 4)

theorem updI32_eq_splice (bs : List Byte) (j : Nat) (x : BitVec 32) :
    updI32 bs j x = bs.take (j * 4) ++ encode (.int 32) (.int 32 (.val x)) ++
      bs.drop (j * 4 + (encode (.int 32) (.int 32 (.val x))).length) := by
  rw [length_encode]; rfl

theorem length_updI32 {bs : List Byte} {j : Nat} (hj : j * 4 + 4 ≤ bs.length) (x : BitVec 32) :
    (updI32 bs j x).length = bs.length := by
  have he : (encode (.int 32) (.int 32 (.val x))).length = 4 := length_encode _ _
  simp only [updI32, List.length_append, List.length_take, List.length_drop, he]
  omega

/-- The bytes of `updI32` (`getElem?_splice`): `x`'s in element `j`, `bs`'s elsewhere. -/
theorem getElem?_updI32 {bs : List Byte} {j : Nat} (hj : j * 4 + 4 ≤ bs.length) (x : BitVec 32)
    (n : Nat) : (updI32 bs j x)[n]? =
      if j * 4 ≤ n ∧ n < j * 4 + 4 then (encode (.int 32) (.int 32 (.val x)))[n - j * 4]?
      else bs[n]? := by
  have he : (encode (.int 32) (.int 32 (.val x))).length = 4 := length_encode _ _
  rw [updI32_eq_splice, getElem?_splice bs (encode (.int 32) (.int 32 (.val x))) (d := j * 4)
    (by rw [he]; exact hj) n]
  simp only [he]

/-- The bytes outside element `j` are kept. -/
theorem getElem?_updI32_of_ne {bs : List Byte} {j n : Nat} (hj : j * 4 + 4 ≤ bs.length)
    (x : BitVec 32) (hn : n < j * 4 ∨ j * 4 + 4 ≤ n) : (updI32 bs j x)[n]? = bs[n]? := by
  rw [getElem?_updI32 hj, ite_eq_right (by omega)]

/-- Element `j`'s bytes are `x`'s. -/
theorem getElem?_updI32_self {bs : List Byte} {j k : Nat} (hj : j * 4 + 4 ≤ bs.length)
    (x : BitVec 32) (hk : k < 4) :
    (updI32 bs j x)[j * 4 + k]? = (encode (.int 32) (.int 32 (.val x)))[k]? := by
  rw [getElem?_updI32 hj, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- **A store inside an owned array**, through the lens: from a fact `Φ` on the state that gives
the write guard and that a write keeping the global part keeps, the array `ownArr q Perm.full bs`
and any framed `F`, a store of `v : t` at `q + d` inside the array leaves it holding the store's
bytes from `d`, the rest as it was; `Φ` and `F` are kept; no error. -/
theorem ltripleL_store_ownArr {q : Ptr} {bs : List Byte} {t : Ty} {d a : Nat} {v : Val}
    (ht : t.storable = true) (hv : t.admits v = true) (hd : d + t.storeSize ≤ bs.length)
    (hnw : q.off.toNat + bs.length < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) (q.add d) t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val (q.add d)) v a) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownArr q Perm.full bs ∗ F) r)
      (fun _ _ s _ r => Φ s ∧
        (ownArr q Perm.full (bs.take d ++ encode t v ++ bs.drop (d + t.storeSize)) ∗ F) r) QE D := by
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  have hL : (bs.take d ++ encode t v ++ bs.drop (d + t.storeSize)).length = bs.length := by
    simp only [List.length_append, List.length_take, length_encode, List.length_drop]; omega
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (store_localG_sub t (q.add d) v a ht hv (cellsIn q.blk q.off.toNat bs.length) ?_ Perm.full
      (arrCells q bs))
    (fun _ s _ => Φ s) (fun _ _ s _ => Φ s) (fun _ s _ h => hG s h)
    (fun _ _ s _ m' h hg => hkeep s m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro l ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [ho] at h2; omega, by rw [ho] at h3; omega⟩
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro _ o s hi res ⟨a, b, hj, ha, hg, hb⟩
    refine ⟨hg, b, a, hj.comm, ?_, ha⟩
    unfold ownArr; rw [hL]
    refine blockPt_congr hb fun l ⟨h1, h2, h3⟩ => ?_
    have hsp := getElem?_splice bs (encode t v) (by rw [length_encode]; exact hd) (l.2 - q.off.toNat)
    rw [length_encode] at hsp
    simp only [arrCells, hsp, ho]
    by_cases hc : d ≤ l.2 - q.off.toNat ∧ l.2 - q.off.toNat < d + t.storeSize
    · have hc' : cellsIn (q.add d).blk (q.off.toNat + d) t.storeSize l := ⟨h1, by omega, by omega⟩
      rw [ite_eq_left hc, ite_eq_left hc']
      congr 1; omega
    · have hc' : ¬ cellsIn (q.add d).blk (q.off.toNat + d) t.storeSize l :=
        fun ⟨_, h4, h5⟩ => hc ⟨by omega, by omega⟩
      rw [ite_eq_right hc, ite_eq_right hc']
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

theorem intBytes_cons {w : Nat} (y : BitVec w) (ys : List (BitVec w)) :
    intBytes w (y :: ys) = encode (.int w) (.int w (.val y)) ++ intBytes w ys := by
  simp [intBytes]

/-- The bytes of an integer array with element `i` set: the old bytes with the new element's
encoding in its place. -/
theorem intBytes_set {w : Nat} (x : BitVec w) :
    ∀ (xs : List (BitVec w)) {i : Nat} (_ : i < xs.length),
      intBytes w (xs.set i x) = (intBytes w xs).take (i * (Ty.int w).storeSize) ++
        encode (.int w) (.int w (.val x)) ++
          (intBytes w xs).drop (i * (Ty.int w).storeSize + (Ty.int w).storeSize)
  | [], _, hi => absurd hi (by simp)
  | y :: ys, 0, _ => by
    rw [List.set_cons_zero, intBytes_cons, intBytes_cons, Nat.zero_mul, List.take_zero,
      List.nil_append, Nat.zero_add, List.drop_left' (length_encode _ _)]
  | y :: ys, i + 1, hi => by
    have ih := intBytes_set x ys (i := i) (by simp at hi; omega)
    have he : (encode (.int w) (.int w (.val y))).length = (Ty.int w).storeSize := length_encode _ _
    rw [List.set_cons_succ, intBytes_cons, intBytes_cons, ih, Nat.succ_mul,
      List.take_append, List.drop_append, he,
      List.take_of_length_le (l := encode (.int w) (.int w (.val y))) (by rw [he]; omega),
      List.drop_of_length_le (l := encode (.int w) (.int w (.val y))) (by rw [he]; omega),
      Nat.add_sub_cancel, show i * (Ty.int w).storeSize + (Ty.int w).storeSize +
        (Ty.int w).storeSize - (Ty.int w).storeSize =
        i * (Ty.int w).storeSize + (Ty.int w).storeSize by omega]
    simp

/-- **A store of element `i` of an owned array of `iw` integers** (full permission): the array
holds `xs.set i x` after it; the fact `Φ` on the state, which gives the write guard and which a
write keeping the global part keeps, and the framed `F` are kept; no error. -/
theorem ltripleL_storeInt_ownInts {w : Nat} (hw : 0 < w) {q : Ptr} {xs : List (BitVec w)}
    {i a : Nat} {v : Val} {x : BitVec w} (hi : i < xs.length)
    (hnw : q.off.toNat + xs.length * (Ty.int w).storeSize < 2 ^ 64) (hv : v = .int w (.val x))
    (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) (q.add (i * (Ty.int w).storeSize))
      (Ty.int w).storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store (.int w) (.val (q.add (i * (Ty.int w).storeSize))) v a) :
        M Unit)
      (fun _ s _ r => Φ s ∧ (ownInts w q Perm.full xs ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownInts w q Perm.full (xs.set i x) ∗ F) r) QE D := by
  subst hv
  have hl := length_intBytes w xs
  have hd : i * (Ty.int w).storeSize + (Ty.int w).storeSize ≤ (intBytes w xs).length := by
    rw [hl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hst : (Ty.int w).storable = true := by simp [Ty.storable, hw]
  have h := ltripleL_store_ownArr (t := .int w) (v := .int w (.val x)) hst (by simp [Ty.admits]) hd (by rw [hl]; exact hnw) Φ hG hkeep
    F QE D
  rw [← intBytes_set x xs hi] at h
  exact h

end

end LLVM2Lean.IR.Own
