import LLVM2Lean.IR.Sound.Gaps
import LLVM2Lean.IR.Memory.DecodeTy

/-!
# Typed values

(docs: reading a module, "The checker is sound"; types and values, "Values and their types")

The value layer under the typing `Val.hasTy`: inversion lemmas (a value of an integer, pointer,
vector or aggregate type has that shape), and the bridges and operations of `IR/Value/*` on typed
values: they raise no `illFormed`, and their results have the expected types. These are the
leaves of the per-instruction lemmas (`Sound/Inst.lean`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

/-! ## Inversion -/

namespace Typing

variable {v : Val} {vs : List Val} {w n : Nat} {t : Ty} {ts : List Ty}

theorem int_iff : v.hasTy (.int w) = true ↔ ∃ x, v = .int w x := by
  constructor
  · intro h
    cases v with
    | int w' x => simp only [Val.hasTy, beq_iff_eq] at h; subst h; exact ⟨x, rfl⟩
    | _ => simp [Val.hasTy] at h
  · rintro ⟨x, rfl⟩; simp [Val.hasTy]

theorem fp_iff {f : FTy} : v.hasTy (.fp f) = true ↔ ∃ x, v = .int f.width x := by
  constructor
  · intro h
    cases v with
    | int w' x => simp only [Val.hasTy, beq_iff_eq] at h; subst h; exact ⟨x, rfl⟩
    | _ => simp [Val.hasTy] at h
  · rintro ⟨x, rfl⟩; simp [Val.hasTy]

theorem ptr_iff {as : AddrSpace} : v.hasTy (.ptr as) = true ↔ ∃ p, v = .ptr p := by
  cases v <;> simp [Val.hasTy]

theorem void_iff : v.hasTy .void = true ↔ v = .unit := by
  cases v <;> simp [Val.hasTy]

theorem byte_iff : v.hasTy (.byte w) = true ↔ ∃ bs, v = .byte bs ∧ bs.length = (w + 7) / 8 := by
  cases v <;> simp [Val.hasTy]

theorem allHaveTy_iff : Val.allHaveTy vs t = true ↔ ∀ v ∈ vs, v.hasTy t = true :=
  Val.allHaveTy_iff

theorem vec_iff : v.hasTy (.vec n t) = true ↔
    ∃ vs, v = .vec vs ∧ vs.length = n ∧ ∀ x ∈ vs, x.hasTy t = true := by
  cases v <;> simp [Val.hasTy, allHaveTy_iff]

theorem arr_iff : v.hasTy (.arr n t) = true ↔
    ∃ vs, v = .agg vs ∧ vs.length = n ∧ ∀ x ∈ vs, x.hasTy t = true := by
  cases v <;> simp [Val.hasTy, allHaveTy_iff]

theorem struct_iff {p : Bool} : v.hasTy (.struct p ts) = true ↔
    ∃ vs, v = .agg vs ∧ Val.haveTys vs ts = true := by
  cases v <;> simp [Val.hasTy]

theorem haveTys_length : ∀ {vs : List Val} {ts : List Ty}, Val.haveTys vs ts = true →
    vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Val.haveTys, Bool.and_eq_true] at h
    simp [haveTys_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.haveTys] at h

theorem haveTys_iff : Val.haveTys vs ts = true ↔
    vs.length = ts.length ∧ ∀ (i : Nat) (v : Val) (t : Ty), vs[i]? = some v → ts[i]? = some t →
      v.hasTy t = true := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp [Val.haveTys]
  | cons v vs ih =>
    cases ts with
    | nil => simp [Val.haveTys]
    | cons t ts =>
      simp only [Val.haveTys, Bool.and_eq_true, ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hv, hl, h⟩
        refine ⟨hl, fun i v' t' h1 h2 => ?_⟩
        cases i with
        | zero => simp at h1 h2; subst h1 h2; exact hv
        | succ i => exact h i v' t' (by simpa using h1) (by simpa using h2)
      · rintro ⟨hl, h⟩
        exact ⟨h 0 v t rfl rfl, hl, fun i v' t' h1 h2 => h (i + 1) v' t' (by simpa using h1)
          (by simpa using h2)⟩

theorem haveTys_append {xs ys : List Val} {ts us : List Ty} (h : Val.haveTys xs ts = true)
    (h' : Val.haveTys ys us = true) : Val.haveTys (xs ++ ys) (ts ++ us) = true :=
  Val.haveTys_append h h'

theorem haveTys_take : ∀ {vs : List Val} {ts : List Ty} (k : Nat), Val.haveTys vs ts = true →
    Val.haveTys (vs.take k) (ts.take k) = true
  | [], [], _, _ => by simp [Val.haveTys]
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: _, _ :: _, k + 1, h => by
    simp only [Val.haveTys, Bool.and_eq_true] at h
    simp [Val.haveTys, h.1, haveTys_take k h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Val.haveTys] at h

end Typing

/-! ## What memory accepts -/

mutual
/-- A value of type `t` is admitted by `t` (`store`'s check). -/
theorem admits_of_hasTy : ∀ (t : Ty) (v : Val), v.hasTy t = true → t.admits v = true
  | .void, .unit, _ => rfl
  | .int w, .int w' _, h => by simp [Val.hasTy, Ty.admits] at h ⊢; exact h
  | .fp f, .int w' _, h => by simp [Val.hasTy, Ty.admits] at h ⊢; exact h
  | .ptr _, .ptr _, _ => rfl
  | .byte _, .byte _, h => by simpa [Val.hasTy, Ty.admits] using h
  | .vec n t, .vec vs, h => by
    simp only [Val.hasTy, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h.1, admits_all t vs h.2⟩
  | .arr n t, .agg vs, h => by
    simp only [Val.hasTy, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h.1, admits_all t vs h.2⟩
  | .struct _ ts, .agg vs, h => by
    simp only [Val.hasTy] at h
    simp only [Ty.admits]
    exact admits_fields ts vs h
  | .void, .int .., h | .void, .ptr _, h | .void, .byte _, h | .void, .vec _, h | .void, .agg _, h
  | .int _, .ptr _, h | .int _, .byte _, h | .int _, .vec _, h | .int _, .agg _, h
  | .int _, .unit, h | .byte _, .int .., h | .byte _, .ptr _, h | .byte _, .vec _, h
  | .byte _, .agg _, h | .byte _, .unit, h | .fp _, .ptr _, h | .fp _, .byte _, h
  | .fp _, .vec _, h | .fp _, .agg _, h | .fp _, .unit, h | .ptr _, .int .., h
  | .ptr _, .byte _, h | .ptr _, .vec _, h | .ptr _, .agg _, h | .ptr _, .unit, h
  | .vec .., .int .., h | .vec .., .ptr _, h | .vec .., .byte _, h | .vec .., .agg _, h
  | .vec .., .unit, h | .arr .., .int .., h | .arr .., .ptr _, h | .arr .., .byte _, h
  | .arr .., .vec _, h | .arr .., .unit, h | .struct .., .int .., h | .struct .., .ptr _, h
  | .struct .., .byte _, h | .struct .., .vec _, h | .struct .., .unit, h => by simp [Val.hasTy] at h
theorem admits_all (t : Ty) : ∀ (vs : List Val), Val.allHaveTy vs t = true →
    vs.all (Ty.admits t) = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [Val.allHaveTy, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨admits_of_hasTy t v h.1, admits_all t vs h.2⟩
theorem admits_fields : ∀ (ts : List Ty) (vs : List Val), Val.haveTys vs ts = true →
    Ty.admitsFields ts vs = true
  | [], [], _ => rfl
  | t :: ts, v :: vs, h => by
    simp only [Val.haveTys, Bool.and_eq_true] at h
    simp only [Ty.admitsFields, Bool.and_eq_true]
    exact ⟨admits_of_hasTy t v h.1, admits_fields ts vs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.haveTys] at h
end

/-! ## Type-preserving maps -/

/-- `v'` has every type `v` has: what poisoning a value and applying metadata keep. -/
def SameTy (v v' : Val) : Prop := ∀ t, v.hasTy t = true → v'.hasTy t = true

namespace SameTy

theorem refl (v : Val) : SameTy v v := fun _ h => h
theorem trans {a b c : Val} (h₁ : SameTy a b) (h₂ : SameTy b c) : SameTy a c :=
  fun t h => h₂ t (h₁ t h)

theorem int {w : Nat} (x y : PVal w) : SameTy (.int w x) (.int w y) := fun t h => by
  cases t <;> simp_all [Val.hasTy]

theorem ptr (p q : PPtr) : SameTy (.ptr p) (.ptr q) := fun t h => by
  cases t <;> simp_all [Val.hasTy]

theorem byte {bs bs' : List Byte} (hl : bs'.length = bs.length) : SameTy (.byte bs) (.byte bs') :=
  fun t h => by cases t <;> simp_all [Val.hasTy]

theorem allHaveTy {vs vs' : List Val} (h : ListRel SameTy vs vs') {t : Ty}
    (hv : Val.allHaveTy vs t = true) : Val.allHaveTy vs' t = true := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [Val.allHaveTy, Bool.and_eq_true] at hv ⊢
    exact ⟨hx _ hv.1, ih hv.2⟩

theorem haveTys {vs vs' : List Val} (h : ListRel SameTy vs vs') :
    ∀ {ts : List Ty}, Val.haveTys vs ts = true → Val.haveTys vs' ts = true := by
  induction h with
  | nil => intro ts h; exact h
  | cons hx _ ih =>
    intro ts hv
    cases ts with
    | nil => simp [Val.haveTys] at hv
    | cons t ts =>
      simp only [Val.haveTys, Bool.and_eq_true] at hv ⊢
      exact ⟨hx _ hv.1, ih hv.2⟩

theorem vec {vs vs' : List Val} (h : ListRel SameTy vs vs') : SameTy (.vec vs) (.vec vs') :=
  fun t ht => by
    cases t with
    | vec n t =>
      simp only [Val.hasTy, Bool.and_eq_true, beq_iff_eq] at ht ⊢
      exact ⟨h.length_eq ▸ ht.1, allHaveTy h ht.2⟩
    | _ => simp [Val.hasTy] at ht

theorem agg {vs vs' : List Val} (h : ListRel SameTy vs vs') : SameTy (.agg vs) (.agg vs') :=
  fun t ht => by
    cases t with
    | arr n t =>
      simp only [Val.hasTy, Bool.and_eq_true, beq_iff_eq] at ht ⊢
      exact ⟨h.length_eq ▸ ht.1, allHaveTy h ht.2⟩
    | struct p ts => simp only [Val.hasTy] at ht ⊢; exact haveTys h ht
    | _ => simp [Val.hasTy] at ht

end SameTy

mutual
theorem poisonInts_sameTy : ∀ v : Val, SameTy v v.poisonInts
  | .int w x => SameTy.int x _
  | .vec vs => by simp only [Val.poisonInts]; exact SameTy.vec (poisonIntsList_sameTy vs)
  | .agg vs => by simp only [Val.poisonInts]; exact SameTy.agg (poisonIntsList_sameTy vs)
  | .ptr _ => SameTy.refl _
  | .byte _ => SameTy.refl _
  | .unit => SameTy.refl _
theorem poisonIntsList_sameTy : ∀ vs : List Val, ListRel SameTy vs (Val.poisonIntsList vs)
  | [] => .nil
  | v :: vs => .cons (poisonInts_sameTy v) (poisonIntsList_sameTy vs)
end

/-! ## Throwing in `M` -/

theorem ST.throwThe {α : Type} {P : St → Prop} {Q : α → St → Prop} {e : Outcome}
    (h : NotIll e) : ST P (throwThe Outcome e : M α) Q :=
  ST.throw (α := α) h

/-! ## Value metadata -/

theorem ST.applyLeaf {P : St → Prop} (md : ValMd) (v : Val) :
    ST P (md.applyLeaf v) (fun v' s => SameTy v v' ∧ P s) := by
  unfold ValMd.applyLeaf
  split
  · rename_i w x
    split
    · split
      · exact ST.pure _ fun s hs => ⟨SameTy.refl _, hs⟩
      · exact ST.pure _ fun s hs => ⟨SameTy.int _ _, hs⟩
    · exact ST.pure _ fun s hs => ⟨SameTy.refl _, hs⟩
  · rename_i p
    refine (ST.fixedR p).bind fun k => ?_
    refine ST.intro fun s₀ hs₀ => ?_
    split
    · split
      · exact ST.pure _ fun s h => ⟨SameTy.ptr _ _, h ▸ hs₀⟩
      · split <;> exact ST.pure _ fun s h => ⟨SameTy.ptr _ _, h ▸ hs₀⟩
    · exact ST.pure _ fun s h => ⟨SameTy.ptr _ _, h ▸ hs₀⟩
  · exact ST.pure _ fun s hs => ⟨SameTy.refl _, hs⟩

theorem ST.applyPoison {P : St → Prop} (md : ValMd) (v : Val) :
    ST P (md.applyPoison v) (fun v' s => SameTy v v' ∧ P s) := by
  unfold ValMd.applyPoison
  split
  · rename_i vs
    refine (ST.mapM_list P SameTy fun x _ => ST.applyLeaf md x).bind fun vs' => ?_
    exact ST.pure _ fun s ⟨h, hs⟩ => ⟨SameTy.vec h, hs⟩
  · exact ST.applyLeaf md _

theorem ST.noundefCheck {P : St → Prop} (md : ValMd) (v₀ v' : Val) :
    ST (fun s => SameTy v₀ v' ∧ P s)
      (if (md.noundef && v'.hasPoison) = true then
        (IR.ub "!noundef: the loaded value is poison" >>= fun (_ : PUnit) => (Pure.pure v' : M Val))
       else Pure.pure v') (fun v'' s => SameTy v₀ v'' ∧ P s) := by
  split
  · exact (ST.ub _).bind fun _ => ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h

/-- `nofpclass` makes leaves poison and keeps every type. -/
theorem SameTy.noFPClass (c : Option (FTy × BitVec 10)) (v : Val) :
    SameTy v (Val.noFPClass c v) := by
  rcases c with _ | ⟨f, mask⟩
  · exact SameTy.refl _
  · have leaf : ∀ u, SameTy u (noFPClassLeaf f mask u) := by
      intro u
      unfold noFPClassLeaf
      split
      · split
        · split
          · exact SameTy.int _ _
          · exact SameTy.refl _
        · exact SameTy.refl _
      · exact SameTy.refl _
    cases v with
    | vec vs =>
      have : ∀ us : List Val, ListRel SameTy us (us.map (noFPClassLeaf f mask)) := by
        intro us
        induction us with
        | nil => exact .nil
        | cons a as ih => exact .cons (leaf a) ih
      exact SameTy.vec (this vs)
    | _ => exact leaf _

theorem ST.mdApply {P : St → Prop} (md : ValMd) (v : Val) :
    ST P (md.apply v) (fun v' s => SameTy v v' ∧ P s) := by
  unfold ValMd.apply
  dsimp only
  have hn := SameTy.noFPClass md.nofpclass v
  revert hn
  generalize Val.noFPClass md.nofpclass v = u
  intro hn
  split
  · rename_i vs
    refine (ST.mapM_list P SameTy fun x _ => ST.applyLeaf md x).bind fun vs' => ?_
    rw [pure_bind]
    exact (ST.noundefCheck md _ _).pre fun s ⟨h, hs⟩ => ⟨hn.trans (SameTy.vec h), hs⟩
  · exact (ST.applyLeaf md _).bind fun v' =>
      (ST.noundefCheck md v v').pre fun s ⟨h, hs⟩ => ⟨hn.trans h, hs⟩

end LLVM2Lean.IR.Sound
