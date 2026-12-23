import LLVM2Lean.IR.Sound.Inst

/-!
# Constants (docs: types and values, "Values and their types"): `ConstOk`

A well-formed constant (`Const.wf`) of a sized type, whose `getelementptr` paths pass the signed
rule (`Const.gepSigned`, `Sound/Gaps.lean`), evaluates without `illFormed` to a value of its type: the
address table has every entity (`St.Ok`), and constant expressions are the instructions' value
operations (`Sound/Ops.lean`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {w : Who}

variable {m : Module} {n : Nat}

theorem allSized_iff {ts : List Ty} : Ty.allSized ts = true ↔ ∀ t ∈ ts, t.sized = true := by
  induction ts with
  | nil => simp [Ty.allSized]
  | cons t ts ih => simp [Ty.allSized, ih]

theorem tyList_eq (cs : List Const) : Const.tyList cs = cs.map Const.ty := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Const.tyList, ih]

theorem isScalar_sized {t : Ty} (h : t.isScalar = true) : t.sized = true := by
  cases t <;> simp_all [Ty.isScalar, Ty.sized]

/-- What evaluating a list of constants gives: values of their types, a literal its own value. -/
def ConstVal (c : Const) (v : Val) : Prop :=
  v.hasTy c.ty = true ∧ ∀ w k, c = .int w k → v = .int w (.val k)

theorem scalarOk_sized {op : CastOp} {fl : CastFlags} {a b : Ty} (h : op.scalarOk fl a b = true) :
    a.isScalar = true ∧ b.isScalar = true := by
  unfold CastOp.scalarOk at h
  split at h <;> simp_all [Ty.isScalar]

/-- The source and destination types of a legal conversion are sized. -/
theorem castOk_sized {op : CastOp} {fl : CastFlags} {src dst : Ty}
    (h : op.ok fl src dst = true) : src.sized = true ∧ dst.sized = true := by
  unfold CastOp.ok at h
  split at h
  · simp only [bitcastOk, Bool.and_eq_true] at h
    exact ⟨h.1.1.2, h.1.2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hn⟩, h⟩ := h
    have := scalarOk_sized h
    simp [Ty.sized, hn, this.1, this.2]
  · have := scalarOk_sized h
    exact ⟨isScalar_sized this.1, isScalar_sized this.2⟩

/-- A well-formed constant has a sized type. -/
theorem Const.wf_int_pos {c : Const} {w : Nat} (hw : c.wf m = true) (ht : c.ty = .int w) :
    (Ty.int w).sized = true := by
  rw [← ht]
  cases c with
  | int w' k => simpa [Const.wf, Const.ty, Ty.sized] using hw
  | poison t | undef t | zero t => simpa [Const.wf, Const.ty] using hw
  | bin op fl w' a b =>
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp [Const.ty, Ty.sized, hw.1.1.1.1.1]
  | cast op fl src dst c' =>
    simp only [Const.wf, Bool.and_eq_true] at hw
    exact (castOk_sized hw.1.1).2
  | _ => simp [Const.ty] at ht

theorem mapM_asIdx_eq : ∀ {cs : List Const}, Const.allInt m cs = true →
    ∀ {vs : List Val}, ListRel ConstVal cs vs →
    ∃ is : List ((w : Nat) × PVal w), vs.mapM Val.asIdx = pure is ∧
      ListRel (fun c r => SidxMatch c.sidx? r) cs is
  | [], _, [], .nil => ⟨[], rfl, .nil⟩
  | c :: cs, hint, v :: vs, .cons hcv hrel => by
    simp only [Const.allInt, Bool.and_eq_true] at hint
    obtain ⟨⟨-, hty⟩, hint⟩ := hint
    obtain ⟨w, hw⟩ : ∃ w, c.ty = .int w := by revert hty; cases c.ty <;> simp
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp (hw ▸ hcv.1)
    obtain ⟨is, his, hrel'⟩ := mapM_asIdx_eq hint hrel
    refine ⟨⟨w, x⟩ :: is, ?_, .cons ?_ hrel'⟩
    · simp only [List.mapM_cons, Val.asIdx, pure_bind, his]
    · intro k hk b hb
      cases c with
      | int w' k' =>
        simp only [Const.sidx?, Option.some.injEq] at hk
        have := hcv.2 w' k' rfl
        simp only [Val.int.injEq] at this
        obtain ⟨rfl, hx⟩ := this
        cases hx; cases hb
        simp [idx64, hk]
      | _ => simp [Const.sidx?] at hk

theorem ST.addrOf {what : String} {o : Option Ptr} (h : o.isSome = true) {P : St → Prop} :
    ST P (addrOf what o) (fun v s => v.hasTy .ptr = true ∧ P s) := by
  cases o with
  | some p => exact ST.pure _ fun _ h => ⟨rfl, h⟩
  | none => cases h

/-- **An assertion under which constants evaluate**: it gives `St.Ok` (constants read the address
table), and survives what a constant expression does to the state (a `ptrtoint` exposes a pointer,
`StG.expose`; an `inrange` `getelementptr` sets `tagged`). `Inv m n` is one (`ConstInv.inv`); module
initialisation uses another (`Sound/Run.lean`). -/
structure ConstInv (m : Module) where
  I : St → Prop
  ok : ∀ s, I s → St.Ok m s
  expose : ∀ s q, I s → I (s.expose q)
  tagged : ∀ s, I s → I { s with tagged := true }

/-- The state invariant at frame depth `n` is a `ConstInv`. -/
def ConstInv.inv (m : Module) (n : Nat) : ConstInv m where
  I := Inv m n
  ok _ h := h.1
  expose _ q h := h.expose q
  tagged _ h := ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6⟩, h.2⟩

mutual
theorem constOk_aux : ∀ (c : Const) (n : ConstInv m), c.wf m = true → c.ty.sized = true →
    c.gepSigned = true → ST n.I c.eval (fun v s => ConstVal c v ∧ n.I s)
  | .int w k, n, _, _, _ => by
    rw [Const.eval_int]; exact ST.pure _ fun _ h => ⟨⟨by simp [Const.ty, Val.hasTy], fun _ _ he => by
      cases he; rfl⟩, h⟩
  | .poison t, n, _, _, _ => by
    rw [Const.eval_poison]
    exact ST.pure _ fun _ h => ⟨⟨Val.poisonOf_hasTy t, fun _ _ he => by cases he⟩, h⟩
  | .undef t, n, _, _, _ => by
    rw [Const.eval_undef]
    exact ST.pure _ fun _ h => ⟨⟨Val.poisonOf_hasTy t, fun _ _ he => by cases he⟩, h⟩
  | .null _, n, _, _, _ => by
    rw [Const.eval_null]; exact ST.pure _ fun _ h => ⟨⟨rfl, fun _ _ he => by cases he⟩, h⟩
  | .zero t, n, _, _, _ => by
    rw [Const.eval_zero]
    exact ST.pure _ fun _ h => ⟨⟨Val.zeroOf_hasTy t, fun _ _ he => by cases he⟩, h⟩
  | .global g _, n, hw, _, _ => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    replace hw := hw.1
    simp only [Const.eval]
    refine ST.getAddrs.bind fun L => ST.intro fun s₀ ⟨hL, hs₀⟩ => ?_
    refine (ST.addrOf ?_).post fun v s ⟨hv, h⟩ =>
      ⟨⟨Typing.ptr_iff.mpr (Typing.ptr_iff.mp hv), fun _ _ he => by cases he⟩, h ▸ hs₀⟩
    rw [hL]; simp [Array.getElem?_eq_getElem ((n.ok _ hs₀).globals ▸ hw)]
  | .func f, n, hw, _, _ => by
    simp only [Const.wf, decide_eq_true_eq] at hw
    simp only [Const.eval]
    refine ST.getAddrs.bind fun L => ST.intro fun s₀ ⟨hL, hs₀⟩ => ?_
    refine (ST.addrOf ?_).post fun v s ⟨hv, h⟩ => ⟨⟨hv, fun _ _ he => by cases he⟩, h ▸ hs₀⟩
    rw [hL]; simp [Array.getElem?_eq_getElem ((n.ok _ hs₀).funcs ▸ hw)]
  | .extern d, n, hw, _, _ => by
    simp only [Const.wf, decide_eq_true_eq] at hw
    simp only [Const.eval]
    refine ST.getAddrs.bind fun L => ST.intro fun s₀ ⟨hL, hs₀⟩ => ?_
    refine (ST.addrOf ?_).post fun v s ⟨hv, h⟩ => ⟨⟨hv, fun _ _ he => by cases he⟩, h ▸ hs₀⟩
    rw [hL]; simp [Array.getElem?_eq_getElem ((n.ok _ hs₀).decls ▸ hw)]
  | .blockaddr f l, n, hw, _, _ => by
    simp only [Const.wf] at hw
    split at hw
    · rename_i fn hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [Const.eval]
      refine ST.getAddrs.bind fun L => ST.intro fun s₀ ⟨hL, hs₀⟩ => ?_
      refine (ST.addrOf ?_).post fun v s ⟨hv, h⟩ => ⟨⟨hv, fun _ _ he => by cases he⟩, h ▸ hs₀⟩
      rw [hL]; exact (n.ok _ hs₀).blocks f fn l hf hw.2
    · cases hw
  | .vec elt lanes, n, hw, _, hg => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hsc, hl⟩, hall⟩ := hw
    simp only [Const.gepSigned] at hg
    simp only [Const.eval]
    refine (constListOk_aux lanes n (fun c hc => ?_) hg).bind fun vs => ?_
    · have := (allOfTy_iff.mp hall) c hc
      exact ⟨this.1, this.2 ▸ isScalar_sized hsc⟩
    · refine ST.pure _ fun _ ⟨hrel, h⟩ => ⟨⟨?_, fun _ _ he => by cases he⟩, h⟩
      refine Typing.vec_iff.mpr ⟨vs, rfl, hrel.length_eq.symm, fun v hv => ?_⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨c, hc, hcv⟩ := hrel.getElem?_rev hi
      rw [← ((allOfTy_iff.mp hall) c (List.mem_of_getElem? hc)).2]; exact hcv.1
  | .arr elt elts, n, hw, _, hg => by
    simp only [Const.wf, Bool.and_eq_true] at hw
    obtain ⟨hsz, hall⟩ := hw
    simp only [Const.gepSigned] at hg
    simp only [Const.eval]
    refine (constListOk_aux elts n (fun c hc => ?_) hg).bind fun vs => ?_
    · have := (allOfTy_iff.mp hall) c hc
      exact ⟨this.1, this.2 ▸ hsz⟩
    · refine ST.pure _ fun _ ⟨hrel, h⟩ => ⟨⟨?_, fun _ _ he => by cases he⟩, h⟩
      refine Typing.arr_iff.mpr ⟨vs, rfl, hrel.length_eq.symm, fun v hv => ?_⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨c, hc, hcv⟩ := hrel.getElem?_rev hi
      rw [← ((allOfTy_iff.mp hall) c (List.mem_of_getElem? hc)).2]; exact hcv.1
  | .struct p fs, n, hw, hs, hg => by
    simp only [Const.wf] at hw
    simp only [Const.gepSigned] at hg
    simp only [Const.ty, Ty.sized, tyList_eq, allSized_iff, List.mem_map] at hs
    simp only [Const.eval]
    refine (constListOk_aux fs n (fun c hc => ⟨(allWf_iff.mp hw) c hc, hs _ ⟨c, hc, rfl⟩⟩) hg).bind
      fun vs => ?_
    refine ST.pure _ fun _ ⟨hrel, h⟩ => ⟨⟨?_, fun _ _ he => by cases he⟩, h⟩
    simp only [Const.ty, Val.hasTy, tyList_eq]
    rw [Typing.haveTys_iff]
    refine ⟨by simp [hrel.length_eq], fun i v t hv ht => ?_⟩
    obtain ⟨c, hc, hcv⟩ := hrel.getElem?_rev hv
    rw [List.getElem?_map, hc] at ht; cases ht
    exact hcv.1
  | .bin op fl w a b, n, hw, _, hg => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨hw0, -⟩, ha⟩, hta⟩, hb⟩, htb⟩ := hw
    simp only [Const.gepSigned, Bool.and_eq_true] at hg
    simp only [Const.eval]
    refine (constOk_aux a n ha (by rw [hta]; simp [Ty.sized, hw0]) hg.1).bind fun x => ?_
    refine ST.pure_pre fun hx => ?_
    refine (constOk_aux b n hb (by rw [htb]; simp [Ty.sized, hw0]) hg.2).bind fun y => ?_
    refine ST.pure_pre fun hy => ?_
    refine (ST.binOp op fl w (hta ▸ hx.1) (htb ▸ hy.1)).post fun v s ⟨hv, h⟩ =>
      ⟨⟨hv, fun _ _ he => by cases he⟩, h⟩
  | .cast op fl src dst c, n, hw, _, hg => by
    simp only [Const.wf, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨hok, hc⟩, htc⟩ := hw
    simp only [Const.gepSigned] at hg
    simp only [Const.eval]
    refine (constOk_aux c n hc (by rw [htc]; exact (castOk_sized hok).1) hg).bind fun x => ?_
    refine ST.pure_pre fun hx => ?_
    refine (ST.castVal_of n.expose hok (htc ▸ hx.1)).bind fun v => ST.pure_pre fun hv => ?_
    exact (ST.provRes #[] _ hv).post fun v s ⟨hv, h⟩ => ⟨⟨hv, fun _ _ he => by cases he⟩, h⟩
  | .gep fl t base idxs, n, hw, _, hg => by
    simp only [Const.wf, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨⟨-, hbw⟩, hbt⟩, hint⟩, -⟩, -⟩ := hw
    obtain ⟨bas, hbt⟩ : ∃ as, base.ty = .ptr as := by
      cases h : base.ty <;> simp [h] at hbt
      exact ⟨_, rfl⟩
    simp only [Const.gepSigned, Bool.and_eq_true] at hg
    obtain ⟨⟨hpath, hbg⟩, hig⟩ := hg
    simp only [Const.eval]
    refine (constOk_aux base n hbw (by rw [hbt]; rfl) hbg).bind fun bv => ?_
    refine ST.pure_pre fun hbv => ?_
    obtain ⟨q, hq⟩ := Typing.ptr_iff.mp (hbt ▸ hbv.1)
    rw [hq, Val.asPtr_ptr, pure_bind]
    refine (constListOk_aux idxs n (fun c hc => ?_) hig).bind fun vs => ?_
    · obtain ⟨hcw, w, hcw'⟩ := (allInt_iff.mp hint) c hc
      exact ⟨hcw, by rw [hcw']; exact Const.wf_int_pos hcw hcw'⟩
    refine ST.pure_pre fun hrel => ?_
    obtain ⟨is, his, hrel'⟩ := mapM_asIdx_eq hint hrel
    rw [his, pure_bind]
    refine (ST.gep fl t q is fun bits hbits => ?_).bind fun r => ?_
    rotate_left
    · split
      · refine (ST.modify (Q := fun _ s => n.I s) fun s hs => n.tagged s hs).bind fun _ =>
            ST.pure _ fun _ h => ⟨⟨rfl, fun _ _ he => by cases he⟩, h⟩
      · exact ST.pure _ fun _ h => ⟨⟨rfl, fun _ _ he => by cases he⟩, h⟩
    have hr := (gepBits_rel hrel' hbits).drop_one
    rw [← List.map_drop] at hr
    exact walkOk_of_pathS t _ _ hpath (by simpa using hr)
theorem constListOk_aux : ∀ (cs : List Const) (n : ConstInv m),
    (∀ c ∈ cs, c.wf m = true ∧ c.ty.sized = true) → Const.gepSignedList cs = true →
    ST n.I (Const.evalList cs) (fun vs s => ListRel ConstVal cs vs ∧ n.I s)
  | [], n, _, _ => by
    simp only [Const.evalList]; exact ST.pure _ fun _ h => ⟨.nil, h⟩
  | c :: cs, n, h, hg => by
    simp only [Const.gepSignedList, Bool.and_eq_true] at hg
    simp only [Const.evalList]
    refine (constOk_aux c n (h c (List.mem_cons_self ..)).1 (h c (List.mem_cons_self ..)).2 hg.1).bind
      fun v => ST.pure_pre fun hv => ?_
    refine (constListOk_aux cs n (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) hg.2).bind
      fun vs => ?_
    exact ST.pure _ fun _ ⟨h1, h2⟩ => ⟨.cons hv h1, h2⟩
end

/-- **Constants evaluate to values of their types, without `illFormed`** (`ConstOk`). -/
theorem constOk : ConstOk m := fun c n hw hs hg =>
  (constOk_aux c (ConstInv.inv m n) hw hs hg).post fun _ _ ⟨h1, h2⟩ => ⟨h1.1, h2⟩

end LLVM2Lean.IR.Sound
