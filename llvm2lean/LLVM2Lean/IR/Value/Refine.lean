import LLVM2Lean.IR.Value.Dyn

/-!
# Refinement of UB-checked steps on dynamic values

(docs: types and values, "Refinement of values"; refinement, "Block injections")

The per-op facts of `Int.lean` (`eval_mono`, `UB_anti`) lifted to the instruction steps on `Val`,
scalars and vectors alike. The statement is the shape of Alive2's refinement (PLDI'21 §5.1, Fig. 4;
the checks of `tools/transform.cpp:689-692` for UB, `:727-734` for poison, `:749-750` for values),
the one FVM's `SemM.RefinedBy` uses for result values (docs: refinement, "The relation for LLVM"):
for source operands refined to target operands,

* the source step is immediate UB (then anything the target does is allowed), or
* both steps fail with the same non-UB outcome (an `illFormed` shape mismatch, which refinement
  preserves since it relates values of the same shape), or
* both succeed and the target's result refines the source's.

This is `ExRefines`, closed under bind (`ExRefines.bind`). It is what makes "undef → poison" and
"every `freeze` choice" sound for a whole instruction, not just for its value function.
-/

namespace LLVM2Lean.IR
open FVM

open PVal

/-- Outcome-level refinement of two runs in `Except Outcome`, relating results by `R`. -/
inductive ExRefines {α β : Type} (R : α → β → Prop) : Except Outcome α → Except Outcome β → Prop
  /-- Source UB: any target behaviour. -/
  | ub (why : String) (t : Except Outcome β) : ExRefines R (.error (.ub why)) t
  /-- The same non-UB outcome on both sides. -/
  | err (e : Outcome) : ExRefines R (.error e) (.error e)
  /-- Both succeed, with related results. -/
  | ok {a : α} {b : β} : R a b → ExRefines R (.ok a) (.ok b)

namespace ExRefines

variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem pure {a : α} {b : β} (h : R a b) : ExRefines R (Pure.pure a) (Pure.pure b) := .ok h

/-- Refinement is closed under bind: related runs followed by continuations that map related
results to related runs. -/
theorem bind {x : Except Outcome α} {y : Except Outcome β} {f : α → Except Outcome γ}
    {g : β → Except Outcome δ} (h : ExRefines R x y) (hf : ∀ a b, R a b → ExRefines S (f a) (g b)) :
    ExRefines S (x >>= f) (y >>= g) := by
  cases h with
  | ub why t => exact .ub why _
  | err e => exact .err e
  | ok hab => exact hf _ _ hab

theorem map {x : Except Outcome α} {y : Except Outcome β} {f : α → γ} {g : β → δ}
    (h : ExRefines R x y) (hf : ∀ a b, R a b → S (f a) (g b)) : ExRefines S (f <$> x) (g <$> y) := by
  cases h with
  | ub why t => exact .ub why _
  | err e => exact .err e
  | ok hab => exact .ok (hf _ _ hab)

theorem imp {R' : α → β → Prop} {x : Except Outcome α} {y : Except Outcome β}
    (h : ExRefines R x y) (hR : ∀ a b, R a b → R' a b) : ExRefines R' x y := by
  cases h with
  | ub why t => exact .ub why _
  | err e => exact .err e
  | ok hab => exact .ok (hR _ _ hab)

/-- The same run on both sides refines itself when `R` is reflexive on its results. -/
theorem refl {x : Except Outcome α} {R : α → α → Prop} (hR : ∀ a, R a a) : ExRefines R x x := by
  cases x with
  | error e => exact .err e
  | ok a => exact .ok (hR a)

end ExRefines

variable {w : Nat}

/-! ## Typed steps -/

/-- The UB-checked binary step refines (`IBinOp.ubDec_or_refines` on outcomes). -/
theorem IBinOp.run_refines (op : IBinOp) (fl : IFlags) {a a' b b' : PVal w} (ha : a ⊑ a')
    (hb : b ⊑ b') : ExRefines PVal.Refines (op.run (m := Except Outcome) fl a b) (op.run fl a' b') := by
  by_cases h : op.ubDec a b
  · simp only [IBinOp.run, h, ite_true]; exact .ub _ _
  · rcases op.ubDec_or_refines fl ha hb with h'' | ⟨h', hr⟩
    · exact absurd h'' h
    · simp only [IBinOp.run, h, h', Bool.false_eq_true, ite_false]; exact .ok hr

/-- The UB-checked vector step refines. -/
theorem IBinOp.runLanes_refines (op : IBinOp) (fl : IFlags) {as as' bs bs' : List (PVal w)}
    (ha : PVal.LanesRefine as as') (hb : PVal.LanesRefine bs bs') :
    ExRefines PVal.LanesRefine (op.runLanes (m := Except Outcome) fl as bs) (op.runLanes fl as' bs') := by
  by_cases h : op.ubDecLanes as bs
  · simp only [IBinOp.runLanes, h, ite_true]; exact .ub _ _
  · rcases op.ubDecLanes_or_refines fl ha hb with h'' | ⟨h', hr⟩
    · exact absurd h'' h
    · simp only [IBinOp.runLanes, h, h', Bool.false_eq_true, ite_false]; exact .ok hr

/-! ## Reading operands -/

/-- Reading a refined operand: the same shape check, refined bits. -/
theorem Val.asInt_refines {v v' : Val} (h : v ⊑ v') :
    ExRefines PVal.Refines (Val.asInt (m := Except Outcome) w v) (Val.asInt w v') := by
  cases h with
  | @int w' a b hab =>
    by_cases hw : w' = w
    · subst hw; simp only [Val.asInt_int]; exact .ok hab
    · simp only [Val.asInt, hw, dite_false]; exact .err _
  | ptr _ | byte _ | vec _ | agg _ | unit => exact .err _

/-- Mapping a refining step over related lists refines, element-wise. -/
theorem ExRefines.mapM {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → Except Outcome γ} {g : β → Except Outcome δ} (hf : ∀ a b, R a b → ExRefines S (f a) (g b)) :
    ∀ {as bs}, ListRel R as bs → ExRefines (ListRel S) (as.mapM f) (bs.mapM g)
  | _, _, .nil => .ok .nil
  | _, _, .cons h hs => by
    simp only [List.mapM_cons]
    exact (hf _ _ h).bind fun _ _ h₁ => (ExRefines.mapM hf hs).bind fun _ _ h₂ => .ok (.cons h₁ h₂)

theorem Val.mapM_asInt_refines {vs vs' : List Val} (h : ListRel Val.Refines vs vs') :
    ExRefines PVal.LanesRefine (vs.mapM (Val.asInt (m := Except Outcome) w)) (vs'.mapM (Val.asInt w)) :=
  ExRefines.mapM (fun _ _ h => Val.asInt_refines h) h

/-! ## Instructions on `Val` -/

/-- A lane-count guard: both sides take the same branch, since refinement preserves lengths. -/
theorem ExRefines.ite {α β : Type} {R : α → β → Prop} {c c' : Prop} [Decidable c] [Decidable c']
    (hc : c ↔ c') {x : Except Outcome α} {y : Except Outcome β} (h : ExRefines R x y) (what : String) :
    ExRefines R (if c then x else throwIllFormed what) (if c' then y else throwIllFormed what) := by
  by_cases h' : c
  · simp only [h', hc.mp h', ite_true]; exact h
  · have : ¬ c' := fun h'' => h' (hc.mpr h'')
    simp only [h', this, ite_false, throwIllFormed]; exact .err _

/-- **The binary instruction on `Val` refines**, scalars and vectors alike: refining the operands,
the source is UB, or both fail alike, or the target's result refines the source's. -/
theorem Val.binOp_refines (op : IBinOp) (fl : IFlags) {v₁ v₁' v₂ v₂' : Val} (h₁ : v₁ ⊑ v₁')
    (h₂ : v₂ ⊑ v₂') :
    ExRefines Val.Refines (Val.binOp (m := Except Outcome) op fl w v₁ v₂) (Val.binOp op fl w v₁' v₂') := by
  have scalar : ∀ {u₁ u₁' u₂ u₂' : Val}, u₁ ⊑ u₁' → u₂ ⊑ u₂' →
      ExRefines Val.Refines
        (do return Val.int w (← op.run (m := Except Outcome) fl (← u₁.asInt w) (← u₂.asInt w)))
        (do return Val.int w (← op.run (m := Except Outcome) fl (← u₁'.asInt w) (← u₂'.asInt w))) :=
    fun h₁ h₂ => (Val.asInt_refines h₁).bind fun _ _ ha => (Val.asInt_refines h₂).bind
      fun _ _ hb => (op.run_refines fl ha hb).bind fun _ _ hr => .ok (.int hr)
  cases h₁ with
  | vec hs₁ =>
    cases h₂ with
    | vec hs₂ =>
      simp only [Val.binOp, Val.asIntLanes]
      exact (Val.mapM_asInt_refines hs₁).bind fun _ _ ha => (Val.mapM_asInt_refines hs₂).bind
        fun _ _ hb => ExRefines.ite (by rw [ha.length_eq, hb.length_eq])
          ((op.runLanes_refines fl ha hb).bind fun _ _ hr => .ok (Val.refines_ofLanes hr)) _
    | int h => exact scalar (.vec hs₁) (.int h)
    | ptr h => exact scalar (.vec hs₁) (.ptr h)
    | byte h => exact scalar (.vec hs₁) (.byte h)
    | agg h => exact scalar (.vec hs₁) (.agg h)
    | unit => exact scalar (.vec hs₁) .unit
  | int h => exact scalar (.int h) h₂
  | ptr h => exact scalar (.ptr h) h₂
  | byte h => exact scalar (.byte h) h₂
  | agg h => exact scalar (.agg h) h₂
  | unit => exact scalar .unit h₂

/-- `icmp` on `Val` refines (it has no UB). -/
theorem Val.icmp_refines (p : ICmpPred) (s : Bool) {v₁ v₁' v₂ v₂' : Val} (h₁ : v₁ ⊑ v₁')
    (h₂ : v₂ ⊑ v₂') :
    ExRefines Val.Refines (Val.icmp (m := Except Outcome) p s w v₁ v₂) (Val.icmp p s w v₁' v₂') := by
  have scalar : ∀ {u₁ u₁' u₂ u₂' : Val}, u₁ ⊑ u₁' → u₂ ⊑ u₂' →
      ExRefines Val.Refines
        (do return Val.int 1 (p.eval s (← u₁.asInt (m := Except Outcome) w) (← u₂.asInt w)))
        (do return Val.int 1 (p.eval s (← u₁'.asInt (m := Except Outcome) w) (← u₂'.asInt w))) :=
    fun h₁ h₂ => (Val.asInt_refines h₁).bind fun _ _ ha => (Val.asInt_refines h₂).bind
      fun _ _ hb => .ok (.int (p.eval_mono s ha hb))
  cases h₁ with
  | vec hs₁ =>
    cases h₂ with
    | vec hs₂ =>
      simp only [Val.icmp, Val.asIntLanes]
      exact (Val.mapM_asInt_refines hs₁).bind fun _ _ ha => (Val.mapM_asInt_refines hs₂).bind
        fun _ _ hb => ExRefines.ite (by rw [ha.length_eq, hb.length_eq])
          (.ok (Val.refines_ofLanes (p.evalLanes_mono s ha hb))) _
    | int h => exact scalar (.vec hs₁) (.int h)
    | ptr h => exact scalar (.vec hs₁) (.ptr h)
    | byte h => exact scalar (.vec hs₁) (.byte h)
    | agg h => exact scalar (.vec hs₁) (.agg h)
    | unit => exact scalar (.vec hs₁) .unit
  | int h => exact scalar (.int h) h₂
  | ptr h => exact scalar (.ptr h) h₂
  | byte h => exact scalar (.byte h) h₂
  | agg h => exact scalar (.agg h) h₂
  | unit => exact scalar .unit h₂

/-- An integer conversion on `Val` refines. -/
theorem Val.cast_refines (op : CastOp) (fl : CastFlags) (v : Nat) {u u' : Val} (h : u ⊑ u') :
    ExRefines Val.Refines (Val.cast (m := Except Outcome) op fl w v u) (Val.cast op fl w v u') := by
  have scalar : ∀ {u u' : Val}, u ⊑ u' →
      ExRefines Val.Refines (do return Val.int v (op.eval fl v (← u.asInt (m := Except Outcome) w)))
        (do return Val.int v (op.eval fl v (← u'.asInt (m := Except Outcome) w))) :=
    fun h => (Val.asInt_refines h).bind fun _ _ ha => .ok (.int (op.eval_mono fl v ha))
  cases h with
  | vec hs =>
    simp only [Val.cast, Val.asIntLanes]
    exact (Val.mapM_asInt_refines hs).bind fun _ _ ha =>
      .ok (Val.refines_ofLanes (op.evalLanes_mono fl v ha))
  | int h => exact scalar (.int h)
  | ptr h => exact scalar (.ptr h)
  | byte h => exact scalar (.byte h)
  | agg h => exact scalar (.agg h)
  | unit => exact scalar .unit

/-- `select` on an `i1` condition refines, given that the target's arms have the arms' type `t`
(needed only when the source condition is poison: the source result is then `poisonOf t`, which
is below every value of type `t`, `Val.poisonOf_refines`). -/
theorem Val.select1_refines (t : Ty) {c c' a a' b b' : Val} (hc : c ⊑ c') (ha : a ⊑ a')
    (hb : b ⊑ b') (hta : a'.hasTy t = true) (htb : b'.hasTy t = true) :
    ExRefines Val.Refines (Val.select1 (m := Except Outcome) t c a b) (Val.select1 t c' a' b') :=
  (Val.asInt_refines hc).bind fun x x' hx => .ok <| by
    rcases hx with rfl | rfl
    · cases x' with
      | poison => exact Val.poisonOf_refines _ _ (Val.poisonOf_hasTy t)
      | val y =>
        simp only [PVal.selectWith]
        split
        · exact Val.poisonOf_refines _ _ hta
        · exact Val.poisonOf_refines _ _ htb
    · cases x with
      | poison => exact Val.Refines.refl _
      | val y => simp only [PVal.selectWith]; split <;> assumption

/-- Reading a refined vector operand: the same shape check, refined lanes. -/
theorem Val.asVec_refines {v v' : Val} (h : v ⊑ v') :
    ExRefines (ListRel Val.Refines) (Val.asVec (m := Except Outcome) v) (Val.asVec v') := by
  cases h with
  | vec h => exact .ok h
  | int _ | ptr _ | byte _ | agg _ | unit => exact .err _

/-- Lane refinement together with the target lanes' type. -/
theorem ListRel.refines_hasTy {t : Ty} : ∀ {as as' : List Val}, ListRel Val.Refines as as' →
    Val.allHaveTy as' t = true →
      ListRel (fun (a a' : Val) => Val.Refines a a' ∧ a'.hasTy t = true) as as'
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, ht => by
    simp only [Val.allHaveTy, Bool.and_eq_true] at ht
    exact .cons ⟨h, ht.1⟩ (ListRel.refines_hasTy hs ht.2)

/-- `select` refines, for an `i1` condition or lane-wise for a vector condition, given that the
target arms have the arms' type `t` (`select1_refines`). -/
theorem Val.select_refines (t : Ty) {c c' a a' b b' : Val} (hc : c ⊑ c') (ha : a ⊑ a')
    (hb : b ⊑ b') (hta : a'.hasTy t = true) (htb : b'.hasTy t = true) :
    ExRefines Val.Refines (Val.select (m := Except Outcome) t c a b) (Val.select t c' a' b') := by
  cases hc with
  | vec hcs =>
    cases ha with
    | vec has =>
      cases hb with
      | vec hbs =>
        obtain ⟨n, elt, rfl⟩ : ∃ n elt, t = .vec n elt := by cases t <;> simp_all [Val.hasTy]
        simp only [Val.hasTy, Bool.and_eq_true] at hta htb
        have hl := ListRel.zip hcs
          (ListRel.zip (ListRel.refines_hasTy has hta.2) (ListRel.refines_hasTy hbs htb.2))
        simp only [Val.select, Val.asVec]
        refine ExRefines.ite (by rw [hcs.length_eq, has.length_eq, hbs.length_eq]) ?_ _
        refine ExRefines.map (ExRefines.mapM ?_ hl) fun _ _ h => .vec h
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨h₁, ⟨h₂, ht₂⟩, ⟨h₃, ht₃⟩⟩
        exact Val.select1_refines _ h₁ h₂ h₃ ht₂ ht₃
      | int _ | ptr _ | byte _ | agg _ | unit => exact .err _
    | int _ | ptr _ | byte _ | agg _ | unit => exact .err _
  | int h => exact Val.select1_refines t (.int h) ha hb hta htb
  | ptr h => exact Val.select1_refines t (.ptr h) ha hb hta htb
  | byte h => exact Val.select1_refines t (.byte h) ha hb hta htb
  | agg h => exact Val.select1_refines t (.agg h) ha hb hta htb
  | unit => exact Val.select1_refines t .unit ha hb hta htb

/-- A UB position (`br`, `switch`): the source is UB, or both read the same defined bits. -/
theorem Val.asCond_refines (why : String) {c c' : Val} (h : c ⊑ c') :
    ExRefines Eq (Val.asCond (m := Except Outcome) w why c) (Val.asCond w why c') :=
  (Val.asInt_refines h).bind fun a a' ha => by
    rcases ha with rfl | rfl
    · exact .ub _ _
    · exact ExRefines.refl fun _ => rfl

end LLVM2Lean.IR
