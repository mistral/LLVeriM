import LLVM2Lean.IR.Sound.Intrinsic

/-!
# The C++ runtime's checks of an unwinding payload (docs: calls, "Exceptions"): `EhOk`

`Eh.checkResume` and `Eh.landing?` on a `{ ptr, i32 }` payload raise no `illFormed`, keep the
invariant, and a landing pad receives a `{ ptr, i32 }` payload.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat}

theorem lpad_iff {e : Val} : e.hasTy Ty.lpad = true ↔
    ∃ obj sel, e = .agg [obj, sel] ∧ obj.hasTy .ptr = true ∧ sel.hasTy (.int 32) = true := by
  constructor
  · intro h
    obtain ⟨vs, rfl, hvs⟩ := Typing.struct_iff.mp h
    match vs, hvs with
    | [a, b], hvs =>
      simp only [Val.haveTys, Bool.and_true, Bool.and_eq_true] at hvs
      exact ⟨a, b, rfl, hvs⟩
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Val.haveTys] at h
  · rintro ⟨obj, sel, rfl, h1, h2⟩
    simp [Ty.lpad, Val.hasTy, Val.haveTys, h1, h2]

theorem ST.excBlock (w : String) {v : Val} (hv : v.hasTy .ptr = true) :
    ST (Inv m n) (Eh.excBlock w v) (fun _ s => Inv m n s) := by
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
  unfold Eh.excBlock
  simp only [Val.asPtr_ptr, pure_bind]
  repeat' (first
    | exact ST.ub _
    | exact ST.pure _ fun _ h => h.2
    | exact ST.pure _ fun _ h => h
    | refine (ST.fixedOf _).bind fun _ => ?_
    | refine (ST.liveOf _).bind fun _ => ?_
    | split)

theorem ST.getField (p : Ptr) (o : Nat) (t : Ty) :
    ST (Inv m n) (Eh.getField p o t) (fun v s => v.hasTy t = true ∧ Inv m n s) :=
  ST.loadU t _ _

theorem ST.setField (p : Ptr) (o : Nat) {t : Ty} {v : Val} (hv : v.hasTy t = true) :
    ST (Inv m n) (Eh.setField p o t v) (fun _ s => Inv m n s) :=
  ST.store hv _ _

theorem ST.getPtrField (w : String) (p : Ptr) (o : Nat) :
    ST (Inv m n) (Eh.getPtrField w p o) (fun _ s => Inv m n s) := by
  unfold Eh.getPtrField
  refine (ST.getField p o .ptr).bind fun v => ST.pure_pre fun hv => ?_
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
  rw [Val.asPtr_ptr, pure_bind]
  split
  · exact ST.pure _ fun _ h => h
  · exact ST.ub _

theorem ST.thrownType (w : String) (p : Ptr) :
    ST (Inv m n) (Eh.thrownType w p) (fun _ s => Inv m n s) := by
  unfold Eh.thrownType
  refine (ST.getPtrField w p _).bind fun q => ?_
  dsimp only
  repeat' (first
    | exact ST.ub_bind _
    | exact ST.ub _
    | exact ST.pure _ fun _ h => h.2
    | exact ST.pure _ fun _ h => h
    | refine ST.getAddrs.bind fun _ => ?_
    | split)

theorem ST.checkResume {e : Val} (he : e.hasTy Ty.lpad = true) :
    ST (Inv m n) (Eh.checkResume e) (fun _ s => Inv m n s) := by
  obtain ⟨obj, sel, rfl, hobj, -⟩ := lpad_iff.mp he
  unfold Eh.checkResume
  simp only [pure_bind]
  exact (ST.excBlock _ hobj).bind fun p => ST.map ((ST.thrownType _ p).post fun _ _ h => h)

theorem ST.catches (h t : GlobalId) {P : St → Prop} :
    ST P (Eh.catches m h t) (fun _ s => P s) := by
  unfold Eh.catches
  repeat' (first
    | exact ST.unsupported _
    | exact ST.pure _ fun _ h => h
    | split
    | dsimp only)

theorem ST.firstCatch (t : GlobalId) {P : St → Prop} :
    ∀ cs : List CatchClause, ST P (Eh.firstCatch m t cs) (fun _ s => P s)
  | [] => ST.pure _ fun _ h => h
  | .all :: _ => ST.pure _ fun _ h => h
  | .typeinfo g :: cs => by
    unfold Eh.firstCatch
    refine (ST.catches g t).bind fun b => ?_
    split
    · exact ST.pure _ fun _ h => h
    · exact ST.firstCatch t cs

theorem ST.adjustedFor (p : Ptr) (c : CatchClause) :
    ST (Inv m n) (Eh.adjustedFor m p c) (fun v s => v.hasTy .ptr = true ∧ Inv m n s) := by
  unfold Eh.adjustedFor
  repeat' (first
    | exact ST.unsupported _
    | exact ST.pure _ fun _ h => ⟨rfl, h⟩
    | exact ST.getField p _ .ptr
    | split)

theorem ST.landing (lp : LandingPad) {e : Val} (he : e.hasTy Ty.lpad = true) :
    ST (Inv m n) (Eh.landing? m lp e)
      (fun r s => (∀ e', r = some e' → e'.hasTy Ty.lpad = true) ∧ Inv m n s) := by
  obtain ⟨obj, sel, rfl, hobj, -⟩ := lpad_iff.mp he
  have hpay : ∀ k, (Eh.payload obj k).hasTy Ty.lpad = true := fun k =>
    lpad_iff.mpr ⟨obj, _, rfl, hobj, by simp [Val.hasTy]⟩
  unfold Eh.landing?
  simp only [pure_bind]
  refine (ST.excBlock _ hobj).bind fun p => ?_
  refine (ST.thrownType _ p).bind fun t => ?_
  refine (ST.firstCatch t _).bind fun c => ?_
  split
  · refine (ST.adjustedFor p _).bind fun v => ST.pure_pre fun hv => ?_
    refine (ST.setField p _ hv).bind fun _ => ?_
    exact ST.pure _ fun _ h => ⟨fun e' he' => by cases he'; exact hpay _, h⟩
  · refine ST.pure _ fun _ h => ⟨fun e' he' => ?_, h⟩
    split at he'
    · cases he'; exact hpay _
    · cases he'

theorem ehOk : EhOk m := ⟨fun _ _ he => ST.checkResume he, fun lp _ _ he => ST.landing lp he⟩

end LLVM2Lean.IR.Sound
