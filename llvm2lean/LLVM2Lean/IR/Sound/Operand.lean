import LLVM2Lean.IR.Sound.Frame

/-!
# Operands

(docs: reading a module, "The checker is sound"; types and values, "Values and their types")

A well-typed operand (`Opd.HasTy`) read in a typed environment evaluates, without `illFormed`, to a
value of its type, given that well-formed constants do (`ConstOk`, `Sound/Const.lean`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

/-- Well-formed constants evaluate, without `illFormed`, to values of their types, keeping the
invariant at every depth. -/
def ConstOk [Who] (m : Module) : Prop :=
  ∀ (c : Const) (n : Nat), c.wf m = true → c.ty.sized = true → c.gepSigned = true →
    ST (Inv m n) c.eval (fun v s => v.hasTy c.ty = true ∧ Inv m n s)

variable {m : Module} {Γ : Ctx} {ρ : Env} {n : Nat}

theorem ST.opdEval (hC : ConstOk m) (hρ : Env.Typed Γ ρ) {o : Opd} {t : Ty}
    (ho : Opd.HasTy m Γ o t) (hg : o.gepSigned = true) :
    ST (Inv m n) (o.eval ρ) (fun v s => v.hasTy t = true ∧ Inv m n s) := by
  obtain ⟨hs, h⟩ := ho
  cases o with
  | loc lvl =>
    obtain ⟨v, hv, hvt⟩ := hρ.getElem? h
    rw [Opd.eval_loc hv]
    exact ST.pure v fun _ h => ⟨hvt, h⟩
  | const c =>
    obtain ⟨hw, rfl⟩ := h
    exact hC c n hw hs hg

/-- A list of operands checked against a list of types (a jump's arguments). -/
theorem ST.opdEvalList (hC : ConstOk m) (hρ : Env.Typed Γ ρ) :
    ∀ {os : List Opd} {ts : List Ty}, os.length = ts.length →
      (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) → (∀ o ∈ os, o.gepSigned = true) →
      ST (Inv m n) (Opd.evalList ρ os) (fun vs s => Val.haveTys vs ts = true ∧ Inv m n s)
  | [], [], _, _, _ => ST.pure [] fun _ h => ⟨rfl, h⟩
  | o :: os, t :: ts, hl, h, hg => by
    unfold Opd.evalList
    rw [List.mapM_cons]
    refine (ST.opdEval hC hρ (h (o, t) (by simp)) (hg o (List.mem_cons_self ..))).bind fun v => ?_
    refine ST.pure_pre fun hv => ?_
    refine ((ST.opdEvalList hC hρ (os := os) (ts := ts) (by simpa using hl)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
      (fun o' ho' => hg o' (List.mem_cons_of_mem _ ho'))).bind fun vs => ?_)
    exact ST.pure _ fun _ ⟨h1, h2⟩ => ⟨by simp [Val.haveTys, hv, h1], h2⟩
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl

end LLVM2Lean.IR.Sound
