import Equiv.Whole.UBFreeOracleIndepARootOffFn

/-!
# The `select` step keeps roots (`InstArm0`, part b)

Part (b) of `InstArm0`.
A root slot is bound only by a `select` of roots
(`select_args_roots`). `rets_selectStep0` shows that the step of such a `select` returns a
`RootVal0`: it goes through `checkInstEffect`, `Inst.exec`, `checkCasWrite`, `poisonInits` and
`nosyncLate`, and all but `Inst.exec` are `pure`, since a `select` has no effect and no atomic.
`Val.select` returns a vector when the condition is a vector (`rootVal0_vec`). Otherwise
`PVal.selectWith (Val.poisonOf t)` returns one of the arms or the poison value of `t`, which is a
`RootVal0` (`rootVal0_poisonOf`).
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnInst

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARootOff

set_option autoImplicit false

/-- A value that is not a pointer is a root value. -/
theorem rootVal0_of_not_ptr {v : Val} (h : ∀ p, v ≠ .ptr p) : RootVal0 v :=
  ⟨fun _ hq => absurd hq (h _), fun _ _ _ _ hq => absurd hq (h _)⟩

/-- The poison value of any type is a root value. -/
theorem rootVal0_poisonOf (t : Ty) : RootVal0 (Val.poisonOf t) := by
  cases t with
  | ptr _ => exact rootVal0_poison
  | _ => exact rootVal0_of_not_ptr fun _ h => by cases h

/-- `select1` returns one of its arms or the poison value of `t`. -/
theorem rets_select1_0 (t : Ty) (c a b : Val) (ha : RootVal0 a) (hb : RootVal0 b) :
    Rets RootVal0 (Val.select1 t c a b : M Val) := by
  unfold Val.select1
  refine Rets.bind fun pc => Rets.pure ?_
  unfold PVal.selectWith
  split
  · exact rootVal0_poisonOf t
  · split
    · exact ha
    · exact hb

/-- `Val.select` of two root values is a root value. -/
theorem rets_valSelect0 (t : Ty) (c a b : Val) (ha : RootVal0 a) (hb : RootVal0 b) :
    Rets RootVal0 (Val.select t c a b : M Val) := by
  unfold Val.select
  split
  · refine Rets.bind fun _ => Rets.bind fun _ => ?_
    split
    · exact Rets.map fun vs => rootVal0_vec vs
    · exact Rets.throw _
  · exact rets_select1_0 t _ a b ha hb

section
variable [Who]

/-- A `.loc` operand reads its level's value. -/
theorem rets_evalLoc (ρ : Env) (l : Nat) :
    Rets (fun v => ρ[l]? = some v) (Opd.eval ρ (.loc l) : M Val) := by
  show Rets _ (match ρ[l]? with
    | some v => pure v
    | none => throwIllFormed "operand: level out of scope" : M Val)
  split
  · rename_i v hv; exact Rets.pure hv
  · exact Rets.throw _

/-- **(b) of `InstArm0`**: the step of a `select` of two root levels returns a root value. -/
theorem rets_selectStep0 (m : Module) (fn : Func) (blk : Label) (fp : FpCfg) (ρ : Env)
    (ct t : Ty) (c : Opd) (la lb : Nat)
    (ha : ∀ v, ρ[la]? = some v → RootVal0 v) (hb : ∀ v, ρ[lb]? = some v → RootVal0 v) :
    Rets RootVal0 (do
      let (ur, pz) ← checkInstEffect ρ (.select ct t c (.loc la) (.loc lb))
      let v ← (Inst.select ct t c (.loc la) (.loc lb)).exec ρ ur fp
        ((Inst.select ct t c (.loc la) (.loc lb)).i2pSlice fn blk)
      checkCasWrite ρ (.select ct t c (.loc la) (.loc lb)) v
      poisonInits pz
      nosyncLate m (.select ct t c (.loc la) (.loc lb))
      pure v : M Val) := by
  simp only [checkInstEffect, pure_bind]
  refine Rets.bind_of (Q := RootVal0) ?_ fun v hv => ?_
  · simp only [Inst.exec]
    refine Rets.bind fun cv => ?_
    refine Rets.bind_of (rets_evalLoc ρ la) fun va hva => ?_
    refine Rets.bind_of (rets_evalLoc ρ lb) fun vb hvb => ?_
    exact rets_valSelect0 t cv va vb (ha va hva) (hb vb hvb)
  · simp only [checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, pure_bind]
    exact Rets.pure hv

end

end Equiv.Whole.UBFreeOracleIndepARootOffFnInst
