import Equiv.Whole.StartLinkErrnoLeaves

/-!
# (d3) `Libc.prelude` returns a defined `i64` head only from the same head argument

Consumer: the `envStepGA_stmt` arm (StartLinkErrnoEnvStep.lean).
`ce_execMalloc`'s `hmax` (StartLinkErrnoLeaves) bounds the head of the post-prelude arguments, while
`CallOk.maxAlloc` (StartLinkErrnoStep.lean) bounds the frame's `e.args.head?`; this bridges them.

* `P64 v r`: a defined `i64` `r` is `v`.
* `p64_poisonInts`, `p64_noFPClass`, `rets_applyPoison`: the value transforms of `checkAttrs`
  keep a value or poison it (`rangeEmpty`, `nofpclass`, `range`/`nonnull`/`align`).
* `rets_checkAttrs64`: `checkAttrs` at any attributes (the rest is UB, `unsupported`,
  ill-formed, or returns the transformed value).
* `rets_prelude_head64`: `Libc.prelude` at any `f`, `e`, `dc` (the shape of
  `UBFreeOracleIndepAStepAlloc.rets_prelude_head`, without its `dc.paramAttrs = {}` premise).

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.Prelude
set_option autoImplicit false

variable [Who]

/-- `r` is `v` whenever `r` is a defined `i64`: what a boundary check keeps of `v`. -/
def P64 (v r : Val) : Prop := ∀ w : BitVec 64, r = .int 64 (.val w) → v = .int 64 (.val w)

omit [Who] in
theorem p64_poisonInts (v : Val) : P64 v v.poisonInts := by
  intro w h
  cases v <;> simp only [Val.poisonInts] at h <;> first | exact h | cases h

omit [Who] in
theorem p64_noFPClass (c : Option (FTy × BitVec 10)) (v : Val) : P64 v (v.noFPClass c) := by
  intro w h
  rcases c with _ | ⟨f, mask⟩
  · exact h
  · cases v with
    | int n x =>
      cases x with
      | val x =>
        simp only [Val.noFPClass, noFPClassLeaf] at h
        split at h
        · split at h
          · cases h
          · exact h
        · exact h
      | poison => cases h
    | vec vs => cases h
    | _ => exact h

theorem rets_applyPoison (md : ValMd) (u : Val) : Rets (P64 u) (md.applyPoison u : M Val) := by
  cases u with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind fun _ => Rets.pure fun w h => by cases h
  | int n x =>
    cases x with
    | val x =>
      simp only [ValMd.applyPoison, ValMd.applyLeaf]
      split
      · split
        · exact Rets.pure fun w h => h
        · exact Rets.pure fun w h => by cases h
      · exact Rets.pure fun w h => h
    | poison =>
      simp only [ValMd.applyPoison, ValMd.applyLeaf]
      exact Rets.pure fun w h => h
  | ptr p =>
    simp only [ValMd.applyPoison, ValMd.applyLeaf]
    refine Rets.bind fun k => ?_
    repeat' (first
      | exact Rets.pure fun w h => by cases h
      | (refine Rets.bind fun _ => ?_)
      | split)
  | _ =>
    simp only [ValMd.applyPoison, ValMd.applyLeaf]
    exact Rets.pure fun w h => h

theorem rets_applyPoison_in (md : ValMd) (c : Option (FTy × BitVec 10)) (b : Bool) (v : Val) :
    Rets (P64 v) (md.applyPoison (Val.noFPClass c (if b then v.poisonInts else v)) : M Val) := by
  intro o s l r s' h w hw
  have h1 := rets_applyPoison md _ o s l r s' h w hw
  have h2 := p64_noFPClass c _ w h1
  split at h2
  · exact p64_poisonInts v w h2
  · exact h2

/-- **`checkAttrs` at any attributes** returns its value or a poisoned form of it: a defined `i64`
out is the same `i64` in. -/
theorem rets_checkAttrs64 (what : String) (a : ParamAttrs) (v : Val) :
    Rets (P64 v) (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  dsimp only
  repeat' (first
    | exact Rets.throw _
    | (refine Rets.bind_of (rets_applyPoison_in _ _ _ v) fun v' hv => ?_)
    | exact Rets.pure ‹_›
    | (refine Rets.bind fun _ => ?_)
    | split)

/-- **`Libc.prelude` keeps a defined `i64` head**, at any declaration (any `dc.paramAttrs`): a
defined `i64` at the head of what it returns is the frame's head argument. -/
theorem rets_prelude_head64 (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    FVM.Rets (fun args : List Val => ∀ w : BitVec 64,
        args.head? = some (.int 64 (.val w)) → e.args.head? = some (.int 64 (.val w)))
      (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine Rets.bind_of (Q := fun args : List Val => ∀ w : BitVec 64,
    args.head? = some (.int 64 (.val w)) → e.args.head? = some (.int 64 (.val w))) ?_
    fun args hargs => ?_
  · unfold checkArgs
    cases ha : e.args with
    | nil => simp only [List.zipIdx_nil, List.mapM_nil]; exact Rets.pure fun _ h => by cases h
    | cons v vs =>
      simp only [List.zipIdx_cons, List.mapM_cons]
      refine Rets.bind_of (rets_checkAttrs64 _ _ v) fun u hu => Rets.bind fun us => Rets.pure ?_
      intro w hh
      simp only [List.head?_cons, Option.some.injEq] at hh ⊢
      exact hu w hh
  · dsimp only
    repeat' (first
      | exact Rets.pure hargs
      | exact Rets.throw _
      | (refine Rets.bind fun _ => ?_)
      | split)

end Equiv.Whole.StartLinkErrno.Prelude
