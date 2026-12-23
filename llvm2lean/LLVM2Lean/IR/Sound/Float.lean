import LLVM2Lean.IR.Sound.Ops

/-!
# Floating-point instructions: no `illFormed`, results of their types

(docs: floating point, "Floating-point instructions")

The steps of `Sem/Float.lean` on operands of their declared types (a contraction's included,
`ST.fbinCVal`) raise no `illFormed`, keep the invariant (a choice only advances the internal
counter, `Inv.bump`), and return a value of the instruction's result type: the bits of the
format (`Val.int f.width`), an `i1` for `fcmp`, the integer of `fptoui`/`fptosi`. Leaves of
`instOk` (`Sound/Inst.lean`) and of the intrinsics' lemma (`Sound/Intrinsic.lean`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {w : Who}

variable {mod : Module} {n : Nat}

/-- A decoded internal choice keeps the invariant. -/
theorem ST.decodeInv {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    ST (Inv mod n) (FVM.decode k dec : M α) (fun _ s => Inv mod n s) :=
  ST.of_run fun _ _ hs => hs.bump k

theorem ST.pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    ST (Inv mod n) (IR.pick fp cs) (fun _ s => Inv mod n s) := by
  unfold IR.pick
  split
  · exact ST.decodeInv _ _
  · exact ST.pure _ fun _ h => h

/-- `either`: one decoded choice, then either branch. -/
theorem ST.either {α : Type} {Q : α → St → Prop} {x y : M α} (hx : ST (Inv mod n) x Q)
    (hy : ST (Inv mod n) y Q) : ST (Inv mod n) (FVM.either .int x y) Q := by
  unfold FVM.either
  exact (ST.decodeInv _ _).bind fun b => by split <;> assumption

/-- The `x86_fp80` guard of a step (a `do` block's join point): `unsupported`, or the rest. -/
macro "fp_guard" : tactic => `(tactic| (dsimp only; split; · exact ST.unsupported_bind _))

/-- The end of a step: a choice then the bits, or the bits. -/
macro "fp_ret" : tactic => `(tactic| first
  | exact (ST.pick _ _).bind fun _ => ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩)

/-- The rest of a step after its guard: the operands read at their widths, a choice, the bits. -/
macro "fp_rest" : tactic => `(tactic| (simp only [Val.asInt_int, pure_bind]; fp_ret))

theorem ST.fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) {a b : Val}
    (ha : a.hasTy (.fp f) = true) (hb : b.hasTy (.fp f) = true) :
    ST (Inv mod n) (IR.fbinVal fp op fl f a b)
      (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := by
  obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
  obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
  unfold IR.fbinVal
  fp_guard
  fp_rest

theorem ST.fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) {a : Val} (ha : a.hasTy (.fp f) = true) :
    ST (Inv mod n) (IR.fnegVal fp fl f a) (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := by
  obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
  unfold IR.fnegVal
  fp_guard
  fp_rest

theorem ST.fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) {a b : Val}
    (ha : a.hasTy (.fp f) = true) (hb : b.hasTy (.fp f) = true) :
    ST (Inv mod n) (IR.fcmpVal p fl f a b)
      (fun v s => v.hasTy (.int 1) = true ∧ Inv mod n s) := by
  obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
  obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
  unfold IR.fcmpVal
  fp_guard
  fp_rest

theorem ST.fcastVal (fp : FpCfg) {op : FCastOp} {fl : FFlags} {nn : Bool} {src dst : Ty}
    (hok : op.ok fl nn src dst = true) {v : Val} (hv : v.hasTy src = true) :
    ST (Inv mod n) (IR.fcastVal fp op fl nn src dst v)
      (fun v' s => v'.hasTy dst = true ∧ Inv mod n s) := by
  unfold IR.fcastVal
  split
  · obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv; fp_guard; fp_rest
  · obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv; fp_guard; fp_rest
  · obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv; fp_guard; fp_rest
  · obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv; fp_guard; fp_rest
  · obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv; fp_guard; simp only [Val.asInt_int, pure_bind]
    split <;> fp_ret
  · obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv; fp_guard; simp only [Val.asInt_int, pure_bind]
    split <;> fp_ret
  · exfalso
    revert hok
    cases op <;> cases src <;> cases dst <;> simp_all [FCastOp.ok]

theorem ST.fmaVal (fp : FpCfg) {f : FTy} {a b c : Val} (ha : a.hasTy (.fp f) = true)
    (hb : b.hasTy (.fp f) = true) (hc : c.hasTy (.fp f) = true) :
    ST (Inv mod n) (IR.fmaVal fp (.fp f) a b c)
      (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := by
  obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
  obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
  obtain ⟨z, rfl⟩ := Typing.fp_iff.mp hc
  unfold IR.fmaVal
  fp_guard
  fp_rest

theorem ST.fmuladdVal (fp : FpCfg) {f : FTy} {a b c : Val} (ha : a.hasTy (.fp f) = true)
    (hb : b.hasTy (.fp f) = true) (hc : c.hasTy (.fp f) = true) :
    ST (Inv mod n) (IR.fmuladdVal fp (.fp f) a b c)
      (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := by
  obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
  obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
  obtain ⟨z, rfl⟩ := Typing.fp_iff.mp hc
  unfold IR.fmuladdVal
  fp_guard
  simp only [Val.asInt_int, pure_bind]
  have hp : ∀ cs : List (BitVec f.width), ST (Inv mod n)
      (do return Val.int f.width (← IR.pick fp cs) : M Val)
      (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := fun cs =>
    (ST.pick _ _).bind fun _ => ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  repeat' (first
    | exact hp _
    | exact ST.either (hp _) (hp _)
    | split)

/-! ### Contractions -/

/-- An operand of a contraction, read where it has its declared type (`FmaOpd.opdTy`): no
`illFormed`, the invariant kept. -/
theorem ST.fmaOpdRead (nd : NanDefault) (f : FTy) {ρ : Env} (o : FmaOpd)
    (ho : ST (Inv mod n) (o.o.eval ρ)
      (fun v s => v.hasTy (.fp (o.src.getD f)) = true ∧ Inv mod n s)) :
    ST (Inv mod n) (o.read nd f ρ) (fun _ s => Inv mod n s) := by
  rcases o with ⟨o, _ | s, neg⟩ <;> dsimp only [Option.getD] at ho ⊢
  · unfold FmaOpd.read
    refine ho.bind fun v => ST.pure_pre fun hv => ?_
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv
    simp only [Val.asInt_int, pure_bind]
    cases x <;> exact ST.pure _ fun _ h => h
  · unfold FmaOpd.read
    refine ho.bind fun v => ST.pure_pre fun hv => ?_
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv
    simp only
    split
    · exact ST.unsupported_bind _
    · simp only [Val.asInt_int, pure_bind]
      cases x <;> exact ST.pure _ fun _ h => h

/-- The guard of a contraction, read where it is an `i1`: no `illFormed`. -/
theorem ST.contrHolds {ρ : Env} (c : Contraction)
    (hg : ∀ g b, c.guard = some (g, b) →
      ST (Inv mod n) (g.eval ρ) (fun v s => v.hasTy (.int 1) = true ∧ Inv mod n s)) :
    ST (Inv mod n) (c.holds ρ) (fun _ s => Inv mod n s) := by
  unfold Contraction.holds
  split
  · exact ST.pure _ fun _ h => h
  · rename_i g b hc
    refine (hg g b hc).bind fun v => ST.pure_pre fun hv => ?_
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv
    simp only [Val.asInt_int, pure_bind]
    cases x <;> exact ST.pure _ fun _ h => h

/-- The candidates of a contraction whose operands read at their declared types: no
`illFormed`. -/
theorem ST.contrCands (nd : NanDefault) (f : FTy) {ρ : Env} (own : List (BitVec f.width))
    (c : Contraction)
    (hc : ∀ o t, (o, t) ∈ c.opdTys f →
      ST (Inv mod n) (o.eval ρ) (fun v s => v.hasTy t = true ∧ Inv mod n s)) :
    ST (Inv mod n) (c.cands nd f ρ own) (fun _ s => Inv mod n s) := by
  unfold Contraction.cands
  split
  · refine (ST.contrHolds c fun g b h => hc _ _ (by simp [Contraction.opdTys, h])).bind fun _ => ?_
    split
    · exact ST.unsupported _
    · exact ST.pure _ fun _ h => h
  refine (ST.fmaOpdRead nd f c.a (hc _ _ (by simp [Contraction.opdTys, FmaOpd.opdTy]))).bind
    fun _ => ?_
  refine (ST.fmaOpdRead nd f c.b (hc _ _ (by simp [Contraction.opdTys, FmaOpd.opdTy]))).bind
    fun _ => ?_
  refine (ST.fmaOpdRead nd f c.c (hc _ _ (by simp [Contraction.opdTys, FmaOpd.opdTy]))).bind
    fun _ => ?_
  refine (ST.contrHolds c fun g b h => hc _ _ (by simp [Contraction.opdTys, h])).bind fun _ => ?_
  split <;> exact ST.pure _ fun _ h => h

theorem ST.pickAlt {w : Nat} (alts : List (List (BitVec w))) :
    ST (Inv mod n) (IR.pickAlt alts) (fun _ s => Inv mod n s) := by
  unfold IR.pickAlt
  split
  · exact ST.decodeInv _ _
  · exact ST.pure _ fun _ h => h

/-- **`fadd` … `frem` with contractions** (`Inst.fbin`): on operands of the format, and
contraction operands of their declared types (`Contraction.opdTys`, part of `Inst.opdTys`), no
`illFormed` and a value of the format. -/
theorem ST.fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    {ρ : Env} {a b : Val}
    (hc : ∀ o t, (o, t) ∈ cs.flatMap (·.opdTys f) →
      ST (Inv mod n) (o.eval ρ) (fun v s => v.hasTy t = true ∧ Inv mod n s))
    (ha : a.hasTy (.fp f) = true) (hb : b.hasTy (.fp f) = true) :
    ST (Inv mod n) (IR.fbinCVal fp op fl f cs ρ a b)
      (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := by
  cases cs with
  | nil => exact ST.fbinVal fp op fl f ha hb
  | cons c cs =>
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
    unfold IR.fbinCVal
    fp_guard
    simp only [Val.asInt_int, pure_bind]
    have hp : ∀ cs : List (BitVec f.width), ST (Inv mod n)
        (do return Val.int f.width (← IR.pick fp cs) : M Val)
        (fun v s => v.hasTy (.fp f) = true ∧ Inv mod n s) := fun cs =>
      (ST.pick _ _).bind fun _ => ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
    refine (ST.mapM_list (Inv mod n) (fun _ _ => True) fun c' hc' =>
      (ST.contrCands _ _ _ c' fun o t h => hc o t (List.mem_flatMap.mpr ⟨c', hc', h⟩)).conseq
        (fun _ h => h) fun _ _ h => ⟨trivial, h⟩).bind fun fused => ST.pure_pre fun _ => ?_
    repeat' (first
      | exact hp _
      | exact ST.either ((ST.pickAlt _).bind fun _ => hp _) (hp _)
      | split)

end LLVM2Lean.IR.Sound
