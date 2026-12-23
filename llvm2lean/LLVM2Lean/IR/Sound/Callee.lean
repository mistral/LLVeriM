import LLVM2Lean.IR.Sound.Jump

/-!
# Callees (docs: calls, "Calls at another type")

A callee resolves, without `illFormed`, to code of the module whose function type the call may run
at (`Callee.resolve`, `CalleeTyOk`): the call's own, or the callee's of a K&R call (`Call.knrOk`);
`codeTy`, `Code.paramAttrs` and `Code.retAttrs` read existing functions.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {w : Who} {m : Module} {n : Nat}

/-- **A callee type a call may run at** (`Callee.resolve`): the call's return type, a prefix of
the call's parameter types, and, unless it is variadic, as many parameters as the call has
arguments. The call's own type is one (`calleeTyOk_self`); so is the callee's type a K&R call
reaches (`Call.knrOk`). -/
def CalleeTyOk (c : Call) (t : FnTy) : Prop :=
  c.fty.ret = t.ret ∧ t.params <+: c.fty.params ∧
    (t.varargs = true ∨ c.args.length = t.params.length)

/-- The arguments of a call well formed at its own type (`Call.tailOk`) have, for the callee's
parameters, the types of a callee type the call may run at. -/
theorem CalleeTyOk.argTys {c : Call} {t : FnTy} (hfit : CalleeTyOk c t) (htail : c.tailOk) :
    (c.args.take t.params.length).map (·.ty) = t.params := by
  obtain ⟨-, hpre, -⟩ := hfit
  have hk : t.params.length ≤ c.fty.params.length := hpre.length_le
  have e := List.prefix_iff_eq_take.mp hpre
  calc (c.args.take t.params.length).map (·.ty)
      = ((c.args.take c.fty.params.length).map (·.ty)).take t.params.length := by
        rw [← List.map_take, List.take_take, Nat.min_eq_left hk]
    _ = t.params := by rw [htail.2, ← e]

/-- A call well formed at its own type may run at it. -/
theorem calleeTyOk_self {c : Call} (h : c.tailOk) : CalleeTyOk c c.fty := by
  refine ⟨rfl, List.prefix_refl _, ?_⟩
  obtain ⟨h1, -⟩ := h
  cases hv : c.fty.varargs
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h1; exact Or.inr h1.symm
  · exact Or.inl rfl

/-- Code of the module: a defined function or declaration that exists (block addresses are
never called). -/
def Code.Valid (m : Module) : Code → Prop
  | .fn f => f < m.funcs.size
  | .decl d => d < m.decls.size
  | .block .. => True

/-- What the address table maps a pointer to is code of the module. -/
theorem codeAt_valid {s : St} (hs : St.Ok m s) {q : Ptr} {c : Code}
    (h : s.addrs.codeAt q = some c) : Code.Valid m c := by
  unfold Addrs.codeAt at h
  split at h
  · rename_i f hf
    cases h
    have := (Array.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
    show f < m.funcs.size
    rw [← hs.funcs]; exact this
  · split at h
    · rename_i d hd
      cases h
      have := (Array.findIdx?_eq_some_iff_findIdx_eq.mp hd).1
      show d < m.decls.size
      rw [← hs.decls]; exact this
    · cases hb : List.find? (fun x => x.2 == q.untagged) s.addrs.blocks with
      | none => rw [hb] at h; cases h
      | some x => rw [hb] at h; cases h; trivial

theorem Code.valid_ty {c : Code} (hc : Code.Valid m c) :
    (∃ t, c.ty? m = some t) ∨ ∃ f l, c = .block f l := by
  cases c with
  | fn f => exact Or.inl ⟨m.funcs[f].ty, by simp [Code.ty?, Array.getElem?_eq_getElem hc]⟩
  | decl d => exact Or.inl ⟨m.decls[d].ty, by simp [Code.ty?, Array.getElem?_eq_getElem hc]⟩
  | block f l => exact Or.inr ⟨f, l, rfl⟩

theorem ST.codeTy {c : Code} (hc : Code.Valid m c) :
    ST (Inv m n) (IR.codeTy m c) (fun t s => c.ty? m = some t ∧ Inv m n s) := by
  cases c with
  | fn f =>
    have hf : m.funcs[f]? = some m.funcs[f] := Array.getElem?_eq_getElem hc
    simp only [IR.codeTy, Module.func?_eq hf, pure_bind]
    exact ST.pure _ fun _ h => ⟨by simp [Code.ty?, hf], h⟩
  | decl d =>
    have hd : m.decls[d]? = some m.decls[d] := Array.getElem?_eq_getElem hc
    simp only [IR.codeTy, Module.decl?_eq hd, pure_bind]
    exact ST.pure _ fun _ h => ⟨by simp [Code.ty?, hd], h⟩
  | block f l => exact ST.ub _

/-- `codeTy` on code of type `t`: `t`, the state unchanged. -/
theorem ST.codeTy_of {P : St → Prop} {c : Code} {t : FnTy} (h : c.ty? m = some t) :
    ST P (IR.codeTy m c) (fun t' s => t' = t ∧ P s) := by
  cases c with
  | fn f =>
    simp only [Code.ty?, Option.map_eq_some_iff] at h
    obtain ⟨fn, hf, rfl⟩ := h
    simp only [IR.codeTy, Module.func?_eq hf, pure_bind]
    exact ST.pure _ fun _ h => ⟨rfl, h⟩
  | decl d =>
    simp only [Code.ty?, Option.map_eq_some_iff] at h
    obtain ⟨dc, hd, rfl⟩ := h
    simp only [IR.codeTy, Module.decl?_eq hd, pure_bind]
    exact ST.pure _ fun _ h => ⟨rfl, h⟩
  | block => simp [Code.ty?] at h

/-- **A direct or indirect callee resolves to code whose type the call may run at**
(`CalleeTyOk`): the call's own type, or the callee's of a K&R call (`Call.knrOk`); or to a
refusal (`.inr`), which `beginCall` answers `unsupported`. -/
theorem ST.resolve (hC : ConstOk m) {Γ : Ctx} {ρ : Env} (hρ : Env.Typed Γ ρ) {c : Call}
    (hshape : Call.shapeOk m c = .ok ()) (hopds : ∀ p ∈ c.opdTys, Opd.HasTy m Γ p.1 p.2)
    (hgs : ∀ p ∈ c.opdTys, p.1.gepSigned = true) (hni : ∀ i, c.callee ≠ .intrinsic i) :
    ST (Inv m n) (c.callee.resolve m ρ c)
      (fun r s => (∀ code, r = Sum.inl code → ∃ t, code.ty? m = some t ∧ CalleeTyOk c t) ∧
        Inv m n s) := by
  have htail := (Call.shapeOk_facts hshape).1
  have tail : ∀ code, ST (fun s => Code.Valid m code ∧ Inv m n s)
      (do
        let t ← IR.codeTy m code
        if t == c.fty || Call.knrOk m c t (Code.callConv m code) then
          Pure.pure (Sum.inl code)
        else
          Pure.pure (Sum.inr "call through a mismatched function type (target-specific in LangRef)")
        : M (Code ⊕ String))
      (fun r s => (∀ code, r = Sum.inl code → ∃ t, code.ty? m = some t ∧ CalleeTyOk c t) ∧
        Inv m n s) := fun code => by
    refine ST.pure_pre fun hvalid => ?_
    refine (ST.codeTy hvalid).bind fun t => ?_
    refine ST.pure_pre fun ht => ?_
    split
    · rename_i hf
      refine ST.pure _ fun _ h => ⟨fun _ hc => ?_, h⟩
      cases hc
      refine ⟨t, ht, ?_⟩
      simp only [Bool.or_eq_true] at hf
      rcases hf with heq | hk
      · simp only [beq_iff_eq] at heq
        subst heq
        exact calleeTyOk_self htail
      · exact Call.knrOk_facts hk
    · exact ST.pure _ fun _ h => ⟨fun _ hc => (by cases hc), h⟩
  have refused : ∀ (w : String) (P : St → Prop),
      ST P (Pure.pure (Sum.inr w) : M (Code ⊕ String))
        (fun r s => (∀ code, r = Sum.inl code → ∃ t, code.ty? m = some t ∧ CalleeTyOk c t) ∧
          P s) :=
    fun _ _ => ST.pure _ fun _ h => ⟨fun _ hc => (by cases hc), h⟩
  unfold Callee.resolve
  dsimp only
  split
  · rename_i f hcal
    simp only [Call.shapeOk, hcal] at hshape
    split at hshape
    · rename_i fn hf
      rw [pure_bind]
      exact (tail _).pre fun _ h => ⟨(Array.getElem?_eq_some_iff.mp hf).1, h⟩
    · simp [Check.bind_eq_ok, fail] at hshape
  · rename_i d hcal
    simp only [Call.shapeOk, hcal] at hshape
    split at hshape
    · rename_i dc hd
      rw [pure_bind]
      exact (tail _).pre fun _ h => ⟨(Array.getElem?_eq_some_iff.mp hd).1, h⟩
    · simp [Check.bind_eq_ok, fail] at hshape
  · rename_i i hcal
    exact absurd hcal (hni i)
  · rename_i p hcal
    have hp : Opd.HasTy m Γ p .ptr := hopds (p, .ptr) (by simp [Call.opdTys, hcal])
    refine (ST.opdEval hC hρ hp (hgs (p, .ptr) (by simp [Call.opdTys, hcal]))).bind fun v => ?_
    refine ST.intro fun s₀ ⟨hv, hs₀⟩ => ?_
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
    rw [Val.asPtr_ptr, pure_bind]
    split
    · split
      · exact ST.ub_bind _
      refine ST.getAddrs.bind fun L => ?_
      refine ST.intro fun s₁ ⟨hL, hs₁⟩ => ?_
      subst hs₁
      split
      · rename_i code hcode
        split
        · exact ST.ub_bind _
        try simp only [pure_bind]
        exact (tail _).pre fun s h => ⟨codeAt_valid hs₀.ok (hL ▸ hcode), h ▸ hs₀⟩
      · refine (ST.fixedOf _).bind fun _ => ?_
        split
        · exact ST.ub_bind _
        · simp only [pure_bind]; exact (refused _ _).pre fun s h => h ▸ hs₀
    · split
      · exact ST.ub_bind _
      refine ST.get.bind fun _ => ?_
      refine ST.intro fun s₁ ⟨_, hs₁⟩ => ?_
      subst hs₁
      split
      · refine ST.getAddrs.bind fun L => ?_
        refine ST.intro fun s₂ ⟨hL, hs₂⟩ => ?_
        subst hs₂
        split
        · rename_i code hcode
          split
          · exact ST.ub_bind _
          try simp only [pure_bind]
          exact (tail _).pre fun s h => ⟨codeAt_valid hs₀.ok (hL ▸ hcode), h ▸ hs₀⟩
        · simp only [pure_bind]; exact (refused _ _).pre fun s h => h ▸ hs₀
      · refine ST.get.bind fun _ => ?_
        refine ST.intro fun s₂ ⟨_, hs₂⟩ => ?_
        subst hs₂
        split
        · exact ST.ub_bind _
        · simp only [pure_bind]; exact (refused _ _).pre fun s h => h ▸ hs₀
      · simp only [pure_bind]; exact (refused _ _).pre fun s h => h ▸ hs₀
      · simp only [pure_bind]; exact (refused _ _).pre fun s h => h ▸ hs₀
    · exact ST.ub_bind _

end LLVM2Lean.IR.Sound
