import Equiv.Whole.ArgvStrStepKind

/-!
# A relational run kit over `ArgvStrEq`

`StepStrOn K` (`ArgvStrStepKind`) asks, for each step kind, that one machine step run from two
`MCfgStrEq sb` configurations at the **same** oracle emit the same events and end in `StepStrRel sb`
results. The `.mem` (`ArgvStrStepMem`) and `.alloc` (`ArgvStrStepAlloc`)
pieces both walk an `M` computation on the two states. This file is the one walking kit both use.

* `SSAt sb o Rv x y s s'`: running `x` from `s` and `y` from `s'` at oracle `o`, a halted run of `x`
  is matched by a halted run of `y` with the same events, `SRes Rv` results (values related by `Rv`,
  outcomes equal), `ArgvStrEq sb` end states and the `file` side's string block bounded
  (`StrBound`); a diverging run of `x` is matched by the same divergence of `y`.
* `SS sb o P Rv x y`: `SSAt` from every pair of `ArgvStrEq sb`, `StrBound` states whose `"todo"`
  side satisfies the guard `P`. The guard carries facts about the `"todo"` state (for a step, the
  configuration's own state, `P := (· = x.2)`); facts about the step's operands travel as closure
  arguments.

The combinators: `SS.mono` (in `Rv`), `SS.mono_pre` (in `P`), `SS.pure`, `SS.throw`, `SS.bind`
(with a post-condition `hQ` that hands the continuation its guard; `SS.bind'` when the
continuation is unguarded), `SS.map`, `SS.get_bind` (a two-state continuation, `ArgvStrEq.rest`
makes everything but the memory equal), `SS.chooseInt`, `SS.emit`, `SS.liftExcept`, `SS.modify` /
`SS.modify_mem`, and the memory accessors `SS.memRead`, `SS.memWrite`, `SS.liftMem`, each from a
`Mem`-level premise over `MemStrEq sb m m'` and `StrBound sb m'` (`…_mem` forms, unguarded) or over
the two states (guarded forms).

`stepStr_of_SSAt` turns an `SSAt sb o Eq` of `mstep` into one configuration's clause of
`StepStrSim`.

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- Results related by `Rv` on values, equal on outcomes. -/
def SRes {α β : Type} (Rv : α → β → Prop) : Except Outcome α → Except Outcome β → Prop
  | .ok a, .ok b => Rv a b
  | .error e, .error e' => e = e'
  | _, _ => False

theorem SRes.refl {α : Type} : ∀ r : Except Outcome α, SRes Eq r r
  | .ok _ => rfl
  | .error _ => rfl

theorem SRes.mono {α β : Type} {Rv Rw : α → β → Prop} (h : ∀ a b, Rv a b → Rw a b) :
    ∀ {r : Except Outcome α} {r' : Except Outcome β}, SRes Rv r r' → SRes Rw r r'
  | .ok _, .ok _, hr => h _ _ hr
  | .error _, .error _, hr => hr
  | .ok _, .error _, hr => hr.elim
  | .error _, .ok _, hr => hr.elim

/-- **One pair of runs** (module docstring). -/
def SSAt {α β : Type} (sb : BlockId) (o : Orc) (Rv : α → β → Prop) (x : M α) (y : M β)
    (s s' : St) : Prop :=
  (∀ l r t, x.run o s = .ret l (r, t) →
    ∃ r' t', y.run o s' = .ret l (r', t') ∧ SRes Rv r r' ∧ ArgvStrEq sb t t' ∧ StrBound sb t'.mem) ∧
  (∀ d, x.run o s = .div d → y.run o s' = .div d)

/-- **The walking relation** (module docstring): `SSAt` from every pair of related states whose
`"todo"` side satisfies `P`. -/
def SS {α β : Type} (sb : BlockId) (o : Orc) (P : St → Prop) (Rv : α → β → Prop) (x : M α)
    (y : M β) : Prop :=
  ∀ s s', P s → ArgvStrEq sb s s' → StrBound sb s'.mem → SSAt sb o Rv x y s s'

section
variable {sb : BlockId} {o : Orc}

/-! ## States -/

/-- `ArgvStrEq` makes every field but the memory equal. -/
theorem ArgvStrEq.setMem_eq {s s' : St} (h : ArgvStrEq sb s s') (m : Mem) :
    s'.setMem m = s.setMem m := by
  rw [h.rest]; rfl

/-- Related states with related new memories are related. -/
theorem ArgvStrEq.setMem {s s' : St} (h : ArgvStrEq sb s s') {m m' : Mem}
    (hm : MemStrEq sb m m') : ArgvStrEq sb (s.setMem m) (s'.setMem m') :=
  ⟨by rw [h.setMem_eq]; rfl, hm⟩

theorem ArgvStrEq.ticks {s s' : St} (h : ArgvStrEq sb s s') : s'.ticks = s.ticks := by
  rw [h.rest]; rfl

theorem ArgvStrEq.bump {s s' : St} (h : ArgvStrEq sb s s') (k : ChoiceKind) :
    ArgvStrEq sb (HasTicks.bump s k) (HasTicks.bump s' k) := by
  refine ⟨?_, h.mem⟩
  rw [h.rest]; rfl

/-- A state update that commutes with `setMem` and keeps the memory keeps `ArgvStrEq`. -/
theorem ArgvStrEq.map {s s' : St} (h : ArgvStrEq sb s s') {f : St → St}
    (hf : ∀ s m, f (s.setMem m) = (f s).setMem m) (hm : ∀ s, (f s).mem = s.mem) :
    ArgvStrEq sb (f s) (f s') := by
  refine ⟨?_, by rw [hm, hm]; exact h.mem⟩
  rw [hm s', h.rest, hf]
  rfl

/-! ## Monotonicity -/

theorem SS.mono {α β : Type} {P : St → Prop} {Rv Rw : α → β → Prop} {x : M α} {y : M β}
    (h : SS sb o P Rv x y) (hR : ∀ a b, Rv a b → Rw a b) : SS sb o P Rw x y := by
  intro s s' hP hs hB
  obtain ⟨h1, h2⟩ := h s s' hP hs hB
  refine ⟨fun l r t hx => ?_, h2⟩
  obtain ⟨r', t', hy, hr, ht, hb⟩ := h1 l r t hx
  exact ⟨r', t', hy, SRes.mono hR hr, ht, hb⟩

theorem SS.mono_pre {α β : Type} {P Q : St → Prop} {Rv : α → β → Prop} {x : M α} {y : M β}
    (h : SS sb o P Rv x y) (hPQ : ∀ s, Q s → P s) : SS sb o Q Rv x y :=
  fun s s' hQ hs hB => h s s' (hPQ s hQ) hs hB

theorem SS.toAt {α β : Type} {P : St → Prop} {Rv : α → β → Prop} {x : M α} {y : M β}
    (h : SS sb o P Rv x y) {s s' : St} (hP : P s) (hs : ArgvStrEq sb s s')
    (hB : StrBound sb s'.mem) : SSAt sb o Rv x y s s' := h s s' hP hs hB

/-! ## Return, throw, bind -/

/-- A step that keeps both states and returns `r` and `r'`. -/
theorem SSAt.of_run {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} {s s' : St}
    {r : Except Outcome α} {r' : Except Outcome β}
    (hx : x.run o s = .ret [] (r, s)) (hy : y.run o s' = .ret [] (r', s')) (hr : SRes Rv r r')
    (hs : ArgvStrEq sb s s') (hB : StrBound sb s'.mem) : SSAt sb o Rv x y s s' := by
  refine ⟨fun l r1 t h => ?_, fun d h => ?_⟩
  · rw [hx] at h; cases h
    exact ⟨r', s', hy, hr, hs, hB⟩
  · rw [hx] at h; cases h

theorem SS.pure {α β : Type} {P : St → Prop} {Rv : α → β → Prop} {a : α} {b : β} (h : Rv a b) :
    SS sb o P Rv (Pure.pure a : M α) (Pure.pure b) :=
  fun _ _ _ hs hB => SSAt.of_run (run_pure _ _ _) (run_pure _ _ _) h hs hB

theorem SS.throw {α β : Type} {P : St → Prop} {Rv : α → β → Prop} (e : Outcome) :
    SS sb o P Rv (throw e : M α) (throw e : M β) :=
  fun _ _ _ hs hB => SSAt.of_run (run_throw _ _ _) (run_throw _ _ _) rfl hs hB

/-- **Bind**, with a post-condition: the continuation's guard `Q a` holds at the state `x` ends in
with value `a`. -/
theorem SS.bind {α β γ δ : Type} {P : St → Prop} {Q : α → St → Prop} {Rv : α → β → Prop}
    {Rw : γ → δ → Prop} {x : M α} {y : M β} {f : α → M γ} {g : β → M δ}
    (hx : SS sb o P Rv x y)
    (hQ : ∀ s l a t, P s → x.run o s = .ret l (.ok a, t) → Q a t)
    (hf : ∀ a b, Rv a b → SS sb o (Q a) Rw (f a) (g b)) :
    SS sb o P Rw (x >>= f) (y >>= g) := by
  intro s s' hP hs hB
  obtain ⟨hr, hd⟩ := hx s s' hP hs hB
  constructor
  · intro l r t h
    cases hxr : x.run o s with
    | div d => rw [run_bind_div hxr] at h; cases h
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨r', t', hy, hR, ht, hb⟩ := hr l1 r1 t1 hxr
      cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          cases hR
          rw [run_bind_error hxr] at h; cases h
          exact ⟨_, _, run_bind_error hy, rfl, ht, hb⟩
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          obtain ⟨r'', t'', hg, hR', ht', hb'⟩ :=
            (hf a b hR t1 t' (hQ s l1 a t1 hP hxr) ht hb).1 l2 r t h2
          exact ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht', hb'⟩
  · intro d h
    cases hxr : x.run o s with
    | div d0 =>
      rw [run_bind_div hxr] at h; cases h
      exact run_bind_div (hd _ hxr)
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨r', t', hy, hR, ht, hb⟩ := hr l1 r1 t1 hxr
      cases r1 with
      | error e => rw [run_bind_error hxr] at h; cases h
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨d', h2, rfl⟩ := T.prepend_eq_div h
          rw [run_bind_ok hy, (hf a b hR t1 t' (hQ s l1 a t1 hP hxr) ht hb).2 d' h2]
          rfl

/-- **Bind** with an unguarded continuation. -/
theorem SS.bind' {α β γ δ : Type} {P : St → Prop} {Rv : α → β → Prop}
    {Rw : γ → δ → Prop} {x : M α} {y : M β} {f : α → M γ} {g : β → M δ}
    (hx : SS sb o P Rv x y) (hf : ∀ a b, Rv a b → SS sb o (fun _ => True) Rw (f a) (g b)) :
    SS sb o P Rw (x >>= f) (y >>= g) :=
  SS.bind (Q := fun _ _ => True) hx (fun _ _ _ _ _ _ => trivial) hf

/-- **Bind on equal values** (`Rv = Eq`): one continuation on both sides. -/
theorem SS.bind_eq {α γ δ : Type} {P : St → Prop} {Q : α → St → Prop}
    {Rw : γ → δ → Prop} {x y : M α} {f : α → M γ} {g : α → M δ}
    (hx : SS sb o P Eq x y)
    (hQ : ∀ s l a t, P s → x.run o s = .ret l (.ok a, t) → Q a t)
    (hf : ∀ a, SS sb o (Q a) Rw (f a) (g a)) :
    SS sb o P Rw (x >>= f) (y >>= g) :=
  SS.bind hx hQ fun a _ h => h ▸ hf a

theorem SS.map {α β γ δ : Type} {P : St → Prop} {Rv : α → β → Prop} {Rw : γ → δ → Prop}
    {x : M α} {y : M β} (f : α → γ) (g : β → δ) (hx : SS sb o P Rv x y)
    (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) : SS sb o P Rw (f <$> x) (g <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact SS.bind' hx fun a b h => SS.pure (hfg a b h)

/-! ## Reading the state, the oracle and events -/

/-- **A two-state continuation of `get`**: the continuations may read the whole state;
`ArgvStrEq.rest` makes every field but the memory equal. -/
theorem SS.get_bind {α β : Type} {P : St → Prop} {Rv : α → β → Prop} {k : St → M α}
    {k' : St → M β}
    (hk : ∀ s s' : St, P s → ArgvStrEq sb s s' → StrBound sb s'.mem → SSAt sb o Rv (k s) (k' s') s s') :
    SS sb o P Rv (get >>= k) (get >>= k') := by
  intro s s' hP hs hB
  obtain ⟨h1, h2⟩ := hk s s' hP hs hB
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at h
    obtain ⟨r', t', hy, hr, ht, hb⟩ := h1 l r t h
    exact ⟨r', t', by rw [run_bind_ok (IR.run_get o s'), T.prepend_nil, hy], hr, ht, hb⟩
  · rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at h
    rw [run_bind_ok (IR.run_get o s'), T.prepend_nil]
    exact h2 d h

/-- `chooseInt` reads the same answer on both sides (the counters are equal). -/
theorem SS.chooseInt {P : St → Prop} : SS sb o P Eq (chooseInt : M Nat) chooseInt := by
  intro s s' _ hs hB
  have ht : HasTicks.tick s' ChoiceKind.int = HasTicks.tick s ChoiceKind.int := by
    unfold HasTicks.tick; rw [show HasTicks.ticks s' = HasTicks.ticks s from hs.ticks]
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [run_choose] at h; cases h
    refine ⟨_, _, run_choose _ _ _, ?_, hs.bump _, hB⟩
    show _ = _
    rw [ht]
  · rw [run_choose] at h; cases h

/-- `chooseInt` with the answer it reads: `o.int` at the `"todo"` state's counter. -/
theorem chooseInt_run (s : St) :
    (chooseInt : M Nat).run o s = .ret [] (.ok (o.int s.ticks.int), HasTicks.bump s .int) :=
  run_choose _ _ _

theorem SS.emit {P : St → Prop} (e : Event) : SS sb o P Eq (SemM.emit e : M Unit) (SemM.emit e) := by
  intro s s' _ hs hB
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [run_emit] at h; cases h
    exact ⟨_, _, run_emit _ _ _, rfl, hs, hB⟩
  · rw [run_emit] at h; cases h

theorem SS.liftExcept {α : Type} {P : St → Prop} (x : Except Outcome α) :
    SS sb o P Eq (IR.liftExcept x : M α) (IR.liftExcept x) :=
  fun _ _ _ hs hB => SSAt.of_run (run_liftExcept _ _ _) (run_liftExcept _ _ _) (SRes.refl _) hs hB

/-- A state update that keeps `ArgvStrEq` and `StrBound`. -/
theorem SS.modify {P : St → Prop} {f : St → St}
    (hf : ∀ s s' : St, P s → ArgvStrEq sb s s' → StrBound sb s'.mem →
      ArgvStrEq sb (f s) (f s') ∧ StrBound sb (f s').mem) :
    SS sb o P Eq (_root_.modify f : M Unit) (_root_.modify f) := by
  intro s s' hP hs hB
  obtain ⟨h1, h2⟩ := hf s s' hP hs hB
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [IR.run_modify] at h; cases h
    exact ⟨_, _, IR.run_modify _ _ _, rfl, h1, h2⟩
  · rw [IR.run_modify] at h; cases h

/-- A state update that commutes with `setMem` and keeps the memory (the counters, the roots, the
activations, …). -/
theorem SS.modify_mem {P : St → Prop} {f : St → St}
    (hf : ∀ s m, f (s.setMem m) = (f s).setMem m) (hm : ∀ s, (f s).mem = s.mem) :
    SS sb o P Eq (_root_.modify f : M Unit) (_root_.modify f) :=
  SS.modify fun _ s' _ hs hB => ⟨hs.map hf hm, by rw [hm s']; exact hB⟩

/-! ## The memory accessors -/

/-- **A memory read** with the same result on both sides. -/
theorem SS.memRead {α : Type} {P : St → Prop} {f : Mem → Except Outcome α}
    (h : ∀ s s' : St, P s → MemStrEq sb s.mem s'.mem → StrBound sb s'.mem → f s'.mem = f s.mem) :
    SS sb o P Eq (IR.memRead f : M α) (IR.memRead f) := by
  intro s s' hP hs hB
  refine SSAt.of_run (run_memRead _ _ _) (run_memRead _ _ _) ?_ hs hB
  rw [h s s' hP hs.mem hB]
  exact SRes.refl _

/-- `SS.memRead` from a `Mem`-level premise. -/
theorem SS.memRead_mem {α : Type} {P : St → Prop} {f : Mem → Except Outcome α}
    (h : ∀ m m', MemStrEq sb m m' → StrBound sb m' → f m' = f m) :
    SS sb o P Eq (IR.memRead f : M α) (IR.memRead f) :=
  SS.memRead fun _ _ _ hm hB => h _ _ hm hB

/-- **A memory write**: success on the `"todo"` side gives success on the `file` side at related
memories, and the same outcome otherwise. -/
theorem SS.memWrite {P : St → Prop} {f : Mem → Except Outcome Mem}
    (h : ∀ s s' : St, P s → MemStrEq sb s.mem s'.mem → StrBound sb s'.mem →
      (∀ m1, f s.mem = .ok m1 → ∃ m1', f s'.mem = .ok m1' ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
      (∀ e, f s.mem = .error e → f s'.mem = .error e)) :
    SS sb o P Eq (IR.memWrite f : M Unit) (IR.memWrite f) := by
  intro s s' hP hs hB
  obtain ⟨hok, herr⟩ := h s s' hP hs.mem hB
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_memWrite] at hx
    cases e1 : f s.mem with
    | ok m1 =>
      rw [e1] at hx; cases hx
      obtain ⟨m1', e2, hm, hb⟩ := hok m1 e1
      exact ⟨.ok (), _, by rw [run_memWrite, e2], rfl, hs.setMem hm, hb⟩
    | error e =>
      rw [e1] at hx; cases hx
      exact ⟨.error e, _, by rw [run_memWrite, herr e e1], rfl, hs, hB⟩
  · rw [run_memWrite] at hx
    cases e1 : f s.mem <;> rw [e1] at hx <;> cases hx

/-- `SS.memWrite` from a `Mem`-level premise. -/
theorem SS.memWrite_mem {P : St → Prop} {f : Mem → Except Outcome Mem}
    (h : ∀ m m', MemStrEq sb m m' → StrBound sb m' →
      (∀ m1, f m = .ok m1 → ∃ m1', f m' = .ok m1' ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
      (∀ e, f m = .error e → f m' = .error e)) :
    SS sb o P Eq (IR.memWrite f : M Unit) (IR.memWrite f) :=
  SS.memWrite fun _ _ _ hm hB => h _ _ hm hB

/-- **A memory step with a result**: success on the `"todo"` side gives success on the `file` side
with an `Rv`-related result at related memories, and the same outcome otherwise. -/
theorem SS.liftMem {α β : Type} {P : St → Prop} {Rv : α → β → Prop}
    {f : Mem → Except Outcome (α × Mem)} {f' : Mem → Except Outcome (β × Mem)}
    (h : ∀ s s' : St, P s → MemStrEq sb s.mem s'.mem → StrBound sb s'.mem →
      (∀ a m1, f s.mem = .ok (a, m1) →
        ∃ b m1', f' s'.mem = .ok (b, m1') ∧ Rv a b ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
      (∀ e, f s.mem = .error e → f' s'.mem = .error e)) :
    SS sb o P Rv (IR.liftMem f : M α) (IR.liftMem f') := by
  intro s s' hP hs hB
  obtain ⟨hok, herr⟩ := h s s' hP hs.mem hB
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_liftMem] at hx
    cases e1 : f s.mem with
    | ok p =>
      obtain ⟨a, m1⟩ := p
      rw [e1] at hx; cases hx
      obtain ⟨b, m1', e2, hR, hm, hb⟩ := hok a m1 e1
      exact ⟨.ok b, _, by rw [run_liftMem, e2], hR, hs.setMem hm, hb⟩
    | error e =>
      rw [e1] at hx; cases hx
      exact ⟨.error e, _, by rw [run_liftMem, herr e e1], rfl, hs, hB⟩
  · rw [run_liftMem] at hx
    cases e1 : f s.mem <;> rw [e1] at hx <;> cases hx

/-- `SS.liftMem` from a `Mem`-level premise. -/
theorem SS.liftMem_mem {α β : Type} {P : St → Prop} {Rv : α → β → Prop}
    {f : Mem → Except Outcome (α × Mem)} {f' : Mem → Except Outcome (β × Mem)}
    (h : ∀ m m', MemStrEq sb m m' → StrBound sb m' →
      (∀ a m1, f m = .ok (a, m1) →
        ∃ b m1', f' m' = .ok (b, m1') ∧ Rv a b ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
      (∀ e, f m = .error e → f' m' = .error e)) :
    SS sb o P Rv (IR.liftMem f : M α) (IR.liftMem f') :=
  SS.liftMem fun _ _ _ hm hB => h _ _ hm hB

/-! ## One machine step -/

/-- **One configuration's clause of `StepStrSim`** from an `SSAt` of its `mstep` run (the two
machine components are equal, `MCfgStrEq`). -/
theorem stepStr_of_SSAt {m : Module} {x x' : MCfg} (hx : MCfgStrEq sb x x')
    (h : SSAt sb o Eq (haveI : Who := Who.main;
        (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) x.2 x'.2) :
    (∀ l y, machineT {} m o x = .ret l y →
      ∃ y', machineT {} m o x' = .ret l y' ∧ StepStrRel sb y y') ∧
    (∀ d, machineT {} m o x = .div d → machineT {} m o x' = .div d) := by
  obtain ⟨h1, h2⟩ := h
  have e1 : x'.1 = x.1 := hx.1
  unfold machineT SemM.cstep
  rw [e1]
  constructor
  · intro l y hy
    generalize hr : (haveI : Who := Who.main;
      (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = rx at hy
    cases rx with
    | div d => cases hy
    | ret l0 p =>
      obtain ⟨r0, t0⟩ := p
      rw [T.map_ret] at hy
      injection hy with hl hp
      subst hl hp
      obtain ⟨r', t', hy', hR, ht, hb⟩ := h1 l0 r0 t0 hr
      refine ⟨_, by rw [hy', T.map_ret], ?_⟩
      rcases r0 with e | (a | b) <;> rcases r' with e' | (a' | b') <;>
        simp only [SRes, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hR <;>
        first | exact hR.elim | skip
      · subst hR; exact ⟨rfl, ht⟩
      · subst hR; exact ⟨rfl, ht, hb⟩
      · subst hR; exact ⟨rfl, ht⟩
  · intro d hd
    generalize hr : (haveI : Who := Who.main;
      (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = rx at hd
    cases rx with
    | ret l0 p => rw [T.map_ret] at hd; cases hd
    | div d0 =>
      have := h2 d0 hr
      rw [this]
      exact hd

/-- **`StepStrSim` from an `SSAt` of every guarded configuration's `mstep` run.** -/
theorem stepStrSim_of_SSAt {m : Module} {P : MCfg → Prop}
    (h : ∀ x x', P x → MCfgStrEq sb x x' →
      SSAt sb o Eq (haveI : Who := Who.main;
          (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
        (haveI : Who := Who.main;
          (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) x.2 x'.2) :
    StepStrSim m o sb P :=
  fun x x' hx hxx => stepStr_of_SSAt hxx (h x x' hx hxx)

end

end Equiv.Whole.ArgvStrEq
