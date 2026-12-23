import Equiv.Whole.UBFreeOracleIndepBLeaves

/-!
# Oracle independence (B): the walker's kit for the self-simulation

Each primitive of a defined function's step relates to
itself under renaming: `SelfR J x` is `RSI (J ·.mem) Eq x x`, the run of `x` at two oracles with
equal environment answers, from two renamed states whose memories satisfy `J`, gives the same events
and result (UB messages up to `OutRel`), renamed end states whose memories satisfy `J`, or `oom` on a
side. `SelfR J` is closed under the monad's structure (`SelfR.closed`), so a definition is proved
blind by one walk (`semwalk`) once its leaves are: the leaves here are the state and oracle
primitives (`emit`, `liftExcept`, the environment's answer `chooseEnv`, a `get` whose continuation
does not see addresses, a `modify` of the fields other than the memory) and the memory operations
(`memRead`, `memWrite`, `liftMem`) at functions that relate renamed memories satisfying `J`.

The internal oracle (`chooseInt`, `decode .int`) is **not** a leaf: its answers differ between the
two oracles. Under `NoDynAlloc` it is unreachable after the set-up (no `alloca`, `malloc`,
`freeze`, weak `cmpxchg`, `byval` copy or floating-point choice); the step walk excludes those
branches by the fragment's guards.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM Lean.Order
set_option autoImplicit false

/-- **`x` is blind to the layout under the memory invariant `J`.** -/
def SelfR {α : Type} (J : Mem → Prop) (x : M α) : Prop := RSI (fun s => J s.mem) Eq x x

theorem ResRelU.refl {α : Type} : ∀ r : Except Outcome α, ResRelU Eq r r
  | .ok _ => rfl
  | .error e => OutRel.refl e

section Kit
variable {J : Mem → Prop}

theorem SelfR.pure' {α : Type} (a : α) : SelfR J (Pure.pure a : M α) := RSI.pure rfl

theorem SelfR.bind {α β : Type} {x : M α} {f : α → M β} (hx : SelfR J x)
    (hf : ∀ a, SelfR J (f a)) : SelfR J (x >>= f) :=
  RSI.bind hx fun a _ h => h ▸ hf a

instance SelfR.closed : SemM.Closed (fun _ x => SelfR J x) where
  pure a := SelfR.pure' a
  bind hx hf := SelfR.bind hx hf

theorem SelfR.throw' {α : Type} (e : Outcome) : SelfR J (throw e : M α) := RSI.throw e

theorem SelfR.throwThe' {α : Type} (e : Outcome) : SelfR J (throwThe Outcome e : M α) :=
  RSI.throw e

theorem SelfR.map {α β : Type} (g : α → β) {x : M α} (hx : SelfR J x) : SelfR J (g <$> x) :=
  SemM.Closed.map (Φ := fun _ x => SelfR J x) g hx

theorem SelfR.seq_right {α β : Type} {x : M α} {y : M β} (hx : SelfR J x) (hy : SelfR J y) :
    SelfR J (x *> y) := by
  rw [seqRight_eq_bind]; exact SelfR.bind hx fun _ => hy

theorem SelfR.discard {α : Type} {x : M α} (hx : SelfR J x) : SelfR J (Functor.discard x) :=
  SemM.Closed.discard (Φ := fun _ x => SelfR J x) hx

theorem SelfR.mapM_list {α β : Type} {g : α → M β} (hg : ∀ a, SelfR J (g a)) :
    ∀ {xs : List α}, SelfR J (xs.mapM g) :=
  @fun xs => SemM.Closed.mapM (Φ := fun _ x => SelfR J x) hg xs

theorem SelfR.forIn_list {α β : Type} {xs : List α} {b : β} {g : α → β → M (ForInStep β)}
    (hg : ∀ a b, SelfR J (g a b)) : SelfR J (forIn xs b g) :=
  SemM.Closed.forIn (Φ := fun _ x => SelfR J x) hg xs b

theorem SelfR.forIn_array {α β : Type} {g : α → β → M (ForInStep β)}
    (hg : ∀ a b, SelfR J (g a b)) (xs : Array α) (b : β) : SelfR J (forIn xs b g) :=
  SemM.Closed.forIn_array (Φ := fun _ x => SelfR J x) hg xs b

theorem SelfR.foldlM_list {α β : Type} {g : β → α → M β} (hg : ∀ b a, SelfR J (g b a)) :
    ∀ {xs : List α} {b : β}, SelfR J (xs.foldlM g b) :=
  @fun xs b => SemM.Closed.foldlM (Φ := fun _ x => SelfR J x) hg xs b

/-! ### State and oracle primitives -/

theorem SelfR.emit' (e : Event) : SelfR J (SemM.emit e : M Unit) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [run_emit] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_emit _ _ _, rfl, hs, hI, hI'⟩)

theorem SelfR.liftExcept' {α : Type} (x : Except Outcome α) : SelfR J (IR.liftExcept x : M α) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [IR.run_liftExcept] at hx; cases hx
  exact .inr (.inr ⟨_, _, IR.run_liftExcept _ _ _, ResRelU.refl _, hs, hI, hI'⟩)

theorem SelfR.liftExceptG {α : Type} (x : Except Outcome α) :
    SelfR J (_root_.liftExcept x : M α) := by
  rw [← IR.liftExcept_eq]; exact SelfR.liftExcept' x

/-- The environment's answer: the same at two oracles with equal environment answers, at the same
counter (`StRen.tick`). -/
theorem SelfR.chooseEnv' : SelfR J (FVM.chooseEnv : M Nat) := by
  intro o o' s s' l r t he hI hI' hs hx
  rw [FVM.chooseEnv, run_choose] at hx; cases hx
  refine .inr (.inr ⟨_, _, run_choose _ _ _, ?_, hs.bump _, hI, hI'⟩)
  show o.get .env _ = o'.get .env _
  rw [Orc.get_env, Orc.get_env, he, hs.tick]

/-- A `get` whose continuation does not see the memory's addresses (it is the same at the state
with its memory blinded), and is blind at every state. -/
theorem SelfR.get_bind {α : Type} {k : St → M α} (hk : ∀ s, k (St.blind s) = k s)
    (hk' : ∀ s, SelfR J (k s)) : SelfR J (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t he hI hI' hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t he hI hI' hs hx

/-- A `modify` of the fields other than the memory: it commutes with blinding the memory. -/
theorem SelfR.modify' {g : St → St} (hb : ∀ s, g (St.blind s) = St.blind (g s))
    (hm : ∀ s, (g s).mem = s.mem) : SelfR J (modify g : M Unit) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [IR.run_modify] at hx; cases hx
  refine .inr (.inr ⟨_, _, IR.run_modify _ _ _, rfl, ?_, ?_, ?_⟩)
  · show St.blind (g s) = St.blind (g s')
    rw [← hb, ← hb, hs]
  · show J (g s).mem; rw [hm]; exact hI
  · show J (g s').mem; rw [hm]; exact hI'

/-! ### Memory primitives -/

/-- A memory read that is blind on renamed memories satisfying `J`. -/
def ReadBlind {α : Type} (J : Mem → Prop) (f : Mem → Except Outcome α) : Prop :=
  ∀ m m', AddrRen m m' → J m → J m' → ResRelU Eq (f m) (f m')

/-- A memory write that keeps `J` and renaming, up to `oom` on a side and UB messages. -/
def WriteBlind {α : Type} (J : Mem → Prop) (f : Mem → Except Outcome (α × Mem)) : Prop :=
  ∀ m m', AddrRen m m' → J m → J m' →
    f m = .error .oom ∨ f m' = .error .oom ∨
      (∃ e e', f m = .error e ∧ f m' = .error e' ∧ OutRel e e') ∨
      ∃ a m1 m1', f m = .ok (a, m1) ∧ f m' = .ok (a, m1') ∧ AddrRen m1 m1' ∧ J m1 ∧ J m1'

theorem SelfR.memRead' {α : Type} {f : Mem → Except Outcome α} (h : ReadBlind J f) :
    SelfR J (memRead f : M α) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [run_memRead] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_memRead _ _ _, h _ _ hs.mem hI hI', hs, hI, hI'⟩)

theorem SelfR.liftMem' {α : Type} {f : Mem → Except Outcome (α × Mem)} (h : WriteBlind J f) :
    SelfR J (liftMem f : M α) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [run_liftMem] at hx
  rcases h s.mem s'.mem hs.mem hI hI' with h1 | h1 | ⟨e, e', h1, h2, hR⟩ |
    ⟨a, m1, m1', h1, h2, hm, hJ, hJ'⟩
  · rw [h1] at hx; cases hx; exact .inl rfl
  · exact .inr (.inl ⟨_, _, by rw [run_liftMem, h1]⟩)
  · rw [h1] at hx; cases hx
    exact .inr (.inr ⟨.error e', _, by rw [run_liftMem, h2], hR, hs, hI, hI'⟩)
  · rw [h1] at hx; cases hx
    exact .inr (.inr ⟨.ok a, _, by rw [run_liftMem, h2], rfl, hs.setMem hm, hJ, hJ'⟩)

/-- `memWrite f` is `liftMem` of `f` with a unit result. -/
theorem memWrite_eq_liftMem (f : Mem → Except Outcome Mem) :
    (memWrite f : M Unit) = liftMem (fun m => (f m).map fun m1 => ((), m1)) := by
  apply SemM.ext; intro o s
  rw [run_memWrite, run_liftMem]
  cases f s.mem <;> rfl

theorem SelfR.memWrite' {f : Mem → Except Outcome Mem}
    (h : WriteBlind J (fun m => (f m).map fun m1 => ((), m1))) :
    SelfR J (memWrite f : M Unit) := by
  rw [memWrite_eq_liftMem]; exact SelfR.liftMem' h

theorem SelfR.ub' {α : Type} (why : String) : SelfR J (ub why : M α) := SelfR.throw' _
theorem SelfR.unsupported' {α : Type} (w : String) : SelfR J (unsupported w : M α) := SelfR.throw' _
theorem SelfR.throwIllFormed' {α : Type} (w : String) : SelfR J (throwIllFormed w : M α) :=
  SelfR.throw' _

end Kit

attribute [semwalk] SelfR.pure' SelfR.throw' SelfR.throwThe' SelfR.bind SelfR.map
  SelfR.seq_right SelfR.discard SelfR.mapM_list SelfR.forIn_list SelfR.forIn_array
  SelfR.foldlM_list SelfR.emit' SelfR.liftExcept' SelfR.liftExceptG SelfR.chooseEnv'
  SelfR.get_bind SelfR.modify' SelfR.ub' SelfR.unsupported' SelfR.throwIllFormed'

end Equiv.Whole.UBFreeOracleIndepB
