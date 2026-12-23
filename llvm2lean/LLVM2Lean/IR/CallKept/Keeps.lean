import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.CallKept.Main
import LLVM2Lean.IR.CallKept.Mem

/-!
# Steps that keep `CallKept`: the toolkit of the primitive obligations

Most of what a primitive of `sem cfg m` does keeps `CallKept` from the state it starts in: it
reads the memory, writes bytes, frees or creates a block, marks one escaped, or touches the state
outside the memory. `Keeps x` says so of a computation (every run that returns does), and is
closed under `bind`, the state primitives and the loops (`Keeps.bind`, `Keeps.forIn_list`, …), so
an obligation reduces to its few steps that move the frames, `used` or a `hidden` flag
(`pushFrameB`, `popFrame`, `alloca`, `stacksave`/`stackrestore`, `hideFrame`), each a lemma on
`FnKept`/`SuspKept` (`IR/CallKept/Mem.lean`, `IR/CallKept/Tail.lean`). A memory update is closed by
`Keeps.memWrite`/`Keeps.liftMem` and a lemma of `IR/CallKept/Mem.lean`.

* **`KT`'s state rules**: Sound's `ST` rules (`IR/Sound/Logic.lean`) with every outcome allowed,
  which they need (`illFormed` is an outcome too), the throwing primitives included.
* **`Keeps`**, its rules and the primitives that keep `CallKept`; `post_ext` and `fnKept_ext`, the
  side condition of `Keeps.kt_bind` for a call's and a running frame's assertion.
* **`KeepsR`**: `Keeps` with a fact about the result, for the steps whose result decides the
  postcondition (an environment step's, `IR/CallKept/EnvAct.lean`).
* **`KeepsSince`, `KeepsFrom`**: for a step that installs a memory wholesale (`setMem`).
* **The tactics** `ck_keeps` (`keeps_struct`, `ck_keeps_leaf`), `keepsR_struct` and `keepsR_leaf`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound

/-! ## State rules of `KT` -/

section KTRules
variable {α β : Type} {P : St → Prop} {Q : α → St → Prop}

theorem KT.throw (e : Outcome) : KT P (throw e : M α) Q :=
  KT.of_run fun _ _ _ => by simp

/-- An impossible precondition. -/
theorem KT.false {x : M α} : KT (fun _ => False) x Q :=
  ⟨fun _ _ _ h => h.elim⟩

/-- A throw followed by anything. -/
theorem KT.throw_bind (e : Outcome) {f : α → M β} {Q : β → St → Prop} :
    KT P ((MonadExcept.throw e : M α) >>= f) Q :=
  (KT.throw e).bind (R := fun _ _ => False) fun _ => KT.false

/-- The throwing primitives, alone and in front of a continuation. -/
theorem KT.ub (w : String) : KT P (IR.ub w : M α) Q := KT.throw _
theorem KT.unsupported (w : String) : KT P (IR.unsupported w : M α) Q := KT.throw _
theorem KT.throwIllFormed (w : String) : KT P (LLVM2Lean.IR.throwIllFormed w : M α) Q := KT.throw _
theorem KT.ub_bind {α β : Type} {P : St → Prop} (w : String) {f : α → M β} {Q : β → St → Prop} :
    KT P ((IR.ub w : M α) >>= f) Q := KT.throw_bind _
theorem KT.unsupported_bind {α β : Type} {P : St → Prop} (w : String) {f : α → M β}
    {Q : β → St → Prop} : KT P ((IR.unsupported w : M α) >>= f) Q := KT.throw_bind _
theorem KT.throwIllFormed_bind {α β : Type} {P : St → Prop} (w : String) {f : α → M β}
    {Q : β → St → Prop} : KT P ((LLVM2Lean.IR.throwIllFormed w : M α) >>= f) Q := KT.throw_bind _

/-! The state rules that throw nothing are Sound's (`ST.toKT`). The memory rules below are not:
Sound's `ST.memRead` and its siblings ask that a failure not be `illFormed` (`NotIll`), which `KT`
allows. -/

theorem KT.get : KT P (get : M St) (fun a s => a = s ∧ P s) := ST.toKT ST.get

theorem KT.getMem : KT P getMem (fun a s => a = s.mem ∧ P s) := ST.toKT ST.getMem

theorem KT.modify {f : St → St} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (f s)) :
    KT P (modify f : M Unit) Q := ST.toKT (ST.modify h)

theorem KT.setMem {m : Mem} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (s.setMem m)) :
    KT P (IR.setMem m) Q := ST.toKT (ST.setMem h)

theorem KT.liftExcept {r : Except Outcome α}
    (h : ∀ s, P s → ∀ a, r = .ok a → Q a s) : KT P (IR.liftExcept r) Q := by
  cases r with
  | ok a => exact KT.pure a fun s hs => h s hs a rfl
  | error e => exact KT.throw e

theorem KT.memRead {f : Mem → Except Outcome α}
    (h : ∀ s, P s → ∀ a, f s.mem = .ok a → Q a s) : KT P (IR.memRead f) Q :=
  KT.getMem.bind fun _ => KT.liftExcept fun s ⟨hm, hs⟩ a ha => h s hs a (hm ▸ ha)

theorem KT.memWrite {f : Mem → Except Outcome Mem} {Q : Unit → St → Prop}
    (h : ∀ s, P s → ∀ m, f s.mem = .ok m → Q () (s.setMem m)) : KT P (IR.memWrite f) Q := by
  refine KT.intro fun s₀ hs₀ => ?_
  refine (KT.getMem (P := fun s => s = s₀)).bind fun m => ?_
  refine KT.bind (R := fun m' s => s = s₀ ∧ f s₀.mem = .ok m')
    (KT.liftExcept fun s ⟨hm, hs⟩ a ha => ⟨hs, hs ▸ hm ▸ ha⟩) fun m' => ?_
  exact KT.setMem fun s ⟨hs, hf⟩ => hs ▸ h s₀ hs₀ m' hf

/-- **A call's copies' charge** (`chargeCopies`): none when `n = 0`, else the memory's charge. -/
theorem KT.chargeCopies {P' : St → Prop} {Q' : Unit → St → Prop} {cfg : SemCfg} {n : Nat}
    (h0 : n = 0 → ∀ s, P' s → Q' () s)
    (h : ∀ s, P' s → ∀ mm, s.mem.charge cfg.budget n = .ok mm → Q' () (s.setMem mm)) :
    KT P' (IR.chargeCopies cfg n) Q' := by
  unfold IR.chargeCopies
  simp only [stackWrite_charge]
  try dsimp only
  split
  · rename_i hn; exact KT.pure _ fun s hs => h0 (by simpa using hn) s hs
  · exact KT.memWrite h

/-- **Giving a call's copies' charge back** (`releaseCopies`): none when `n = 0`, else the
memory's `uncharge`. -/
theorem KT.releaseCopies {P' : St → Prop} {Q' : Unit → St → Prop} {n : Nat}
    (h0 : n = 0 → ∀ s, P' s → Q' () s)
    (h : ∀ s, P' s → Q' () (s.setMem (uncharged s.mem n))) :
    KT P' (IR.releaseCopies n) Q' := by
  unfold IR.releaseCopies
  simp only [stackWrite_uncharge]
  try dsimp only
  split
  · rename_i hn; exact KT.pure _ fun s hs => h0 (by simpa using hn) s hs
  · exact KT.memWrite fun s hs mm hm => by obtain rfl := uncharge_ok hm; exact h s hs

theorem KT.liftMem {f : Mem → Except Outcome (α × Mem)}
    (h : ∀ s, P s → ∀ a m, f s.mem = .ok (a, m) → Q a (s.setMem m)) : KT P (IR.liftMem f) Q := by
  refine KT.intro fun s₀ hs₀ => ?_
  refine (KT.getMem (P := fun s => s = s₀)).bind fun m => ?_
  refine KT.bind (R := fun p s => s = s₀ ∧ f s₀.mem = .ok p)
    (KT.liftExcept fun s ⟨hm, hs⟩ a ha => ⟨hs, hs ▸ hm ▸ ha⟩) fun p => ?_
  obtain ⟨a, m'⟩ := p
  refine (KT.setMem (Q := fun _ s => Q a s) fun s ⟨hs, hf⟩ => hs ▸ h s₀ hs₀ a m' hf).bind
    fun _ => KT.pure a fun _ h => h

/-- `forIn` over a list with an invariant on the accumulator. -/
theorem KT.forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (I : β → St → Prop) (hf : ∀ x ∈ xs, ∀ b, KT (I b) (f x b) (fun r s => I r.value s)) :
    KT (I b) (forIn xs b f) I := by
  induction xs generalizing b with
  | nil => exact KT.pure b fun _ h => h
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hf x (List.mem_cons_self ..) b).bind fun r => ?_
    cases r with
    | done b' => exact KT.pure b' fun _ h => h
    | yield b' => exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- `List.mapM` with a state invariant. -/
theorem KT.mapM_list {γ : Type} {f : γ → M β} (I : St → Prop) :
    ∀ {xs : List γ}, (∀ x ∈ xs, KT I (f x) (fun _ s => I s)) → KT I (xs.mapM f) (fun _ s => I s)
  | [], _ => KT.pure [] fun _ h => h
  | x :: xs, hf => by
    rw [List.mapM_cons]
    refine (hf x (List.mem_cons_self ..)).bind fun _ => ?_
    exact (KT.mapM_list I (xs := xs) fun y hy => hf y (List.mem_cons_of_mem _ hy)).bind
      fun _ => KT.pure _ fun _ h => h

/-- `List.foldlM` with an invariant on the accumulator. -/
theorem KT.foldlM_list {γ : Type} {f : β → γ → M β} (I : β → St → Prop) :
    ∀ {xs : List γ} {b : β}, (∀ x ∈ xs, ∀ b, KT (I b) (f b x) I) → KT (I b) (xs.foldlM f b) I
  | [], b, _ => KT.pure b fun _ h => h
  | x :: xs, b, hf => by
    rw [List.foldlM_cons]
    exact (hf x (List.mem_cons_self ..) b).bind fun b' =>
      KT.foldlM_list I (xs := xs) fun y hy => hf y (List.mem_cons_of_mem _ hy)

/-- A postcondition that every result and state satisfies. -/
theorem KT.of_post {α : Type} {P : St → Prop} {x : M α} {Q : α → St → Prop}
    (h : ∀ a s, Q a s) : KT P x Q :=
  KT.of_run fun _ _ _ => by split <;> first | trivial | exact h _ _

/-- Anything in front of a continuation, forgetting the state. -/
theorem KT.any_bind {α β : Type} {P : St → Prop} {x : M α} {f : α → M β} {Q : β → St → Prop}
    (hf : ∀ a, KT (fun _ => True) (f a) Q) : KT P (x >>= f) Q :=
  KT.bind (R := fun _ _ => True) (KT.of_post fun _ _ => trivial) hf

/-- Two state triples of one computation, together. -/
theorem KT.and {α : Type} {P : St → Prop} {x : M α} {Q₁ Q₂ : α → St → Prop}
    (h₁ : KT P x Q₁) (h₂ : KT P x Q₂) : KT P x (fun a s => Q₁ a s ∧ Q₂ a s) :=
  KT.of_run fun o s hs => by
    have a := h₁.run (o := o) hs
    have b := h₂.run (o := o) hs
    revert a b
    split
    · exact fun a b => ⟨a, b⟩
    · exact fun _ _ => trivial
    · exact fun _ _ => trivial

/-- A map keeps a state assertion. -/
theorem KT.map_same {α β : Type} {P : St → Prop} {x : M α} {f : α → β}
    (h : KT P x (fun _ s => P s)) : KT P (f <$> x) (fun _ s => P s) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => KT.pure _ fun _ h => h

end KTRules

/-! ## Computations that keep `CallKept` -/

/-- **`x` keeps `CallKept`** from the state it starts in: every run that returns does. -/
def Keeps {α : Type} (x : M α) : Prop :=
  ∀ s₀, KT (· = s₀) x (fun _ s => CallKept (globOf s₀.mem) (globOf s.mem))

namespace Keeps
variable {α β : Type} {x : M α}

/-- Using `Keeps`: any postcondition that follows from the precondition and `CallKept`. -/
theorem kt {P : St → Prop} {Q : α → St → Prop} (hx : Keeps x)
    (h : ∀ a s₀ s, P s₀ → CallKept (globOf s₀.mem) (globOf s.mem) → Q a s) : KT P x Q :=
  KT.intro fun s₀ hs₀ => (hx s₀).conseq (fun _ h => h) fun a s hk => h a s₀ s hs₀ hk

/-- A computation that keeps `CallKept` in front of a continuation, under a precondition that
`CallKept` extends (`Post g`, `FnKept g`). -/
theorem kt_bind {P : St → Prop} {f : α → M β} {Q : β → St → Prop} (hx : Keeps x)
    (hP : ∀ s₀ s, P s₀ → CallKept (globOf s₀.mem) (globOf s.mem) → P s)
    (hf : ∀ a, KT P (f a) Q) : KT P (x >>= f) Q :=
  (hx.kt (Q := fun _ => P) fun _ s₀ s h hk => hP s₀ s h hk).bind hf

/-- A call's postcondition is kept. -/
theorem post (hx : Keeps x) (g : Glob) : KT (Post g) x (fun _ => Post g) :=
  hx.kt fun _ _ _ h hk => CallKept.trans h hk

/-- A defined function's running frame is kept. -/
theorem fnKept (hx : Keeps x) (g : Glob) :
    KT (fun s => FnKept g (globOf s.mem)) x (fun _ s => FnKept g (globOf s.mem)) :=
  hx.kt fun _ _ _ h hk => h.callKept hk

theorem of_kt (h : ∀ s₀, KT (· = s₀) x (fun _ s => CallKept (globOf s₀.mem) (globOf s.mem))) :
    Keeps x := h

/-- A computation that never changes the memory. -/
theorem of_mem (h : ∀ s₀, KT (· = s₀) x (fun _ s => s.mem = s₀.mem)) : Keeps x :=
  fun s₀ => (h s₀).conseq (fun _ h => h) fun _ _ hs => hs ▸ CallKept.refl _

theorem pure (a : α) : Keeps (pure a : M α) :=
  fun _ => KT.pure a fun _ h => h ▸ CallKept.refl _

theorem bind {f : α → M β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) :=
  fun s₀ => (hx s₀).bind fun a => KT.intro fun s₁ hk =>
    (hf a s₁).conseq (fun _ h => h) fun _ _ h => hk.trans h

theorem map {f : α → β} (hx : Keeps x) : Keeps (f <$> x) := by
  rw [map_eq_pure_bind]; exact hx.bind fun _ => Keeps.pure _

theorem throw (e : Outcome) : Keeps (throw e : M α) := fun _ => KT.throw e

theorem discard (hx : Keeps x) : Keeps (Functor.discard x) := by
  unfold Functor.discard; rw [map_const]; exact hx.map

theorem ub (w : String) : Keeps (IR.ub w : M α) := Keeps.throw _
theorem unsupported (w : String) : Keeps (IR.unsupported w : M α) := Keeps.throw _
theorem throwIllFormed (w : String) : Keeps (LLVM2Lean.IR.throwIllFormed w : M α) := Keeps.throw _

theorem get : Keeps (get : M St) :=
  of_mem fun _ => KT.get.conseq (fun _ h => h) fun _ _ ⟨_, h⟩ => h ▸ rfl

theorem getMem : Keeps getMem :=
  of_mem fun _ => KT.getMem.conseq (fun _ h => h) fun _ _ ⟨_, h⟩ => h ▸ rfl

/-- A state update outside the memory. -/
theorem modify {f : St → St} (hf : ∀ s, (f s).mem = s.mem) : Keeps (modify f : M Unit) :=
  of_mem fun _ => KT.modify fun s h => h ▸ hf s

theorem memRead {f : Mem → Except Outcome α} : Keeps (IR.memRead f) :=
  of_mem fun _ => KT.memRead fun _ h _ _ => h ▸ rfl

theorem liftExcept {r : Except Outcome α} : Keeps (IR.liftExcept r) :=
  of_mem fun _ => KT.liftExcept fun _ h _ _ => h ▸ rfl

/-- A memory update that keeps `CallKept`. -/
theorem memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', f mm = .ok mm' → CallKept (globOf mm) (globOf mm')) : Keeps (IR.memWrite f) :=
  fun _ => KT.memWrite fun _ h _ hm => h ▸ hf _ _ hm

/-- A memory operation with a result that keeps `CallKept`. -/
theorem liftMem {f : Mem → Except Outcome (α × Mem)}
    (hf : ∀ mm a mm', f mm = .ok (a, mm') → CallKept (globOf mm) (globOf mm')) :
    Keeps (IR.liftMem f) :=
  fun _ => KT.liftMem fun _ h _ _ hm => h ▸ hf _ _ _ hm

theorem ite {p : Prop} [Decidable p] {y : M α} (hx : p → Keeps x) (hy : ¬ p → Keeps y) :
    Keeps (if p then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x ∈ xs, ∀ b, Keeps (f x b)) : Keeps (forIn xs b f) := fun s₀ =>
  (KT.forIn_list (fun _ s => CallKept (globOf s₀.mem) (globOf s.mem)) (b := b)
    fun x hx b => (hf x hx b).kt fun _ _ _ h hk => h.trans hk).conseq
    (fun _ h => h ▸ CallKept.refl _) fun _ _ h => h

theorem mapM_list {γ : Type} {f : γ → M β} {xs : List γ} (hf : ∀ x ∈ xs, Keeps (f x)) :
    Keeps (xs.mapM f) := fun s₀ =>
  (KT.mapM_list (fun s => CallKept (globOf s₀.mem) (globOf s.mem))
    fun x hx => (hf x hx).kt fun _ _ _ h hk => h.trans hk).conseq
    (fun _ h => h ▸ CallKept.refl _) fun _ _ h => h

theorem foldlM_list {γ : Type} {f : β → γ → M β} {xs : List γ} {b : β}
    (hf : ∀ x ∈ xs, ∀ b, Keeps (f b x)) : Keeps (xs.foldlM f b) := fun s₀ =>
  (KT.foldlM_list (fun _ s => CallKept (globOf s₀.mem) (globOf s.mem)) (b := b)
    fun x hx b => (hf x hx b).kt fun _ _ _ h hk => h.trans hk).conseq
    (fun _ h => h ▸ CallKept.refl _) fun _ _ h => h

end Keeps

/-! ## More primitives

The oracle's draws (`chooseInt`, `chooseEnv`), the address table, an event, and `ptrtoint`'s
exposure (`StG.expose`, which marks a block escaped). -/

section Primitives
variable {α : Type}

theorem Keeps.throwThe (e : Outcome) : Keeps (throwThe Outcome e : M α) := Keeps.throw (α := α) e

theorem Keeps.getAddrs : Keeps getAddrs :=
  Keeps.of_mem fun _ => KT.of_run fun _ _ h => h ▸ rfl

theorem Keeps.chooseInt : Keeps (chooseInt : M Nat) :=
  Keeps.of_mem fun _ => KT.of_run fun _ _ h => h ▸ rfl

theorem Keeps.chooseEnv : Keeps (chooseEnv : M Nat) :=
  Keeps.of_mem fun _ => KT.of_run fun _ _ h => h ▸ rfl

/-- A state update whose memory change keeps `CallKept`. -/
theorem Keeps.modify_kept {f : St → St} (hf : ∀ s, CallKept (globOf s.mem) (globOf (f s).mem)) :
    Keeps (_root_.modify f : M Unit) :=
  fun _ => KT.modify fun s h => h ▸ hf s

/-- `ptrtoint`'s exposure (`StG.expose`) marks a block escaped. -/
theorem Keeps.expose (q : Ptr) : Keeps (_root_.modify (·.expose q) : M Unit) :=
  Keeps.modify_kept fun s => by rw [St.mem_expose]; exact callKept_escape _ _

/-- Emitting an event leaves the state alone. -/
theorem Keeps.emit (e : Event) : Keeps (SemM.emit e : M Unit) :=
  Keeps.of_mem fun _ => KT.of_run fun _ _ h => h ▸ rfl

end Primitives

/-! ## Extending a precondition by `CallKept`

The side condition of `Keeps.kt_bind` for the two preconditions the obligations carry: a call's
`CallKept g` and a running frame's `FnKept g`. -/

/-- `CallKept g` of the current state is extended by `CallKept`. -/
theorem post_ext (g : Glob) (s₀ s : St) (h : CallKept g (globOf s₀.mem))
    (hk : CallKept (globOf s₀.mem) (globOf s.mem)) : CallKept g (globOf s.mem) := h.trans hk

/-- A running frame's assertion is extended by `CallKept`. -/
theorem fnKept_ext (g : Glob) (s₀ s : St) (h : FnKept g (globOf s₀.mem))
    (hk : CallKept (globOf s₀.mem) (globOf s.mem)) : FnKept g (globOf s.mem) := h.callKept hk

/-! ## Keeping `CallKept` with a fact about the result -/

/-- **`x` keeps `CallKept`** from the state it starts in, and every value it returns satisfies
`R`: `Keeps` with a result predicate, for the steps whose result decides the postcondition
(`StepA`). -/
def KeepsR {α : Type} (R : α → Prop) (x : M α) : Prop :=
  ∀ s₀, KT (· = s₀) x (fun a s => R a ∧ CallKept (globOf s₀.mem) (globOf s.mem))

namespace KeepsR

variable {α β : Type} {R : α → Prop} {x : M α}

/-- Using `KeepsR`: any postcondition that follows from the precondition, the result's fact and
`CallKept`. -/
theorem kt {P : St → Prop} {Q : α → St → Prop} (hx : KeepsR R x)
    (h : ∀ a s₀ s, P s₀ → R a → CallKept (globOf s₀.mem) (globOf s.mem) → Q a s) : KT P x Q :=
  KT.intro fun s₀ hs₀ => (hx s₀).conseq (fun _ h => h) fun a s ⟨hr, hk⟩ => h a s₀ s hs₀ hr hk

theorem keeps (hx : KeepsR R x) : Keeps x :=
  fun s₀ => (hx s₀).conseq (fun _ h => h) fun _ _ h => h.2

theorem pure {a : α} (h : R a) : KeepsR R (pure a : M α) :=
  fun _ => KT.pure a fun _ h' => ⟨h, h' ▸ CallKept.refl _⟩

theorem throw (e : Outcome) : KeepsR R (throw e : M α) := fun _ => KT.throw e

theorem ub (w : String) : KeepsR R (IR.ub w : M α) := KeepsR.throw _
theorem unsupported (w : String) : KeepsR R (IR.unsupported w : M α) := KeepsR.throw _
theorem throwIllFormed (w : String) : KeepsR R (LLVM2Lean.IR.throwIllFormed w : M α) :=
  KeepsR.throw _

/-- A computation that keeps `CallKept`, then one with a result fact. -/
theorem bind {y : M β} {f : β → M α} (hy : Keeps y) (hf : ∀ b, KeepsR R (f b)) :
    KeepsR R (y >>= f) :=
  fun s₀ => (hy s₀).bind fun b => KT.intro fun s₁ hk =>
    (hf b s₁).conseq (fun _ h => h) fun _ _ ⟨hr, h⟩ => ⟨hr, hk.trans h⟩

/-- A computation with a result fact, then a continuation that may use it. -/
theorem bindR {R' : β → Prop} {y : M β} {f : β → M α} (hy : KeepsR R' y)
    (hf : ∀ b, R' b → KeepsR R (f b)) : KeepsR R (y >>= f) :=
  fun s₀ => (hy s₀).bind fun b => KT.intro fun s₁ ⟨hb, hk⟩ =>
    (hf b hb s₁).conseq (fun _ h => h) fun _ _ ⟨hr, h⟩ => ⟨hr, hk.trans h⟩

/-- `x >>= pure`, which `return ← x` elaborates to. -/
theorem bind_pure (hx : KeepsR R x) : KeepsR R (x >>= fun a => Pure.pure a) :=
  hx.bindR fun _ h => KeepsR.pure h

theorem imp {R' : α → Prop} (hx : KeepsR R x) (h : ∀ a, R a → R' a) : KeepsR R' x :=
  fun s₀ => (hx s₀).conseq (fun _ h => h) fun a _ ⟨hr, hk⟩ => ⟨h a hr, hk⟩

end KeepsR

/-! ## Wholesale memory updates: `KeepsSince`, `KeepsFrom`

A step that installs a memory wholesale (`setMem`) keeps `CallKept` only given where that memory
came from, which `Keeps` cannot say. Two forms, anchored at the two ends of `CallKept`:

* `KeepsSince mm x`: `mm` is a memory the step read before (`getMem`); every state from one
  `CallKept` from `mm` ends in one `CallKept` from `mm` (`keeps_getMem_bind` closes the read);
* `KeepsFrom mm x`: `mm` is the memory to install, `CallKept` from the start state; every run ends
  `CallKept` from its start (`KeepsFrom.setMem_bind`).

Neither implies the other for the same `mm` (`CallKept` is not symmetric), and each lemma that
uses one has its statement in that form (`keeps_format_bind`, `IR/CallKept/Libc.lean`), so both are
kept. -/

/-- **`x` keeps `CallKept` since the memory `mm`**: from a state whose global part is `CallKept`
from `mm`'s, every run that returns ends in one that is too. The form of a step that reads the
memory (`getMem`) and later sets it wholesale (`setMem`) to a memory computed from what it read
(`freshEnvBlock`, `envExcEffects`): the new memory is `CallKept` from the one read, whatever the
steps in between did, if they kept `CallKept` (`KeepsSince.setMem`, `keeps_getMem_bind`). -/
def KeepsSince {α : Type} (mm : Mem) (x : M α) : Prop :=
  KT (fun s => CallKept (globOf mm) (globOf s.mem)) x
    (fun _ s => CallKept (globOf mm) (globOf s.mem))

theorem keepsSince_of_keeps {α : Type} {x : M α} (hx : Keeps x) (mm : Mem) : KeepsSince mm x :=
  hx.kt fun _ _ _ h hk => h.trans hk

theorem KeepsSince.bind {α β : Type} {mm : Mem} {x : M β} {f : β → M α} (hx : KeepsSince mm x)
    (hf : ∀ b, KeepsSince mm (f b)) : KeepsSince mm (x >>= f) :=
  KT.bind hx hf

/-- **A wholesale memory update** keeps `CallKept` from `mm` if its memory does. -/
theorem KeepsSince.setMem {mm mm' : Mem} (h : CallKept (globOf mm) (globOf mm')) :
    KeepsSince mm (IR.setMem mm') :=
  KT.setMem fun _ _ => h

/-- A pure result decoded from an `Except` (`liftExcept`), with the fact that decoded it. -/
theorem KeepsSince.liftExcept_bind {α β : Type} {mm : Mem} {r : Except Outcome β} {f : β → M α}
    (h : ∀ b, r = .ok b → KeepsSince mm (f b)) : KeepsSince mm (IR.liftExcept r >>= f) :=
  KT.bind (R := fun b s => r = .ok b ∧ CallKept (globOf mm) (globOf s.mem))
    (KT.liftExcept fun _ hs _ hb => ⟨hb, hs⟩)
    fun b => KT.intro fun _ ⟨hb, hs⟩ => (h b hb).conseq (fun _ h' => h' ▸ hs) fun _ _ h' => h'

/-- Reading the memory, then a computation that keeps `CallKept` from what was read. -/
theorem keeps_getMem_bind {α : Type} {f : Mem → M α} (hf : ∀ mm, KeepsSince mm (f mm)) :
    Keeps (getMem >>= f) :=
  fun s₀ => KT.getMem.bind fun mm => KT.intro fun s ⟨hm, hs⟩ => by
    subst hs; subst hm
    exact (hf s.mem).conseq (fun _ h => h ▸ CallKept.refl _) fun _ _ h => h

/-- A computation whose every returning run keeps `CallKept`. -/
theorem keeps_of_run {α : Type} {x : M α}
    (h : ∀ o s t a s', x.run o s = .ret t (.ok a, s') → CallKept (globOf s.mem) (globOf s'.mem)) :
    Keeps x :=
  fun _ => KT.of_run fun o s hs => by
    subst hs
    split
    · next t a s' heq => exact h o s t a s' heq
    · trivial
    · trivial

section From
variable {α β : Type}

/-- **`x` keeps `CallKept` from a state from which `mm` is `CallKept`**: a computation that
installs the memory `mm` computed from an earlier one (`printf`'s `setMem` of the memory its `%n`
stores made, `Libc.exec`) keeps `CallKept` only given where `mm` came from. -/
def KeepsFrom (mm : Mem) (x : M α) : Prop :=
  ∀ s₀, CallKept (globOf s₀.mem) (globOf mm) →
    KT (· = s₀) x (fun _ s => CallKept (globOf s₀.mem) (globOf s.mem))

namespace KeepsFrom
variable {mm : Mem}

theorem of_keeps {x : M α} (h : Keeps x) : KeepsFrom mm x := fun s₀ _ => h s₀

/-- Installing `mm`, then anything that keeps `CallKept`. -/
theorem setMem_bind {f : Unit → M β} (hf : ∀ a, Keeps (f a)) : KeepsFrom mm (IR.setMem mm >>= f) :=
  fun s₀ h => (KT.setMem (Q := fun _ s => CallKept (globOf s₀.mem) (globOf s.mem))
      fun _ hs => hs ▸ h).bind fun a =>
    KT.intro fun s₁ hk => (hf a s₁).conseq (fun _ h => h) fun _ _ h' => hk.trans h'

theorem throw_bind (e : Outcome) {f : α → M β} : KeepsFrom mm ((throw e : M α) >>= f) :=
  fun _ _ => KT.throw_bind e

theorem ub_bind (w : String) {f : α → M β} : KeepsFrom mm ((IR.ub w : M α) >>= f) :=
  throw_bind _

theorem unsupported_bind (w : String) {f : α → M β} :
    KeepsFrom mm ((IR.unsupported w : M α) >>= f) :=
  throw_bind _

/-- A case split (`if` with the continuation inlined into both branches). -/
theorem ite_split {c : Prop} [Decidable c] {x y : M α} (hx : c → KeepsFrom mm x)
    (hy : ¬ c → KeepsFrom mm y) : KeepsFrom mm (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end KeepsFrom

end From

/-! ## A tactic for `do` blocks -/

/-- The structural steps of a `Keeps` proof of a `do` block: a `bind`, a `map`, a loop, a case
split, a `let`/join point. Matched at reducible transparency, so that a call of a definition is
never unfolded by unification: it is left to a lemma about it. -/
syntax "keeps_struct" : tactic
macro_rules
  | `(tactic| keeps_struct) => `(tactic| first
    | with_reducible refine Keeps.forIn_list fun _ _ _ => ?_
    | with_reducible refine Keeps.mapM_list fun _ _ => ?_
    | with_reducible refine Keeps.foldlM_list fun _ _ _ => ?_
    | with_reducible refine Keeps.bind ?_ fun _ => ?_
    | with_reducible refine Keeps.map ?_
    | with_reducible refine Keeps.discard ?_
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)

/-- The leaves of a `Keeps` proof: the primitives that keep `CallKept`. -/
syntax "ck_keeps_leaf" : tactic
macro_rules
  | `(tactic| ck_keeps_leaf) => `(tactic| first
    | with_reducible exact Keeps.pure _
    | with_reducible exact Keeps.ub _
    | with_reducible exact Keeps.unsupported _
    | with_reducible exact Keeps.throwIllFormed _
    | with_reducible exact Keeps.throw _
    | with_reducible exact Keeps.get
    | with_reducible exact Keeps.getMem
    | with_reducible exact Keeps.memRead
    | with_reducible exact Keeps.liftExcept
    | ((with_reducible refine Keeps.modify ?_) <;> (intro _; rfl)))

/-- One step of a `Keeps` proof of a `do` block. -/
syntax "keeps_step" : tactic
macro_rules
  | `(tactic| keeps_step) => `(tactic| first | keeps_struct | ck_keeps_leaf)

/-- Apply `keeps_step` to a `Keeps` goal on a `do` block and to its subgoals, by `repeat'`. Goals no
step applies to are left open; the tactic does not fail on its own. -/
macro "ck_keeps" : tactic => `(tactic| repeat' keeps_step)

/-- **An OS request at `Mem` keeps `CallKept`**: it is the plain one (`osReqPlain`), which reads or
replaces the OS state only. -/
theorem Keeps.osReq {β : Type} (w : Who) (r : OSReq β) : Keeps (LHeap.osReq (H := Mem) w r) := by
  show Keeps (osReqPlain r : M β)
  cases r <;> (simp only [osReqPlain]; ck_keeps)

macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact Keeps.osReq _ _)

/-- **The main-thread gate keeps `CallKept`** when the entry does (`Sys.onMain`). -/
theorem Keeps.onMain [Who] {α : Type} {x : M α} (hx : Keeps x) : Keeps (Sys.onMain x) := by
  unfold Sys.onMain; split
  · exact hx
  · exact Keeps.unsupported _

macro_rules | `(tactic| keeps_struct) => `(tactic| with_reducible refine Keeps.onMain ?_)

/-! ## The OS entry (`Sem/Sys/Ops.lean`), given its copies and answers

`Sys.exec` is the gate, the start and the call's first section (`Sys.runSection`), `Sys.resume` the
gate and a later section; a section is the instance's OS requests (`Keeps.osReq`), copies and
answers. The copies are the C library's checked reads and stores (`Libc.readArea`,
`Libc.storeBytes`) and the answers `chooseEnvs`, whose lemmas come later (`IR/CallKept/Libc.lean`,
`IR/CallKept/Ops.lean`): the lemmas here take them as premises (`hE`, `hIn`, `hOut`), which
`IR/CallKept/Libc.lean` discharges. -/

/-- **A list's effects in order keep `CallKept`** when each does (`List.forM`). -/
theorem Keeps.forM_list {γ : Type} {f : γ → M PUnit} :
    ∀ {xs : List γ}, (∀ x ∈ xs, Keeps (f x)) → Keeps (xs.forM f)
  | [], _ => Keeps.pure _
  | x :: _, hf => (hf x (by simp)).bind fun _ =>
    Keeps.forM_list fun y hy => hf y (List.mem_cons_of_mem _ hy)

macro_rules
  | `(tactic| keeps_struct) =>
    `(tactic| with_reducible refine Keeps.forM_list fun _ _ => ?_)

/-- The environment's answer to a question (`Sys.draw`), given the answers' (`chooseEnvs`). -/
theorem Keeps.draw_of (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat))) (q : OS.Ask) :
    Keeps (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; ck_keeps
  all_goals first | exact Keeps.chooseEnv | exact hE _

/-- The start at the first OS entry (`Sys.ensureStarted`), given the answers' (`chooseEnvs`). -/
theorem Keeps.ensureStarted_of [Who] (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat)))
    (cfg : SemCfg) :
    Keeps (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; ck_keeps
  all_goals first | exact Keeps.chooseEnv | exact hE _

/-- The source's word at a point of a call (`Sys.src`), given the answers' (`chooseEnvs`). -/
theorem Keeps.src_of [Who] (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat))) (cfg : SemCfg)
    (p : Sys.Point) : Keeps (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; ck_keeps
  all_goals first | exact hE _ | exact Keeps.unsupported _

/-- The answer to a question (`Sys.answer`), given the answers' (`chooseEnvs`). -/
theorem Keeps.answer_of [Who] (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat))) (cfg : SemCfg)
    (q : OS.Ask) : Keeps (Sys.answer cfg q : M OS.Answer) := by
  have hS := Keeps.src_of hE cfg
  have hD := Keeps.draw_of hE
  unfold Sys.answer; ck_keeps
  all_goals first | exact hS _ | exact hD _

/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`), given
its copies' and answers'. -/
theorem Keeps.osRun_of [Who] {cfg : SemCfg} (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Keeps (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Keeps (Sys.copyOut cfg p bs : M Unit)) {A R : Type}
    (sp : OS.Spec PosixExt A Val R) (a : A) : Keeps ((Sys.osOps cfg).run sp a : M (Option R)) := by
  have hD := Keeps.answer_of hE cfg
  have hS := Keeps.src_of hE cfg
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  ck_keeps
  all_goals first | exact hIn _ _ | exact hOut _ _ | exact hD _ | exact hS _ | exact Keeps.emit _

/-- One section of a call (`Sys.runSection`), given its copies' and answers'. -/
theorem Keeps.runSection_of [Who] {cfg : SemCfg} (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Keeps (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Keeps (Sys.copyOut cfg p bs : M Unit))
    (c : OS.Linux.Call Val) : Keeps (Sys.runSection cfg c : M Sys.Ret) := by
  have hR := Keeps.osRun_of hE hIn hOut (OS.Linux.Table.spec (X := PosixExt)) c
  unfold Sys.runSection; ck_keeps
  all_goals first | exact hR | exact Keeps.unsupported _

/-- **A call that goes on in a later step keeps `CallKept`** (`Sys.resume`), given its copies' and
answers'. -/
theorem Keeps.sysResume_of [Who] {cfg : SemCfg} (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Keeps (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Keeps (Sys.copyOut cfg p bs : M Unit))
    (c : OS.Linux.Call Val) : Keeps (Sys.resume cfg c : M Sys.Ret) := by
  have hC := Keeps.runSection_of hE hIn hOut c
  have hS := Keeps.src_of hE cfg
  unfold Sys.resume; ck_keeps
  all_goals first | exact hC | exact hS _ | exact Keeps.unsupported _

/-- **A system call through the kernel's table keeps `CallKept`** (`Sys.exec`), given its copies'
and answers' (discharged in `IR/CallKept/Libc.lean`). -/
theorem Keeps.sysExec_of [Who] {cfg : SemCfg} (hE : ∀ n, Keeps (chooseEnvs n : M (List Nat)))
    (hIn : ∀ p n, Keeps (Sys.copyIn cfg p n : M (List UInt8)))
    (hOut : ∀ p bs, Keeps (Sys.copyOut cfg p bs : M Unit)) (pointer : Nat → Val) (n : Nat)
    (args : List Nat) : Keeps (Sys.exec cfg pointer n args : M Sys.Ret) := by
  have hS := Keeps.ensureStarted_of hE cfg
  have hC := Keeps.runSection_of hE hIn hOut
  have hP := Keeps.src_of hE cfg
  unfold Sys.exec; ck_keeps
  all_goals first | exact hS | exact hC _ | exact hP _ | exact Keeps.unsupported _

/-! ## A tactic for `do` blocks with a result fact -/

/-- The structural steps of a `KeepsR` proof (`KeepsR.bind`), then those of `Keeps` (a case split,
a loop, …). -/
syntax "keepsR_struct" : tactic
macro_rules
  | `(tactic| keepsR_struct) => `(tactic| first
    | with_reducible refine KeepsR.bind ?_ fun _ => ?_
    | keeps_struct)

/-- The leaves of a `KeepsR` proof: a result with its fact (closed by `trivial`), a throw. -/
syntax "keepsR_leaf" : tactic
macro_rules
  | `(tactic| keepsR_leaf) => `(tactic| first
    | ((with_reducible refine KeepsR.pure ?_) <;> trivial)
    | with_reducible exact KeepsR.ub _
    | with_reducible exact KeepsR.unsupported _
    | with_reducible exact KeepsR.throwIllFormed _
    | with_reducible exact KeepsR.throw _
    | ck_keeps_leaf)

end LLVM2Lean.IR.CallKept
