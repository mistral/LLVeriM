import LLVM2Lean.IR.Sem.Run
import FVM.Core.Machine.InvariantLink
import FVM.Core.Machine.Invariant
import FVM.Core.Trace.Partial
import FVM.Core.Trace.Step

/-!
# A state logic for "no `illFormed`" (docs: reading a module, "The checker is sound")

The dynamic half of checker soundness is a family of partial-correctness triples over `M` whose
exception postcondition `noIll` rejects exactly the `illFormed` outcomes (every other outcome, and
divergence, is allowed). Its assertions read the state only: `ST P x Q` is the triple with
precondition `P s` and postcondition `Q a s'`, at every oracle and every history.

This file gives the rules the per-definition lemmas use: `pure`, `bind`, consequence, the
primitives of `M` (`get`, `modify`, `throw`, the oracles, `emit`), the memory wrappers (`memRead`,
`memWrite`, `liftMem`), and loops over lists (`forIn`, `mapM`, `foldlM`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

/-- An outcome other than `illFormed`. -/
def NotIll : Outcome → Prop
  | .illFormed _ => False
  | _ => True

@[simp] theorem notIll_ub (w : String) : NotIll (.ub w) := trivial
@[simp] theorem notIll_unsupported (w : String) : NotIll (.unsupported w) := trivial
@[simp] theorem notIll_oom : NotIll .oom := trivial
@[simp] theorem notIll_stackOverflow : NotIll .stackOverflow := trivial
@[simp] theorem notIll_exit (c : BitVec 32) : NotIll (.exit c) := trivial
@[simp] theorem notIll_trap : NotIll .trap := trivial
@[simp] theorem not_notIll_illFormed (w : String) : ¬ NotIll (.illFormed w) := id

/-- The exception postcondition of checker soundness: no `illFormed` outcome; every other outcome,
and divergence (partial correctness), is allowed. -/
def noIll : SemM.EPost Outcome St Event := (fun e _ _ => NotIll e, DivPost.partial)

/-- The side condition of `PartialWP` for `M` (`instPartialWPReaderT` over `ExceptT`, `StateT`
and `T`). -/
abbrev DivOK : SemM.Assn St Event → SemM.EPost Outcome St Event → Prop :=
  fun P E => ∀ r s h, P r s h → admissible fun t => E.2 (Str.prepend h t)

theorem divOK_noIll (P : SemM.Assn St Event) : DivOK P noIll :=
  fun _ _ h _ => divOK_partial h

/-- **A state triple**: from a state satisfying `P`, `x` raises no `illFormed`, and if it returns
`a` then the final state satisfies `Q a`. Oracles and histories are universally quantified. -/
def ST {α : Type} (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  Triple x (fun _ s _ => P s) (fun a _ s _ => Q a s) noIll

variable {α β : Type} {P P' : St → Prop} {Q Q' : α → St → Prop} {x : M α}

/-- A state triple read off the run: the three-way case of `SemM.wp_eq`. -/
theorem ST.of_run (h : ∀ o s, P s → match x.run o s with
    | .ret _ (.ok a, s') => Q a s'
    | .ret _ (.error e, _) => NotIll e
    | .div _ => True) : ST P x Q :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    have := h o s hs
    split at this <;> simp_all [DivPost.partial]⟩

/-- The converse: a state triple speaks about every run from a `P` state. -/
theorem ST.run (h : ST P x Q) {o : Orc} {s : St} (hs : P s) : match x.run o s with
    | .ret _ (.ok a, s') => Q a s'
    | .ret _ (.error e, _) => NotIll e
    | .div _ => True := by
  have := h.le_wp o s [] hs
  change wp x _ (_, _) o s [] at this
  rw [SemM.wp_eq] at this
  split <;> simp_all

theorem ST.conseq (h : ST P x Q) (hp : ∀ s, P' s → P s) (hq : ∀ a s, Q a s → Q' a s) :
    ST P' x Q' :=
  ⟨fun o s hh hs => Triple.entails_wp_of_pre_post h (fun _ _ _ h => hp _ h)
    (fun a _ _ _ h => hq a _ h) o s hh hs⟩

theorem ST.pre (h : ST P x Q) (hp : ∀ s, P' s → P s) : ST P' x Q := h.conseq hp fun _ _ h => h
theorem ST.post (h : ST P x Q) (hq : ∀ a s, Q a s → Q' a s) : ST P x Q' := h.conseq (fun _ h => h) hq

theorem ST.pure (a : α) (h : ∀ s, P s → Q a s) : ST P (pure a : M α) Q :=
  Triple.pure a fun _ s _ hs => h s hs

theorem ST.bind {f : α → M β} {R : α → St → Prop} {Q : β → St → Prop} (hx : ST P x R)
    (hf : ∀ a, ST (R a) (f a) Q) : ST P (x >>= f) Q :=
  Triple.bind x f (fun a _ s _ => R a s) hx hf

theorem ST.map {f : α → β} {Q : β → St → Prop} (h : ST P x (fun a => Q (f a))) :
    ST P (f <$> x) Q :=
  Triple.map f x h

theorem ST.seqRight {y : M β} {R : α → St → Prop} {Q : β → St → Prop} (hx : ST P x R)
    (hy : ∀ a, ST (R a) y Q) : ST P (x *> y) Q := by
  rw [seqRight_eq_bind]; exact hx.bind hy

/-- A pure fact in the precondition may be assumed. -/
theorem ST.pure_pre {φ : Prop} (h : φ → ST P x Q) : ST (fun s => φ ∧ P s) x Q :=
  ⟨fun o s hh ⟨hφ, hs⟩ => (h hφ).le_wp o s hh hs⟩

/-- A fact about the initial state may be assumed: the triple from each such state. -/
theorem ST.intro (h : ∀ s₀, P s₀ → ST (fun s => s = s₀) x Q) : ST P x Q :=
  ⟨fun o s hh hs => (h s hs).le_wp o s hh rfl⟩

/-- An impossible precondition. -/
theorem ST.false (h : ∀ s, P s → False) : ST P x Q :=
  ⟨fun _ s _ hs => (h s hs).elim⟩

theorem ST.throw {e : Outcome} (h : NotIll e) : ST P (throw e : M α) Q :=
  ST.of_run fun _ _ _ => by simpa using h

theorem ST.ub (w : String) : ST P (IR.ub w : M α) Q := ST.throw trivial
theorem ST.unsupported (w : String) : ST P (IR.unsupported w : M α) Q := ST.throw trivial

/-- A throw followed by anything. -/
theorem ST.throw_bind {e : Outcome} {f : α → M β} {Q : β → St → Prop} (h : NotIll e) :
    ST P ((MonadExcept.throw e : M α) >>= f) Q :=
  (ST.throw h).bind (R := fun _ _ => False) fun _ => ST.false fun _ h => h

theorem ST.ub_bind (w : String) {f : α → M β} {Q : β → St → Prop} :
    ST P (IR.ub w >>= f) Q := ST.throw_bind (e := .ub w) trivial

theorem ST.unsupported_bind (w : String) {f : α → M β} {Q : β → St → Prop} :
    ST P (IR.unsupported w >>= f) Q := ST.throw_bind (e := .unsupported w) trivial

theorem ST.throwIllFormed (w : String) (h : ∀ s, P s → False) :
    ST P (LLVM2Lean.IR.throwIllFormed w : M α) Q :=
  ST.false h

theorem ST.get : ST P (get : M St) (fun a s => a = s ∧ P s) :=
  ST.of_run fun _ _ hs => ⟨rfl, hs⟩

/-- A pointer's resolution at its use (`PPtr.resolveR`) reads the state only. -/
theorem ST.resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    ST P (p.resolveR n al c : M (PPtr × Nat)) (fun _ s => P s) := by
  unfold PPtr.resolveR
  split
  · split
    · refine ST.get.bind fun _ => ?_
      split
      · exact ST.throw (e := .ub _) trivial
      · exact ST.pure _ fun _ h => h.2
    · exact ST.pure _ fun _ h => h
  all_goals exact ST.pure _ fun _ h => h

/-- An `inttoptr`'s stamp (`PPtr.stampR`) reads the state only. -/
theorem ST.stampR (p : PPtr) : ST P (p.stampR : M PPtr) (fun _ s => P s) := by
  unfold PPtr.stampR
  exact ST.get.bind fun _ => ST.pure _ fun _ h => h.2

theorem ST.resolveP (p : PPtr) (n : Nat) (c : Bool) :
    ST P (p.resolveP n c : M PPtr) (fun _ s => P s) := by
  unfold PPtr.resolveP
  exact (ST.resolveR p n 1 c).bind fun _ => ST.pure _ fun _ h => h

theorem ST.modify {f : St → St} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (f s)) : ST P (modify f : M Unit) Q :=
  ST.of_run fun _ s hs => h s hs

theorem ST.getMem : ST P getMem (fun a s => a = s.mem ∧ P s) :=
  ST.of_run fun _ _ hs => ⟨rfl, hs⟩

theorem ST.getAddrs : ST P getAddrs (fun a s => a = s.addrs ∧ P s) :=
  ST.of_run fun _ _ hs => ⟨rfl, hs⟩

theorem ST.setMem {m : Mem} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (s.setMem m)) : ST P (IR.setMem m) Q :=
  ST.of_run fun _ s hs => h s hs

theorem ST.liftExcept {r : Except Outcome α}
    (h : ∀ s, P s → match r with | .ok a => Q a s | .error e => NotIll e) :
    ST P (IR.liftExcept r) Q := by
  cases r with
  | ok a => exact ST.pure a h
  | error e => exact ST.intro fun s hs => ST.throw (h s hs)

/-- A read-only memory operation. -/
theorem ST.memRead {f : Mem → Except Outcome α}
    (h : ∀ s, P s → match f s.mem with | .ok a => Q a s | .error e => NotIll e) :
    ST P (IR.memRead f) Q :=
  ST.getMem.bind fun _ => ST.liftExcept fun s ⟨hm, hs⟩ => hm ▸ h s hs

/-- **A record read** (`CReq.fixedOf`, `CReq.liveOf`): a read of the memory that changes nothing. -/
theorem ST.fixedOf (b : BlockId) : ST P (LHeap.access (H := Mem) w (.fixedOf b)) (fun _ s => P s) :=
  ST.memRead (f := fun mm => .ok (mm.fixedOf b)) fun _ hs => hs

theorem ST.liveOf (b : BlockId) : ST P (LHeap.access (H := Mem) w (.liveOf b)) (fun _ s => P s) :=
  ST.memRead (f := fun mm => .ok (mm.livenessOf b)) fun _ hs => hs

/-- **The activation mark** (`CReq.actMark`): a read of the memory that changes nothing. -/
theorem ST.actMark {nf : Bool} : ST P (LHeap.access (H := Mem) w (.actMark nf)) (fun _ s => P s) :=
  ST.memRead (f := fun mm => .ok mm.blocks.size) fun _ hs => hs

/-- **An activation's exit** (`CReq.actExit`): nothing at `Mem`. -/
theorem ST.actExit : ST P (LHeap.access (H := Mem) w .actExit) (fun _ s => P s) :=
  ST.pure () fun _ hs => hs

/-- A pointer's block's fixed fields through the record request (`PPtr.fixedR`). -/
theorem ST.fixedR (p : PPtr) : ST P (p.fixedR : M _) (fun _ s => P s) := by
  cases p with
  | val q => exact ST.fixedOf _
  | noprov a => exact ST.pure _ fun _ h => h
  | poison => exact ST.pure _ fun _ h => h

/-- `addrspacecast` through the record request (`PPtr.castR`). -/
theorem ST.castR (d : AddrSpace) (p : PPtr) : ST P (p.castR d : M _) (fun _ s => P s) := by
  unfold PPtr.castR
  refine (ST.fixedR p).bind fun _ => ?_
  split
  · exact ST.unsupported _
  · exact ST.pure _ fun _ h => h

/-- A pointer's address through the record request (`PPtr.addrR`). -/
theorem ST.addrR (p : PPtr) : ST P (p.addrR : M _) (fun _ s => P s) := by
  cases p with
  | val q => exact (ST.fixedOf _).bind fun _ => ST.pure _ fun _ h => h
  | noprov a => exact ST.pure _ fun _ h => h
  | poison => exact ST.pure _ fun _ h => h

/-- `ptrtoint` through the record request (`PPtr.toIntR`). -/
theorem ST.toIntR (b : Nat) (p : PPtr) : ST P (p.toIntR b : M _) (fun _ s => P s) :=
  (ST.addrR p).bind fun _ => ST.pure _ fun _ h => h

/-- A memory update. -/
theorem ST.memWrite {f : Mem → Except Outcome Mem} {Q : Unit → St → Prop}
    (h : ∀ s, P s → match f s.mem with | .ok m => Q () (s.setMem m) | .error e => NotIll e) :
    ST P (IR.memWrite f) Q := by
  refine ST.intro fun s₀ hs₀ => ?_
  have := h s₀ hs₀
  refine (ST.getMem (P := fun s => s = s₀)).bind fun m => ?_
  refine ST.bind (R := fun m' s => s = s₀ ∧ f s₀.mem = .ok m') (ST.liftExcept fun s ⟨hm, hs⟩ => ?_)
    fun m' => ST.setMem fun s ⟨hs, hf⟩ => ?_
  · subst hm hs; cases hf : f s.mem <;> simp_all
  · subst hs; rw [hf] at this; exact this

/-- A memory operation with a result. -/
theorem ST.liftMem {f : Mem → Except Outcome (α × Mem)}
    (h : ∀ s, P s → match f s.mem with | .ok (a, m) => Q a (s.setMem m) | .error e => NotIll e) :
    ST P (IR.liftMem f) Q := by
  refine ST.intro fun s₀ hs₀ => ?_
  have := h s₀ hs₀
  refine (ST.getMem (P := fun s => s = s₀)).bind fun m => ?_
  refine ST.bind (R := fun p s => s = s₀ ∧ f s₀.mem = .ok p) (ST.liftExcept fun s ⟨hm, hs⟩ => ?_)
    fun p => ?_
  · subst hm hs; cases hf : f s.mem <;> simp_all
  · obtain ⟨a, m'⟩ := p
    refine (ST.setMem (Q := fun _ s => Q a s) fun s ⟨hs, hf⟩ => ?_).bind fun _ => ST.pure a fun _ h => h
    subst hs; rw [hf] at this; exact this

theorem ST.chooseInt : ST P (chooseInt : M Nat)
    (fun _ s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .int) :=
  ST.of_run fun _ s hs => ⟨s, hs, rfl⟩

theorem ST.chooseEnv : ST P (chooseEnv : M Nat)
    (fun _ s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .env) :=
  ST.of_run fun _ s hs => ⟨s, hs, rfl⟩

theorem ST.emit (e : Event) : ST P (SemM.emit e : M Unit) (fun _ s => P s) :=
  ST.of_run fun _ _ hs => hs

/-! ## Related lists -/

theorem _root_.LLVM2Lean.IR.ListRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as bs}, ListRel R as bs → ListRel S as bs
  | _, _, .nil => .nil
  | _, _, .cons hab hs => .cons (h _ _ hab) (ListRel.imp h hs)

theorem _root_.LLVM2Lean.IR.ListRel.append {α β : Type} {R : α → β → Prop} :
    ∀ {as bs cs ds}, ListRel R as bs → ListRel R cs ds → ListRel R (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab hs, h => .cons hab (ListRel.append hs h)

theorem _root_.LLVM2Lean.IR.ListRel.mem_zip {α β : Type} {R : α → β → Prop} :
    ∀ {as bs}, ListRel R as bs → ∀ {a b}, (a, b) ∈ as.zip bs → R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab hs, _, _, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hab
    · exact ListRel.mem_zip hs h

/-! ## Loops over lists -/

/-- `forIn` over a list with an invariant on the accumulator. -/
theorem ST.forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (I : β → St → Prop)
    (hf : ∀ x ∈ xs, ∀ b, ST (I b) (f x b) (fun r s => I r.value s)) :
    ST (I b) (forIn xs b f) I := by
  induction xs generalizing b with
  | nil => exact ST.pure b fun _ h => h
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hf x (List.mem_cons_self ..) b).bind fun r => ?_
    cases r with
    | done b' => exact ST.pure b' fun _ h => h
    | yield b' => exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- `forIn` over a list with an invariant on the processed prefix and the accumulator, for a body
that always continues (a `for` loop without `break`). -/
theorem ST.forIn_prefix {γ : Type} {f : γ → β → M (ForInStep β)} (I : List γ → β → St → Prop)
    (hf : ∀ pre x b, ST (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), ST (I pre b) (forIn xs b f) (I (pre ++ xs))
  | [], pre, b => by
    rw [List.forIn_nil, List.append_nil]; exact ST.pure b fun _ h => h
  | x :: xs, pre, b => by
    rw [List.forIn_cons]
    refine (hf pre x b).bind fun r => ?_
    cases r with
    | done b' => exact ST.false fun _ ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine ((ST.forIn_prefix I hf xs (pre ++ [x]) b').pre fun s ⟨b'', h, hs⟩ => ?_).post
        fun _ _ h => by simpa using h
      cases h; exact hs

/-- `List.mapM` with a state invariant and a property of each result. -/
theorem ST.mapM_list {γ : Type} {f : γ → M β} (I : St → Prop) (R : γ → β → Prop) :
    ∀ {xs : List γ}, (∀ x ∈ xs, ST I (f x) (fun r s => R x r ∧ I s)) →
      ST I (xs.mapM f) (fun rs s => ListRel R xs rs ∧ I s)
  | [], _ => ST.pure [] fun _ h => ⟨.nil, h⟩
  | x :: xs, hf => by
    rw [List.mapM_cons]
    refine (hf x (List.mem_cons_self ..)).bind fun r => ?_
    refine (ST.pure_pre fun hr => (ST.mapM_list I R (xs := xs)
      fun y hy => hf y (List.mem_cons_of_mem _ hy)).bind fun rs => ?_)
    exact ST.pure _ fun _ ⟨h1, h2⟩ => ⟨.cons hr h1, h2⟩

/-- `List.foldlM` with an invariant on the accumulator. -/
theorem ST.foldlM_list {γ : Type} {f : β → γ → M β} (I : β → St → Prop) :
    ∀ {xs : List γ} {b : β}, (∀ x ∈ xs, ∀ b, ST (I b) (f b x) I) →
      ST (I b) (xs.foldlM f b) I
  | [], b, _ => ST.pure b fun _ h => h
  | x :: xs, b, hf => by
    rw [List.foldlM_cons]
    exact (hf x (List.mem_cons_self ..) b).bind fun b' =>
      ST.foldlM_list I (xs := xs) fun y hy => hf y (List.mem_cons_of_mem _ hy)

end LLVM2Lean.IR.Sound
