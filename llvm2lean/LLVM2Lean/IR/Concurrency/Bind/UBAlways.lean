import LLVM2Lean.IR.Concurrency.Bind.LetterU
import FVM.Libraries.Concurrency.Pool.LetterFirst
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# A request that fails on its records is UB whatever the oracle

(docs: memory model and atomic orderings, "What follows undefined behaviour")

`ReportsJ (Judge.ubAlways notWrite notAccess p po)` (`IR/Concurrency/Bind/Letter.lean`) drops the
accesses of a move that faults with UB whatever its thread's oracle (`UBAlways`,
`FVM/Libraries/Concurrency/Pool/LetterFirst.lean`). Over the guessing heap (`GMem pick`) a request
its records refuse throws before it logs anything. This module shows, for every program, that a
move whose access the records refuse is UB whatever its oracle, whatever `pick` returns: nothing
the step draws before its request changes the records, and the request throws the records' error
whatever bytes it reads (`IR/Concurrency/Bind/LetterU.lean`).

**The records are the thread's own**: `GThread.rd`, the fixed fields decoded from the
block id, the liveness the thread's own actions gave the block (`GThread.ended`) and its hides
(`hid`). So the moves characterised here are UB through a fixed field (null, bounds, alignment,
read-only) or through the thread's own end, hide or lifetime mark, the class that stays UB whatever
the oracle. UB through another thread's end comes from the log's liveness bytes, read after a draw,
and is not claimed here.

* **UB, or a postcondition, at one oracle** (`UBOr x o s Q`): the run of `x` from `s` at `o`
  throws an outcome of kind `ub` or returns a value satisfying `Q`. Its rules follow the
  monad's (`UBOr.bind`, `UBOr.forIn`, …), and a computation that is UB or satisfies nothing throws
  an outcome of kind `ub` (`UBOr.fails`). A running thread whose step does so at every oracle makes
  a move UB whatever its oracle (`ubAlways_of_run`, for every pool program). A failed
  well-formedness check (`illFormed`) and a construct outside the model (`unsupported`) are of
  kind `unsupported`, not `ub` (`MemInst.kind`), so no rule here covers them: a path that reaches
  one is not UB, and the characterised moves reach none.
* **What the frame step keeps before its request** (`ReqKeeps`): the block records, the address
  table and whether the module spawns. The effect check keeps them or is UB
  (`checkEffect_keeps`, `checkRead_keeps`): its verdicts read the state and it narrows the
  activations' shadows. An access to another thread's stack block that only `memory(...)`'s
  exemption could allow (`StG.exemptUnknown`) is noted `unsupported` for the step's end
  (`checkForeign_keeps`, `StG.deferWhy`), after the access's own UB, so no lemma excludes it. The read
  site's `poisonInits` writes nothing (`unsupported` for a deferred read under a right `none`); a
  content request `poisonAt` is a
  write of contents, logged with keys the oracle draws (`gWrite_poisonAt_keeps`); so does a drawn
  choice (`chooseInt_keeps`), and an operand that is a
  local, `null`, an integer or a global's address evaluates without a change (`OpdAt`).
* **The frame** (`fnStep_fails_of`, `tstep_fails_of`, `tprogG_ubAlways_of_fnStep`): a move of
  `tprogG` at a function frame is UB whatever its oracle when the frame step is UB from every
  state the thread step starts it from (`Entered`: the thread's state, or it with its activation
  ids moved); at an instruction other than a call or an `alloca`, when the effect check keeps the
  records and the instruction is UB from every state that keeps them.
* **The instructions**: a non-volatile load through a pointer the memory refuses
  (`tprogG_load_ubAlways`; through one that fails the access check, `tprogG_load_check_ubAlways`),
  an `unordered` load in a module that spawns included (its refusal comes after the request,
  `gOrdered`); a non-volatile
  `cmpxchg` and `atomicrmw` whose records check fails (`Mem.rmwCheckIn` through the
  thread's reader `GThread.rd`; `tprogG_cmpxchg_ubAlways`,
  `tprogG_atomicrmw_ubAlways`), whatever their update, the spurious failure and the NaN payload
  they draw, when no live activation of the thread tracks accesses (`Act.quiet`: one that
  restricts reads to its own writes makes the update of bytes it has not written `unsupported`).
* **A `byval` argument** whose source the records refuse is UB at every oracle from every state
  that keeps the records (`abiCheck_byval_fails`, and in the argument's ABI step,
  `checkAbi_byval_fails`). The call's frame step around it (the callee, and the earlier
  arguments' check pass) is not characterised; no copy is drawn before every argument is checked
  and read (`makeCopies`, `evalCallArgs`). A source
  out of bounds, freed or nonexistent already fails the `dereferenceable` check, a `byval`
  parameter's bytes counting as dereferenceable (`ParamAttrs.derefBytes`), which reads the records
  and logs nothing; the `byval` read itself refuses a misaligned source.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
variable {w : Who}

/-! ## UB, or a postcondition, at one oracle -/

section UBOr
variable {H : Type} [HeapView H] {α β : Type}

/-- **From state `s`, at oracle `o`, computation `x` terminates, and either throws an outcome of
kind `ub` (`MemInst.kind`) or returns a value `a` at a state `s'` with `Q a s'`.** -/
def UBOr (x : MG H α) (o : Orc) (s : StG H) (Q : α → StG H → Prop) : Prop :=
  ∃ l r s', x.run o s = .ret l (r, s') ∧ match r with
    | .error e => MemInst.kind e = .ub
    | .ok a => Q a s'

namespace UBOr
variable {x : MG H α} {o : Orc} {s : StG H} {Q Q' : α → StG H → Prop} {R : β → StG H → Prop}

/-- A run that returns a value satisfying `Q`. -/
theorem of_ok {l : List Event} {a : α} {s' : StG H} (h : x.run o s = .ret l (.ok a, s'))
    (hq : Q a s') : UBOr x o s Q := ⟨l, .ok a, s', h, hq⟩

/-- A run that throws an outcome of kind `ub`. -/
theorem of_error {l : List Event} {e : Outcome} {s' : StG H}
    (h : x.run o s = .ret l (.error e, s')) (he : MemInst.kind e = .ub) : UBOr x o s Q :=
  ⟨l, .error e, s', h, he⟩

/-- A weaker postcondition. -/
theorem mono (h : UBOr x o s Q) (hq : ∀ a s', Q a s' → Q' a s') : UBOr x o s Q' := by
  obtain ⟨l, r, s', hr, h⟩ := h
  refine ⟨l, r, s', hr, ?_⟩
  cases r with
  | error e => exact h
  | ok a => exact hq a s' h

/-- `pure` returns its value, the state unchanged. -/
theorem pure' {a : α} (h : Q a s) : UBOr (pure a : MG H α) o s Q := of_ok rfl h

/-- Throwing an outcome of kind `ub`. -/
theorem throw' {e : Outcome} (h : MemInst.kind e = .ub) : UBOr (throw e : MG H α) o s Q :=
  of_error rfl h

/-- Immediate UB. -/
theorem ub' (w : String) : UBOr (ub w : MG H α) o s Q := of_error rfl rfl

/-- **Sequencing**: `x` is UB or reaches `Q`, and from every value and state satisfying `Q` the
rest is UB or reaches `R`. -/
theorem bind {f : α → MG H β} (hx : UBOr x o s Q) (hf : ∀ a s', Q a s' → UBOr (f a) o s' R) :
    UBOr (x >>= f) o s R := by
  obtain ⟨l, r, s', hr, hq⟩ := hx
  cases r with
  | error e =>
    exact ⟨l ++ [], .error e, s', by rw [SemM.run_bind, hr]; rfl, hq⟩
  | ok a =>
    obtain ⟨l', r', s'', hr', hq'⟩ := hf a s' hq
    exact ⟨l ++ l', r', s'', by rw [SemM.run_bind, hr]; simp only [T.ret_bind, hr', T.prepend_ret],
      hq'⟩

/-- A step whose run is known, then the rest. -/
theorem ok_bind {f : α → MG H β} {l : List Event} {a : α} {s' : StG H}
    (h : x.run o s = .ret l (.ok a, s')) (hf : UBOr (f a) o s' R) : UBOr (x >>= f) o s R :=
  bind (Q := fun a' s'' => a' = a ∧ s'' = s') (of_ok h ⟨rfl, rfl⟩) fun _ _ ⟨ha, hs⟩ => by
    subst ha hs; exact hf

/-- Mapping the value. -/
theorem map {g : α → β} (h : UBOr x o s fun a s' => R (g a) s') : UBOr (g <$> x) o s R := by
  rw [map_eq_pure_bind]
  exact bind h fun _ _ hq => pure' hq

/-- Reading the state, then going on from it. -/
theorem get_bind {f : StG H → MG H β} (h : UBOr (f s) o s R) :
    UBOr ((get : MG H (StG H)) >>= f) o s R :=
  ok_bind rfl h

/-- Changing the state, then going on from the new one. -/
theorem modify_bind {g : StG H → StG H} {f : PUnit → MG H β} (h : UBOr (f ⟨⟩) o (g s) R) :
    UBOr ((modify g : MG H PUnit) >>= f) o s R :=
  ok_bind rfl h

/-- **A computation that is UB or satisfies nothing throws an outcome of kind `ub`.** -/
theorem fails (h : UBOr x o s fun _ _ => False) :
    ∃ l e s', x.run o s = .ret l (.error e, s') ∧ MemInst.kind e = .ub := by
  obtain ⟨l, r, s', hr, h⟩ := h
  cases r with
  | error e => exact ⟨l, e, s', hr, h⟩
  | ok a => exact h.elim

/-- **A loop over a list keeps an invariant** when each round does, or is UB. -/
theorem forIn {γ : Type} (P : StG H → Prop) {f : γ → β → MG H (ForInStep β)}
    (hf : ∀ c b s, P s → UBOr (f c b) o s fun _ s' => P s') :
    ∀ (l : List γ) (b : β) (s : StG H), P s →
      UBOr (ForIn.forIn l b f : MG H β) o s fun _ s' => P s'
  | [], b, s, hs => by rw [List.forIn_nil]; exact pure' hs
  | c :: l, b, s, hs => by
    rw [List.forIn_cons]
    refine bind (hf c b s hs) fun r s' hs' => ?_
    cases r with
    | done b' => exact pure' hs'
    | yield b' => exact UBOr.forIn P hf l b' s' hs'

/-- **A loop over a list keeps an invariant** when each round on a member of the list does, or is
UB (`forIn`, for a round whose proof needs the element's membership). -/
theorem forIn_mem {γ : Type} (P : StG H → Prop) {f : γ → β → MG H (ForInStep β)} :
    ∀ (l : List γ), (∀ c ∈ l, ∀ b s, P s → UBOr (f c b) o s fun _ s' => P s') →
    ∀ (b : β) (s : StG H), P s → UBOr (ForIn.forIn l b f : MG H β) o s fun _ s' => P s'
  | [], _, b, s, hs => by rw [List.forIn_nil]; exact pure' hs
  | c :: l, hf, b, s, hs => by
    rw [List.forIn_cons]
    refine bind (hf c List.mem_cons_self b s hs) fun r s' hs' => ?_
    cases r with
    | done b' => exact pure' hs'
    | yield b' =>
      exact UBOr.forIn_mem P l (fun c' hc' => hf c' (List.mem_cons_of_mem _ hc')) b' s' hs'

end UBOr

end UBOr

/-- **The refusal of `unordered` keeps UB or a postcondition** of a request that is not an
`unordered` load or store: it runs after the request (`gOrdered`) and refuses nothing then. -/
theorem UBOr.gOrdered_of (pick : Pick) {β : Type} {r : CReq β} (hr : r.unordered = false)
    {k : MG (GMem pick) β} {o : Orc} {s : StG (GMem pick)} {Q : β → StG (GMem pick) → Prop}
    (h : UBOr k o s Q) : UBOr (gOrdered pick r k) o s Q := by
  unfold gOrdered
  refine UBOr.bind h fun v s' hq => ?_
  refine UBOr.bind (Q := fun _ s'' => s'' = s') ?_ fun _ _ h => h ▸ UBOr.pure' hq
  unfold LogHeap.ordered
  refine UBOr.get_bind ?_
  simp only [hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact UBOr.pure' rfl

/-- **An error of the request is the access's**: the refusal of `unordered` runs after it
(`gOrdered`). -/
theorem gOrdered_run_error (pick : Pick) {β : Type} (r : CReq β) {k : MG (GMem pick) β}
    {o : Orc} {s s' : StG (GMem pick)} {l : List Event} {e : Outcome}
    (h : k.run o s = .ret l (.error e, s')) :
    (gOrdered pick r k).run o s = .ret l (.error e, s') := by
  unfold gOrdered
  rw [SemM.run_bind, h, T.ret_bind]
  show T.prepend l (T.ret [] _) = _
  rw [T.prepend_ret, List.append_nil]

/-- **An error of the request is its root marks' wrapper's** (`gRoots`): the marks come after it. -/
theorem gRoots_run_error (pick : Pick) [Who] {β : Type} (r : CReq β) {k : MG (GMem pick) β}
    {o : Orc} {s s' : StG (GMem pick)} {l : List Event} {e : Outcome}
    (h : k.run o s = .ret l (.error e, s')) :
    (gRoots pick r k).run o s = .ret l (.error e, s') := by
  unfold gRoots
  have hg : (gGrp pick).run o s = .ret [] (.ok s.mem.mem.grp, s) := rfl
  rw [SemM.run_bind, hg, T.ret_bind, T.prepend_nil]
  dsimp only
  rw [SemM.run_bind, h, T.ret_bind]
  show T.prepend l (T.ret [] _) = _
  rw [T.prepend_ret, List.append_nil]

/-- **A request whose pointer carries no root runs as its own code** (`gRoots`): it logs no root
mark. -/
theorem gRoots_run_of_nil (pick : Pick) [Who] {β : Type} {r : CReq β}
    (hr : ∀ g₀ g₁, r.rootMarks g₀ g₁ = []) (k : MG (GMem pick) β) (o : Orc) (s : StG (GMem pick)) :
    (gRoots pick r k).run o s = k.run o s := by
  unfold gRoots
  have hg : ∀ t, (gGrp pick).run o t = .ret [] (.ok t.mem.mem.grp, t) := fun _ => rfl
  rw [SemM.run_bind, hg, T.ret_bind, T.prepend_nil]
  dsimp only
  rw [SemM.run_bind]
  cases hk : k.run o s with
  | div d => rfl
  | ret l p =>
    obtain ⟨r', s'⟩ := p
    cases r' with
    | error e =>
      rw [T.ret_bind]
      show T.prepend l (T.ret [] _) = _
      rw [T.prepend_ret, List.append_nil]
    | ok v =>
      rw [T.ret_bind]
      dsimp only
      rw [SemM.run_bind, hg, T.ret_bind, T.prepend_nil]
      dsimp only
      rw [hr]
      have hm : (gRootMarks pick []).run o s' = .ret [] (.ok (), s') := rfl
      rw [SemM.run_bind, hm, T.ret_bind, T.prepend_nil]
      show T.prepend l (T.ret [] _) = _
      rw [T.prepend_ret, List.append_nil]

/-- **A request with no root mark is UB or keeps `Q` as its own code does** (`gRoots`). -/
theorem UBOr.gRoots_of_nil (pick : Pick) [Who] {β : Type} {r : CReq β}
    (hr : ∀ g₀ g₁, r.rootMarks g₀ g₁ = []) {k : MG (GMem pick) β} {o : Orc} {s : StG (GMem pick)}
    {Q : β → StG (GMem pick) → Prop} (h : UBOr k o s Q) : UBOr (gRoots pick r k) o s Q := by
  obtain ⟨l, r', s', hk, hq⟩ := h
  exact ⟨l, r', s', (gRoots_run_of_nil pick hr k o s).trans hk, hq⟩

/-! ## A move UB whatever its oracle, from the step's runs -/

section Move
variable {σ μ ε E C R M : Type}

/-- **A running thread's move is UB whatever its oracle when its step, from the thread's state,
throws an error of kind `ub` at every oracle.** -/
theorem ubAlways_of_run {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {c : C} (hk : k.get i = some th) (hs : th.status = .run c)
    (h : ∀ o, ∃ l e s', (p.step i c).run o (k.stateOf p th) = .ret l (.error e, s') ∧
      p.kind e = .ub) :
    UBAlways p po k i := fun o => by
  obtain ⟨l, e, s', hr, he⟩ := h o
  have hm : move p (po.setThr i o) k i = some (k.answer p i th l (.error e, s')) := by
    simp only [move, hk, hs, POrc.setThr_thr, Cfg.answerT, hr]
  exact ⟨_, .err e, _, hm.trans rfl, he⟩

end Move

/-! ## The frame step before the request, over the guessing heap -/

section Frame
variable (pick : Pick)

/-- **What the frame step keeps before its request**: the thread's reader of block records
(`GThread.rd`: what the thread's own actions gave its blocks, `ended`, and the blocks it hides,
`hid`), the address table, and whether the module spawns. -/
structure ReqKeeps (s₀ s : StG (GMem pick)) : Prop where
  /-- The thread's reader of block records. -/
  rd : s.mem.mem.rd = s₀.mem.mem.rd
  /-- The address table. -/
  addrs : s.addrs = s₀.addrs
  /-- Whether the module spawns. -/
  spawns : s.mem.spawns = s₀.mem.spawns

variable {pick}

/-- A state keeps its own records. -/
theorem ReqKeeps.refl (s : StG (GMem pick)) : ReqKeeps pick s s := ⟨rfl, rfl, rfl⟩

/-- What two steps keep, the two keep. -/
theorem ReqKeeps.trans {s₀ s₁ s₂ : StG (GMem pick)} (h₁ : ReqKeeps pick s₀ s₁)
    (h₂ : ReqKeeps pick s₁ s₂) :
    ReqKeeps pick s₀ s₂ :=
  ⟨h₂.rd.trans h₁.rd, h₂.addrs.trans h₁.addrs, h₂.spawns.trans h₁.spawns⟩

variable (pick)

/-- **The other threads' check keeps the activations and the records** over the guessing heap: no
other thread's activation judges an access there (`HeapReg.foreignAccess` is `none`), and an access
only `memory(...)`'s exemption of another thread's stack block could allow is noted for the step's
end (`StG.deferNote`), which writes neither. -/
theorem checkForeign_keeps (s₀ : StG (GMem pick)) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w : Bool) (o : Orc) (s : StG (GMem pick)) :
    UBOr (checkForeign (H := GMem pick) s₀ b x cands n w : MG (GMem pick) Unit) o s
      fun _ s' => s'.acts = s.acts ∧ ReqKeeps pick s s' := by
  have hf : HeapReg.foreignAccess (H := GMem pick) s₀.mem b x cands n w = .ok none := rfl
  unfold checkForeign
  rw [hf]
  by_cases hc : s₀.exemptUnknown b x cands n w = true
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]
    refine UBOr.modify_bind ?_
    exact UBOr.pure' ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact UBOr.pure' ⟨rfl, ReqKeeps.refl s⟩

/-- **Making the unread `initializes` bytes poison keeps the records**: a write of contents,
logged with its write requests. -/
theorem gWrite_poisonAt_keeps (b : BlockId) (sz : Nat) (offs : List Nat) (o : Orc)
    (s : StG (GMem pick)) :
    UBOr (gWrite pick (.poisonAt b sz offs)) o s fun _ s' => ReqKeeps pick s s' := by
  unfold gWrite
  refine UBOr.ok_bind (getMem_run o s) ?_
  refine UBOr.bind (Q := fun _ s' => ReqKeeps pick s s') (UBOr.of_ok rfl ⟨rfl, rfl, rfl⟩)
    fun v s₁ h₁ => ?_
  refine UBOr.ok_bind (getMem_run o s₁) ?_
  refine UBOr.ok_bind (gRd_run pick o s₁) ?_
  refine UBOr.bind (UBOr.forIn (ReqKeeps pick s) ?_ _ _ s₁ h₁) fun _ s₂ h₂ => UBOr.pure' h₂
  intro c _ s₂ h₂
  split
  · exact UBOr.ok_bind (issueG_run pick o s₂ _) (UBOr.pure' (h₂.trans ⟨rfl, rfl, rfl⟩))
  · exact UBOr.pure' h₂

/-- **Root marks keep the records**: no-op fences, logged (`gRootMarks`). -/
theorem gRootMarks_keeps (ms : List (Nat × Nat × Nat × Keep)) (o : Orc) (s : StG (GMem pick)) :
    UBOr (gRootMarks pick ms) o s fun _ s' => ReqKeeps pick s s' := by
  unfold gRootMarks
  refine UBOr.bind (UBOr.forIn (ReqKeeps pick s) ?_ ms PUnit.unit s (ReqKeeps.refl s))
    fun _ _ h => UBOr.pure' h
  intro c _ s₂ h₂
  exact UBOr.ok_bind (issueG_run pick o s₂ _) (UBOr.pure' (h₂.trans ⟨rfl, rfl, rfl⟩))

/-- **A request and its root marks keep the records** when the request does, or are UB
(`gRoots`). -/
theorem UBOr.gRoots_keeps {β : Type} (r : CReq β) {k : MG (GMem pick) β} {o : Orc}
    {s : StG (GMem pick)} (h : UBOr k o s fun _ s' => ReqKeeps pick s s') :
    UBOr (gRoots pick r k) o s fun _ s' => ReqKeeps pick s s' := by
  unfold gRoots
  refine UBOr.ok_bind (rfl : (gGrp pick).run o s = .ret [] (.ok s.mem.mem.grp, s)) ?_
  refine UBOr.bind h fun _ s₁ h₁ => ?_
  refine UBOr.ok_bind (rfl : (gGrp pick).run o s₁ = .ret [] (.ok s₁.mem.mem.grp, s₁)) ?_
  exact UBOr.bind (gRootMarks_keeps pick _ o s₁) fun _ _ h₂ => UBOr.pure' (h₁.trans h₂)

/-- **The effect check keeps the records**, or is UB: its own checks read the state, and it
narrows the activations' shadows. -/
theorem checkEffect_keeps (p : PPtr) (n : Nat) (w : Bool) (o : Orc) (s : StG (GMem pick))
    (d : Bool := false) :
    UBOr (checkEffect p n w d : MG (GMem pick) (List Nat)) o s fun _ s' => ReqKeeps pick s s' := by
  unfold checkEffect
  refine UBOr.get_bind ?_
  split
  · exact UBOr.pure' (ReqKeeps.refl s)
  split
  · refine UBOr.bind (checkForeign_keeps pick s _ _ _ _ _ o s) fun _ s₁ ⟨_, h₁⟩ => ?_
    split
    · split
      · split
        · exact UBOr.ub' _
        · exact UBOr.pure' h₁
        · refine UBOr.modify_bind ?_
          exact UBOr.pure' ⟨h₁.rd, h₁.addrs, h₁.spawns⟩
      · exact UBOr.ub' _
    · exact UBOr.pure' h₁
    · refine UBOr.modify_bind ?_
      exact UBOr.pure' ⟨h₁.rd, h₁.addrs, h₁.spawns⟩
  · exact UBOr.pure' (ReqKeeps.refl s)

/-- **The effect check of a read keeps the records**, or is UB (`checkEffect_keeps`). -/
theorem checkRead_keeps (p : PPtr) (n : Nat) (o : Orc) (s : StG (GMem pick)) :
    UBOr (checkRead p n : MG (GMem pick) (List Nat × Option InitPz)) o s
      fun _ s' => ReqKeeps pick s s' := by
  unfold checkRead
  refine UBOr.get_bind ?_
  exact UBOr.bind (checkEffect_keeps pick _ _ _ o s true) fun _ s' h => UBOr.pure' h


end Frame

/-! ## Operands and the `nosync` check -/

section Opd
variable {H : Type} [LHeap H]

/-- **Operand `op` evaluates to `v` in environment `ρ` from every state with the address table
`A`**, in every thread (`Who`) and at every oracle, with no event and the state unchanged: a local
of the environment (`OpdAt.loc`), a null pointer (`OpdAt.null`), an integer (`OpdAt.int`), a
global's address (`OpdAt.global`). A constant `getelementptr` with `inrange` is not one: it marks
the state (`StG.tagged`). -/
def OpdAt (H : Type) [LHeap H] (ρ : Env) (op : Opd) (A : Addrs) (v : Val) : Prop :=
  ∀ (_ : Who) (o : Orc) (s : StG H), s.addrs = A →
    (op.eval ρ : MG H Val).run o s = .ret [] (.ok v, s)

/-- A local of the environment. -/
theorem OpdAt.loc {ρ : Env} {lvl : Nat} {v : Val} (h : ρ[lvl]? = some v) (A : Addrs) :
    OpdAt H ρ (.loc lvl) A v := fun _ _ _ _ => by
  rw [Opd.eval_loc h]; rfl

/-- A null pointer. -/
theorem OpdAt.null (ρ : Env) (as : AddrSpace) (A : Addrs) :
    OpdAt H ρ (.const (.null as)) A (.ptr (.val Ptr.null)) := fun _ _ _ _ => by
  rw [Opd.eval_const, Const.eval_null]; rfl

/-- An integer constant. -/
theorem OpdAt.int (ρ : Env) (w : Nat) (x : BitVec w) (A : Addrs) :
    OpdAt H ρ (.const (.int w x)) A (.int w (.val x)) := fun _ _ _ _ => by
  rw [Opd.eval_const, Const.eval_int]; rfl

/-- A global's address, read off the address table. -/
theorem OpdAt.global (ρ : Env) {g : GlobalId} (as : AddrSpace) {A : Addrs} {q : Ptr}
    (h : A.globals[g]? = some q) : OpdAt H ρ (.const (.global g as)) A (.ptr (.val q)) :=
  fun _ o s hA => by
    subst hA
    simp only [Opd.eval_const, Const.eval, getAddrs, SemM.run_bind, get_run, T.ret_bind,
      T.prepend_nil, SemM.run_pure, h, addrOf]
    done

/-- **The `nosync` check** is UB or changes nothing. -/
theorem syncCheck_same (a : Atomic) (o : Orc) (s : StG H) :
    UBOr (syncCheck a : MG H Unit) o s fun _ s' => s' = s := by
  unfold syncCheck
  exact UBOr.pure' rfl

/-- **A pointer's resolution at its use** (`PPtr.resolveR`) reads the state and changes nothing. -/
theorem resolveR_same [Who] (p : PPtr) (n al : Nat) (c : Bool) (o : Orc) (s : StG H) :
    UBOr (p.resolveR n al c : MG H (PPtr × Nat)) o s fun _ s' => s' = s := by
  unfold PPtr.resolveR
  split
  · split
    · refine UBOr.get_bind ?_
      split
      · exact UBOr.ub' _
      · exact UBOr.pure' rfl
    · exact UBOr.pure' rfl
  all_goals exact UBOr.pure' rfl

end Opd

/-! ## A load -/

section Load
variable (pick : Pick)

/-- **A load's effect check keeps the records**, or is UB. -/
theorem checkInstEffect_load_keeps {ρ : Env} {t : Ty} {op : Opd} {al : Nat} {vol : Bool}
    {md : ValMd} {ao : Option Atomic} {sp : AccSpace} {A : Addrs} {pq : PPtr}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (o : Orc) (s : StG (GMem pick)) (hA : s.addrs = A) :
    UBOr (checkInstEffect ρ (.load t op al vol md ao sp) :
      MG (GMem pick) (List Nat × Option InitPz)) o s fun _ s' => ReqKeeps pick s s' := by
  have hc : UBOr (do
      if (← get).accessFree then pure ([], none) else
        let q := (← (← (← op.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1
        if vol then
          if (← get).volatileReaches q t.storeSize then checkRead q t.storeSize else pure ([], none)
        else checkRead q t.storeSize : MG (GMem pick) (List Nat × Option InitPz))
      o s fun _ s' => ReqKeeps pick s s' := by
    refine UBOr.get_bind ?_
    split
    · exact UBOr.pure' (ReqKeeps.refl s)
    · refine UBOr.ok_bind (hop _ o s hA) (UBOr.ok_bind rfl ?_)
      refine UBOr.bind (resolveR_same _ _ _ _ o s) fun r s' hs => ?_
      subst s'
      split
      · refine UBOr.get_bind ?_
        split
        · exact checkRead_keeps pick _ _ o s
        · exact UBOr.pure' (ReqKeeps.refl s)
      · exact checkRead_keeps pick _ _ o s
  cases ao with
  | none => simp only [checkInstEffect]; exact hc
  | some a =>
    simp only [checkInstEffect]
    exact UBOr.bind (syncCheck_same a o s) fun _ s' hs => by subst hs; exact hc

/-- Whether a load is `unordered` does not depend on its mask. -/
theorem CReq.unordered_load (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (ur ur' : List Nat)
    (ao : Option Atomic) :
    (CReq.load sp t p a ur ao).unordered = (CReq.load sp t p a ur' ao).unordered := by
  cases ao <;> rfl

/-- `loadUIn`'s errors are `loadUBIn`'s: the address-capture refusal (`Fixed.loadAddrBarred`) comes
after every check of `loadUIn`. -/
theorem Mem.loadUBIn_error_of_loadUIn {rd : Rd} {m : Mem} {bar : List (Nat × Nat)} {t : Ty}
    {p : PPtr} {a : Nat} {e : Outcome} (h : Mem.loadUIn rd m t p a = .error e) :
    Mem.loadUBIn rd m bar t p a = .error e := by
  unfold Mem.loadUIn at h; unfold Mem.loadUBIn
  cases hd : Mem.deref p t.storeSize a with
  | error e' => simpa [hd, bind, Except.bind] using h
  | ok q =>
    cases hs : t.storable with
    | false => simpa [hd, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] using h
    | true =>
      cases hc : Mem.checkIn rd q t.storeSize a .read with
      | error e' => simpa [hd, hs, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] using h
      | ok k =>
        cases hr : Fixed.loadRefusal rd.fixed t (m.bytesOf k q t.storeSize) with
        | some e' =>
          simpa [hd, hs, hc, hr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] using h
        | none =>
          simp [hd, hs, hc, hr, bind, Except.bind, pure,
            Except.pure] at h

/-- `loadViaIn`'s errors are `loadViaUBIn`'s, whatever `bar` (`Mem.loadViaUIn_error_of_loadViaIn`). -/
theorem Mem.loadViaUBIn_error_of_loadViaIn {rd : Rd} {m : Mem} {bar : List (Nat × Nat)}
    {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : Mem.loadViaIn rd m sp t p a = .error e) : Mem.loadViaUBIn rd m bar sp t p a = .error e := by
  have h' := Mem.loadViaUIn_error_of_loadViaIn h
  rw [Mem.loadViaUIn_eq] at h'
  have e1 : Mem.loadViaUBIn rd m bar sp t p a =
      (do Mem.spaceCheckIn rd sp p; Mem.loadUBIn rd m bar t p a) := by
    unfold Mem.loadViaUBIn; split
    · rw [Mem.spaceCheckIn_generic]; rfl
    · rfl
  rw [e1]
  cases hs : Mem.spaceCheckIn rd sp p with
  | error e' => simpa [hs, bind, Except.bind] using h'
  | ok u =>
    simp only [hs, bind, Except.bind] at h' ⊢
    exact Mem.loadUBIn_error_of_loadUIn h'

/-- **The guessing heap's load that the records refuse throws the error**, whatever the pairs
`bar` the load carries (`gAccess_load_run_error`, at `bar = []`). -/
theorem gAccess_loadB_run_error {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {ur : List Nat}
    {ao : Option Atomic} {bar : List (Nat × Nat)} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : (s.view.maskUnread p ur).loadViaIn s.mem.mem.rd sp t p a = .error e) :
    ∃ s', (gAccess pick (.load sp t p a ur ao bar)).run o s = .ret [] (.error e, s') := by
  have hg : gOwn (pick := pick) (.load sp t p a ur ao bar) s.mem.mem = .error e := by
    exact (congrArg (Except.map _) (Mem.loadViaUBIn_error_of_loadViaIn h) : _)
  cases p with
  | val q => exact ⟨_, guessRead_run_error pick o s hg⟩
  | poison => exact ⟨_, kAccess_run_error pick o s hg⟩
  | noprov _ => exact ⟨_, kAccess_run_error pick o s hg⟩

/-- **A non-volatile load through a pointer the records refuse is UB**, whatever `pick` returns,
at every oracle, from every state with those records (`ReqKeeps`), an `unordered` load in a module
that spawns included: the operand gives the pointer, and the guessing heap's request throws the
memory's error (`gAccess_load_run_error`), whatever the effect check's mask. -/
theorem exec_load_fails {tgt : Target} {ρ : Env} {t : Ty} {op : Opd} {al : Nat} {md : ValMd}
    {ao : Option Atomic} {sp : AccSpace} {A : Addrs} {pq : PPtr} {e : Outcome}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (ur : List Nat) (fp : FpCfg) (o : Orc)
    {s₀ : StG (GMem pick)} (hA : s₀.addrs = A)
    (hf : s₀.view.loadViaIn s₀.mem.mem.rd sp t pq (alignOr t al) = .error e)
    (he : MemInst.kind e = .ub) (s : StG (GMem pick)) (hk : ReqKeeps pick s₀ s) :
    UBOr (Inst.exec ρ (.load t op al false md ao sp) ur fp (tgt := tgt) : MG (GMem pick) Val) o s
      fun _ _ => False := by
  have hf' : (s.view.maskUnread pq ur).loadViaIn s.mem.mem.rd sp t pq (alignOr t al) = .error e :=
    by rw [hk.rd]; exact Mem.loadViaIn_error_of_rd hf
  have hres : ∀ {β : Type} (f : PPtr × Nat → MG (GMem pick) β),
      (pq.resolveR t.storeSize (alignOr t al) >>= f) = f (pq, alignOr t al) := fun f => by
    rw [PPtr.resolveR_of_ub fun a q sl _ h => by subst h; exact Mem.noprov_ub_of_loadViaIn hf he, pure_bind]
  obtain ⟨s', hr⟩ := gAccess_loadB_run_error pick (ao := ao) (bar := s.addrBarSet) o s hf'
  obtain ⟨s'', hr'⟩ := gAccess_loadB_run_error pick (ao := ao) (bar := []) o s hf'
  simp only [Inst.exec, Bool.false_eq_true, ↓reduceIte]
  rw [← hk.addrs] at hA
  refine UBOr.ok_bind (hop _ o s hA) (UBOr.ok_bind rfl ?_)
  rw [hres]
  split
  · refine UBOr.ok_bind rfl (UBOr.ok_bind rfl ?_)
    exact UBOr.bind
      (UBOr.of_error (Q := fun _ _ => False) (gOrdered_run_error pick _ (gRoots_run_error pick _ hr)) he)
      fun _ _ h => h.elim
  · refine UBOr.ok_bind rfl ?_
    exact UBOr.bind
      (UBOr.of_error (Q := fun _ _ => False) (gOrdered_run_error pick _ (gRoots_run_error pick _ hr')) he)
      fun _ _ h => h.elim

end Load

/-! ## The frame step around an instruction -/

/-- **The states a thread's frame step starts from**, thread `i` at state `s`: `s` itself (the
sequential step, `sstep`), or `s` with the thread's activation ids moved (`tstepT`,
`StG.enterThread`). -/
def Entered {H : Type} (s : StG H) (i : Tid) (s' : StG H) : Prop :=
  s' = s ∨ s' = StG.enterThread i.enc s

/-- An entered state keeps the records, the address table and the module's spawning. -/
theorem Entered.keeps {pick : Pick} {s s' : StG (GMem pick)} {i : Tid} (h : Entered s i s') :
    ReqKeeps pick s s' := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- And the activations. -/
theorem Entered.acts {H : Type} {s s' : StG H} {i : Tid} (h : Entered s i s') :
    s'.acts = s.acts := by
  rcases h with rfl | rfl <;> rfl

section Step
variable (pick : Pick)

/-- **The frame step at an instruction other than a call or an `alloca` is UB**, at oracle `o`
from state `s`, when its effect check keeps the records or is UB, with a mask satisfying `P`, and
the instruction is UB from every state that keeps the records, with such a mask: the function, the
block and the instruction are read off the frame, which draws nothing. -/
theorem fnStep_fails_of {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    {ins : Inst} (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some ins) (hcall : ∀ c, ins ≠ .call c)
    (halloca : ∀ t cw n a sd, ins ≠ .alloca t cw n a sd) {P : List Nat → Prop} (o : Orc)
    (s : StG (GMem pick))
    (heff : UBOr (checkInstEffect fr.env ins : MG (GMem pick) (List Nat × Option InitPz)) o s
      fun r s' => P r.1 ∧ ReqKeeps pick s s')
    (hex : ∀ ur s', P ur → ReqKeeps pick s s' →
      UBOr (ins.exec fr.env ur cfg.fp (ins.i2pSlice fn fr.blk) m.target : MG (GMem pick) Val) o s'
        fun _ _ => False) :
    UBOr (fnStep cfg m fr : MG (GMem pick) StepRes) o s fun _ _ => False := by
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind]
  split
  · rename_i c hc; rw [hi] at hc; cases hc; exact absurd rfl (hcall c)
  · rename_i t cw n a sd hc; rw [hi] at hc; cases hc; exact absurd rfl (halloca t cw n a sd)
  · rename_i i _ _ hc
    rw [hi] at hc; cases hc
    refine UBOr.bind heff fun r s' ⟨hp, hk⟩ => ?_
    obtain ⟨ur, pz⟩ := r
    exact UBOr.bind (hex ur s' hp hk) fun _ _ h => h.elim
  · rename_i hc; rw [hi] at hc; cases hc

/-- **The thread step at a function frame is UB**, at oracle `o` from state `s`, when the frame
step is UB in every thread (`Who`) from every state that keeps the records: in a module that
spawns (`tstepT`) the thread's activation ids are moved first, which keeps them, then the machine
steps (`machStep`); in one that does not, the sequential step is the machine's (`sstep`). -/
theorem tstep_fails_of {cfg : SemCfg} {m : Module} {fr : FnFrame} {st : List CallFrame} (i : Tid)
    (o : Orc) (s : StG (GMem pick))
    (h : ∀ (_ : Who) s', Entered s i s' → UBOr (fnStep cfg m fr : MG (GMem pick) StepRes) o s'
      fun _ _ => False) :
    UBOr (tstep cfg m i (.mach (.exec (.fn fr) st)) : MG (GMem pick) _) o s fun _ _ => False := by
  have hms : ∀ (_ : Who) s', Entered s i s' →
      UBOr (mstep (sem cfg m) (.exec (.fn fr) st) : MG (GMem pick) _) o s' fun _ _ => False :=
    fun _ s' hk => UBOr.map (h _ s' hk)
  unfold tstep
  split
  · refine UBOr.bind (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
    unfold tstepT
    refine UBOr.modify_bind ?_
    simp only [threadCallAt?]
    refine UBOr.bind (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
    unfold machStep
    refine UBOr.get_bind ?_
    exact UBOr.bind (hms _ _ (.inr rfl)) fun _ _ h => h.elim
  · refine UBOr.map ?_
    simp only [sstep, threadCallAt?]
    exact UBOr.map (hms _ s (.inl rfl))

/-- **A move of `tprogG` over the guessing heap at a function frame is UB whatever its oracle**
(`UBAlways`) when the frame step is UB in every thread (`Who`), at every oracle, from every state
that keeps the records, the address table and the module's spawning of the thread's state
(`ReqKeeps`): what the thread step does around the frame step keeps them (`tstep_fails_of`). -/
theorem tprogG_ubAlways_of_fnStep {cfg : SemCfg} {m : Module} {po : POrc}
    {k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : Thr (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {fr : FnFrame}
    {st : List CallFrame} (hk : k.get i = some th)
    (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (h : ∀ (_ : Who) o s, Entered (k.stateOf (tprogG cfg m) th) i s →
      UBOr (fnStep cfg m fr : MG (GMem pick) StepRes) o s fun _ _ => False) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  ubAlways_of_run hk hs fun o => (tstep_fails_of pick i o _ fun _ => h _ o).fails

end Step

/-! ## A load -/

section LoadMove
variable (pick : Pick)

/-- **A move of `tprogG` over the guessing heap whose thread is at a non-volatile load through a
pointer the records refuse is UB whatever its oracle** (`UBAlways`), whatever `pick` returns:
the thread runs the LLVM machine at a frame whose instruction is the load, its operand gives the
pointer (`OpdAt`: a local, `null`, a global's address), the memory of the thread's state refuses
the load (`Mem.loadVia`, an error of kind `ub`), an `unordered` load in a module that spawns
included (`gOrdered` refuses it after the request). Nothing the step draws before the request changes the records: the
effect check reads the state and writes contents only (`checkInstEffect_load_keeps`), and the
request throws the memory's error whatever its bytes (`exec_load_fails`,
`gAccess_load_run_error`). -/
theorem tprogG_load_ubAlways {cfg : SemCfg} {m : Module} {po : POrc}
    {k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : Thr (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {fr : FnFrame}
    {st : List CallFrame} {fn : Func} {b : Block} {t : Ty} {op : Opd} {al : Nat} {md : ValMd}
    {ao : Option Atomic} {sp : AccSpace} {pq : PPtr} {e : Outcome}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.load t op al false md ao sp))
    (hop : OpdAt (GMem pick) fr.env op (k.stateOf (tprogG cfg m) th).addrs (.ptr pq))
    (hf : (k.stateOf (tprogG cfg m) th).view.loadViaIn (k.stateOf (tprogG cfg m) th).mem.mem.rd sp
      t pq (alignOr t al) = .error e)
    (he : MemInst.kind e = .ub) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_ubAlways_of_fnStep pick hk hs fun _ o s he₀ =>
    have hk₀ := he₀.keeps
    fnStep_fails_of pick hfn hb hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (P := fun _ => True) o s
      ((checkInstEffect_load_keeps pick hop o s hk₀.addrs).mono
        fun _ _ h => ⟨trivial, h⟩)
      fun ur s' _ hk' => exec_load_fails pick hop ur cfg.fp o rfl hf he s' (hk₀.trans hk')

/-- **A load through a pointer whose access check fails is refused**, with the check's error,
through an address space whose check passes, at a type with a layout. -/
theorem Mem.loadViaIn_error_of_check {rd : Mem.Rd} {mm : Mem} {sp : AccSpace} {t : Ty} {q : Ptr}
    {a : Nat} {e : Outcome} (hsp : Mem.spaceCheckIn rd sp (.val q) = .ok ())
    (ht : t.storable = true) (hc : Mem.checkIn rd q t.storeSize a .read = .error e) :
    mm.loadViaIn rd sp t (.val q) a = .error e := by
  rw [Mem.loadViaIn_eq]
  simp [hsp, Mem.loadIn, Mem.deref, ht, hc, bind, Except.bind]

/-- **The narrow form: a load through a pointer that fails the access check** (null, a block that
does not exist, freed, out of bounds, misaligned) is UB whatever its oracle
(`tprogG_load_ubAlways`), when the check's error is UB (a load from a block a `tail` call hides
is `unsupported`, `Mem.hiddenRead`). -/
theorem tprogG_load_check_ubAlways {cfg : SemCfg} {m : Module} {po : POrc}
    {k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : Thr (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {fr : FnFrame}
    {st : List CallFrame} {fn : Func} {b : Block} {t : Ty} {op : Opd} {al : Nat} {md : ValMd}
    {ao : Option Atomic} {sp : AccSpace} {q : Ptr} {e : Outcome}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.load t op al false md ao sp))
    (hop : OpdAt (GMem pick) fr.env op (k.stateOf (tprogG cfg m) th).addrs (.ptr (.val q)))
    (hsp : Mem.spaceCheckIn (k.stateOf (tprogG cfg m) th).mem.mem.rd sp (.val q) = .ok ())
    (ht : t.storable = true)
    (hc : Mem.checkIn (k.stateOf (tprogG cfg m) th).mem.mem.rd q t.storeSize (alignOr t al) .read =
      .error e) (he : MemInst.kind e = .ub) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_load_ubAlways pick hk hs hfn hb hi hop (Mem.loadViaIn_error_of_check hsp ht hc) he

end LoadMove

/-! ## A read-modify-write -/

section Rmw

/-- `accessCheck_ok_quiet` for `accessCheckIn`. -/
theorem accessCheckIn_ok_quiet {H : Type} [HeapReg H] {s : StG H} (h : s.acts.all (·.quiet) = true)
    {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat} {w mk : Bool}
    {r : Option (BlockMeta × List Act × List Nat)} (hr : accessCheckIn s b x cands n w mk = .ok r) :
    r = none := by
  unfold accessCheckIn at hr
  simp only [h, bind, Except.bind, pure, Except.pure, ite_true] at hr
  repeat' split at hr
  all_goals first | (cases hr; rfl) | cases hr

/-- **With every live activation of the thread quiet**, the access verdict is a refusal or no
update (`Act.quiet`: no "based on" shadow, no write tracked), the `errno` object's included
(`Act.quiet_errnoView`). -/
theorem accessCheck_ok_quiet {H : Type} [HeapReg H] {s : StG H} (h : s.acts.all (·.quiet) = true)
    {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat} {w mk : Bool}
    {r : Option (BlockMeta × List Act × List Nat)} (hr : accessCheck s b x cands n w mk = .ok r) :
    r = none := by
  unfold accessCheck at hr
  split at hr
  · have hq : s.errnoView.acts.all (·.quiet) = true := by
      simp only [StG.errnoView, StG.setActs, List.all_map, List.all_eq_true, Function.comp_def]
        at h ⊢
      exact fun a ha => Act.quiet_errnoView (h a ha)
    cases hc : accessCheckIn s.errnoView b x cands n w mk with
    | error e => rw [hc] at hr; cases hr
    | ok r' =>
      obtain rfl := accessCheckIn_ok_quiet hq hc
      rw [hc] at hr; cases hr; rfl
  · exact accessCheckIn_ok_quiet h hr

/-- **With every live activation of the thread quiet**, the access verdict is a refusal or no
update. -/
theorem accessVerdict_ok_quiet {H : Type} [HeapReg H] {s : StG H} (h : s.acts.all (·.quiet) = true)
    {q : Ptr} {n : Nat} {w mk : Bool} {r : Option (BlockMeta × List Act × List Nat × List Nat)}
    (hr : accessVerdict s q n w mk = .ok r) : r = none := by
  have hin : ∀ {s : StG H}, s.acts.all (·.quiet) = true →
      ∀ {r : Option (BlockMeta × List Act × List Nat × List Nat)},
        accessVerdictIn s q n w mk = .ok r → r = none := by
    intro s h r hr
    unfold accessVerdictIn at hr
    simp only [bind, Except.bind, pure, Except.pure] at hr
    split at hr
    · cases hr
    · rename_i r' hc
      obtain rfl := accessCheck_ok_quiet h hc
      cases hr; rfl
  unfold accessVerdict at hr
  split at hr
  · split at hr
    · rename_i f _ _
      cases hv : accessVerdictIn (s.exemptRelax f q.blk) q n w mk with
      | error e => rw [hv] at hr; cases hr
      | ok r' =>
        rw [hv] at hr
        obtain rfl := hin (StG.exemptRelax_quiet h f q.blk) hv
        cases hr; rfl
    · exact hin h hr
  · exact hin h hr

variable (pick : Pick)

/-- **With every live activation of the thread quiet, the effect check is UB or changes neither the
activations nor the records**, with no mask (it may note the step's deferred refusal,
`checkForeign_keeps`). -/
theorem checkEffect_quiet (p : PPtr) (n : Nat) (w : Bool) (o : Orc) (s : StG (GMem pick))
    (h : s.acts.all (·.quiet) = true) (d : Bool := false) :
    UBOr (checkEffect p n w d : MG (GMem pick) (List Nat)) o s
      fun ur s' => ur = [] ∧ s'.acts = s.acts ∧ ReqKeeps pick s s' := by
  unfold checkEffect
  refine UBOr.get_bind ?_
  split
  · exact UBOr.pure' ⟨rfl, rfl, ReqKeeps.refl s⟩
  split
  · refine UBOr.bind (checkForeign_keeps pick s _ _ _ _ _ o s) fun _ s₁ ⟨ha₁, h₁⟩ => ?_
    split
    · split
      · split
        · exact UBOr.ub' _
        · exact UBOr.pure' ⟨rfl, ha₁, h₁⟩
        · rename_i hv; cases accessVerdict_ok_quiet (s := s.relaxNone) (StG.relaxNone_quiet h) hv
      · exact UBOr.ub' _
    · exact UBOr.pure' ⟨rfl, ha₁, h₁⟩
    · rename_i hv; cases accessVerdict_ok_quiet h hv
  · exact UBOr.pure' ⟨rfl, rfl, ReqKeeps.refl s⟩

/-- **With every live activation of the thread quiet, the effect check of a read is UB or changes
nothing**, with no mask and no unmarked `initializes` byte. -/
theorem checkRead_quiet (p : PPtr) (n : Nat) (o : Orc) (s : StG (GMem pick))
    (h : s.acts.all (·.quiet) = true) :
    UBOr (checkRead p n : MG (GMem pick) (List Nat × Option InitPz)) o s
      fun r s' => r.1 = [] ∧ InitPz.hasBytes r.2 = false ∧ s'.acts = s.acts ∧ ReqKeeps pick s s' := by
  have hq : (s.relaxNone).acts.all (·.quiet) = true := StG.relaxNone_quiet h
  have hu : ∀ t : StG (GMem pick), t.acts.all (·.quiet) = true → t.unmarkedInits p n = none := by
    intro t ht
    unfold StG.unmarkedInits
    split
    · rfl
    · cases p with
      | val q =>
        dsimp only
        split
        · rename_i hv; cases accessVerdict_ok_quiet ht hv
        · rfl
      | noprov _ => rfl
      | poison => rfl
  have hz : InitPz.hasBytes (s.readInits p n) = false := by
    unfold StG.readInits
    cases p with
    | val q =>
      dsimp only
      split
      · rfl
      · split
        · rw [hu s h]; rfl
        · rw [hu _ hq]; dsimp only; split <;> rfl
    | noprov _ => rw [hu s h]; rfl
    | poison => rw [hu s h]; rfl
  unfold checkRead
  refine UBOr.get_bind ?_
  exact UBOr.bind (checkEffect_quiet pick _ _ _ o s h true) fun ur s' ⟨hur, ha', hs'⟩ =>
    UBOr.pure' ⟨hur, hz, ha', hs'⟩

/-- **A read site's `poisonInits`** writes nothing: UB, or the state unchanged. -/
theorem poisonInits_ubOr (z : Option InitPz) (o : Orc) (s : StG (GMem pick)) :
    UBOr (poisonInits z : MG (GMem pick) Unit) o s fun _ s' => s' = s := by
  unfold poisonInits
  split
  · exact UBOr.pure' rfl
  · split
    · exact UBOr.pure' rfl
    · exact UBOr.ub' _

/-- **The effect check of a `cmpxchg`**: the `nosync` check, then the read check of the pointer's
bytes (its write is judged after the access, `checkCasWrite`). With every live activation quiet it
is UB or changes nothing, with no mask. -/
theorem checkRmw_quiet {ρ : Env} {op : Opd} {A : Addrs} {pq : PPtr} {vol : Bool}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (a : Atomic) (sz al : Nat) (o : Orc)
    (s : StG (GMem pick)) (hA : s.addrs = A) (h : s.acts.all (·.quiet) = true) :
    UBOr (do
      syncCheck a
      if (← get).accessFree then pure ([], none) else
        let q := (← (← (← op.eval ρ).asPtr).resolveR sz al).1
        if vol then
          if (← get).volatileReaches q sz then checkRmw q sz else pure ([], none)
        else checkRmw q sz : MG (GMem pick) (List Nat × Option InitPz)) o s
      fun r s' => r.1 = [] ∧ ReqKeeps pick s s' := by
  refine UBOr.bind (syncCheck_same a o s) fun _ s' hs => ?_
  subst hs
  refine UBOr.get_bind ?_
  split
  · exact UBOr.pure' ⟨rfl, ReqKeeps.refl _⟩
  refine UBOr.ok_bind (hop _ o _ hA) (UBOr.ok_bind rfl ?_)
  -- A volatile access outside the module's memory skips the check (`StG.volatileReaches`).
  refine UBOr.bind (resolveR_same _ _ _ _ o _) fun rq s₀ hs => ?_
  subst s₀
  have hq : UBOr (checkRmw rq.1 sz : MG (GMem pick) (List Nat × Option InitPz)) o s'
      fun r s'' => r.1 = [] ∧ ReqKeeps pick s' s'' := by
    unfold checkRmw
    refine UBOr.bind (checkRead_quiet pick _ _ o _ h) fun r s₁ ⟨hr, _, _, hk₁⟩ => ?_
    obtain ⟨ur, pz⟩ := r
    dsimp only at hr ⊢
    refine UBOr.bind (poisonInits_ubOr pick pz o s₁) fun _ s₂ hs₂ => ?_
    subst hs₂
    exact UBOr.pure' ⟨hr, hk₁⟩
  split
  · refine UBOr.get_bind ?_
    split
    · exact hq
    · exact UBOr.pure' ⟨rfl, ReqKeeps.refl _⟩
  · exact hq

/-- **The effect check of an `atomicrmw`** (`checkAtomicRmw`): as `checkRmw_quiet`; with every live
activation quiet no `initializes` byte is unmarked, so its UB is not reached. -/
theorem checkAtomicRmw_quiet {ρ : Env} {op : Opd} {A : Addrs} {pq : PPtr} {vol : Bool}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (a : Atomic) (sz al : Nat) (o : Orc)
    (s : StG (GMem pick)) (hA : s.addrs = A) (h : s.acts.all (·.quiet) = true) :
    UBOr (do
      syncCheck a
      if (← get).accessFree then pure ([], none) else
        let q := (← (← (← op.eval ρ).asPtr).resolveR sz al).1
        if vol then
          if (← get).volatileReaches q sz then checkAtomicRmw q sz else pure ([], none)
        else checkAtomicRmw q sz : MG (GMem pick) (List Nat × Option InitPz)) o s
      fun r s' => r.1 = [] ∧ ReqKeeps pick s s' := by
  refine UBOr.bind (syncCheck_same a o s) fun _ s' hs => ?_
  subst hs
  refine UBOr.get_bind ?_
  split
  · exact UBOr.pure' ⟨rfl, ReqKeeps.refl _⟩
  refine UBOr.ok_bind (hop _ o _ hA) (UBOr.ok_bind rfl ?_)
  -- A volatile access outside the module's memory skips the check (`StG.volatileReaches`).
  refine UBOr.bind (resolveR_same _ _ _ _ o _) fun rq s₀ hs => ?_
  subst s₀
  have hq : UBOr (checkAtomicRmw rq.1 sz : MG (GMem pick) (List Nat × Option InitPz)) o s'
      fun r s'' => r.1 = [] ∧ ReqKeeps pick s' s'' := by
    unfold checkAtomicRmw
    refine UBOr.bind (checkRead_quiet pick _ _ o _ h) fun r s₁ ⟨hr, hb, ha₁, hk₁⟩ => ?_
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine UBOr.bind (checkEffect_quiet pick _ _ _ o _ (ha₁ ▸ h)) fun _ s₂ ⟨_, _, hk₂⟩ => ?_
    exact UBOr.pure' ⟨hr, hk₁.trans hk₂⟩
  split
  · refine UBOr.get_bind ?_
    split
    · exact hq
    · exact UBOr.pure' ⟨rfl, ReqKeeps.refl _⟩
  · exact hq

/-- A `cmpxchg`'s effect check (`checkRmw_quiet`). -/
theorem checkInstEffect_cmpxchg_quiet {ρ : Env} {t : Ty} {op oc on : Opd} {al : Nat}
    {weak vol : Bool} {so fo : AtomicOrd} {sc : SyncScope} {A : Addrs} {pq : PPtr}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (o : Orc) (s : StG (GMem pick)) (hA : s.addrs = A)
    (h : s.acts.all (·.quiet) = true) :
    UBOr (checkInstEffect ρ (.cmpxchg t op oc on al weak vol so fo sc) :
      MG (GMem pick) (List Nat × Option InitPz)) o s fun r s' => r.1 = [] ∧ ReqKeeps pick s s' := by
  simp only [checkInstEffect]
  exact checkRmw_quiet pick (vol := vol) hop _ _ _ o s hA h

/-- An `atomicrmw`'s effect check (`checkAtomicRmw_quiet`). -/
theorem checkInstEffect_atomicrmw_quiet {ρ : Env} {rop : RmwOp} {t : Ty} {op ov : Opd}
    {al : Nat} {vol : Bool} {ao : Atomic} {A : Addrs} {pq : PPtr}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (o : Orc) (s : StG (GMem pick)) (hA : s.addrs = A)
    (h : s.acts.all (·.quiet) = true) :
    UBOr (checkInstEffect ρ (.atomicrmw rop t op ov al vol ao) :
      MG (GMem pick) (List Nat × Option InitPz)) o s fun r s' => r.1 = [] ∧ ReqKeeps pick s s' := by
  simp only [checkInstEffect]
  exact checkAtomicRmw_quiet pick (vol := vol) hop _ _ _ o s hA h

/-- **A drawn choice keeps the records**: it moves a counter only. -/
theorem chooseInt_keeps (o : Orc) (s : StG (GMem pick)) :
    UBOr (chooseInt : MG (GMem pick) Nat) o s fun _ s' => ReqKeeps pick s s' :=
  UBOr.of_ok rfl ⟨rfl, rfl, rfl⟩

/-- **The guessing heap's read-modify-write whose records check fails is UB** from every state
that keeps the records. -/
theorem access_rmw_fails {t : Ty} {pq : PPtr} {a : Nat} {f : Mem.RmwUpd} {upd fail : Atomic}
    {e : Outcome} (o : Orc) {s₀ : StG (GMem pick)}
    (hf : Mem.rmwCheckIn s₀.mem.mem.rd t pq a = .error e)
    (he : MemInst.kind e = .ub) (s : StG (GMem pick)) (hk : ReqKeeps pick s₀ s)
    {R : Val → StG (GMem pick) → Prop} :
    UBOr (LHeap.access (H := GMem pick) w (.rmw t pq a f upd fail)) o s R := by
  obtain ⟨s', hr⟩ := gAccess_rmw_run_error pick (f := f) (upd := upd) (fail := fail) o s
    (by rw [hk.rd]; exact hf)
  exact UBOr.of_error (gOrdered_run_error pick _ (gRoots_run_error pick _ hr)) he

/-- **A non-volatile `cmpxchg` through a pointer whose records check fails is UB**, at every
oracle, from every state that keeps the records, with no mask: its operands give the pointer and
two values, a weak one draws its spurious failure, which changes no record, and the guessing heap's
request throws the records' error whatever its update (`gAccess_rmw_run_error`). -/
theorem exec_cmpxchg_fails {tgt : Target} {ρ : Env} {t : Ty} {op oc on : Opd} {al : Nat}
    {weak : Bool}
    {so fo : AtomicOrd} {sc : SyncScope} {A : Addrs} {pq : PPtr} {vc vn : Val} {e : Outcome}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (hc : OpdAt (GMem pick) ρ oc A vc)
    (hn : OpdAt (GMem pick) ρ on A vn) (fp : FpCfg) (o : Orc) {s₀ : StG (GMem pick)}
    (hA : s₀.addrs = A) (hf : Mem.rmwCheckIn s₀.mem.mem.rd t pq (cmpxchgAlign t al) = .error e)
    (he : MemInst.kind e = .ub) (s : StG (GMem pick)) (hk : ReqKeeps pick s₀ s) :
    UBOr (Inst.exec ρ (.cmpxchg t op oc on al weak false so fo sc) [] fp (tgt := tgt) :
      MG (GMem pick) Val)
      o s fun _ _ => False := by
  have hres : ∀ {β : Type} (f : PPtr × Nat → MG (GMem pick) β),
      (pq.resolveR t.storeSize (cmpxchgAlign t al) >>= f) = f (pq, cmpxchgAlign t al) := fun f => by
    rw [PPtr.resolveR_of_ub fun a q sl _ h => by subst h; exact Mem.noprov_ub_of_rmwCheckIn hf he, pure_bind]
  simp only [Inst.exec, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
  rw [← hk.addrs] at hA
  refine UBOr.ok_bind (hop _ o s hA) (UBOr.ok_bind rfl ?_)
  rw [hres]
  refine UBOr.ok_bind (hc _ o s hA) (UBOr.ok_bind (hn _ o s hA) ?_)
  split
  · exact UBOr.bind (chooseInt_keeps pick o s) fun _ s' h =>
      UBOr.ok_bind rfl (UBOr.bind
        (access_rmw_fails pick o hf he s' (hk.trans h) (R := fun _ _ => False))
        fun _ _ h => h.elim)
  · exact UBOr.ok_bind rfl (UBOr.bind
      (access_rmw_fails pick o hf he s hk (R := fun _ _ => False)) fun _ _ h => h.elim)

/-- **So is a non-volatile `atomicrmw`**: a floating-point one draws its NaN's payload first,
which changes no record. -/
theorem exec_atomicrmw_fails {tgt : Target} {ρ : Env} {rop : RmwOp} {t : Ty} {op ov : Opd}
    {al : Nat}
    {ao : Atomic} {A : Addrs} {pq : PPtr} {vv : Val} {e : Outcome}
    (hop : OpdAt (GMem pick) ρ op A (.ptr pq)) (hv : OpdAt (GMem pick) ρ ov A vv) (fp : FpCfg)
    (o : Orc) {s₀ : StG (GMem pick)} (hA : s₀.addrs = A)
    (hf : Mem.rmwCheckIn s₀.mem.mem.rd t pq (alignOr t al) = .error e) (he : MemInst.kind e = .ub)
    (s : StG (GMem pick)) (hk : ReqKeeps pick s₀ s) :
    UBOr (Inst.exec ρ (.atomicrmw rop t op ov al false ao) [] fp (tgt := tgt) : MG (GMem pick) Val)
      o s fun _ _ => False := by
  have hres : ∀ {β : Type} (f : PPtr × Nat → MG (GMem pick) β),
      (pq.resolveR t.storeSize (alignOr t al) >>= f) = f (pq, alignOr t al) := fun f => by
    rw [PPtr.resolveR_of_ub fun a q sl _ h => by subst h; exact Mem.noprov_ub_of_rmwCheckIn hf he, pure_bind]
  simp only [Inst.exec, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
  rw [← hk.addrs] at hA
  refine UBOr.ok_bind (hop _ o s hA) (UBOr.ok_bind rfl ?_)
  rw [hres]
  refine UBOr.ok_bind (hv _ o s hA) ?_
  split
  · exact UBOr.bind (chooseInt_keeps pick o s) fun _ s' h =>
      access_rmw_fails pick o hf he s' (hk.trans h)
  · exact UBOr.bind (chooseInt_keeps pick o s) fun _ s' h =>
      access_rmw_fails pick o hf he s' (hk.trans h)
  · exact access_rmw_fails pick o hf he s hk

/-- **A move of `tprogG` over the guessing heap whose thread is at a non-volatile `cmpxchg` through
a pointer whose records check fails is UB whatever its oracle** (`UBAlways`), whatever `pick`
returns, its update and the spurious failure a weak one draws: its operands are locals or
constants (`OpdAt`), the thread's block records refuse the access (`Mem.rmwCheckIn` through
`GThread.rd`, an error of kind `ub`), and no live activation of the thread tracks accesses (`Act.quiet`; one that
restricts reads to its own writes would make the read-modify-write of bytes it has not written
`unsupported`). -/
theorem tprogG_cmpxchg_ubAlways {cfg : SemCfg} {m : Module} {po : POrc}
    {k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : Thr (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {fr : FnFrame}
    {st : List CallFrame} {fn : Func} {b : Block} {t : Ty} {op oc on : Opd} {al : Nat}
    {weak : Bool} {so fo : AtomicOrd} {sc : SyncScope} {pq : PPtr} {vc vn : Val} {e : Outcome}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.cmpxchg t op oc on al weak false so fo sc))
    (hop : OpdAt (GMem pick) fr.env op (k.stateOf (tprogG cfg m) th).addrs (.ptr pq))
    (hc : OpdAt (GMem pick) fr.env oc (k.stateOf (tprogG cfg m) th).addrs vc)
    (hn : OpdAt (GMem pick) fr.env on (k.stateOf (tprogG cfg m) th).addrs vn)
    (hq : (k.stateOf (tprogG cfg m) th).acts.all (·.quiet) = true)
    (hf : Mem.rmwCheckIn (k.stateOf (tprogG cfg m) th).mem.mem.rd t pq (cmpxchgAlign t al) =
      .error e)
    (he : MemInst.kind e = .ub) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_ubAlways_of_fnStep pick hk hs fun _ o s he₀ =>
    have hk₀ := he₀.keeps
    fnStep_fails_of pick hfn hb hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (P := fun ur => ur = []) o s
      (checkInstEffect_cmpxchg_quiet pick hop o s hk₀.addrs (he₀.acts ▸ hq))
      fun ur s' (hur : ur = []) hk' => by
        subst hur
        exact exec_cmpxchg_fails pick hop hc hn cfg.fp o rfl hf he s' (hk₀.trans hk')

/-- **So is a move at a non-volatile `atomicrmw`**, whatever its update and the NaN payload a
floating-point one draws. -/
theorem tprogG_atomicrmw_ubAlways {cfg : SemCfg} {m : Module} {po : POrc}
    {k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : Thr (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret} {fr : FnFrame}
    {st : List CallFrame} {fn : Func} {b : Block} {rop : RmwOp} {t : Ty} {op ov : Opd} {al : Nat}
    {ao : Atomic} {pq : PPtr} {vv : Val} {e : Outcome}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.atomicrmw rop t op ov al false ao))
    (hop : OpdAt (GMem pick) fr.env op (k.stateOf (tprogG cfg m) th).addrs (.ptr pq))
    (hv : OpdAt (GMem pick) fr.env ov (k.stateOf (tprogG cfg m) th).addrs vv)
    (hq : (k.stateOf (tprogG cfg m) th).acts.all (·.quiet) = true)
    (hf : Mem.rmwCheckIn (k.stateOf (tprogG cfg m) th).mem.mem.rd t pq (alignOr t al) = .error e)
    (he : MemInst.kind e = .ub) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_ubAlways_of_fnStep pick hk hs fun _ o s he₀ =>
    have hk₀ := he₀.keeps
    fnStep_fails_of pick hfn hb hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (P := fun ur => ur = []) o s
      (checkInstEffect_atomicrmw_quiet pick hop o s hk₀.addrs (he₀.acts ▸ hq))
      fun ur s' (hur : ur = []) hk' => by
        subst hur
        exact exec_atomicrmw_fails pick hop hv cfg.fp o rfl hf he s' (hk₀.trans hk')

end Rmw

/-! ## A `byval` read -/

section Byval

/-- **A read of the records that fails with the access check's error is UB**, and otherwise
changes nothing. -/
theorem memRead_check {H : Type} [HeapView H] [HeapMem H] {α : Type} {f : Mem → Except Outcome α}
    (hf : ∀ mm e, f mm = .error e → MemInst.kind e = .ub) (o : Orc) (s : StG H) :
    UBOr (memRead f : MG H α) o s fun _ s' => s' = s := by
  refine UBOr.ok_bind (getMem_run o s) ?_
  cases h : f s.view with
  | error e => exact UBOr.of_error rfl (hf _ _ h)
  | ok a => exact UBOr.pure' rfl

variable (pick : Pick)

/-- **A liveness answer at most as alive as `rec`** (`Mem.Liveness.meet`): `rec` itself, or its
meet with another answer. -/
def Mem.Liveness.Below (rec lv : Mem.Liveness) : Prop := lv = rec ∨ ∃ l', lv = rec.meet l'

/-- **`Mem.checkLive` passes exactly when none of its checks refuses.** -/
theorem Mem.checkLive_ok_iff {k : Fixed} {l : Mem.Liveness} {p : Ptr} {n a : Nat}
    {acc : Mem.Access} :
    Mem.checkLive k l p n a acc = .ok () ↔
      l.live ≠ .freed ∧ ¬(acc = .write ∧ l.hidden = true) ∧ ¬(acc = .write ∧ l.live = .dead) ∧
      ¬(acc = .write ∧ k.readOnly = true) ∧ ¬ k.size < p.off.toNat + n ∧ k.alignsFor p a ∧
      l.hidden = false ∧ ¬(acc = .read ∧ l.reused = true) := by
  by_cases h0 : n = 0
  · subst h0
    have hz := @Mem.checkLive_zero_ok_iff k l p a acc
    rw [hz]
    obtain ⟨lv, lh, lr, ln⟩ := l
    cases acc <;> simp [Nat.not_lt, and_comm, and_left_comm, and_assoc]
  unfold Mem.checkLive
  simp only [h0, ↓reduceIte]
  -- The anchor first (`Ptr.maskAligns`): then the alignment clause is the block clause, or holds.
  by_cases hM : p.maskAligns a = true
  all_goals
    repeat' split
    all_goals simp_all [Mem.ub, Mem.reusedRead, Mem.hiddenRead, Fixed.alignsFor]
    all_goals first | assumption | omega

/-- **A check that passes at a meet passes at its first argument**: the meet is at most as alive. -/
theorem Mem.checkLive_of_meet {k : Fixed} {l l' : Mem.Liveness} {p : Ptr} {n a : Nat}
    {acc : Mem.Access} (h : Mem.checkLive k (l.meet l') p n a acc = .ok ()) :
    Mem.checkLive k l p n a acc = .ok () := by
  -- Through the checks one by one (`Mem.checkLive_ok_iff`): a case split of both liveness
  -- answers' fields over the whole check costs about 15 times as much.
  rw [Mem.checkLive_ok_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨lv, lh, lr, ln⟩ := l
  obtain ⟨lv', lh', lr', ln'⟩ := l'
  refine ⟨?_, ?_, ?_, h4, h5, h6, ?_, ?_⟩ <;> cases lv <;> cases lv' <;>
    simp_all [Mem.Liveness.meet]

/-- **The record check refuses with UB an answer below one it refuses with UB**
(`Mem.checkLive_ub_of_below`). -/
theorem Mem.checkRec_below_error {k? : Option Fixed} {rec lv : Mem.Liveness} {p : Ptr} {n a : Nat}
    {acc : Mem.Access} {e : Outcome} (h : Mem.checkRec k? rec p n a acc = .error e)
    (he : MemInst.kind e = .ub) (hb : rec.Below lv) :
    ∃ e', Mem.checkRec k? lv p n a acc = .error e' ∧ MemInst.kind e' = .ub := by
  obtain ⟨w, rfl⟩ := Outcome.kind_eq_ub.mp he
  have hb' : (rec.live = .freed → lv.live = .freed) ∧ (rec.live = .dead → lv.live ≠ .alive) ∧
      (rec.hidden = true → lv.hidden = true) ∧ (rec.noModRef = true → lv.noModRef = true) := by
    rcases hb with rfl | ⟨l', rfl⟩
    · exact ⟨id, fun h => by simp [h], id, id⟩
    · obtain ⟨rv, rh, -, rn⟩ := rec
      obtain ⟨v', h', -, n'⟩ := l'
      cases rv <;> cases v' <;> cases rh <;> cases h' <;> cases rn <;> simp [Mem.Liveness.meet]
  unfold Mem.checkRec at h ⊢
  by_cases h0 : p.blk = 0
  · simp only [h0, ↓reduceIte] at h ⊢; exact ⟨_, rfl, rfl⟩
  simp only [h0, ↓reduceIte] at h ⊢
  cases k? with
  | none => exact ⟨_, rfl, rfl⟩
  | some k =>
    cases hl : Mem.checkLive k rec p n a acc with
    | ok u => simp [hl, Except.map] at h
    | error e0 =>
      simp only [hl, Except.map] at h
      cases h
      obtain ⟨w', hw'⟩ := Mem.checkLive_ub_of_below hl hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2
      exact ⟨.ub w', by simp only [hw', Except.map], rfl⟩

/-- **`liveOf` over the guessing heap** (`gLiveOf`): the records' answer, met with the log's for a
block other than the null block, so at most as alive as the records say; the records, the address
table and whether the module spawns are kept. -/
theorem liveOf_ubOr (b : BlockId) (o : Orc) (s : StG (GMem pick)) :
    UBOr (LHeap.access (H := GMem pick) w (.liveOf b)) o s fun lv s' =>
      ReqKeeps pick s s' ∧ (s.mem.mem.rd.liveness b).Below lv := by
  refine UBOr.gOrdered_of pick rfl (UBOr.gRoots_of_nil pick (fun _ _ => rfl) ?_)
  show UBOr (gLiveOf pick b) o s _
  unfold gLiveOf
  refine UBOr.bind (Q := fun l s' => l = s.mem.mem.rd.liveness b ∧ ReqKeeps pick s s')
    (UBOr.of_ok rfl ⟨rfl, rfl, rfl, rfl⟩) fun l s₁ ⟨hl, hk⟩ => ?_
  subst hl
  split
  · exact UBOr.pure' ⟨hk, .inl rfl⟩
  · exact UBOr.ok_bind (issueG_run pick o s₁ _)
      (UBOr.pure' ⟨hk.trans ⟨rfl, rfl, rfl⟩, .inr ⟨_, rfl⟩⟩)

/-- **The record check of a store over the guessing heap** (`checkR`): its fixed fields are the
records' (`gAccess` → `kAccess`, `gOwn`), its liveness the records' met with the log's
(`gLiveOf`), so it fails only with the check's UB (`Mem.checkRec_error_ub`; a load from a hidden
block is `unsupported`, `Mem.hiddenRead`; so is an access of no byte to a hidden block,
`Mem.zeroSizeAccess`) and otherwise keeps the records. -/
theorem checkR_ubOr (p : Ptr) (n a : Nat) (acc : Mem.Access) (o : Orc) (s : StG (GMem pick))
    (hw : acc = .write) (hn : n ≠ 0) :
    UBOr (checkR p n a acc : MG (GMem pick) _) o s fun _ s' => ReqKeeps pick s s' := by
  unfold checkR
  refine UBOr.ok_bind (rfl : (LHeap.access (H := GMem pick) w (.fixedOf p.blk)).run o s =
    .ret [] (.ok (s.mem.mem.rd.fixed p.blk), s)) ?_
  refine UBOr.bind (liveOf_ubOr pick p.blk o s) fun lv s' ⟨hk, _⟩ => ?_
  cases h : Mem.checkRec (s.mem.mem.rd.fixed p.blk) lv p n a acc with
  | error e =>
    obtain ⟨w, rfl⟩ := Mem.checkRec_error_ub h (.inl hw) hn
    exact UBOr.of_error rfl rfl
  | ok k => exact UBOr.pure' hk

/-- **The `dereferenceable` check over the guessing heap** (`checkDerefBytes`) of a pointer the
records refuse with UB: the record check at the records' liveness met with the log's refuses it
with UB too (`Mem.checkRec_below_error`), its UB renamed (still UB). A pointer the records accept
may meet a hide in the log, where the check is `unsupported` (`Mem.hiddenRead`). -/
theorem checkDerefBytes_ubOr (what attr : String) (p : Ptr) (n : Nat) (o : Orc)
    (s : StG (GMem pick)) {e : Outcome}
    (hr : Mem.checkRec (s.mem.mem.rd.fixed p.blk) (s.mem.mem.rd.liveness p.blk) p n 1 .read =
      .error e) (he : MemInst.kind e = .ub) :
    UBOr (checkDerefBytes what attr p n : MG (GMem pick) Unit) o s
      fun _ s' => ReqKeeps pick s s' := by
  unfold checkDerefBytes
  refine UBOr.ok_bind (rfl : (LHeap.access (H := GMem pick) w (.fixedOf p.blk)).run o s =
    .ret [] (.ok (s.mem.mem.rd.fixed p.blk), s)) ?_
  refine UBOr.bind (liveOf_ubOr pick p.blk o s) fun lv s' ⟨hk, hb⟩ => ?_
  obtain ⟨e', he', hk'⟩ := Mem.checkRec_below_error hr he hb
  obtain ⟨w, rfl⟩ := Outcome.kind_eq_ub.mp hk'
  rw [he']
  exact UBOr.of_error rfl rfl

/-- **The record check of a `byval` source the records refuse** (`checkR`: the fixed fields and the
records' liveness met with the log's): UB. -/
theorem byvalSrc_checkR_fails {p : Ptr} {n al : Nat} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (hf : s.view.byvalBytesIn s.mem.mem.rd (.val p) n al = .error e) (he : MemInst.kind e = .ub) :
    UBOr (checkR p n al .read : MG (GMem pick) _) o s fun _ _ => False := by
  have hn : n ≠ 0 := fun hz => by simp [Mem.byvalBytesIn, hz, pure, Except.pure] at hf
  have hck : Mem.checkIn s.mem.mem.rd p n al .read = .error e := by
    cases hk : Mem.checkIn s.mem.mem.rd p n al .read with
    | error e' => simpa [Mem.byvalBytesIn, hn, hk, Mem.deref, bind, Except.bind] using hf
    | ok k => simp [Mem.byvalBytesIn, hn, hk, Mem.deref, bind, Except.bind, pure, Except.pure] at hf
  have hrec : Mem.checkRec (s.mem.mem.rd.fixed p.blk) (s.mem.mem.rd.liveness p.blk) p n al .read =
      .error e := by
    (rw [← Mem.checkIn_map_eq, hck]) <;> rfl
  unfold checkR
  refine UBOr.ok_bind (rfl : (LHeap.access (H := GMem pick) w (.fixedOf p.blk)).run o s =
    .ret [] (.ok (s.mem.mem.rd.fixed p.blk), s)) ?_
  refine UBOr.bind (liveOf_ubOr pick p.blk o s) fun lv s' ⟨_, hb⟩ => ?_
  obtain ⟨e', he', hk'⟩ := Mem.checkRec_below_error hrec he hb
  have hr : (liftExcept (Mem.checkRec (s.mem.mem.rd.fixed p.blk) lv p n al .read) :
      MG (GMem pick) (Fixed × Mem.Liveness)).run o s' = .ret [] (.error e', s') := by
    (rw [he']) <;> rfl
  exact UBOr.of_error hr hk'

/-- **A `byval` source under a later `readnone`** (`abiCheck`): checked on its records alone
(`checkR`), so a source whose read the records refuse is UB. -/
theorem readnoneSrc_fails {p : Ptr} {n al : Nat} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (hf : s.view.byvalBytesIn s.mem.mem.rd (.val p) n al = .error e) (he : MemInst.kind e = .ub) :
    UBOr ((if n = 0 then pure (Byte.poisons n) else
      (fun _ => Byte.poisons n) <$> checkR p n al .read) : MG (GMem pick) (List Byte)) o s
      fun _ _ => False := by
  have hn : n ≠ 0 := fun hz => by simp [Mem.byvalBytesIn, hz, pure, Except.pure] at hf
  simp only [hn, ↓reduceIte]
  exact UBOr.map (byvalSrc_checkR_fails pick o s hf he)

/-- **A `byval` copy's read the activations forbid, of a source the records refuse**
(`byvalForbidden`): its record check comes first, so it is UB; when the activations allow the read,
nothing happens: the answer is `false`. -/
theorem byvalForbidden_ubOr {p : Ptr} {n al : Nat} {e : Outcome} (o : Orc)
    (s : StG (GMem pick))
    (hf : s.view.byvalBytesIn s.mem.mem.rd (.val p) n al = .error e) (he : MemInst.kind e = .ub) :
    UBOr (byvalForbidden p n al : MG (GMem pick) Bool) o s fun b s' => b = false ∧ s' = s := by
  unfold byvalForbidden
  refine UBOr.ok_bind (rfl : (get : MG (GMem pick) (StG (GMem pick))).run o s =
    .ret [] (.ok s, s)) ?_
  split <;> split <;> first
    | exact UBOr.bind (Q := fun _ _ => False) (UBOr.map (byvalSrc_checkR_fails pick o s hf he))
        fun _ _ h => h.elim
    | exact UBOr.pure' ⟨rfl, rfl⟩
    | simp_all

/-- **A `byval` argument whose source the records refuse is UB**, at every oracle, from every
state that keeps the records (`abiCheck`, the check pass of the argument): the `sret` checks read
the records, the effect check of the read keeps them or is UB (`checkEffect_keeps`), and the
guessing heap's read throws the memory's error (`gAccess_byval_run_error`); with a later source
`readnone` the source is checked on the records alone. The copy must have an alignment (else the
call refuses it, `argsRefusal?`, and the source is judged at alignment 1). Each `sret` check must
decide (`hsret`): a type of a byte or more, where the check of no byte can be `unsupported`
(`Mem.zeroSizeAccess`). -/
theorem abiCheck_byval_fails {what : String} {as : List ParamAttrs} {need : Nat} {p : Ptr} {ty : Ty}
    {e : Outcome} (hby : as.findSome? (·.byval) = some ty)
    (hal : as.foldl (fun n a => max n (a.align.getD 0)) 0 ≠ 0) (o : Orc) {s₀ : StG (GMem pick)}
    (hf : s₀.view.byvalBytesIn s₀.mem.mem.rd (.val p) ty.allocSize
      (as.foldl (fun n a => max n (a.align.getD 0)) 0) = .error e) (he : MemInst.kind e = .ub)
    (s : StG (GMem pick)) (hk : ReqKeeps pick s₀ s)
    (hsret : as.all (fun a => a.sret.all fun t => t.allocSize != 0) = true) :
    UBOr (abiCheck what as need p : MG (GMem pick) ArgPre) o s fun _ _ => False := by
  have hf' : ∀ s' : StG (GMem pick), ReqKeeps pick s₀ s' → ∀ ur,
      ((s'.view.maskUnread (.val p) ur).byvalBytesIn s'.mem.mem.rd (.val p) ty.allocSize
        (as.foldl (fun n a => max n (a.align.getD 0)) 0)) = .error e := fun s' hk' ur => by
    rw [hk'.rd]; exact Mem.byvalBytesIn_error_of_rd hf
  have hmax : max 1 (as.foldl (fun n a => max n (a.align.getD 0)) 0) =
      as.foldl (fun n a => max n (a.align.getD 0)) 0 :=
    Nat.max_eq_right (Nat.one_le_iff_ne_zero.mpr hal)
  unfold abiCheck
  dsimp only
  rw [hmax]
  cases as with
  | nil => cases hby
  | cons a tl =>
    refine UBOr.bind (UBOr.forIn_mem (ReqKeeps pick s₀) _ ?_ _ s hk) fun _ s' hk₁ => ?_
    · intro c hc _ s₁ h₁
      split
      · rename_i t ht
        have hn : t.allocSize ≠ 0 := by
          have := List.all_eq_true.mp hsret c hc
          simpa [ht] using this
        exact UBOr.bind (UBOr.map (checkR_ubOr pick _ _ _ _ o _ rfl hn))
          fun _ _ h =>
          UBOr.pure' (h₁.trans h)
      · exact UBOr.pure' h₁
    rw [hby]
    dsimp only
    split
    · refine UBOr.bind (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
      have h0 := hf' _ hk₁ []
      rw [Mem.maskUnread_nil] at h0
      exact readnoneSrc_fails pick o _ h0 he
    · split
      · rename_i hn0
        have h0 := hf' _ hk₁ []
        rw [Mem.maskUnread_nil] at h0
        -- A read the activations forbid: the record check first, UB (`byvalForbidden`).
        refine UBOr.bind (byvalForbidden_ubOr pick o _ h0 he) fun _ s₂ ⟨hb₂, hs₂⟩ => ?_
        subst hb₂ hs₂
        simp only [Bool.false_eq_true, ↓reduceIte]
        try simp only [hn0, ne_eq, not_false_eq_true, ↓reduceIte]
        refine UBOr.bind (checkRead_keeps pick _ _ o _) fun r s'' hk' => ?_
        obtain ⟨ur, pz⟩ := r
        dsimp only
        refine UBOr.bind (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
        obtain ⟨s'', hr⟩ := gAccess_byval_run_error pick o s'' (hf' s'' (hk₁.trans hk') ur)
        exact UBOr.of_error (gOrdered_run_error pick _ (gRoots_run_error pick _ hr)) he
      · simp only [pure_bind]
        refine UBOr.bind (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
        obtain ⟨s'', hr⟩ := gAccess_byval_run_error pick o _ (hf' _ hk₁ [])
        exact UBOr.of_error (gOrdered_run_error pick _ (gRoots_run_error pick _ hr)) he

/-- **The ABI step of a `byval` argument whose source the records refuse is UB**, at every
oracle, from every state that keeps the records (`checkAbi`, after the argument's value and
`dereferenceable` checks): the `byval` copy's check pass reads the source
(`abiCheck_byval_fails`). Every `sret` attribute in `as` names a type of nonzero allocation size
(`hsret`): an `sret` check of no byte can answer `Mem.zeroSizeAccess`, `unsupported`. -/
theorem checkAbi_byval_fails {what : String} {as : List ParamAttrs} {p : Ptr} {ty : Ty}
    {e : Outcome} (hby : as.findSome? (·.byval) = some ty)
    (hal : as.foldl (fun n a => max n (a.align.getD 0)) 0 ≠ 0) (o : Orc) {s₀ : StG (GMem pick)}
    (hf : s₀.view.byvalBytesIn s₀.mem.mem.rd (.val p) ty.allocSize
      (as.foldl (fun n a => max n (a.align.getD 0)) 0) = .error e) (he : MemInst.kind e = .ub)
    (s : StG (GMem pick)) (hk : ReqKeeps pick s₀ s)
    (hsret : as.all (fun a => a.sret.all fun t => t.allocSize != 0) = true := by decide) :
    UBOr (checkAbi what as (.ptr (.val p)) : MG (GMem pick) ArgPre) o s fun _ _ => False := by
  obtain ⟨a, ha, hat⟩ := List.exists_of_findSome?_eq_some hby
  have hbv : as.any (·.byval.isSome) = true := List.any_eq_true.mpr ⟨a, ha, by simp [hat]⟩
  have hab : as.any (·.abiAction) = true :=
    List.any_eq_true.mpr ⟨a, ha, by simp [ParamAttrs.abiAction, hat]⟩
  unfold checkAbi
  simp only [hab, ParamAttrs.derefChecked_of_byval hbv, ↓reduceIte]
  exact abiCheck_byval_fails pick hby hal o hf he s hk hsret

end Byval

end LLVM2Lean.IR
