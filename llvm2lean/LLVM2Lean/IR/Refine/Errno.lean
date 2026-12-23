import LLVM2Lean.IR.Refine.Inst
import LLVM2Lean.IR.Sem.Libc.Base

/-!
# States equal up to the `errno` object (docs: refinement, "The relation for LLVM")

A C library built-in that fails stores an error number into the running thread's `errno` object
(`Libc.errnoSet`, `Libc.errnoStore`). A target that drops such a call (malloc elision drops a
`malloc` whose failing answer the source takes) ends in a state that differs from the source's in
that object's bytes alone, so it refines the source under a relation that ignores them, not under
`IntEqv`:

* `StG.forgetErrno`: the state with the running thread's object's bytes forgotten
  (`Libc.errnoHere?`), and the `noalias` marks of the live activations' parameters on its block
  (`Act.forgetNa`), which the store also changes (`Libc.errnoStore`). In a thread without an object,
  a GPU launch's, it changes nothing (`StG.forgetErrno_of_none`).
* `ErrEqv`: `IntEqv` after the forgetting. It is an equivalence, `IntEqv` implies it
  (`ErrEqv.of_intEqv`), and in a thread without an object it is `IntEqv` (`errEqv_eq_intEqv`).
* `ErrBlind x`, the non-interference of a step: from two states equal up to the object's bytes,
  `x` runs alike and ends in two states equal up to them. It is closed under the monad's structure
  (`ErrBlind.bind`, the loops), holds of a `get` whose continuation reads no byte of the object and
  of a `modify` that commutes with forgetting them, and of a memory operation that reads and writes
  no byte (`ErrBlind.memRead`, `ErrBlind.memWrite`). The steps of a call's entry and exit have it
  (`errBlind_enterActive`, `errBlind_pushAct`, `errBlind_pushFrameB`, `errBlind_popFrame`).
* `refines_refl_errno`: a relocatable step blind to the object refines itself under `ErrEqv`, the
  reflexivity the common steps of the two sides need (`refines_bind`).
* `forgetErrno_initGlobal`: the store into the object (`run_errnoStore`, a write of its block,
  `Mem.initGlobal`) keeps the state up to its bytes.
-/

namespace LLVM2Lean.IR

open FVM FVM.SemM

/-- **The bytes `keep` rejects forgotten**, every other byte and every record kept: a forgotten
byte reads as absent (`byteAt`). -/
def Mem.forget (m : Mem) (keep : BlockId × Nat → Bool) : Mem :=
  { m with contents := m.contents.filter fun k _ => keep k }

variable [Who]

/-- The bytes outside the running thread's `errno` object (`Libc.errnoHere?`): every byte in a
thread without one. -/
def StG.errnoKeep (s : St) (k : BlockId × Nat) : Bool :=
  (Libc.errnoHere? s).all fun p => k.1 != p.blk

/-- **The `noalias` marks of activation `a`'s parameters on the `errno` object's block forgotten**
(`o`, `Libc.errnoHere?`; `ParamShadow.na`): what the library's store into the object adds to them
(`Libc.errnoStore`, `Act.accessAll`). Nothing without an object. -/
def Act.forgetNa (o : Option Ptr) (a : Act) : Act :=
  { a with params := a.params.map fun pr =>
      if o.any (·.blk == pr.blk) then { pr with na := [] } else pr }

/-- **The running thread's `errno` object's bytes forgotten** (`Libc.errnoHere?`), with the
`noalias` marks on its block (`Act.forgetNa`). In a thread without an object (a GPU launch's,
`Who.place`) nothing is forgotten (`forgetErrno_of_none`). -/
def StG.forgetErrno (s : St) : St :=
  (s.setMem (s.mem.forget s.errnoKeep)).setActs (s.acts.map (Act.forgetNa (Libc.errnoHere? s)))

/-- **States equal up to the running thread's `errno` object's bytes and the internal counter**:
`IntEqv` once those bytes are forgotten (`StG.forgetErrno`). The relation of a refinement whose
source may store into the object where the target does not (`ErrBlind`, `refines_refl_errno`). -/
def ErrEqv (s s' : St) : Prop := IntEqv s.forgetErrno s'.forgetErrno

namespace StG

theorem forgetErrno_atInt (s : St) (t : Nat) : (atInt s t).forgetErrno = atInt s.forgetErrno t :=
  rfl

theorem forgetErrno_bump (s : St) (k : ChoiceKind) :
    (HasTicks.bump s k).forgetErrno = HasTicks.bump s.forgetErrno k := rfl

theorem tick_forgetErrno (s : St) (k : ChoiceKind) :
    HasTicks.tick s.forgetErrno k = HasTicks.tick s k := rfl

/-- Two states equal up to the object's bytes have memories equal up to their contents. -/
theorem mem_eq_of_forgetErrno {s₁ s₂ : St} (h : s₁.forgetErrno = s₂.forgetErrno) :
    s₁.mem = { s₂.mem with contents := s₁.mem.contents } :=
  calc s₁.mem = { s₁.forgetErrno.mem with contents := s₁.mem.contents } := rfl
    _ = { s₂.forgetErrno.mem with contents := s₁.mem.contents } := by rw [h]

/-- Forgetting the object's bytes after a change of the memory forgets them in the new memory. -/
theorem forgetErrno_setMem (s : St) (m : Mem) :
    (s.setMem m).forgetErrno = s.forgetErrno.setMem (m.forget s.errnoKeep) := rfl

/-- **In a thread without an `errno` object nothing is forgotten.** -/
theorem forgetErrno_of_none {s : St} (h : Libc.errnoHere? s = none) : s.forgetErrno = s := by
  have hc : (s.mem.contents.filter fun k _ => s.errnoKeep k) = s.mem.contents :=
    Std.ExtTreeMap.filter_eq_self_iff.mpr fun _ _ => by simp [StG.errnoKeep, h]
  have ha : s.acts.map (Act.forgetNa (Libc.errnoHere? s)) = s.acts := by
    rw [h]
    exact (List.map_congr_left fun a _ => by cases a; simp [Act.forgetNa]).trans (List.map_id _)
  show (s.setMem { s.mem with contents := _ }).setActs _ = s
  rw [hc, ha]; rfl

/-- Activations whose `noalias` marks on the object's block alone changed leave the state as it is,
up to the object. -/
theorem forgetErrno_setActs {s : St} {acts : List Act}
    (h : acts.map (Act.forgetNa (Libc.errnoHere? s)) =
      s.acts.map (Act.forgetNa (Libc.errnoHere? s))) :
    (s.setActs acts).forgetErrno = s.forgetErrno := by
  show (s.setMem (s.mem.forget s.errnoKeep)).setActs (acts.map (Act.forgetNa (Libc.errnoHere? s))) =
    (s.setMem (s.mem.forget s.errnoKeep)).setActs (s.acts.map (Act.forgetNa (Libc.errnoHere? s)))
  rw [h]

end StG

/-! ## The relation -/

theorem ErrEqv.refl (s : St) : ErrEqv s s := IntEqv.refl _

theorem ErrEqv.symm {s s' : St} (h : ErrEqv s s') : ErrEqv s' s := IntEqv.symm h

theorem ErrEqv.trans {s s' s'' : St} (h : ErrEqv s s') (h' : ErrEqv s' s'') : ErrEqv s s'' :=
  IntEqv.trans h h'

/-- States equal up to the internal counter are equal up to the object's bytes too. -/
theorem ErrEqv.of_intEqv {s s' : St} (h : IntEqv s s') : ErrEqv s s' := by
  unfold ErrEqv IntEqv
  rw [← StG.forgetErrno_atInt, ← StG.forgetErrno_atInt, show atInt s 0 = atInt s' 0 from h]

/-- An internal choice of the source keeps the relation. -/
@[simp] theorem errEqv_bump_int_left {s s' : St} :
    ErrEqv (HasTicks.bump s .int) s' ↔ ErrEqv s s' := by
  unfold ErrEqv; rw [StG.forgetErrno_bump]; exact intEqv_bump_int_left

/-- **In a thread without an `errno` object** (a GPU launch's, `Libc.errnoHere?`), `ErrEqv` is
`IntEqv`. -/
theorem errEqv_eq_intEqv (hw : ‹Who›.place.isNone = false) :
    (ErrEqv : St → St → Prop) = IntEqv := by
  have hn : ∀ s : St, Libc.errnoHere? s = none := fun s => by simp [Libc.errnoHere?, hw]
  funext s s'
  unfold ErrEqv
  rw [StG.forgetErrno_of_none (hn s), StG.forgetErrno_of_none (hn s')]

/-! ## Computations blind to the object's bytes -/

/-- **`x` is blind to the running thread's `errno` object's bytes**: from two states equal up to
them, at the same oracles, its runs match (the same events and result or outcome, or the same
diverging stream) and end in two states equal up to them. -/
def ErrBlind {α : Type} (x : M α) : Prop :=
  ∀ o s₁ s₂, StG.forgetErrno s₁ = StG.forgetErrno s₂ →
    Match Eq (fun a b : St => a.forgetErrno = b.forgetErrno) (x.run o s₁) (x.run o s₂)

namespace ErrBlind

variable {α β : Type}

theorem pure (a : α) : ErrBlind (Pure.pure a : M α) := fun _ _ _ h => ⟨rfl, rfl, h⟩

theorem throw (e : Outcome) : ErrBlind (MonadExcept.throw e : M α) :=
  fun _ _ _ h => ⟨rfl, rfl, h⟩

theorem bind {x : M α} {f : α → M β} (hx : ErrBlind x) (hf : ∀ a, ErrBlind (f a)) :
    ErrBlind (x >>= f) := by
  intro o s₁ s₂ h
  have hm := hx o s₁ s₂ h
  rcases h₁ : x.run o s₁ with ⟨l, ⟨e | a, t₁⟩⟩ | d <;>
    rcases h₂ : x.run o s₂ with ⟨l', ⟨e' | b, t₂⟩⟩ | d' <;>
    rw [h₁, h₂] at hm <;> simp only [Match] at hm
  · obtain ⟨rfl, rfl, ht⟩ := hm
    rw [run_bind_error h₁, run_bind_error h₂]; exact ⟨rfl, rfl, ht⟩
  · obtain ⟨rfl, rfl, ht⟩ := hm
    rw [run_bind_ok h₁, run_bind_ok h₂]; exact (hf a o t₁ t₂ ht).prepend l
  · subst hm; rw [run_bind_div h₁, run_bind_div h₂]; exact rfl

/-- `ErrBlind` is a closed property: the walker's structural rules hold of it. -/
instance closed : Closed (ε := Outcome) (σ := St) (E := Event) (fun _ x => ErrBlind x) where
  pure a := ErrBlind.pure a
  bind hx hf := ErrBlind.bind hx hf

theorem map (f : α → β) {x : M α} (hx : ErrBlind x) : ErrBlind (f <$> x) :=
  Closed.map (Φ := fun _ x => ErrBlind x) f hx

theorem forIn {γ : Type} {f : α → γ → M (ForInStep γ)} (hf : ∀ a b, ErrBlind (f a b))
    (l : List α) (b : γ) : ErrBlind (ForIn.forIn l b f) :=
  Closed.forIn (Φ := fun _ x => ErrBlind x) hf l b

/-- **Reading the state, then going on with a computation that does not read the object's
bytes.** -/
theorem get_bind {k : St → M α} (hk : ∀ s, k s.forgetErrno = k s) (h : ∀ s, ErrBlind (k s)) :
    ErrBlind (get >>= k) := by
  intro o s₁ s₂ hs
  rw [run_bind_ok (IR.run_get o s₁), run_bind_ok (IR.run_get o s₂), T.prepend_nil,
    T.prepend_nil, show k s₁ = k s₂ by rw [← hk s₁, hs, hk s₂]]
  exact h s₂ o s₁ s₂ hs

/-- **A change of the state that commutes with forgetting the object's bytes.** -/
theorem modify {f : St → St} (hf : ∀ s, f s.forgetErrno = (f s).forgetErrno) :
    ErrBlind (modify f : M PUnit) := by
  intro o s₁ s₂ hs
  rw [IR.run_modify, IR.run_modify]
  refine ⟨rfl, rfl, ?_⟩
  show (f s₁).forgetErrno = (f s₂).forgetErrno
  rw [← hf, ← hf, hs]

/-- **A memory operation that reads no byte.** -/
theorem memRead {f : Mem → Except Outcome α}
    (hf : ∀ m (c : Mem.Contents), f { m with contents := c } = f m) :
    ErrBlind (IR.memRead f) := by
  intro o s₁ s₂ hs
  rw [run_memRead, run_memRead, StG.mem_eq_of_forgetErrno hs, hf]
  cases f s₂.mem <;> exact ⟨rfl, rfl, hs⟩

/-- **A memory update that reads and writes no byte**: it commutes with replacing the contents. -/
theorem memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ m (c : Mem.Contents), f { m with contents := c } =
      (f m).map fun m' => { m' with contents := c }) : ErrBlind (IR.memWrite f) := by
  intro o s₁ s₂ hs
  rw [run_memWrite, run_memWrite, StG.mem_eq_of_forgetErrno hs, hf]
  have hself := hf s₂.mem s₂.mem.contents
  cases h₂ : f s₂.mem with
  | error e => exact ⟨rfl, rfl, hs⟩
  | ok m =>
    rw [h₂] at hself
    change Except.ok m = Except.ok { m with contents := s₂.mem.contents } at hself
    have hc : m.contents = s₂.mem.contents := by
      have := congrArg Mem.contents (Except.ok.inj hself)
      exact this
    have hf' : (s₁.mem.contents.filter fun k _ => s₁.errnoKeep k) =
        s₂.mem.contents.filter fun k _ => s₂.errnoKeep k :=
      congrArg (fun s : St => s.mem.contents) hs
    refine ⟨rfl, rfl, ?_⟩
    show (s₁.setMem { m with contents := s₁.mem.contents }).forgetErrno =
      (s₂.setMem m).forgetErrno
    rw [StG.forgetErrno_setMem, StG.forgetErrno_setMem, hs]
    show s₂.forgetErrno.setMem
        { m with contents := s₁.mem.contents.filter fun k _ => s₁.errnoKeep k } =
      s₂.forgetErrno.setMem { m with contents := m.contents.filter fun k _ => s₂.errnoKeep k }
    rw [hf', hc]

end ErrBlind

/-! ## The steps of a call's entry and exit -/

omit [Who] in
/-- Ending blocks changes their records alone. -/
theorem Mem.endAll_contents (m : Mem) (c : Mem.Contents) (bs : List BlockId) :
    Mem.endAll { m with contents := c } bs = { m.endAll bs with contents := c } := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => exact ih (m.setLive b .dead)

omit [Who] in
/-- A frame's pop reads and writes no byte. -/
theorem Mem.popFrame_contents (m : Mem) (c : Mem.Contents) :
    Mem.popFrame { m with contents := c } =
      (Mem.popFrame m).map fun m' => { m' with contents := c } := by
  rcases m with ⟨bl, ct, fs, u, pk, mk, cp, q, j⟩
  cases fs with
  | nil => rfl
  | cons fr frs =>
    show Except.ok { Mem.endAll
      { (⟨bl, ct, fr :: frs, u, pk, mk, cp, q, j⟩ : Mem) with contents := c } fr.blks with
        frames := frs, used := fr.usedAt } = _
    rw [Mem.endAll_contents]
    rfl

omit [Who] in
/-- A frame's push and its charge read and write no byte. -/
theorem Mem.pushFrameB_contents (cfg : SemCfg) (f : Nat) (m : Mem) (c : Mem.Contents) :
    Mem.pushFrameB cfg { m with contents := c } f =
      (Mem.pushFrameB cfg m f).map fun m' => { m' with contents := c } := by
  unfold Mem.pushFrameB Mem.charge Mem.pushFrame
  by_cases h : (cfg.budget.all fun b => m.used + cfg.cost.push f ≤ b) = true
  all_goals simp only [h, ↓reduceIte]; rfl

theorem errBlind_func? (m : Module) (g : FnId) : ErrBlind (m.func? g : M Func) := by
  unfold Module.func?; split
  · exact ErrBlind.pure _
  · exact ErrBlind.throw _

/-- A call's entry on the call graph reads the active functions alone. -/
theorem errBlind_enterActive (m : Module) (f : FnId) : ErrBlind (enterActive m f : M Unit) := by
  unfold enterActive
  refine ErrBlind.get_bind (fun _ => rfl) fun s =>
    ErrBlind.bind (ErrBlind.forIn (fun g _ => ?_) _ _) fun _ => ErrBlind.modify fun _ => rfl
  refine ErrBlind.bind (errBlind_func? m g) fun fn => ?_
  split
  · exact ErrBlind.bind (ErrBlind.throw _) fun _ => ErrBlind.pure _
  · exact ErrBlind.pure _

/-- An activation's limits read the block count alone. -/
theorem errBlind_pushAct (a : FnAttrs) : ErrBlind (pushAct a : M Unit) := by
  have hm : ErrBlind (LHeap.access (H := Mem) ‹Who› (.actMark a.nofree)) := by
    rw [access_mem, memAccess_actMark]; exact ErrBlind.memRead fun _ _ => rfl
  unfold pushAct
  split
  · exact ErrBlind.bind (ErrBlind.throw _) fun _ =>
      ErrBlind.bind hm fun _ => ErrBlind.modify fun _ => rfl
  · exact ErrBlind.bind hm fun _ => ErrBlind.modify fun _ => rfl

theorem errBlind_pushFrameB (cfg : SemCfg) (f : Nat) :
    ErrBlind (memWrite fun m => Mem.pushFrameB cfg m f : M Unit) :=
  ErrBlind.memWrite fun m c => Mem.pushFrameB_contents cfg f m c

theorem errBlind_popFrame : ErrBlind (popFrame : M Unit) := by
  rw [popFrame_mem]
  exact ErrBlind.bind (ErrBlind.memWrite Mem.popFrame_contents) fun _ =>
    ErrBlind.modify fun s => by
      have h : (s.acts.map (Act.forgetNa (Libc.errnoHere? s))).tail =
          s.acts.tail.map (Act.forgetNa (Libc.errnoHere? s)) := by cases s.acts <;> rfl
      show (s.forgetErrno.setActive s.forgetErrno.active.tail).setActs
          (s.acts.map (Act.forgetNa (Libc.errnoHere? s))).tail = _
      rw [h]; rfl

/-! ## Reflexivity -/

/-- **A relocatable computation blind to the `errno` object refines itself under `ErrEqv`**: the
source runs at the target's internal counter (`refines_refl`), then from a state equal to the
target's up to the object's bytes (`ErrBlind`). -/
theorem refines_refl_errno {α : Type} {U : Outcome → Prop} {x : M α} (hx : Reloc x)
    (hb : ErrBlind x) : RefinedBy U Eq ErrEqv x x := by
  intro env ss st hst i
  have hm : (atInt ss (HasTicks.tick st .int)).forgetErrno = st.forgetErrno := by
    rw [StG.forgetErrno_atInt, ← atInt_atInt _ 0,
      show atInt ss.forgetErrno 0 = atInt st.forgetErrno 0 from hst, atInt_atInt,
      ← StG.tick_forgetErrno st .int, atInt_self]
  obtain ⟨i', hi'⟩ := refines_refl (U := U) (fun _ => rfl) hx env ss
    (atInt ss (HasTicks.tick st .int)) (by unfold IntEqv; rw [atInt_atInt]) i
  refine ⟨i', Admits.comp (Rs₁ := IntEqv)
    (Rs₂ := fun a b : St => a.forgetErrno = b.forgetErrno)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) (fun a b c h₁ h₂ => ?_) hi'
    (.inr (hb ⟨i, env⟩ _ st hm))⟩
  unfold ErrEqv IntEqv
  rw [← StG.forgetErrno_atInt, ← StG.forgetErrno_atInt, show atInt a 0 = atInt b 0 from h₁,
    StG.forgetErrno_atInt, StG.forgetErrno_atInt, h₂]

/-! ## The store into the object -/

/-- The state after the live `noalias` shadows judged the library's store into the object at `p`
(`Libc.errnoStore`): `s` where none sees it (`Libc.errnoUnaliased`), else `s` with the shadows
`Act.accessAll` updates, or the violated rule. -/
def errnoAliasSt (s : St) (p : Ptr) : Except String St :=
  if Libc.errnoUnaliased s p.blk then .ok s else
    match Act.accessAll p.blk [[]] p.off.toNat 4 true true s.acts with
    | .error why => .error why
    | .ok (acts, _) => .ok (s.setActs acts)

/-- `Libc.errnoStore` with a given error number, run at `Mem`: where the running thread has an
object, the live `noalias` shadows' judgement (`errnoAliasSt`: UB, or their update), then the write
of the number over the object's block (`Mem.initGlobal`). -/
theorem run_errnoStore (c : Nat) (o : Orc) (s : St) :
    (Libc.errnoStore (some c) : M Unit).run o s = match Libc.errnoHere? s with
      | some p =>
        match errnoAliasSt s p with
        | .error why => .ret [] (.error (.ub why), s)
        | .ok s' =>
          (match s'.mem.initGlobal p.blk (.int 32) (.int 32 (.val (BitVec.ofNat 32 c))) with
            | .ok m => .ret [] (.ok (), s'.setMem m)
            | .error e => .ret [] (.error e, s'))
      | none => .ret [] (.ok (), s) := by
  unfold Libc.errnoStore
  rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  cases h : Libc.errnoHere? s with
  | none => rfl
  | some p =>
    simp only [pure_bind, checkForeign_mem, access_mem, memAccess_initGlobal, errnoAliasSt]
    cases hu : Libc.errnoUnaliased s p.blk
    · cases ha : Act.accessAll p.blk [[]] p.off.toNat 4 true true s.acts with
      | error why =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, ub]
        rw [run_bind_error (run_throw _ _ _)]
      | ok r =>
        obtain ⟨acts, z⟩ := r
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [run_bind_ok (IR.run_modify _ o s), T.prepend_nil, run_memWrite]
        split <;> next heq => rw [heq]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [run_memWrite]
      split <;> next heq => rw [heq]

omit [Who] in
/-- A parameter's shadow after an access through a pointer based on no parameter, with its
`noalias` marks on block `b` forgotten, is as before: only those marks change. -/
theorem ParamShadow.access_unbased_forget {pr pr' : ParamShadow} {b x n : Nat} {z : List Nat}
    (h : pr.access false true b x n true true = .ok (pr', z)) :
    (if b == pr'.blk then { pr' with na := [] } else pr') =
      (if b == pr.blk then { pr with na := [] } else pr) := by
  unfold ParamShadow.access at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, ParamShadow.deadMark,
    Bool.and_false] at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    split at h
    · cases h; simp only [hc.2, ↓reduceIte]
    · cases h
  · cases h; rfl

omit [Who] in
/-- `ParamShadow.access_unbased_forget` over a list of shadows. -/
theorem ParamShadow.accessAll_unbased_forget (aid : Nat) {b x n : Nat} :
    ∀ {prs prs' : List ParamShadow} {z : List Nat},
      ParamShadow.accessAll aid b [[]] x n true true prs = .ok (prs', z) →
        prs'.map (fun pr => if b == pr.blk then { pr with na := [] } else pr) =
          prs.map (fun pr => if b == pr.blk then { pr with na := [] } else pr)
  | [], prs', z, h => by
    simp only [ParamShadow.accessAll, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | pr :: prs, prs', z, h => by
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false,
      Bool.not_false] at h
    cases h1 : pr.access false true b x n true true with
    | error e => simp [h1, bind, Except.bind] at h
    | ok v =>
      obtain ⟨pr', z1⟩ := v
      cases h2 : ParamShadow.accessAll aid b [[]] x n true true prs with
      | error e => simp [h1, h2, bind, Except.bind] at h
      | ok w =>
        obtain ⟨prs'', z2⟩ := w
        simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        rw [← h.1, List.map_cons, List.map_cons, ParamShadow.access_unbased_forget h1,
          ParamShadow.accessAll_unbased_forget aid h2]

omit [Who] in
/-- **The live activations after the library's store into the object at `p`** (`Act.accessAll`
through a pointer based on no parameter) are as before once their `noalias` marks on its block are
forgotten (`Act.forgetNa`). -/
theorem Act.accessAll_unbased_forget (p : Ptr) {x n : Nat} :
    ∀ {acts acts' : List Act} {z : List Nat},
      Act.accessAll p.blk [[]] x n true true acts = .ok (acts', z) →
        acts'.map (Act.forgetNa (some p)) = acts.map (Act.forgetNa (some p))
  | [], acts', z, h => by
    simp only [Act.accessAll, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | a :: as, acts', z, h => by
    simp only [Act.accessAll] at h
    cases h2 : Act.accessAll p.blk [[]] x n true true as with
    | error e =>
      split at h
      · simp [h2, bind, Except.bind, pure, Except.pure] at h
      · cases h1 : ParamShadow.accessAll a.id p.blk [[]] x n true true a.params <;>
          simp [h1, h2, bind, Except.bind] at h
    | ok w =>
      obtain ⟨as', z2⟩ := w
      have ih := Act.accessAll_unbased_forget p h2
      split at h
      · next he =>
        simp only [h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        rw [← h.1, List.map_cons, List.map_cons, ih]
        congr 1
        simp only [Act.forgetNa, List.isEmpty_iff.mp he, List.map_nil]
      · cases h1 : ParamShadow.accessAll a.id p.blk [[]] x n true true a.params with
        | error e => simp [h1, bind, Except.bind] at h
        | ok v =>
          obtain ⟨ps, z1⟩ := v
          simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h
          rw [← h.1, List.map_cons, List.map_cons, ih]
          congr 1
          simp only [Act.forgetNa, Option.any_some]
          rw [ParamShadow.accessAll_unbased_forget a.id h1]

omit [Who] in
/-- **The `noalias` judgement of the store changes the activations alone**, and only their marks
on the object's block (`Act.accessAll_unbased_forget`). -/
theorem errnoAliasSt_ok {s s' : St} {p : Ptr} (h : errnoAliasSt s p = .ok s') :
    ∃ acts, s' = s.setActs acts ∧
      acts.map (Act.forgetNa (some p)) = s.acts.map (Act.forgetNa (some p)) := by
  unfold errnoAliasSt at h
  split at h
  · cases h; exact ⟨s.acts, rfl, rfl⟩
  · split at h
    · cases h
    · rename_i acts z hr
      cases h
      exact ⟨acts, rfl, Act.accessAll_unbased_forget p hr⟩


omit [Who] in
/-- **A write into block `b` leaves the bytes outside `b` as they were.** -/
theorem Mem.filter_writeList {keep : BlockId × Nat → Bool} {b : BlockId}
    (hb : ∀ o, keep (b, o) = false) (c : Mem.Contents) (o : Nat) (bs : List Byte) :
    (Mem.writeList c b o bs).filter (fun k _ => keep k) = c.filter fun k _ => keep k := by
  induction bs generalizing c o with
  | nil => rfl
  | cons x xs ih =>
    rw [Mem.writeList, ih]
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter',
      Std.ExtTreeMap.getElem?_insert]
    split
    · next he =>
      cases Std.LawfulEqCmp.eq_of_compare he
      simp [hb]
    · rfl

/-- **The store into the object keeps the state up to its bytes**: an initialiser's write over the
object's block (`Mem.initGlobal`) writes that block's bytes alone. -/
theorem forgetErrno_initGlobal {s : St} {p : Ptr} (hp : Libc.errnoHere? s = some p) {t : Ty}
    {v : Val} {m : Mem} (h : s.mem.initGlobal p.blk t v = .ok m) :
    (s.setMem m).forgetErrno = s.forgetErrno := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
      rw [StG.forgetErrno_setMem]
      show s.forgetErrno.setMem { s.mem with contents :=
          (Mem.writeList s.mem.contents p.blk 0 _).filter fun k _ => s.errnoKeep k } =
        s.forgetErrno.setMem { s.mem with contents := s.mem.contents.filter fun k _ => s.errnoKeep k }
      rw [Mem.filter_writeList (fun o => by simp [StG.errnoKeep, hp])]
    · cases h
  · cases h

end LLVM2Lean.IR
