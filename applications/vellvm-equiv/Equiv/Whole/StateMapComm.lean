import Equiv.Whole.LibOkExact
import LLVM2Lean.IR.Sem.RunSimp

/-!
# Commuting a state map with a run

A map `W : St → St` of the semantic state *commutes* with a computation `x` at oracle `o` under a
guard `P` (`CommAt W o P x`) when, from every state `s` with `P s`, the run of `x` from `W s` is the
run from `s` with `W` applied to its final state: same events, same result or outcome. `Comm W P x`
is that at every oracle, and `CommU W x` is `Comm` with no guard.

The startlink obligations use it with two maps that only change the address table (`Addrs`):

* (c4) `W := withOpt b` (`StartLinkOptnone`): the `allOptnone` flag, read only by
  `StG.exposureStands` (Resolve.lean:212);
* (d3) `W := withErrno q` (`StartLinkErrno`): the `errno` entry, read by `errnoStore` and the
  access checks. Its commutation holds only at the oracle a run hypothesis fixes, which is why the
  oracle is a parameter of `CommAt` and every rule below is stated at a fixed `o`.

The kit:

* **structure** (fixed `o`): `pure`, `throw`/`throwThe`, `bind` with a post-condition `Q` of the
  first computation's ok results (as `SS.bind`), `map`, `seqRight`, `ite`/`dite`, `List.mapM`,
  `for … in` over a list or an array, `List.foldlM` (each with a guard the body keeps), the state
  primitives `get >>= k` and `modify f`;
* **leaves** under `WOk W` (`W` keeps the counters and the memory, and commutes with replacing
  them): `emit`, `liftExcept`, the oracle (`choose`, `decode`, `either`, `chooseDef`), `ub`,
  `unsupported`, `throwIllFormed`, and the pure-memory primitives (`getMem`, `setMem`, `memRead`,
  `memWrite`, `liftMem`, `stackWrite`, `memAccess`, `LHeap.access` at `Mem`). Nothing that goes
  through `StG.accessCheck` is a leaf here: its guard is the map's own fact;
* **the machine step** (`machineT_comm`): a commuting step primitive (`init`,
  `fnStep`/`envStep`, `fnResume`/`EnvFrame.resume`; `CommAt.stepM_*`) gives
  `machineT {} m o (c, W s) = mapCfg W <$> machineT {} m o (c, s)`, and a post-condition of the
  primitive holds after the step (`machineT_post`), so a step-preserved guard carries on;
* **the walker**: `CommU W` is closed (`SemM.Closed`), so the generic loop rules apply to it.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StateMapComm

variable {α β γ : Type}

/-! ## Maps on runs -/

/-- The state map on a run: `W` on the final state of a halted run, a diverging run unchanged. -/
def mapRes (W : St → St) (r : T Event (Except Outcome α × St)) : T Event (Except Outcome α × St) :=
  (fun p => (p.1, W p.2)) <$> r

@[simp] theorem mapRes_ret (W : St → St) (l : List Event) (p : Except Outcome α × St) :
    mapRes W (.ret l p) = .ret l (p.1, W p.2) := T.map_ret _ _ _

@[simp] theorem mapRes_div (W : St → St) (d : Str Event) :
    mapRes W (.div d : T Event (Except Outcome α × St)) = .div d := rfl

theorem mapRes_prepend (W : St → St) (l : List Event) (r : T Event (Except Outcome α × St)) :
    mapRes W (T.prepend l r) = T.prepend l (mapRes W r) := by
  cases r with
  | ret l' p => rw [T.prepend_ret, mapRes_ret, mapRes_ret, T.prepend_ret]
  | div d => rfl

/-! ## The property -/

/-- **`W` commutes with `x` at oracle `o`**, from every state with `P`. -/
def CommAt (W : St → St) (o : Orc) (P : St → Prop) (x : M α) : Prop :=
  ∀ s, P s → x.run o (W s) = mapRes W (x.run o s)

/-- **`W` commutes with `x`** at every oracle, from every state with `P`. -/
def Comm (W : St → St) (P : St → Prop) (x : M α) : Prop := ∀ o, CommAt W o P x

/-- **`W` commutes with `x`** at every oracle, from every state. -/
def CommU (W : St → St) (x : M α) : Prop := Comm W (fun _ => True) x

/-- **The ok results of `x` from states with `P` satisfy `Q`**, at oracle `o`: the post-condition
`CommAt.bind` asks of its first computation. -/
def PostAt (o : Orc) (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  ∀ s l a t, P s → x.run o s = .ret l (.ok a, t) → Q a t

section Structure

variable {W : St → St} {o : Orc} {P P' : St → Prop}

theorem CommAt.mono {x : M α} (h : CommAt W o P x) (hP : ∀ s, P' s → P s) : CommAt W o P' x :=
  fun s hs => h s (hP s hs)

theorem Comm.at {x : M α} (h : Comm W P x) (o : Orc) : CommAt W o P x := h o

theorem Comm.ofU {x : M α} (h : CommU W x) : Comm W P x :=
  fun o => (h o).mono fun _ _ => trivial

theorem CommAt.pure (a : α) : CommAt W o P (Pure.pure a : M α) := by
  intro s _; rfl

theorem CommAt.throw (e : Outcome) : CommAt W o P (MonadExcept.throw e : M α) := by
  intro s _; rfl

theorem CommAt.throwThe (e : Outcome) : CommAt W o P (throwThe Outcome e : M α) := by
  intro s _; rfl

/-- **`bind`**: the first computation commutes from `P`, its ok results satisfy `Q`, and each
continuation commutes from its `Q`. -/
theorem CommAt.bind {Q : α → St → Prop} {x : M α} {f : α → M β} (hx : CommAt W o P x)
    (hQ : PostAt o P x Q) (hf : ∀ a, CommAt W o (Q a) (f a)) : CommAt W o P (x >>= f) := by
  intro s hs
  rw [SemM.run_bind, SemM.run_bind, hx s hs]
  cases h : x.run o s with
  | div d => rfl
  | ret l p =>
    obtain ⟨r, t⟩ := p
    cases r with
    | ok a =>
      rw [mapRes_ret, T.ret_bind, T.ret_bind]
      exact (congrArg (T.prepend l) (hf a t (hQ s l a t hs h))).trans (mapRes_prepend W l _).symm
    | error e => rfl

/-- `bind` with a continuation that commutes from every state. -/
theorem CommAt.bindU {x : M α} {f : α → M β} (hx : CommAt W o P x)
    (hf : ∀ a, CommAt W o (fun _ => True) (f a)) : CommAt W o P (x >>= f) :=
  hx.bind (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) hf

theorem CommAt.map (g : α → β) {x : M α} (hx : CommAt W o P x) : CommAt W o P (g <$> x) := by
  rw [map_eq_pure_bind]; exact hx.bindU fun _ => CommAt.pure _

theorem CommAt.seqRight {x : M α} {y : M β} {Q : St → Prop} (hx : CommAt W o P x)
    (hQ : PostAt o P x fun _ t => Q t) (hy : CommAt W o Q y) : CommAt W o P (x *> y) := by
  rw [seqRight_eq_bind]; exact hx.bind hQ fun _ => hy

theorem CommAt.ite {c : Prop} [Decidable c] {x y : M α} (hx : c → CommAt W o P x)
    (hy : ¬ c → CommAt W o P y) : CommAt W o P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem CommAt.dite {c : Prop} [Decidable c] {x : c → M α} {y : ¬ c → M α}
    (hx : ∀ h, CommAt W o P (x h)) (hy : ∀ h, CommAt W o P (y h)) :
    CommAt W o P (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

/-- `List.mapM`, under a guard `P` each call keeps. -/
theorem CommAt.mapM {f : α → M β} (hf : ∀ a, CommAt W o P (f a))
    (hP : ∀ a, PostAt o P (f a) fun _ t => P t) :
    ∀ l : List α, CommAt W o P (l.mapM f)
  | [] => CommAt.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind (hP a) fun _ => (CommAt.mapM hf hP l).bindU fun _ => CommAt.pure _

/-- A `for … in` loop over a list, under a guard `P` each iteration keeps. -/
theorem CommAt.forIn {f : α → γ → M (ForInStep γ)} (hf : ∀ a b, CommAt W o P (f a b))
    (hP : ∀ a b, PostAt o P (f a b) fun _ t => P t) :
    ∀ (l : List α) (b : γ), CommAt W o P (forIn l b f)
  | [], _ => CommAt.pure _
  | a :: l, b => by
    rw [List.forIn_cons]
    refine (hf a b).bind (hP a b) fun r => ?_
    cases r with
    | done c => exact CommAt.pure _
    | yield c => exact CommAt.forIn hf hP l c

/-- A `for … in` loop over an array: the loop over its list. -/
theorem CommAt.forIn_array {f : α → γ → M (ForInStep γ)} (hf : ∀ a b, CommAt W o P (f a b))
    (hP : ∀ a b, PostAt o P (f a b) fun _ t => P t) (l : Array α) (b : γ) :
    CommAt W o P (ForIn.forIn l b f) := by
  rw [← Array.forIn_toList]; exact CommAt.forIn hf hP _ _

/-- `List.foldlM`, under a guard `P` each call keeps. -/
theorem CommAt.foldlM {f : γ → α → M γ} (hf : ∀ b a, CommAt W o P (f b a))
    (hP : ∀ b a, PostAt o P (f b a) fun _ t => P t) :
    ∀ (l : List α) (b : γ), CommAt W o P (l.foldlM f b)
  | [], _ => CommAt.pure _
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact (hf b a).bind (hP b a) fun c => CommAt.foldlM hf hP l c

/-- **`get >>= k`**: the continuation does not tell `W s` from `s`, and commutes from the state it
was given (its guard pins the state: `t = s`). -/
theorem CommAt.get_bind {k : St → M α} (hk : ∀ s, P s → k (W s) = k s)
    (hc : ∀ s, P s → CommAt W o (fun t => t = s) (k s)) : CommAt W o P (get >>= k) := by
  intro s hs
  rw [SemM.run_bind, SemM.run_bind, SemM.run_get, SemM.run_get, T.ret_bind, T.ret_bind,
    T.prepend_nil, T.prepend_nil]
  dsimp only
  rw [hk s hs]
  exact hc s hs s rfl

/-- `get >>= k` with continuations that commute from `P`. -/
theorem CommAt.get_bind' {k : St → M α} (hk : ∀ s, P s → k (W s) = k s)
    (hc : ∀ s, P s → CommAt W o P (k s)) : CommAt W o P (get >>= k) :=
  CommAt.get_bind hk fun s hs => (hc s hs).mono fun _ h => h ▸ hs

/-- **`modify f`**: `f` commutes with `W` from `P`. -/
theorem CommAt.modify {f : St → St} (hf : ∀ s, P s → f (W s) = W (f s)) :
    CommAt W o P (modify f : M PUnit) := by
  intro s hs
  rw [SemM.run_modify, SemM.run_modify, mapRes_ret]
  dsimp only
  rw [hf s hs]

theorem PostAt.mono {x : M α} {Q Q' : α → St → Prop} (h : PostAt o P x Q)
    (hQ : ∀ a t, Q a t → Q' a t) : PostAt o P x Q' :=
  fun s l a t hs hr => hQ a t (h s l a t hs hr)

theorem PostAt.pure {Q : α → St → Prop} (a : α) (h : ∀ s, P s → Q a s) :
    PostAt o P (Pure.pure a : M α) Q := by
  intro s l b t hs hr
  cases hr; exact h s hs

theorem PostAt.throw {Q : α → St → Prop} (e : Outcome) :
    PostAt o P (MonadExcept.throw e : M α) Q := by
  intro s l b t hs hr; cases hr

/-- `bind`: the first computation's ok results satisfy `R`, and each continuation's satisfy `Q`
from `R`. -/
theorem PostAt.bind {R : α → St → Prop} {Q : β → St → Prop} {x : M α} {f : α → M β}
    (hx : PostAt o P x R) (hf : ∀ a, PostAt o (R a) (f a) Q) : PostAt o P (x >>= f) Q := by
  intro s l b t hs hr
  rw [SemM.run_bind] at hr
  cases h : x.run o s with
  | div d => rw [h] at hr; cases hr
  | ret l0 p =>
    obtain ⟨r, t0⟩ := p
    rw [h, T.ret_bind] at hr
    cases r with
    | ok a =>
      obtain ⟨l2, h2, -⟩ := T.prepend_eq_ret hr
      exact hf a t0 l2 b t (hx s l0 a t0 hs h) h2
    | error e => cases hr

theorem PostAt.map {Q : β → St → Prop} (g : α → β) {x : M α}
    (hx : PostAt o P x fun a t => Q (g a) t) : PostAt o P (g <$> x) Q := by
  rw [map_eq_pure_bind]
  exact hx.bind fun a => PostAt.pure _ fun _ h => h

theorem PostAt.get_bind {Q : α → St → Prop} {k : St → M α}
    (hk : ∀ s, P s → PostAt o (fun t => t = s) (k s) Q) : PostAt o P (get >>= k) Q := by
  intro s l b t hs hr
  rw [SemM.run_bind, SemM.run_get, T.ret_bind, T.prepend_nil] at hr
  exact hk s hs s l b t rfl hr

theorem PostAt.modify {f : St → St} {Q : PUnit → St → Prop} (h : ∀ s, P s → Q ⟨⟩ (f s)) :
    PostAt o P (modify f : M PUnit) Q := by
  intro s l a t hs hr
  rw [SemM.run_modify] at hr
  cases hr; exact h s hs

end Structure

/-! ## The maps that keep the counters and the memory -/

/-- **A map that keeps the counters and the memory** and commutes with replacing them: the maps of
the address table (`withOpt b`, `withErrno q`) are such maps, each field by `rfl`. -/
structure WOk (W : St → St) : Prop where
  hT : ∀ s, (W s).ticks = s.ticks
  hTk : ∀ s t, W (s.setTicks t) = (W s).setTicks t
  hM : ∀ s, (W s).mem = s.mem
  hS : ∀ s m, W (s.setMem m) = (W s).setMem m

/-- A map of the address table is `WOk`. -/
theorem WOk.setAddrs (g : Addrs → Addrs) : WOk fun s => s.setAddrs (g s.addrs) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

section Leaves

variable {W : St → St} {o : Orc} {P : St → Prop}

theorem CommAt.emit (e : Event) : CommAt W o P (SemM.emit e : M Unit) := by
  intro s _; rfl

theorem CommAt.liftExcept (x : Except Outcome α) : CommAt W o P (IR.liftExcept x : M α) := by
  intro s _; rw [run_liftExcept, run_liftExcept, mapRes_ret]

theorem CommAt.ub (why : String) : CommAt W o P (ub why : M α) := CommAt.throw _

theorem CommAt.unsupported (what : String) : CommAt W o P (unsupported what : M α) :=
  CommAt.throw _

theorem CommAt.throwIllFormed (what : String) : CommAt W o P (throwIllFormed what : M α) :=
  CommAt.throwThe _

theorem CommAt.decode (hW : WOk W) (k : ChoiceKind) (dec : Nat → α) :
    CommAt W o P (FVM.decode k dec : M α) := by
  intro s _
  show T.ret [] (.ok (dec (o.get k (HasTicks.tick (W s) k))), HasTicks.bump (W s) k) =
    mapRes W (T.ret [] (.ok (dec (o.get k (HasTicks.tick s k))), HasTicks.bump s k))
  rw [mapRes_ret]
  simp only [HasTicks.tick, HasTicks.bump, St.hasTicks_ticks, St.hasTicks_setTicks, hW.hT,
    hW.hTk]

theorem CommAt.choose (hW : WOk W) (k : ChoiceKind) : CommAt W o P (FVM.choose k : M Nat) :=
  CommAt.decode hW k id

theorem CommAt.chooseInt (hW : WOk W) : CommAt W o P (FVM.chooseInt : M Nat) :=
  CommAt.choose hW _

theorem CommAt.chooseEnv (hW : WOk W) : CommAt W o P (FVM.chooseEnv : M Nat) :=
  CommAt.choose hW _

/-- The post-state of a decoded choice is the state with the counter advanced. -/
theorem PostAt.decode {Q : α → St → Prop} (k : ChoiceKind) (dec : Nat → α)
    (h : ∀ s a, P s → Q a (HasTicks.bump s k)) : PostAt o P (FVM.decode k dec : M α) Q := by
  intro s l a t hs hr
  change (T.ret [] (Except.ok (dec (o.get k (HasTicks.tick s k))), HasTicks.bump s k) :
    T Event (Except Outcome α × St)) = _ at hr
  cases hr; exact h s _ hs

/-- `either k x y`, with branches that commute from a guard `P` the choice keeps. -/
theorem CommAt.either (hW : WOk W) (k : ChoiceKind) {x y : M α}
    (hP : ∀ s, P s → P (HasTicks.bump s k)) (hx : CommAt W o P x) (hy : CommAt W o P y) :
    CommAt W o P (FVM.either k x y) := by
  unfold FVM.either
  refine (CommAt.decode hW k decBool).bind (PostAt.decode (Q := fun _ t => P t) k decBool
    fun s _ hs => hP s hs) fun b => ?_
  exact CommAt.ite (fun _ => hx) (fun _ => hy)

/-- `chooseDef k defs`, with definitions that commute from a guard `P` the choice keeps. -/
theorem CommAt.chooseDef (hW : WOk W) (k : ChoiceKind) {defs : List (M α)} (hne : defs ≠ [])
    (hP : ∀ s, P s → P (HasTicks.bump s k)) (hd : ∀ x ∈ defs, CommAt W o P x) :
    CommAt W o P (FVM.chooseDef k defs hne) := by
  unfold FVM.chooseDef
  refine (CommAt.choose hW k).bind (PostAt.decode (Q := fun _ t => P t) k id
    fun s _ hs => hP s hs) fun n => ?_
  exact hd _ (List.getElem_mem _)

/-! ## Pure-memory leaves

The primitives that read or write the memory as a whole, at `Mem`: a `WOk` map keeps the memory and
commutes with replacing it. The access checks (`StG.accessCheck`, `StG.accessFree`) read more of
the state than the memory, and are not leaves here. -/

theorem CommAt.getMem (hW : WOk W) : CommAt W o P (IR.getMem : M Mem) := by
  intro s _
  rw [run_getMem, run_getMem, mapRes_ret, hW.hM]

theorem CommAt.setMem (hW : WOk W) (mm : Mem) : CommAt W o P (IR.setMem mm : M Unit) := by
  intro s _
  rw [run_setMem, run_setMem, mapRes_ret, hW.hS]

theorem CommAt.memRead (hW : WOk W) (f : Mem → Except Outcome α) :
    CommAt W o P (IR.memRead f : M α) := by
  intro s _
  rw [run_memRead, run_memRead, mapRes_ret, hW.hM]

theorem CommAt.memWrite (hW : WOk W) (f : Mem → Except Outcome Mem) :
    CommAt W o P (IR.memWrite f : M Unit) := by
  intro s _
  rw [run_memWrite, run_memWrite, hW.hM]
  cases f s.mem with
  | ok mm => rw [mapRes_ret, hW.hS]
  | error e => rw [mapRes_ret]

theorem CommAt.liftMem (hW : WOk W) (f : Mem → Except Outcome (α × Mem)) :
    CommAt W o P (IR.liftMem f : M α) := by
  intro s _
  rw [run_liftMem, run_liftMem, hW.hM]
  cases f s.mem with
  | ok p => obtain ⟨a, mm⟩ := p; rw [mapRes_ret, hW.hS]
  | error e => rw [mapRes_ret]

theorem CommAt.stackWrite (hW : WOk W) (f : Stack → Except Outcome Stack) :
    CommAt W o P (IR.stackWrite f : M Unit) := by
  rw [stackWrite_mem]; exact CommAt.memWrite hW _

/-- Every content request at `Mem` (`memAccess`) is a pure-memory primitive. -/
theorem CommAt.memAccess (hW : WOk W) (r : CReq α) : CommAt W o P (IR.memAccess r : M α) := by
  cases r <;> simp only [IR.memAccess] <;>
    first
    | exact CommAt.memRead hW _
    | exact CommAt.memWrite hW _
    | exact CommAt.liftMem hW _
    | exact CommAt.pure _
    | exact CommAt.ite (fun _ => CommAt.memWrite hW _) (fun _ => CommAt.memWrite hW _)

/-- A heap request at `Mem` (`LHeap.access`, `access_mem`). -/
theorem CommAt.access (hW : WOk W) (w : Who) (r : CReq α) :
    CommAt W o P (LHeap.access (H := Mem) w r : M α) := by
  rw [access_mem]; exact CommAt.memAccess hW r

end Leaves

/-! ## The walker: `CommU W` is closed -/

instance CommU.closed (W : St → St) :
    SemM.Closed (ε := Outcome) (σ := St) (E := Event) (fun _ x => CommU W x) where
  pure a _ := CommAt.pure a
  bind hx hf o := (hx o).bindU fun a => hf a o

/-! ## The machine step -/

section Machine

variable {W : St → St} {o : Orc} {P : St → Prop}

/-- The state map on a machine step's result: on the state of the next configuration or of the
end. -/
def mapCfg (W : St → St) : MCfg ⊕ MEnd → MCfg ⊕ MEnd
  | .inl (c, s) => .inl (c, W s)
  | .inr (r, s) => .inr (r, W s)

/-- The machine's step primitive at a configuration (`mstep (sem {} m)`, the main thread's). -/
abbrev stepM (m : Module) (c : FVM.MState CallTarget CallFrame Ret) :
    M (FVM.MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main
  FVM.mstep (sem {} m) c

theorem machineT_eq (m : Module) (o : Orc) (x : MCfg) :
    machineT {} m o x = route <$> (stepM m x.1).run o x.2 := rfl

/-- **The machine step commutes with `W`** when its primitive does. -/
theorem machineT_comm {m : Module} {c : FVM.MState CallTarget CallFrame Ret} {s : St}
    (h : CommAt W o P (stepM m c)) (hs : P s) :
    machineT {} m o (c, W s) = mapCfg W <$> machineT {} m o (c, s) := by
  rw [machineT_eq, machineT_eq]
  dsimp only
  rw [h s hs]
  cases (stepM m c).run o s with
  | div d => rfl
  | ret l p =>
    obtain ⟨r, t⟩ := p
    rw [mapRes_ret, T.map_ret, T.map_ret, T.map_ret]
    cases r with
    | ok x => cases x <;> rfl
    | error e => rfl

/-- **A post-condition of the primitive holds after the step**: a step to a configuration `c'`
comes from the primitive's ok result `.inl c'`. -/
theorem machineT_post {m : Module} {c : FVM.MState CallTarget CallFrame Ret} {s : St}
    {Q : (FVM.MState CallTarget CallFrame Ret ⊕ Ret) → St → Prop}
    (h : PostAt o P (stepM m c) Q) (hs : P s) {l : List Event}
    {c' : FVM.MState CallTarget CallFrame Ret} {t : St}
    (hr : machineT {} m o (c, s) = .ret l (.inl (c', t))) : Q (.inl c') t := by
  rw [machineT_eq] at hr
  dsimp only at hr
  cases hrun : (stepM m c).run o s with
  | div d => rw [hrun] at hr; cases hr
  | ret l0 p =>
    rw [hrun, T.map_ret] at hr
    obtain ⟨r, t0⟩ := p
    have hQ := h s l0
    cases r with
    | error e => cases hr
    | ok x =>
      cases x with
      | inr x => cases hr
      | inl x =>
        cases hr
        exact hQ _ _ hs hrun

/-- **The primitive of each configuration commutes** when the three primitives do (`mstep_of`). -/
theorem CommAt.stepM_of {m : Module}
    (hinit : ∀ c, CommAt W o P (haveI : Who := Who.main; (sem {} m).init c : M CallFrame))
    (hfstep : ∀ fr, CommAt W o P (haveI : Who := Who.main; (sem {} m).fstep fr : M StepRes))
    (hresume : ∀ fr r, CommAt W o P
      (haveI : Who := Who.main; (sem {} m).resume fr r : M (CallFrame ⊕ Ret)))
    (c : FVM.MState CallTarget CallFrame Ret) : CommAt W o P (stepM m c) := by
  match c with
  | .call c _ => exact CommAt.map _ (hinit c)
  | .exec fr _ => exact CommAt.map _ (hfstep fr)
  | .ret _ [] => exact CommAt.pure _
  | .ret r (susp :: _) => exact CommAt.map _ (hresume susp r)

/-- The primitive of a call configuration: the callee's `init`. -/
theorem CommAt.stepM_call {m : Module} {c : CallTarget} {st : List CallFrame}
    (h : CommAt W o P (haveI : Who := Who.main; init {} m c : M CallFrame)) :
    CommAt W o P (stepM m (.call c st)) := CommAt.map _ h

/-- The primitive of a function frame's configuration: `fnStep`. -/
theorem CommAt.stepM_fn {m : Module} {fr : FnFrame} {st : List CallFrame}
    (h : CommAt W o P (haveI : Who := Who.main; fnStep {} m fr : M StepRes)) :
    CommAt W o P (stepM m (.exec (.fn fr) st)) := CommAt.map _ h

/-- The primitive of an environment frame's configuration: `envStep`. -/
theorem CommAt.stepM_env {m : Module} {e : EnvFrame} {st : List CallFrame}
    (h : CommAt W o P (haveI : Who := Who.main; envStep {} m e : M StepRes)) :
    CommAt W o P (stepM m (.exec (.env e) st)) := CommAt.map _ h

/-- The primitive of the last return: nothing runs. -/
theorem CommAt.stepM_ret_nil {m : Module} {r : Ret} : CommAt W o P (stepM m (.ret r [])) :=
  CommAt.pure _

/-- The primitive of a return into a function frame: `fnResume`. -/
theorem CommAt.stepM_resume_fn {m : Module} {r : Ret} {fr : FnFrame} {st : List CallFrame}
    (h : CommAt W o P (haveI : Who := Who.main; fnResume m fr r : M (CallFrame ⊕ Ret))) :
    CommAt W o P (stepM m (.ret r (.fn fr :: st))) := CommAt.map _ h

/-- The primitive of a return into an environment frame: `EnvFrame.resume`. -/
theorem CommAt.stepM_resume_env {m : Module} {r : Ret} {e : EnvFrame} {st : List CallFrame}
    (h : CommAt W o P (EnvFrame.resume e r : M (CallFrame ⊕ Ret))) :
    CommAt W o P (stepM m (.ret r (.env e :: st))) := CommAt.map _ h

end Machine

end Equiv.Whole.StateMapComm
