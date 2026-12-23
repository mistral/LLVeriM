import LLVM2Lean.IR.CallKept.Owned
import LLVM2Lean.IR.CallKept.Logic
import LLVM2Lean.IR.Sem.MemWf

/-!
# `Mem.Wf` at a call's ends, and the local triples of the steps around a call

`IR/CallKept/Logic.lean` carries global facts across a call (`Module.call_rule`); a caller also
needs `Mem.Wf` kept by the steps at a call's ends, and local triples for those steps. This module
gives both, for the cases below.

* **`WfK x`**: `x` keeps `Mem.Wf` on every run that returns (a `KT`), closed under the monad's
  structure (`WfK.closed`, the tactic `wf_walk`), so a `do` block reduces to its memory writes, each
  a lemma of `IR/Memory/Wf.lean` or `IR/Sem/MemWf.lean`. Proved for the operations that had none:
  - the `initializes` writes: an external call's runs (`wfK_poisonInitializes`, `CReq.poisonRun`)
    and the normal return's (`wfK_finalizeInit`); the post-read poison (`kt_poisonInits_wf`) under
    `InitPz.InBlock`;
  - the `writable` store-back (`kt_storeBack_wf`) and a copy's mask (`kt_maskCopied_wf`) under
    their masks' bound;
  - the end of a function's parameters (`wfK_exitParams`), of a call's arguments
    (`wfK_unwindArgs`), leaving a function (`wfK_leave`, `wfK_popFrameM`);
  - the environment step's marks (`wfK_checkEnvStep`, `Mem.markEnvFrags`) and the C++ runtime's
    havoc of thrown values (`wfK_envExcEffects`);
  - module initialisation as a whole (`wfK_initModule`), so the reference run's machine starts in
    `Mem.Wf` (`wf_initModule_run`).
* **`ViewK x`**: `x` keeps the view (the cells `cellOf` and records `infoOf` an owned assertion
  reads) and `Mem.Wf`, on every run that returns or fails; closed (`view_walk`), and it implies
  `WfK` (`ViewK.wfK`). The value, constant and operand walk of `IR/CallKept/Ops.lean`
  (`viewK_constEval`, …), the callee's entry (`viewK_initFn`, `viewK_init`), the caller's
  resumption after a return when the call's arguments end plainly (`viewK_fnResume_ret`,
  `PlainEnd`), and the frame's push, a `tail` call's hide and reveal, the copies' charge
  (`viewK_pushFrameB`, `viewK_hideFrame`, `viewK_releaseCopies`) keep it.
* **Local triples through `stL`** (`ltripleL_ofViewK`, `ltripleL_ofViewOn`): a step that keeps the
  view has, for any whole-state triple of it, the local triple with any owned frame, on returns and
  on errors, as `LTriple.ofPres` has for a step that leaves the memory alone. So:
  - **the begin** (`ltripleL_initFn`, `ltripleL_init`): the callee's entry, its frame's push
    included;
  - **the normal return at the caller** (`ltripleL_fnResume_ret`, and
    `ltripleL_fnResume_ret_callKept`: the caller's whole-state triple with `kt_fnResume_callKept`,
    the half of `callInst_kept` after the callee), the call's arguments ending plainly (no `byval`
    copy, no memory left dead on return);
  - **the return's pop** (`ltripleL_popFrame`) of a frame that owns no block (`TopFrameEmpty`);
  - the memory steps a walk of `initFn`, `fnResume` or `leave` meets (`ltripleL_pushFrameB`,
    `ltripleL_hideFrame`, `ltripleL_releaseCopies`; `ltripleL_of_false` for a branch the callee's
    contract excludes).

**Not covered here.** `Mem.Wf` across a whole call (`Module.call`) is `Module.call_wf`
(`IR/CallKept/WfCall.lean`), from the walk of every instruction, intrinsic, built-in and
environment step (`IR/CallKept/WfInst.lean`, `WfIntrinsic.lean`, `WfStep.lean`), whose data-flow
leaves (`poisonInits`, the store-back, `maskCopied`, `freeCopy`) take their bound from the site that
computed it. The local triples of the unwind (`fnResume … (.unwind e)`: `padFor`'s `Eh.landing?`
writes the adjusted-pointer field of the exception object, `setField`, a store, so an unwind into
an `invoke`'s catch clause changes a cell and needs an owned spec of that store; an unwind past a
`.inst` frame needs `TopFrameEmpty` at its pop) and of the step that suspends the caller's frame
(`beginCall`: its copies and store-backs write memory); a pop of a frame that owns blocks, and
`byval`, `writable`, `dead_on_*` or `initializes` arguments and parameters, whose ends change cells:
their local triples need owned specs of those writes.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound SemM

section
variable {w : Who}

/-! ## Computations that keep `Mem.Wf` -/

/-- **`x` keeps `Mem.Wf`**: every run of `x` that returns, from a state whose memory is
well-formed, ends in one. Errors are not constrained (`KT`). -/
def WfK (α : Type) (x : M α) : Prop := KT (fun s => s.mem.Wf) x (fun _ s => s.mem.Wf)

instance WfK.closed : Closed WfK where
  pure a := KT.pure a fun _ h => h
  bind hx hf := KT.bind hx hf

namespace WfK
variable {α β : Type}

theorem throw (e : Outcome) : WfK α (throw e) := KT.throw e
theorem ub (s : String) : WfK α (IR.ub s) := KT.ub s
theorem unsupported (s : String) : WfK α (IR.unsupported s) := KT.unsupported s
theorem throwIllFormed (s : String) : WfK α (LLVM2Lean.IR.throwIllFormed s) := KT.throwIllFormed s
theorem get : WfK St get := KT.conseq KT.get (fun _ h => h) fun _ _ h => h.2
theorem getMem : WfK Mem getMem := KT.conseq KT.getMem (fun _ h => h) fun _ _ h => h.2
theorem memRead {f : Mem → Except Outcome α} : WfK α (IR.memRead f) :=
  KT.memRead fun _ h _ _ => h
theorem liftExcept {r : Except Outcome α} : WfK α (IR.liftExcept r) :=
  KT.liftExcept fun _ h _ _ => h
theorem chooseInt : WfK Nat (chooseInt : M Nat) :=
  ST.toKT (ST.chooseInt.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)
theorem chooseEnv : WfK Nat (chooseEnv : M Nat) :=
  ST.toKT (ST.chooseEnv.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)

/-- A state change outside the memory. -/
theorem modify {f : St → St} (hf : ∀ s, (f s).mem = s.mem) : WfK Unit (modify f) :=
  KT.modify fun _ h => by rw [hf]; exact h

/-- A memory update that keeps `Mem.Wf`. -/
theorem memWrite {f : Mem → Except Outcome Mem} (hf : ∀ mm mm', mm.Wf → f mm = .ok mm' → mm'.Wf) :
    WfK Unit (IR.memWrite f) :=
  KT.memWrite fun _ h _ hm => hf _ _ h hm

/-- A memory update that cannot fail and keeps `Mem.Wf`. -/
theorem memWrite_ok {f : Mem → Mem} (hf : ∀ mm, mm.Wf → (f mm).Wf) :
    WfK Unit (IR.memWrite fun mm => .ok (f mm)) :=
  memWrite fun _ _ h hm => by cases hm; exact hf _ h

/-- A memory operation with a result that keeps `Mem.Wf`. -/
theorem liftMem {f : Mem → Except Outcome (α × Mem)}
    (hf : ∀ mm a mm', mm.Wf → f mm = .ok (a, mm') → mm'.Wf) : WfK α (IR.liftMem f) :=
  KT.liftMem fun _ h _ _ hm => hf _ _ _ h hm

theorem bind {x : M α} {f : α → M β} (hx : WfK α x) (hf : ∀ a, WfK β (f a)) : WfK β (x >>= f) :=
  Closed.bind hx hf

/-- `n` environment answers (`IR.chooseEnvs`: a start vector, a declaration's contents): no
memory. -/
theorem chooseEnvs : ∀ n, WfK (List Nat) (IR.chooseEnvs n : M (List Nat))
  | 0 => by rw [IR.chooseEnvs]; exact Closed.pure _
  | n + 1 => by
    rw [IR.chooseEnvs]
    exact bind chooseEnv fun _ => bind (chooseEnvs n) fun _ => Closed.pure _

theorem map {x : M α} (g : α → β) (hx : WfK α x) : WfK β (g <$> x) := Closed.map g hx

theorem discard {x : M α} (hx : WfK α x) : WfK PUnit (Functor.discard x) := Closed.discard hx

theorem forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, WfK (ForInStep β) (f x b)) : WfK β (forIn xs b f) :=
  KT.forIn_list (fun _ s => s.mem.Wf) fun x _ b => hf x b

theorem mapM_list {γ : Type} {f : γ → M β} {xs : List γ} (hf : ∀ x, WfK β (f x)) :
    WfK (List β) (xs.mapM f) :=
  KT.mapM_list (fun s => s.mem.Wf) fun x _ => hf x

theorem foldlM_list {γ : Type} {f : β → γ → M β} {xs : List γ} {b : β}
    (hf : ∀ b x, WfK β (f b x)) : WfK β (xs.foldlM f b) :=
  KT.foldlM_list (fun _ s => s.mem.Wf) fun x _ b => hf b x

/-- A `KT` that keeps `Mem.Wf`, from a stronger precondition. -/
theorem of_kt {x : M α} {P : St → Prop} (hx : KT P x (fun _ s => s.mem.Wf))
    (hP : ∀ s, s.mem.Wf → P s) : WfK α x :=
  hx.conseq hP fun _ _ h => h

end WfK

/-- The structural steps of a `WfK` proof of a `do` block, as `keeps_struct`. -/
syntax "wf_struct" : tactic
macro_rules
  | `(tactic| wf_struct) => `(tactic| first
    | with_reducible refine WfK.forIn_list fun _ _ => ?_
    | with_reducible refine WfK.mapM_list fun _ => ?_
    | with_reducible refine WfK.foldlM_list fun _ _ => ?_
    | with_reducible refine WfK.bind ?_ fun _ => ?_
    | with_reducible refine WfK.map _ ?_
    | with_reducible refine WfK.discard ?_
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)

/-- The leaves of a `WfK` proof that leave the memory alone. -/
syntax "wf_leaf" : tactic
macro_rules
  | `(tactic| wf_leaf) => `(tactic| first
    | with_reducible exact Closed.pure _
    | with_reducible exact WfK.ub _
    | with_reducible exact WfK.unsupported _
    | with_reducible exact WfK.throwIllFormed _
    | with_reducible exact WfK.throw _
    | with_reducible exact WfK.get
    | with_reducible exact WfK.getMem
    | with_reducible exact WfK.memRead
    | with_reducible exact WfK.liftExcept
    | with_reducible exact WfK.chooseInt
    | with_reducible exact WfK.chooseEnv
    | ((with_reducible refine WfK.modify ?_) <;> (intro _; rfl)))

/-- Walk a `WfK` goal on a `do` block: `wf_struct` and `wf_leaf`, by `repeat'`. Goals no step
applies to are left open. -/
macro "wf_walk" : tactic => `(tactic| repeat' (first | wf_struct | wf_leaf))

/-! ## The `initializes` writes and the ends of parameters and arguments -/

/-- Memory well-formed, with block `b` of size `n`: the invariant of a write loop into `b` whose
bound was read from `b`'s records. -/
def WfAt (b : BlockId) (n : Nat) (s : St) : Prop :=
  s.mem.Wf ∧ ∃ k, s.mem.meta? b = some k ∧ k.size = n

/-- **An external call's `initializes` bytes not marked, made poison at its return**
(`poisonInitializes`): each gap lies inside its run (`ivGaps_le`), each run inside the block, whose
size the request `fixedOf` gave (`initializesRuns_le`). -/
theorem wfK_poisonInitializes (pr : ParamShadow) :
    WfK Unit (poisonInitializes pr : M Unit) := by
  unfold poisonInitializes
  simp only [access_mem, memAccess_fixedOf, memAccess_poisonRun]
  split
  · exact Closed.pure _
  refine KT.bind (R := fun k s => s.mem.Wf ∧ s.mem.fixedOf pr.blk = k)
    (KT.memRead fun s h _ hk => ⟨h, by cases hk; rfl⟩) fun fk => ?_
  cases fk with
  | none => exact KT.pure _ fun _ h => h.1
  | some k =>
    dsimp only
    refine KT.conseq (P := WfAt pr.blk k.size) ?_ (fun s ⟨h, hk⟩ => ?_) (fun _ _ h => h)
    · refine KT.bind (R := fun _ => WfAt pr.blk k.size)
        (KT.forIn_list (fun _ => WfAt pr.blk k.size) fun _ _ _ => ?_)
        fun _ => KT.pure _ fun _ h => h.1
      refine KT.bind (R := fun _ => WfAt pr.blk k.size)
        (KT.forIn_list (fun _ => WfAt pr.blk k.size) fun on hon _ => ?_)
        fun _ => KT.pure _ fun _ h => h
      refine KT.bind (R := fun _ => WfAt pr.blk k.size)
        (KT.forIn_list (fun _ => WfAt pr.blk k.size) fun gc hgc _ => ?_)
        fun _ => KT.pure _ fun _ h => h
      refine KT.bind (R := fun _ => WfAt pr.blk k.size)
        (KT.memWrite fun s ⟨h, k', hk', hs⟩ mm hm => ?_) fun _ => KT.pure _ fun _ h => h
      cases hm
      have hb := initializesRuns_le hon
      have hg := ivGaps_le hgc
      exact ⟨h.poisonRun hk' (by omega), k', hk', hs⟩
    · simp only [Mem.fixedOf, Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      exact ⟨h, k', hk', rfl⟩

/-- **The effect check writes no memory** (`checkEffect`): at `Mem` the other threads' step is
nothing (`checkForeign_mem`), and the rest reads the state and sets the activations. -/
theorem wfK_checkEffect (p : PPtr) (n : Nat) (write defer : Bool) :
    WfK (List Nat) (checkEffect p n write defer : M (List Nat)) := by
  unfold checkEffect
  simp only [checkForeign_mem, pure_bind]
  wf_walk

/-- **The `initializes` poison judged as writes** (`checkFinalize`): effect checks only, and the
activations set. -/
theorem wfK_checkFinalize (pr : ParamShadow) (x : Option Val) :
    WfK Unit (checkFinalize pr x : M Unit) := by
  unfold checkFinalize
  repeat' (first
    | exact wfK_checkEffect _ _ _ _
    | wf_struct
    | wf_leaf)

/-- **`initializes` at a normal return** (`finalizeInit`, `ParamShadow.finalize`). -/
theorem wfK_finalizeInit (i : Nat) (x : Option Val) : WfK Unit (finalizeInit i x : M Unit) := by
  unfold finalizeInit
  simp only [access_mem, memAccess_finalize]
  repeat' (first
    | exact wfK_checkFinalize _ _
    | wf_struct
    | wf_leaf)
  exact WfK.memWrite_ok fun _ h => h.finalize _

/-- **The memory a parameter leaves dead** (`poisonParam`). -/
theorem wfK_poisonParam (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    WfK Unit (poisonParam a unwind x : M Unit) := by
  unfold poisonParam
  simp only [access_mem, memAccess_poisonParam]
  exact WfK.memWrite_ok fun _ h => h.poisonMem a unwind x

/-- **What a `dead_on_*` argument leaves dead** (`poisonArg`). -/
theorem wfK_poisonArg (n : Option Nat) (v : Val) : WfK Unit (IR.poisonArg n v : M Unit) := by
  unfold IR.poisonArg
  simp only [access_mem, memAccess_poisonArg]
  exact WfK.memWrite_ok fun _ h => h.poisonArg

/-- **A defined function's `dead_on_*` parameter at its exit** (`poisonRecorded`). -/
theorem wfK_poisonRecorded (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    WfK Unit (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded
  repeat' (first
    | exact wfK_poisonArg _ _
    | exact WfK.unsupported _
    | wf_struct
    | wf_leaf)

/-- **A function's parameters at its exit** (`exitParams`). -/
theorem wfK_exitParams (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat), WfK Unit (exitParams fin unwind arg as i : M Unit)
  | [], _ => by unfold exitParams; exact Closed.pure _
  | a :: as, i => by
    unfold exitParams
    repeat' (first
      | exact wfK_exitParams fin unwind arg as (i + 1)
      | exact wfK_poisonParam _ _ _
      | exact wfK_poisonRecorded _ _ _ _
      | exact wfK_finalizeInit _ _
      | wf_struct
      | wf_leaf)

/-- **What a `dead_on_*` argument leaves dead at its call's end** (`poisonDead`). -/
theorem wfK_poisonDead (a : ParamAttrs) (unwind : Bool) (x : Val) :
    WfK Unit (poisonDead a unwind x : M Unit) := by
  unfold poisonDead
  split
  · exact wfK_poisonArg _ _
  · exact Closed.pure _

/-- **The arguments of a call that unwound** (`unwindArgs`). -/
theorem wfK_unwindArgs : ∀ (args : List Arg) (xs : List Val), WfK Unit (unwindArgs args xs : M Unit)
  | [], _ => by unfold unwindArgs; exact Closed.pure _
  | _ :: _, [] => by unfold unwindArgs; exact Closed.pure _
  | ⟨_, _, a⟩ :: as, x :: xs => by
    unfold unwindArgs
    repeat' (first
      | exact wfK_unwindArgs as xs
      | exact wfK_poisonDead _ _ _
      | wf_struct
      | wf_leaf)

end

/-! ## Steps that keep the view

What an owned assertion reads of a memory is its view: the cells (`cellOf`) and the records
(`infoOf`, the lifecycle state). A step that changes only the rest of the global part (the frames,
`used`, `peak`, the copies, the `hidden` and `escaped` flags) or the state outside the memory keeps
every owned assertion, of the frame as of the step's own (`ltripleL_ofViewK`): this is how the steps
around a call, which push and pop frames, charge stack bytes and hide blocks, get a local triple
from their whole-state one, as `LTriple.ofPres` does for a step that leaves the memory alone.
`ViewK x`: every run of `x` that returns or fails, from a well-formed memory, ends in one with the
same view; it is closed under the monad's structure (`ViewK.closed`) and implies `WfK`. -/

section
variable {w : Who}

/-- The memory well-formed, with the cells and records of `m₀`. -/
def ViewAt (m₀ : Mem) (s : St) : Prop :=
  s.mem.Wf ∧ cellOf s.mem = cellOf m₀ ∧ infoOf s.mem = infoOf m₀

/-- **`x` keeps the view and `Mem.Wf`**, on every run that returns or fails. -/
def ViewK (α : Type) (x : M α) : Prop :=
  ∀ m₀, Triple x (fun _ s _ => ViewAt m₀ s) (fun _ _ s _ => ViewAt m₀ s)
    (fun _ s _ => ViewAt m₀ s, DivPost.partial)

instance ViewK.closed : Closed ViewK where
  pure a := fun _ => Triple.pure a fun _ _ _ h => h
  bind hx hf := fun m₀ => Triple.bind _ _ _ (hx m₀) fun a => hf a m₀

/-- A triple read off the run, with an error assertion on the state. -/
theorem triple_of_run {α : Type} {x : M α} {P : St → Prop} {Q : α → St → Prop} {E : St → Prop}
    (h : ∀ o s, P s → match x.run o s with
      | .ret _ (.ok a, s') => Q a s'
      | .ret _ (.error _, s') => E s'
      | .div _ => True) :
    Triple x (fun _ s _ => P s) (fun a _ s _ => Q a s) (fun _ s _ => E s, DivPost.partial) :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    have := h o s hs
    split at this <;> simp_all [DivPost.partial]⟩

namespace ViewK
variable {α β : Type}

/-- `ViewK` read off the run. -/
theorem of_run {x : M α} (h : ∀ m₀ o s, ViewAt m₀ s → match x.run o s with
    | .ret _ (_, s') => ViewAt m₀ s'
    | .div _ => True) : ViewK α x :=
  fun m₀ => triple_of_run fun o s hs => by
    have := h m₀ o s hs
    revert this
    cases x.run o s with
    | ret l p =>
      obtain ⟨r, s'⟩ := p
      cases r <;> exact id
    | div t => exact fun _ => trivial

/-- A step that keeps the view keeps `Mem.Wf`. -/
theorem wfK {x : M α} (hx : ViewK α x) : WfK α x :=
  KT.intro fun s₀ h₀ => KT.of_run fun o s hs => by
    have := (hx s.mem).le_wp o s [] ⟨hs ▸ h₀, rfl, rfl⟩
    change wp x _ (_, _) o s [] at this
    rw [SemM.wp_eq] at this
    split <;> simp_all [ViewAt]

theorem throw (e : Outcome) : ViewK α (throw e) := of_run fun _ _ _ hs => hs
theorem ub (s : String) : ViewK α (IR.ub s) := throw _
theorem unsupported (s : String) : ViewK α (IR.unsupported s) := throw _
theorem throwIllFormed (s : String) : ViewK α (LLVM2Lean.IR.throwIllFormed s) := throw _
theorem throwThe (e : Outcome) : ViewK α (throwThe Outcome e : M α) := throw e
theorem get : ViewK St get := of_run fun _ _ _ hs => hs
theorem getMem : ViewK Mem getMem := of_run fun _ _ _ hs => hs
theorem getAddrs : ViewK _ (getAddrs : M _) := of_run fun _ _ _ hs => hs
theorem liftExcept {r : Except Outcome α} : ViewK α (IR.liftExcept r) :=
  of_run fun _ _ _ hs => by cases r <;> exact hs
theorem memRead {f : Mem → Except Outcome α} : ViewK α (IR.memRead f) :=
  Closed.bind getMem fun _ => liftExcept
theorem chooseInt : ViewK Nat (chooseInt : M Nat) := of_run fun _ _ _ hs => hs
theorem chooseEnv : ViewK Nat (chooseEnv : M Nat) := of_run fun _ _ _ hs => hs

/-- A state change outside the memory. -/
theorem modify {f : St → St} (hf : ∀ s, (f s).mem = s.mem) : ViewK Unit (modify f) :=
  of_run fun _ _ s hs => by show ViewAt _ (f s); unfold ViewAt; rw [hf]; exact hs

/-- `ptrtoint`'s exposure: an `escaped` flag, not a record. -/
theorem expose (q : Ptr) : ViewK Unit (_root_.modify (·.expose q) : M Unit) :=
  of_run fun _ _ s ⟨h, hc, hi⟩ => by
    show ViewAt _ (s.expose q)
    refine ⟨by rw [St.mem_expose]; exact h.escape _, ?_, ?_⟩
    · rw [St.mem_expose, Mem.escape,
        cellOf_modifyMeta s.mem q.blk (f := fun k => { k with escaped := true }) fun _ => rfl]
      exact hc
    · rw [St.mem_expose, Mem.escape,
        infoOf_modifyMeta s.mem q.blk (f := fun k => { k with escaped := true }) fun _ => rfl]
      exact hi

/-- **A memory update that keeps the view and `Mem.Wf`** (a frame's push or pop, a charge, a
`hidden` flag). -/
theorem memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', mm.Wf → f mm = .ok mm' →
      mm'.Wf ∧ cellOf mm' = cellOf mm ∧ infoOf mm' = infoOf mm) :
    ViewK Unit (IR.memWrite f) := fun m₀ => by
  refine Triple.bind _ _ (fun mm _ s _ => mm = s.mem ∧ ViewAt m₀ s)
    (triple_of_run fun _ _ hs => ⟨rfl, hs⟩) fun mm => ?_
  refine Triple.bind _ _ (fun mm' _ s _ => f s.mem = .ok mm' ∧ ViewAt m₀ s)
    (triple_of_run fun _ s ⟨hm, hs⟩ => ?_) fun mm' => triple_of_run fun _ s ⟨hfm, hs⟩ => ?_
  · subst hm; cases hfm : f s.mem <;> simp_all
  · obtain ⟨h₁, h₂, h₃⟩ := hf _ _ hs.1 hfm
    exact ⟨h₁, h₂.trans hs.2.1, h₃.trans hs.2.2⟩

theorem bind {x : M α} {f : α → M β} (hx : ViewK α x) (hf : ∀ a, ViewK β (f a)) :
    ViewK β (x >>= f) := Closed.bind hx hf
theorem map {x : M α} (g : α → β) (hx : ViewK α x) : ViewK β (g <$> x) := Closed.map g hx
theorem discard {x : M α} (hx : ViewK α x) : ViewK PUnit (Functor.discard x) := Closed.discard hx
theorem forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, ViewK (ForInStep β) (f x b)) : ViewK β (forIn xs b f) := Closed.forIn hf xs b
theorem mapM_list {γ : Type} {f : γ → M β} {xs : List γ} (hf : ∀ x, ViewK β (f x)) :
    ViewK (List β) (xs.mapM f) := Closed.mapM hf xs
theorem foldlM_list {γ : Type} {f : β → γ → M β} {xs : List γ} {b : β}
    (hf : ∀ b x, ViewK β (f b x)) : ViewK β (xs.foldlM f b) := Closed.foldlM hf xs b

end ViewK

end

/-- The structural steps of a `ViewK` proof of a `do` block (`wf_struct`). -/
syntax "view_struct" : tactic
macro_rules
  | `(tactic| view_struct) => `(tactic| first
    | with_reducible refine ViewK.forIn_list fun _ _ => ?_
    | with_reducible refine ViewK.mapM_list fun _ => ?_
    | with_reducible refine ViewK.foldlM_list fun _ _ => ?_
    | with_reducible refine ViewK.bind ?_ fun _ => ?_
    | with_reducible refine ViewK.map _ ?_
    | with_reducible refine ViewK.discard ?_
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)

/-- The leaves of a `ViewK` proof. -/
syntax "view_leaf" : tactic
macro_rules
  | `(tactic| view_leaf) => `(tactic| first
    | with_reducible exact Closed.pure _
    | with_reducible exact ViewK.ub _
    | with_reducible exact ViewK.unsupported _
    | with_reducible exact ViewK.throwIllFormed _
    | with_reducible exact ViewK.throw _
    | with_reducible exact ViewK.get
    | with_reducible exact ViewK.getMem
    | with_reducible exact ViewK.memRead
    | with_reducible exact ViewK.liftExcept
    | with_reducible exact ViewK.chooseInt
    | with_reducible exact ViewK.chooseEnv
    | ((with_reducible refine ViewK.modify ?_) <;> (intro _; rfl)))

/-- Walk a `ViewK` goal on a `do` block (`wf_walk`). -/
macro "view_walk" : tactic => `(tactic| repeat' (first | view_struct | view_leaf))

/-! ## Values, constants and operands keep the view

The walk of `IR/CallKept/Ops.lean` (`keeps_constEval`, …) with `ViewK` for `Keeps`: these read the
memory and the address table, draw internal choices, throw, or mark a block escaped (`ptrtoint`'s
exposure: a flag, not a record, `infoOf_escape`). -/

section
variable {w : Who} {α : Type}


theorem viewK_fixedR {p : PPtr} : ViewK _ p.fixedR := by
  unfold PPtr.fixedR; view_walk

theorem viewK_applyLeaf (md : ValMd) (v : Val) : ViewK _ (md.applyLeaf v) := by
  unfold ValMd.applyLeaf
  repeat' (first
    | view_struct
    | with_reducible exact viewK_fixedR
    | view_leaf)

theorem viewK_applyPoison (md : ValMd) (v : Val) : ViewK _ (md.applyPoison v) := by
  unfold ValMd.applyPoison
  split
  · exact (ViewK.mapM_list fun _ => viewK_applyLeaf _ _).bind fun _ => Closed.pure _
  · exact viewK_applyLeaf _ _

theorem viewK_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    ViewK _ (checkDerefBytes what attr p n) := by
  rw [checkDerefBytes_mem]; exact ViewK.memRead

theorem viewK_checkR {p : Ptr} {n a : Nat} {acc : Mem.Access} : ViewK _ (checkR p n a acc) := by
  rw [checkR_mem]; exact ViewK.memRead

/-- A pointer's resolution at its use (`PPtr.resolveR`): record requests and a state read. -/
theorem viewK_resolveR {p : PPtr} {n al : Nat} {c : Bool} : ViewK _ (p.resolveR n al c) := by
  unfold PPtr.resolveR; view_walk

theorem viewK_resolveP {p : PPtr} {n : Nat} {c : Bool} : ViewK _ (p.resolveP n c) := by
  unfold PPtr.resolveP
  repeat' (first | view_struct | with_reducible exact viewK_resolveR | view_leaf)

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_resolveR)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_resolveP)

theorem wfK_resolveR {p : PPtr} {n al : Nat} {c : Bool} : WfK _ (p.resolveR n al c) := by
  unfold PPtr.resolveR; wf_walk

theorem wfK_resolveP {p : PPtr} {n : Nat} {c : Bool} : WfK _ (p.resolveP n c) := by
  unfold PPtr.resolveP
  repeat' (first | wf_struct | with_reducible exact wfK_resolveR | wf_leaf)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_resolveR)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_resolveP)

/-- `ptrtoint`'s exposure through the record request `expose` (`exposeR`): at `Mem` it is
`StG.expose` (`exposeR_mem`). -/
theorem viewK_exposeR {q : Ptr} : ViewK _ (exposeR q) := by
  rw [exposeR_mem]; exact ViewK.expose q

/-- The record reads are leaves of every `ViewK` walk below. -/
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkR)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_exposeR)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_fixedR)

theorem viewK_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    ViewK _ (checkAttrs what a v) := by
  unfold checkAttrs
  repeat' (first
    | view_struct
    | with_reducible exact viewK_applyPoison _ _
    | with_reducible exact viewK_checkDerefBytes _ _ _ _
    | view_leaf)

/-! ## Values -/

theorem viewK_asInt {w : Nat} {v : Val} : ViewK _ (Val.asInt (m := M) w v) := by
  unfold Val.asInt; view_walk

theorem viewK_asIntLanes {w : Nat} {v : Val} : ViewK _ (Val.asIntLanes (m := M) w v) := by
  unfold Val.asIntLanes
  repeat' (first
    | view_struct
    | with_reducible exact viewK_asInt
    | view_leaf)

theorem viewK_asPtr {v : Val} : ViewK _ (Val.asPtr (m := M) v) := by
  unfold Val.asPtr; view_walk

theorem viewK_asVec {v : Val} : ViewK _ (Val.asVec (m := M) v) := by
  unfold Val.asVec; view_walk

theorem viewK_getDefined {w : Nat} {why : String} {x : PVal w} :
    ViewK _ (PVal.getDefined (m := M) why x) := by
  unfold PVal.getDefined
  repeat' (first
    | view_struct
    | with_reducible exact ViewK.throwThe _
    | view_leaf)

theorem viewK_asCond {w : Nat} {why : String} {c : Val} : ViewK _ (Val.asCond (m := M) w why c) := by
  unfold Val.asCond
  repeat' (first
    | view_struct
    | with_reducible exact viewK_asInt
    | with_reducible exact viewK_getDefined
    | view_leaf)

theorem viewK_asIdx {v : Val} : ViewK _ (Val.asIdx v) := by
  unfold Val.asIdx; view_walk

theorem viewK_opRun {w : Nat} {op : IBinOp} {fl : IFlags} {a b : PVal w} :
    ViewK _ (op.run (m := M) fl a b) := by
  unfold IBinOp.run
  repeat' (first
    | view_struct
    | with_reducible exact ViewK.throwThe _
    | view_leaf)

theorem viewK_runLanes {w : Nat} {op : IBinOp} {fl : IFlags} {as bs : List (PVal w)} :
    ViewK _ (op.runLanes (m := M) fl as bs) := by
  unfold IBinOp.runLanes
  repeat' (first
    | view_struct
    | with_reducible exact ViewK.throwThe _
    | view_leaf)

theorem viewK_binOp {op : IBinOp} {fl : IFlags} {w : Nat} {a b : Val} :
    ViewK _ (Val.binOp (m := M) op fl w a b) := by
  unfold Val.binOp
  repeat' (first
    | view_struct
    | with_reducible exact viewK_asIntLanes
    | with_reducible exact viewK_asInt
    | with_reducible exact viewK_opRun
    | with_reducible exact viewK_runLanes
    | view_leaf)

theorem viewK_valCast {op : CastOp} {fl : CastFlags} {w v : Nat} {a : Val} :
    ViewK _ (Val.cast (m := M) op fl w v a) := by
  unfold Val.cast
  repeat' (first
    | view_struct
    | with_reducible exact viewK_asIntLanes
    | with_reducible exact viewK_asInt
    | view_leaf)

theorem viewK_bitLanes {w : Nat} {v : Val} : ViewK _ (Val.bitLanes w v) := by
  unfold Val.bitLanes
  repeat' (first
    | view_struct
    | with_reducible exact viewK_asInt
    | view_leaf)

theorem viewK_asBytes {v : Val} : ViewK _ (Val.asBytes (m := M) v) := by
  unfold Val.asBytes; view_walk

theorem viewK_byteResolveR {b : Byte} : ViewK _ b.resolveR := by
  unfold Byte.resolveR; view_walk

theorem viewK_bytesResolveR {bs : List Byte} : ViewK _ (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; exact ViewK.mapM_list fun _ => viewK_byteResolveR

theorem viewK_bytesCastR {t : Ty} {bs : List Byte} : ViewK _ (Bytes.castR t bs) := by
  unfold Bytes.castR
  repeat' (first
    | view_struct
    | with_reducible exact viewK_bytesResolveR
    | view_leaf)

theorem viewK_bitcastLanesVal {src dst : Ty} {v : Val} : ViewK _ (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal
  repeat' (first
    | view_struct
    | with_reducible exact viewK_bitLanes
    | view_leaf)

theorem viewK_bitcastVal {src dst : Ty} {v : Val} : ViewK _ (bitcastVal src dst v) := by
  unfold bitcastVal
  repeat' (first
    | view_struct
    | with_reducible exact viewK_bitcastLanesVal
    | with_reducible exact viewK_asBytes
    | with_reducible exact viewK_bytesCastR
    | view_leaf)

theorem viewK_addrR {p : PPtr} : ViewK _ p.addrR := by
  unfold PPtr.addrR; view_walk

theorem viewK_castR {d : AddrSpace} {p : PPtr} : ViewK _ (p.castR d) := by
  unfold PPtr.castR
  repeat' (first
    | view_struct
    | with_reducible exact viewK_fixedR
    | view_leaf)

theorem viewK_toIntR {b : Nat} {p : PPtr} : ViewK _ (p.toIntR b) := by
  unfold PPtr.toIntR
  repeat' (first
    | view_struct
    | with_reducible exact viewK_addrR
    | view_leaf)

/-- An `inttoptr`'s stamp (`PPtr.stampR`): a state read. -/
theorem viewK_stampR {p : PPtr} : ViewK _ (p.stampR) := by
  unfold PPtr.stampR; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_stampR)

theorem viewK_castVal {op : CastOp} {fl : CastFlags} {src dst : Ty} {v : Val} :
    ViewK _ (castVal op fl src dst v) := by
  unfold castVal
  repeat' (first
    | view_struct
    | with_reducible exact viewK_toIntR
    | with_reducible exact viewK_castR
    | with_reducible exact viewK_bitcastVal
    | with_reducible exact viewK_asPtr
    | with_reducible exact viewK_asVec
    | with_reducible exact viewK_asInt
    | with_reducible exact viewK_asIntLanes
    | with_reducible exact viewK_valCast
    | with_reducible exact ViewK.expose _
    | view_leaf)

theorem viewK_gepWalk : ∀ (t : Ty) (is : List Int), ViewK _ (gepWalk t is)
  | _, [] => by unfold gepWalk; view_walk
  | .arr _ e, i :: is => by
    unfold gepWalk
    exact (viewK_gepWalk e is).bind fun _ => Closed.pure _
  | .vec _ e, i :: is => by
    unfold gepWalk
    exact (viewK_gepWalk e is).bind fun _ => Closed.pure _
  | .struct p fs, i :: is => by
    unfold gepWalk
    split
    · split
      · exact (viewK_gepWalk _ is).bind fun _ => Closed.pure _
      · exact ViewK.throwIllFormed _
    · exact ViewK.throwIllFormed _
  | .int _, _ :: _ | .byte _, _ :: _ | .fp _, _ :: _ | .ptr _, _ :: _ | .void, _ :: _ => by
    unfold gepWalk; view_walk

theorem viewK_gepTerms {t : Ty} {is : List Int} : ViewK _ (gepTerms t is) := by
  unfold gepTerms
  repeat' (first
    | view_struct
    | with_reducible exact viewK_gepWalk _ _
    | view_leaf)

theorem viewK_blockSize? {b : BlockId} : ViewK _ (blockSize? b) := by
  unfold blockSize?; view_walk

theorem viewK_blockAddr? {b : BlockId} : ViewK _ (blockAddr? b) := by
  unfold blockAddr?; view_walk

theorem viewK_gep {fl : GepFlags} {t : Ty} {base : PPtr} {idxs : List ((w : Nat) × PVal w)}
    {as : AddrSpace} : ViewK _ (LLVM2Lean.IR.gep fl t base idxs as) := by
  unfold LLVM2Lean.IR.gep
  repeat' (first
    | view_struct
    | with_reducible exact viewK_gepTerms
    | with_reducible exact viewK_blockSize?
    | with_reducible exact viewK_blockAddr?
    | view_leaf)

theorem viewK_addrOf {what : String} {p : Option Ptr} : ViewK _ (addrOf what p) := by
  unfold addrOf; view_walk

/-- An `inttoptr` result's resolved contributor (`provRes`): address table and record reads. -/
theorem viewK_provRes {ρ : Env} {sl : I2PSlice} {v : Val} : ViewK _ (provRes ρ sl v) := by
  unfold provRes
  repeat' (first
    | view_struct
    | with_reducible exact ViewK.getAddrs
    | view_leaf)

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_provRes)

mutual
theorem viewK_constEval : ∀ c : Const, ViewK _ c.eval
  | .int _ _ => by unfold Const.eval; view_walk
  | .poison _ => by unfold Const.eval; view_walk
  | .undef _ => by unfold Const.eval; view_walk
  | .null _ => by unfold Const.eval; view_walk
  | .zero _ => by unfold Const.eval; view_walk
  | .global _ _ => by
    unfold Const.eval
    exact ViewK.getAddrs.bind fun _ => viewK_addrOf
  | .func _ => by
    unfold Const.eval
    exact ViewK.getAddrs.bind fun _ => viewK_addrOf
  | .extern _ => by
    unfold Const.eval
    exact ViewK.getAddrs.bind fun _ => viewK_addrOf
  | .blockaddr _ _ => by
    unfold Const.eval
    exact ViewK.getAddrs.bind fun _ => viewK_addrOf
  | .vec _ cs => by
    unfold Const.eval
    exact (viewK_constEvalList cs).bind fun _ => Closed.pure _
  | .arr _ cs => by
    unfold Const.eval
    exact (viewK_constEvalList cs).bind fun _ => Closed.pure _
  | .struct _ cs => by
    unfold Const.eval
    exact (viewK_constEvalList cs).bind fun _ => Closed.pure _
  | .bin _ _ _ a b => by
    unfold Const.eval
    exact (viewK_constEval a).bind fun _ => (viewK_constEval b).bind fun _ => viewK_binOp
  | .cast _ _ _ _ c => by
    unfold Const.eval
    exact (viewK_constEval c).bind fun _ => viewK_castVal.bind fun _ => viewK_provRes
  | .gep _ _ base idxs => by
    unfold Const.eval
    refine (viewK_constEval base).bind fun _ => viewK_asPtr.bind fun _ => ?_
    refine (viewK_constEvalList idxs).bind fun _ =>
      (ViewK.mapM_list fun _ => viewK_asIdx).bind fun _ => ?_
    refine viewK_gep.bind fun _ => ?_
    view_walk
theorem viewK_constEvalList : ∀ cs : List Const, ViewK _ (Const.evalList cs)
  | [] => by unfold Const.evalList; view_walk
  | c :: cs => by
    unfold Const.evalList
    exact (viewK_constEval c).bind fun _ => (viewK_constEvalList cs).bind fun _ => Closed.pure _
end

theorem viewK_opdEval {ρ : Env} {o : Opd} : ViewK _ (o.eval ρ) := by
  unfold Opd.eval
  split
  · view_walk
  · exact viewK_constEval _

theorem viewK_opdEvalList {ρ : Env} {os : List Opd} : ViewK _ (Opd.evalList ρ os) := by
  unfold Opd.evalList
  exact ViewK.mapM_list fun _ => viewK_opdEval

end

/-! ## Leaving a function, the environment step's pieces, module initialisation -/

section
variable {w : Who}

/-- **Leaving a function's memory frame** (`popFrame`, `Mem.Wf.popFrame`). -/
theorem wfK_popFrameM : WfK Unit (IR.popFrame : M Unit) := by
  rw [popFrame_mem]
  exact WfK.bind (WfK.memWrite fun _ _ h hm => h.popFrame hm) fun _ => WfK.modify fun _ => rfl

/-- **The exit check of a variadic definition** (`vaExit`): reads the state, may fail. -/
theorem wfK_vaExit (fn : Func) : WfK Unit (vaExit fn : M Unit) := by
  unfold vaExit; wf_walk

/-- **A call's note of a variadic definition's extra arguments** (`vaNoteCall`): the caller's
activation only. -/
theorem wfK_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    WfK Unit (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_vaExit _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_vaNoteCall _ _ _)

/-- **Leaving a function** (`leave`): its parameters' ends (`wfK_exitParams`), then the pop. -/
theorem wfK_leave (fn : Func) (ρ : Env) (r : Ret) : WfK StepRes (leave fn ρ r : M StepRes) := by
  unfold leave
  repeat' (first
    | with_reducible exact wfK_exitParams _ _ _ _ _
    | with_reducible exact wfK_popFrameM
    | wf_struct
    | wf_leaf)

/-- **The environment's checks of one block's accesses** (`checkEnvAccess`): no memory write. -/
theorem wfK_checkEnvAccess {b : BlockId} {runs : List (Nat × Nat)} {cands : List (List Root)}
    {write : Bool} {full : List (List Root)} :
    WfK Unit (checkEnvAccess b runs cands write full : M Unit) := by
  unfold checkEnvAccess; simp only [checkForeign_mem, HeapReg.foreignAccess_mem, pure_bind]; wf_walk

/-- **An environment read** (`checkEnvRead`): no memory write. -/
theorem wfK_checkEnvRead {s₁ : St} {b : BlockId} {size : Nat} {cands full : List (List Root)} :
    WfK Unit (checkEnvRead s₁ b size cands full : M Unit) := by
  unfold checkEnvRead; simp only [checkForeign_mem]
  repeat' (first | wf_struct | with_reducible exact wfK_checkEnvAccess | wf_leaf)

/-- **The reads of an environment step** (`checkEnvReads`): no memory write. -/
theorem wfK_checkEnvReads {s : St} {eff : MemEffects} {params : List ParamAttrs}
    {args : List Val} {loads : List Ptr} {after : Mem} :
    WfK Unit (checkEnvReads s eff params args loads after : M Unit) := by
  unfold checkEnvReads
  repeat' (first | wf_struct | with_reducible exact wfK_checkEnvRead | wf_leaf)

/-- **The environment step's judgement and record** (`checkEnvStep`): its one memory write is the
fragment marks (`Mem.Wf.markEnvFrags`). -/
theorem wfK_checkEnvStep {a : FnAttrs} {params : List ParamAttrs} {args : List Val}
    {before after : Mem} : WfK Unit (checkEnvStep a params args before after : M Unit) := by
  unfold checkEnvStep
  simp only [HeapReg.freeNote_mem, HeapReg.envNote_mem, pure_bind]
  repeat' (first
    | wf_struct
    | with_reducible exact wfK_checkEnvAccess
    | with_reducible exact wfK_checkEnvReads
    | ((with_reducible refine WfK.memWrite_ok ?_) <;> (intro mm h; exact h.markEnvFrags _))
    | wf_leaf)

/-- `chooseEnvs n` draws `n` answers. Sound's `ST.chooseEnvs` (`IR/Sound/Mem.lean`) is the same
triple; CallKept does not import Sound's modules above its logic (sibling layers, 11.6 in
`scripts/layers.py`). -/
theorem st_chooseEnvs {P : St → Prop} (hb : ∀ s, P s → P (HasTicks.bump s .env)) :
    ∀ n, ST P (IR.chooseEnvs n : M (List Nat)) (fun l s => l.length = n ∧ P s)
  | 0 => by unfold IR.chooseEnvs; exact Sound.ST.pure _ fun _ h => ⟨rfl, h⟩
  | n + 1 => by
    unfold IR.chooseEnvs
    refine (ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ hb s₀ h).bind fun c => ?_
    exact (st_chooseEnvs hb n).bind fun l =>
      Sound.ST.pure _ fun _ ⟨h1, h2⟩ => ⟨by simp [h1], h2⟩

/-- **The C++ runtime's havoc of thrown values** (`envExcEffects`): one answer per byte of
`[hdrSize, size)` of each exception object it reaches, so each answer list ends within its block
(`Mem.Wf.havocBlock`). -/
theorem wfK_envExcEffects (a : FnAttrs) (args frags : List BlockId) (lim : Option Nat) :
    WfK Unit (envExcEffects a args frags lim : M Unit) := by
  unfold envExcEffects
  refine KT.bind (R := fun mm _ => mm.Wf)
    (KT.conseq KT.getMem (fun _ h => h) fun _ _ h => h.1 ▸ h.2) fun mm => ?_
  refine KT.intro fun _ hmm => ?_
  refine KT.any_bind fun s => ?_
  generalize excBlocks mm s.eh args = bs
  refine KT.any_bind fun _ => ?_
  refine KT.bind (R := fun ans _ => ListRel (fun n (cs : List Nat) => cs.length = n)
      (bs.map fun b => mm.sizeOf b - Eh.hdrSize) ans)
    (ST.toKT ((ST.mapM_list (fun _ => True) (fun n (cs : List Nat) => cs.length = n)
      fun n _ => st_chooseEnvs (P := fun _ => True) (fun _ _ => trivial) n).conseq
        (fun _ _ => trivial) fun _ _ h => h.1)) fun ans => ?_
  refine KT.setMem fun _ hans => (Mem.Wf.foldl_inv (fun m' : Mem => m'.Wf ∧ m'.blocks = mm.blocks)
    _ ⟨hmm, rfl⟩ fun m' x hx hm' => ?_).1
  obtain ⟨b, cs⟩ := x
  have hlen : cs.length = mm.sizeOf b - Eh.hdrSize := by
    have hx' : (mm.sizeOf b - Eh.hdrSize, cs) ∈
        (bs.map fun b => mm.sizeOf b - Eh.hdrSize).zip ans := by
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(b, cs), hx, rfl⟩
    exact ListRel.mem_zip hans hx'
  dsimp only
  split
  · cases hcs : cs with
    | nil => exact hm'
    | cons c cs' =>
      have hpos : Eh.hdrSize < mm.sizeOf b := by
        have : 0 < cs.length := by rw [hcs]; simp
        omega
      cases hk : mm.meta? b with
      | none => simp [Mem.sizeOf, hk] at hpos
      | some k =>
        have hsz : mm.sizeOf b = k.size := by simp [Mem.sizeOf, hk]
        have hk' : m'.meta? b = some k := by simpa [Mem.meta?, hm'.2] using hk
        rw [← hcs]
        refine ⟨Mem.Wf.havocBlock hm'.1 hk' (by omega), ?_⟩
        rw [(Mem.havocBlock_blocks ..).1]; exact hm'.2
  · exact hm'

/-- **The environment's write of the `errno` object** (`envErrnoEffect`): one answer per byte of
the block, so the answer list ends within it (`Mem.Wf.havocBlock`). -/
theorem wfK_envErrnoEffect (a : FnAttrs) : WfK Unit (envErrnoEffect a : M Unit) := by
  unfold envErrnoEffect
  refine KT.bind (R := fun mm _ => mm.Wf)
    (KT.conseq KT.getMem (fun _ h => h) fun _ _ h => h.1 ▸ h.2) fun mm => ?_
  refine KT.intro fun _ hmm => ?_
  refine KT.any_bind fun s => ?_
  generalize (s.addrs.errno.map (·.blk)).toList = bs
  refine KT.bind (R := fun ans _ => ListRel (fun n (cs : List Nat) => cs.length = n)
      (bs.map mm.sizeOf) ans)
    (ST.toKT ((ST.mapM_list (fun _ => True) (fun n (cs : List Nat) => cs.length = n)
      fun n _ => st_chooseEnvs (P := fun _ => True) (fun _ _ => trivial) n).conseq
        (fun _ _ => trivial) fun _ _ h => h.1)) fun ans => ?_
  refine KT.setMem fun _ hans => (Mem.Wf.foldl_inv (fun m' : Mem => m'.Wf ∧ m'.blocks = mm.blocks)
    _ ⟨hmm, rfl⟩ fun m' x hx hm' => ?_).1
  obtain ⟨b, cs⟩ := x
  have hlen : cs.length = mm.sizeOf b := by
    have hx' : (mm.sizeOf b, cs) ∈ (bs.map mm.sizeOf).zip ans := by
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(b, cs), hx, rfl⟩
    exact ListRel.mem_zip hans hx'
  dsimp only
  split
  · cases hcs : cs with
    | nil => exact hm'
    | cons c cs' =>
      have hpos : 0 < mm.sizeOf b := by
        have : 0 < cs.length := by rw [hcs]; simp
        omega
      cases hk : mm.meta? b with
      | none => simp [Mem.sizeOf, hk] at hpos
      | some k =>
        have hsz : mm.sizeOf b = k.size := by simp [Mem.sizeOf, hk]
        have hk' : m'.meta? b = some k := by simpa [Mem.meta?, hm'.2] using hk
        rw [← hcs]
        refine ⟨Mem.Wf.havocBlock hm'.1 hk' (by omega), ?_⟩
        rw [(Mem.havocBlock_blocks ..).1]; exact hm'.2
  · exact hm'

/-- **The code blocks of module initialisation** (`allocCode`). -/
theorem wfK_allocCode (n : Nat) (u : Nat → Bool) : WfK _ (IR.allocCode n u : M _) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  repeat' (first
    | wf_struct
    | (with_reducible refine WfK.liftMem fun _ _ _ h hm => ?_
       exact h.alloc hm)
    | wf_leaf)

/-- **Module initialisation keeps `Mem.Wf`** (`initModule`): it allocates the globals' and the code
blocks (`Mem.Wf.alloc`) and writes the initialisers (`Mem.Wf.initGlobal`). -/
theorem wfK_initModule (m : Module) : WfK Unit (IR.initModule m : M Unit) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  repeat' (first
    | wf_struct
    | with_reducible exact wfK_allocCode _ _
    | with_reducible exact (viewK_constEval _).wfK
    | with_reducible exact WfK.chooseEnvs _
    | (with_reducible refine WfK.liftMem fun _ _ _ h hm => ?_
       exact h.alloc hm)
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       exact h.initGlobal hm)
    | wf_leaf)

/-- **The reference run's machine starts in `Mem.Wf`**: module initialisation from the empty
memory (`Mem.Wf.empty`) ends, if it returns, in a well-formed memory. -/
theorem wf_initModule_run (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (IR.initModule m : M Unit).run o { mem := Mem.empty } = .ret l (.ok (), s)) : s.mem.Wf := by
  have := (wfK_initModule (w := w) m).run (o := o) (s := { mem := Mem.empty }) Mem.Wf.empty
  rw [h] at this
  exact this

/-! ## The writes whose bound the site gives -/

/-- **The post-read poison of `z` lies inside its block**: the bound `z.size` is at most the size
of `z.blk` (`StG.unmarkedInits` takes it from the block's records). -/
def _root_.LLVM2Lean.IR.InitPz.InBlock (z : InitPz) (mm : Mem) : Prop :=
  ∃ k, mm.meta? z.blk = some k ∧ z.size ≤ k.size

/-- **The post-read poison of unmarked `initializes` bytes** (`poisonInits`, `CReq.poisonAt`). -/
theorem kt_poisonInits_wf (z : Option InitPz) :
    KT (fun s => s.mem.Wf ∧ ∀ z', z = some z' → z'.InBlock s.mem) (poisonInits z : M Unit)
      (fun _ s => s.mem.Wf) := by
  rcases z with _ | ⟨b, sz, offs, nr⟩
  · exact KT.pure _ fun _ h => h.1
  · cases nr with
    | none => exact KT.pure _ fun _ h => h.1
    | some w => exact KT.ub _

/-- **The `writable` store-back** (`CReq.storeBack`, `Mem.maskUnread`), its mask inside the block. -/
theorem kt_storeBack_wf (p : PPtr) (n : Nat) (ur : List Nat) :
    KT (fun s => s.mem.Wf ∧
        ∀ q : Ptr, p = .val q → ∀ y ∈ ur, ∃ k, s.mem.meta? q.blk = some k ∧ y < k.size)
      (LHeap.access w (.storeBack p n ur) : M Unit) (fun _ s => s.mem.Wf) := by
  simp only [access_mem, memAccess_storeBack]
  exact KT.memWrite fun _ ⟨h, hp⟩ _ hm => by cases hm; exact h.maskUnread hp

/-- **A copy's mask on its destination** (`CReq.maskCopied`, `Mem.maskCopied`), each masked offset
landing inside the destination's block. -/
theorem kt_maskCopied_wf (d s : PPtr) (ur : List Nat) :
    KT (fun st => st.mem.Wf ∧ ∀ d' s' : Ptr, d = .val d' → s = .val s' → ∀ y ∈ ur,
        ∃ k, st.mem.meta? d'.blk = some k ∧ d'.off.toNat + (y - s'.off.toNat) < k.size)
      (LHeap.access w (.maskCopied d s ur) : M Unit) (fun _ st => st.mem.Wf) := by
  simp only [access_mem, memAccess_maskCopied]
  exact KT.memWrite fun _ ⟨h, hp⟩ _ hm => by cases hm; exact h.maskCopied hp

end

/-! ## The steps at a call's ends keep the view

The callee's entry (`initFn`: its checks, `enterActive`, `pushAct`, `bindRoots`, the frame's push),
the caller's resumption after a return (`fnResume`: the charge given back, a `tail` call's reveal,
the result's checks, the jump of an `invoke`), and, at a function's end, the pop of a frame that
owns no block: none changes a cell or a record. The arguments' and parameters' ends do when they
are `byval`, `dead_on_*` or `initializes`; the lemmas below take the plain case. -/

section
variable {w : Who}

/-- Two memories with the same blocks and bytes have the same view. -/
theorem view_of_same {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.contents = m.contents) :
    cellOf m' = cellOf m ∧ infoOf m' = infoOf m := by
  constructor <;> funext l <;> simp [cellOf, infoOf, Mem.meta?, hb, hc]

/-- **The push of a defined function's frame and its charge** (`Mem.pushFrameB`). -/
theorem viewK_pushFrameB (cfg : SemCfg) (f : Nat) :
    ViewK Unit (IR.memWrite (·.pushFrameB cfg f) : M Unit) :=
  ViewK.memWrite fun mm mm' h hm => by
    refine ⟨h.pushFrameB hm, ?_⟩
    unfold Mem.pushFrameB Mem.charge at hm
    split at hm
    · cases hm; exact view_of_same rfl rfl
    · cases hm

theorem viewK_func? (m : Module) (f : FnId) : ViewK _ (m.func? f : M _) := by
  unfold Module.func?; view_walk

theorem viewK_decl? (m : Module) (d : DeclId) : ViewK _ (m.decl? d : M _) := by
  unfold Module.decl?; view_walk

theorem viewK_enterActive (m : Module) (f : FnId) : ViewK Unit (enterActive m f : M Unit) := by
  unfold enterActive
  repeat' (first
    | view_struct
    | with_reducible exact viewK_func? _ _
    | view_leaf)

theorem viewK_pushAct (a : FnAttrs) : ViewK Unit (pushAct a : M Unit) := by
  unfold pushAct; view_walk

theorem viewK_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) : ViewK _ (bindRoots cfg eff ps args : M _) := by
  unfold bindRoots; view_walk

/-- **Entering a defined function keeps the view** (`initFn`), on every path. -/
theorem viewK_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    ViewK FnFrame (initFn cfg m f args site : M FnFrame) := by
  unfold initFn
  simp only [access_mem, memAccess_pushFrame]
  repeat' (first
    | with_reducible exact viewK_func? _ _
    | with_reducible exact viewK_checkAttrs _ _ _
    | with_reducible exact viewK_enterActive _ _
    | with_reducible exact viewK_pushAct _
    | with_reducible exact viewK_bindRoots _ _ _ _
    | with_reducible exact viewK_pushFrameB _ _
    | view_struct
    | view_leaf)

/-- **Entering a variadic definition keeps the view** (`vaInit`): the note taken, the `byval`
copies read, `initFn`, the layout recorded on the activation; no cell or record changes. -/
theorem viewK_vaTakeCall :
    ViewK (Option (List (Ty × Option (Nat × Nat)))) (vaTakeCall : M _) := by
  unfold vaTakeCall; view_walk

theorem viewK_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    ViewK VaPrep (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep
  repeat' (first
    | with_reducible exact viewK_asPtr
    | view_struct
    | view_leaf)

theorem viewK_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    ViewK FnFrame (vaInit cfg m f args site : M FnFrame) := by
  unfold vaInit
  repeat' (first
    | with_reducible exact viewK_func? _ _
    | with_reducible exact viewK_vaTakeCall
    | with_reducible exact viewK_vaPrep _ _ _
    | with_reducible exact viewK_initFn _ _ _ _ _
    | view_struct
    | view_leaf)

/-- **A call's start keeps the view** (`init`): a defined function's entry, or an environment
frame, which pushes no memory frame. -/
theorem viewK_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    ViewK CallFrame (IR.init cfg m c : M CallFrame) := by
  unfold IR.init
  repeat' (first
    | with_reducible exact viewK_func? _ _
    | with_reducible exact viewK_decl? _ _
    | with_reducible exact viewK_initFn _ _ _ _ _
    | with_reducible exact viewK_vaInit _ _ _ _ _
    | view_struct
    | view_leaf)

theorem viewK_checkDeref {what : String} {deref orNull : Nat} {v : Val} {as : List ParamAttrs}
    {pend : Bool} : ViewK _ (checkDeref what deref orNull v as pend : M _) := by
  unfold checkDeref
  repeat' (first
    | view_struct
    | with_reducible exact viewK_checkDerefBytes _ _ _ _
    | view_leaf)

theorem viewK_checkAttrsAll {what : String} {as : List ParamAttrs} {md : ValMd} {v : Val}
    {pend : Bool} : ViewK Val (checkAttrsAll what as md v pend : M Val) := by
  unfold checkAttrsAll
  repeat' (first
    | view_struct
    | with_reducible exact viewK_applyPoison _ _
    | with_reducible exact viewK_checkDeref
    | view_leaf)

/-- An argument whose end at a normal return changes no memory: no `byval` copy, no memory left
dead on return (`dead_on_unwind` is read only by an unwinding call's end). -/
def PlainEnd (a : ParamAttrs) : Prop :=
  a.byval = none ∧ a.deadExtent false = none

/-- **The returned arguments' checks of a call whose arguments end plainly**
(`checkReturnedArgs`). -/
theorem viewK_checkReturnedArgs {ret : Ty} {v : Val} :
    ∀ (args : List Arg) (xs : List Val), (∀ a ∈ args, PlainEnd a.attrs) →
      ViewK Unit (checkReturnedArgs ret v args xs : M Unit)
  | [], _, _ => by unfold checkReturnedArgs; view_walk
  | _ :: _, [], _ => by unfold checkReturnedArgs; view_walk
  | ⟨t, o, a⟩ :: as, x :: xs, h => by
    obtain ⟨hb, hd⟩ := h _ (List.mem_cons_self ..)
    dsimp only at hb hd
    have hx : (argAtExit a false x : M Unit) = pure () := by
      unfold argAtExit; simp [hb, hd, ParamAttrs.siteExtent]
    unfold checkReturnedArgs
    rw [hx]
    repeat' (first
      | exact viewK_checkReturnedArgs as xs fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
      | view_struct
      | view_leaf)

/-- **A returned call's result** (`callResult`), its arguments ending plainly. -/
theorem viewK_callResult {c : Call} {callee : ParamAttrs} {args : List Val} {v : Val}
    {late : CalleeLate} (h : ∀ a ∈ c.args, PlainEnd a.attrs) :
    ViewK Val (callResult c callee args v late : M Val) := by
  unfold callResult
  repeat' (first
    | with_reducible exact viewK_checkReturnedArgs _ _ h
    | with_reducible exact viewK_checkAttrsAll
    | view_struct
    | view_leaf)

/-- **A `byval` copy hidden or revealed** (`Mem.setHidden`): a flag, not a record. -/
theorem viewK_setHidden (b : BlockId) (hd : Bool) :
    ViewK Unit (IR.memWrite fun mm => .ok (mm.setHidden b hd) : M Unit) :=
  ViewK.memWrite fun mm _ h hm => by
    cases hm
    exact ⟨h.setHidden, by
      rw [Mem.setHidden, cellOf_modifyMeta mm b (f := fun k => { k with hidden := hd }) fun _ => rfl],
      by rw [Mem.setHidden, infoOf_modifyMeta mm b (f := fun k => { k with hidden := hd })
        fun _ => rfl]⟩

/-- **The mark of the hide LLVM exploits** (`Mem.setNoModRef`): a flag, not a record. -/
theorem viewK_setNoModRef (bs : List BlockId) (v : Bool) :
    ViewK Unit (IR.memWrite fun mm => .ok (mm.setNoModRef bs v) : M Unit) :=
  ViewK.memWrite fun mm _ h hm => by
    cases hm
    exact ⟨h.setNoModRef, cellOf_setNoModRef mm bs v, infoOf_setNoModRef mm bs v⟩

/-- **The marks of a `tail` call's hide or reveal** (`markNoModRef`): it reads the state, then sets
flags. -/
theorem viewK_markNoModRef (hd : Bool) : ViewK Unit (markNoModRef hd : M Unit) := by
  unfold markNoModRef
  simp only [access_mem, memAccess_setNoModRef]
  repeat' (first
    | with_reducible exact ViewK.get
    | with_reducible exact viewK_setNoModRef _ _
    | view_struct
    | view_leaf)

/-- **A `tail` call's hide or reveal** (`hideFrame`): `hidden` flags, not records. -/
theorem viewK_hideFrame (fn : Func) (ρ : Env) (hd : Bool) :
    ViewK Unit (hideFrame fn ρ hd : M Unit) := by
  unfold hideFrame hideByval
  simp only [access_mem, memAccess_setFrameHidden, memAccess_setHidden]
  repeat' (first
    | (with_reducible refine ViewK.memWrite fun mm mm' h hm => ?_
       cases hm
       exact ⟨h.setFrameHidden _, cellOf_setFrameHidden _ _, infoOf_setFrameHidden _ _⟩)
    | with_reducible exact viewK_setHidden _ _
    | with_reducible exact viewK_markNoModRef _
    | view_struct
    | view_leaf)

/-- **The copies' charge given back** (`releaseCopies`). -/
theorem viewK_releaseCopies (n : Nat) : ViewK Unit (releaseCopies n : M Unit) := by
  unfold releaseCopies
  simp only [stackWrite_uncharge]
  view_walk
  exact ViewK.memWrite fun mm mm' h hm => by
    cases hm
    exact ⟨⟨h.nonnull, h.contents, h.owned, h.unique, h.placed.of_blocks rfl⟩, view_of_same rfl rfl⟩

theorem viewK_blockQ {fn : Func} {l : Label} : ViewK _ (fn.block? l : M _) := by
  unfold Func.block?; view_walk

theorem viewK_takeJump {fn : Func} {fr : FnFrame} {ρ : Env} {visible pushed : List Val} {j : Jump} :
    ViewK _ (takeJump fn fr ρ visible pushed j : M _) := by
  unfold takeJump
  exact viewK_blockQ.bind fun _ => viewK_opdEvalList.bind fun _ => Closed.pure _

/-- **A `tail` `va_start`'s tag check** (`vaTailTag`): a hide, a check, a reveal. -/
theorem viewK_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    ViewK Unit (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag
  repeat' (first
    | with_reducible exact viewK_hideFrame _ _ _
    | view_struct
    | view_leaf)

/-- **The caller's resumption after a return keeps the view** (`fnResume … (.ret v)`), the call's
arguments ending plainly: the charge given back, a `tail` call's reveal, the result's checks, and
the continued frame (an `invoke`'s jump). -/
theorem viewK_fnResume_ret (m : Module) (fr : FnFrame) (v : Val)
    (h : ∀ a ∈ fr.site.args, PlainEnd a.attrs) :
    ViewK _ (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) := by
  unfold fnResume
  repeat' (first
    | with_reducible exact viewK_releaseCopies _
    | with_reducible exact viewK_func? _ _
    | with_reducible exact viewK_hideFrame _ _ _
    | with_reducible exact viewK_callResult h
    | with_reducible exact viewK_takeJump
    | view_struct
    | view_leaf)

end

/-! ## Local triples of the steps at a call's ends -/

section
variable {w : Who}
open FVM.Memory MProp

/-- The view of a memory is its cells and records. -/
theorem view_eq_of {m m' : Mem} (hc : cellOf m' = cellOf m) (hi : infoOf m' = infoOf m) :
    Memory.view m' = Memory.view m := by
  show (⟨Frag.view (cellOf m'), Frag.view (infoOf m')⟩ :
      Memory.Res BlockId (BlockId × Nat) (Option Byte) Live) =
    ⟨Frag.view (cellOf m), Frag.view (infoOf m)⟩
  rw [hc, hi]

/-- **A local triple from a whole-state one, for a step that keeps the view from the states of its
precondition** (`LTriple.ofPres` for a step that may change the memory but not what an owned
assertion reads): the frame `F` and every caller's frame are kept, on returns and on errors. -/
theorem ltripleL_ofViewOn {α : Type} {x : M α} {Φ : SemM.Assn St Event}
    {Ψ : α → SemM.Assn St Event} {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple x Φ Ψ (EΦ, D))
    (hx : ∀ s₀, Triple x (fun o s hi => (Φ o s hi ∧ s.mem.Wf) ∧ s = s₀)
      (fun _ _ s _ => ViewAt s₀.mem s) (fun _ s _ => ViewAt s₀.mem s, DivPost.partial))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL x (fun o s hi r => Φ o s hi ∧ F r) (fun v o s hi r => Ψ v o s hi ∧ F r)
      (fun e s hi r => EΦ e s hi ∧ F r) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦ, hF⟩ => ?_⟩
  have hw := ht.le_wp o s hi hΦ
  have hv := (hx s).le_wp o s hi ⟨⟨hΦ, hwf⟩, rfl⟩
  change wp x _ (_, _) o s hi at hv
  rw [SemM.wp_eq] at hw hv ⊢
  revert hw hv
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a =>
      rintro hΨ ⟨hw', hc, hi'⟩
      refine ⟨hw', b, c, ?_, r₁, r₂, hr, hR, hΨ, hF⟩
      show Memory.Res.Join c b (Memory.view s'.mem)
      rw [view_eq_of hc hi']; exact hj
    | error e =>
      rintro hE ⟨hw', hc, hi'⟩
      refine ⟨hw', b, c, ?_, r₁, r₂, hr, hR, hE, hF⟩
      show Memory.Res.Join c b (Memory.view s'.mem)
      rw [view_eq_of hc hi']; exact hj
  | div t => exact fun hD _ => hD

/-- **A local triple from a whole-state one, for a step that keeps the view** (`ViewK`). -/
theorem ltripleL_ofViewK {α : Type} {x : M α} (hx : ViewK α x) {Φ : SemM.Assn St Event}
    {Ψ : α → SemM.Assn St Event} {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple x Φ Ψ (EΦ, D)) (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL x (fun o s hi r => Φ o s hi ∧ F r) (fun v o s hi r => Ψ v o s hi ∧ F r)
      (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewOn ht (fun s₀ => ⟨fun o s hi ⟨⟨_, hw⟩, hs⟩ =>
    (hx s₀.mem).le_wp o s hi ⟨hw, by subst hs; rfl, by subst hs; rfl⟩⟩) F

/-- **The begin: entering a defined function**, as a local triple (`initFn`: its checks, its
activation, its roots, its frame's push): any whole-state triple of it, with any owned frame. -/
theorem ltripleL_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs)
    {Φ : SemM.Assn St Event} {Ψ : FnFrame → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (initFn cfg m f args site : M FnFrame) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (initFn cfg m f args site : M FnFrame) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_initFn cfg m f args site) ht F

/-- **The begin of a call**, a defined function's or an environment frame's (`init`). -/
theorem ltripleL_init (cfg : SemCfg) (m : Module) (c : CallTarget)
    {Φ : SemM.Assn St Event} {Ψ : CallFrame → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (IR.init cfg m c : M CallFrame) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (IR.init cfg m c : M CallFrame) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_init cfg m c) ht F

/-- **The normal return, at the caller**: `fnResume` after the callee returned `v`, the call's
arguments ending plainly (no `byval` copy, no memory left dead), as a local triple. -/
theorem ltripleL_fnResume_ret (m : Module) (fr : FnFrame) (v : Val)
    (hplain : ∀ a ∈ fr.site.args, PlainEnd a.attrs)
    {Φ : SemM.Assn St Event} {Ψ : CallFrame ⊕ Ret → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) (fun o s hi r => Φ o s hi ∧ F r)
      (fun x o s hi r => Ψ x o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_fnResume_ret m fr v hplain) ht F

/-- **The normal return at the caller, from `callInst_kept`'s half** (`kt_fnResume_callKept`): the
caller's whole-state triple `ht` of the resume (its errors `EΦ` and its divergence `D` kept, so a
contract without UB composes), with the caller's relation `CallerSusp` at the suspension turned
into `CallKept` from the caller's global part `g` before the call instruction for a continued
frame, and any owned frame kept. -/
theorem ltripleL_fnResume_ret_callKept (m : Module) (fr : FnFrame) (v : Val) (g : Glob)
    (hplain : ∀ a ∈ fr.site.args, PlainEnd a.attrs)
    {Φ : SemM.Assn St Event} {Ψ : CallFrame ⊕ Ret → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret))
      (fun o s hi r => (Φ o s hi ∧ F r) ∧ CallerSusp m fr g (globOf s.mem))
      (fun x o s hi r => (Ψ x o s hi ∧ F r) ∧ ∀ cf, x = .inl cf → CallKept g (globOf s.mem))
      (fun e s hi r => EΦ e s hi ∧ F r) D :=
  (ltripleL_fnResume_ret m fr v hplain ht F).andTriple (kt_fnResume_callKept m fr (.ret v) g)

/-- **An unsatisfiable precondition**: a branch a contract excludes (an unwinding of a callee whose
contract only returns) needs no triple. -/
theorem ltripleL_of_false {β : Type} {x : M β}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : β → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hP : ∀ o s hi r, P o s hi r → False) : LTriple stL x P Q QE D := by
  intro R
  exact ⟨fun o s hi ⟨_, _, _, _, _, r₂, _, _, h⟩ => (hP o s hi r₂ h).elim⟩

/-- Popping a frame that owns no block (`TopFrameEmpty`, `IR/Sem/MemWf.lean`) keeps the view. -/
theorem view_popFrame {mm mm' : Mem} (ht : TopFrameEmpty mm) (h : mm.popFrame = .ok mm') :
    cellOf mm' = cellOf mm ∧ infoOf mm' = infoOf mm := by
  obtain ⟨fr, frs, hf, hb⟩ := ht
  unfold Mem.popFrame at h
  rw [hf] at h; cases h
  rw [hb]
  exact view_of_same rfl rfl

/-- **The return's pop** (`popFrame`) of a frame that owns no block, as a local triple: any
whole-state triple of it whose precondition says the innermost frame is empty. -/
theorem ltripleL_popFrame {Φ : SemM.Assn St Event} {Ψ : Unit → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (IR.popFrame : M Unit) Φ Ψ (EΦ, D))
    (hΦ : ∀ o s hi, Φ o s hi → TopFrameEmpty s.mem)
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (IR.popFrame : M Unit) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D := by
  refine ltripleL_ofViewOn ht (fun s₀ => ?_) F
  suffices T₀ : Triple (IR.popFrame : M Unit)
      (fun _ s _ => (TopFrameEmpty s.mem ∧ s.mem.Wf) ∧ s = s₀)
      (fun _ _ s _ => ViewAt s₀.mem s) (fun _ s _ => ViewAt s₀.mem s, DivPost.partial) from
    ⟨fun o s hi ⟨⟨hp, hw⟩, hs⟩ => T₀.le_wp o s hi ⟨⟨hΦ _ _ _ hp, hw⟩, hs⟩⟩
  rw [popFrame_mem]
  refine Triple.bind _ _ (fun _ _ s _ => ViewAt s₀.mem s) ?_ fun _ =>
    triple_of_run fun _ _ hs => hs
  refine Triple.bind _ _ (fun mm _ s _ => mm = s.mem ∧ ViewAt s₀.mem s ∧ TopFrameEmpty s.mem)
    (triple_of_run fun o s ⟨⟨hte, hw⟩, hs⟩ => ?_) fun mm => ?_
  · subst hs; exact ⟨rfl, ⟨hw, rfl, rfl⟩, hte⟩
  refine Triple.bind _ _ (fun mm' _ s _ => mm.popFrame = .ok mm' ∧ mm = s.mem ∧ ViewAt s₀.mem s ∧
      TopFrameEmpty s.mem) (triple_of_run fun _ s ⟨hm, hs, hte⟩ => ?_) fun mm' =>
    triple_of_run fun _ s ⟨hp, hm, hs, hte⟩ => ?_
  · cases hp : mm.popFrame <;> simp_all
  · subst hm
    obtain ⟨hc, hi⟩ := view_popFrame hte hp
    exact ⟨hs.1.popFrame hp, hc.trans hs.2.1, hi.trans hs.2.2⟩

end

/-! ### The memory steps around a call, for a walk (`lvcgen`)

A walk of `initFn`, `fnResume` or `leave` takes a memory-free step's whole-state spec through
`LTriple.ofPres` and these steps through their view (`ltripleL_ofViewK`): -/

section
variable {w : Who}
open FVM.Memory MProp

/-- The frame's push and charge (`Mem.pushFrameB`, `initFn`'s last step). -/
theorem ltripleL_pushFrameB (cfg : SemCfg) (f : Nat) {Φ : SemM.Assn St Event}
    {Ψ : Unit → SemM.Assn St Event} {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (IR.memWrite (·.pushFrameB cfg f) : M Unit) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (IR.memWrite (·.pushFrameB cfg f) : M Unit) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_pushFrameB cfg f) ht F

/-- A `tail` call's hide or reveal (`hideFrame`). -/
theorem ltripleL_hideFrame (fn : Func) (ρ : Env) (hd : Bool) {Φ : SemM.Assn St Event}
    {Ψ : Unit → SemM.Assn St Event} {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (hideFrame fn ρ hd : M Unit) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (hideFrame fn ρ hd : M Unit) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_hideFrame fn ρ hd) ht F

/-- The copies' charge given back (`releaseCopies`, `fnResume`'s first step). -/
theorem ltripleL_releaseCopies (n : Nat) {Φ : SemM.Assn St Event}
    {Ψ : Unit → SemM.Assn St Event} {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (releaseCopies n : M Unit) Φ Ψ (EΦ, D))
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (releaseCopies n : M Unit) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_releaseCopies n) ht F

end

end LLVM2Lean.IR.CallKept
