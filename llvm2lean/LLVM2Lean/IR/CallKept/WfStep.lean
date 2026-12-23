import LLVM2Lean.IR.CallKept.WfIntrinsic

/-!
# `Mem.Wf` across a frame's step and its resumption

The `WfK` walk of `fnStep` (`IR/CallKept/Step.lean`'s, with `WfK` for `Keeps`) and of the
resumption as the memory layer sees it (`fnResumeL`, `IR/CallKept/Steps.lean`), with the bounds of
the call's data flow threaded from the sites that compute them:

* **a call's arguments** (`wfK_evalCallArgs`): the check pass returns each argument with its bound
  (`ArgOK`, `kt_checkCallArgs`): a `byval` copy's bytes fit the copy and its source's post-read
  poison lies inside its block (`kt_abiByvalRead`, from `kt_checkRead_range`); a `writable`
  argument's store-back mask lies inside its block (`kt_abiStoreBack`: the mask is in the range
  `storeBackRead` read, `kt_storeBackRead_range`, which `abiCheck`'s `checkR` checked). The store-backs'
  checks and the copies' charge keep the bounds (they keep the blocks' sizes), and the write pass
  writes inside the blocks (`kt_makeCopies`: `Mem.Wf.allocCopy`, `kt_poisonInits_wf`,
  `kt_storeBack_wf`);
* **`beginCall`** (`wfK_beginCall`): an intrinsic's arguments have no `byval` copy, so its result's
  checks free none (`wfK_callResult_noByval`); **`allocaStep`**, **`fnStep`** (`wfK_fnStep`: an
  instruction and its post-read poison through `kt_instStep`);
* **the resumption through the layer** (`wfK_fnResumeL`): each `byval` copy's end is the layer's
  `freeCopy`, whose guard is the copy mark, and which ends the copy, dead, not freed
  (`Mem.Wf.freeCopyRun`); the landing pad's store into the exception object is a `store`
  (`wfK_setField`, `wfK_padFor`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound SemM

/-- What the write pass needs of an argument checked by the check pass: a copy's post-read poison
and a store-back's mask inside their blocks. -/
def ArgOK : ArgPre → Mem → Prop
  | .val _, _ => True
  | .copy n _ bs pz _, mm => bs.length ≤ n ∧ ∀ z, pz = some z → z.InBlock mm
  | .storeBack p _ mask, mm => ∀ y ∈ mask, ∃ k, mm.meta? p.blk = some k ∧ y < k.size
  | .refused _, _ => True

theorem ArgOK.sizes {x : ArgPre} {mm mm' : Mem} (h : ArgOK x mm) (hs : SizesKept mm mm') :
    ArgOK x mm' := by
  cases x with
  | val _ => trivial
  | copy _ _ _ pz _ => exact ⟨h.1, fun z hz => (h.2 z hz).sizes hs⟩
  | storeBack p _ mask =>
    intro y hy
    obtain ⟨k, hk, hlt⟩ := h y hy
    obtain ⟨k', hk', he⟩ := hs _ k hk
    exact ⟨k', hk', he ▸ hlt⟩
  | refused _ => trivial

/-- `Mem.Wf` and the check pass's bound on one argument. -/
def ArgPost (x : ArgPre) (s : St) : Prop := s.mem.Wf ∧ ArgOK x s.mem

/-- `Mem.Wf` and the check pass's bound on every argument. -/
def ArgsPost (xs : List ArgPre) (s : St) : Prop := s.mem.Wf ∧ ∀ x ∈ xs, ArgOK x s.mem

section
variable {w : Who} {α : Type}

/-- A prefix that keeps `Mem.Wf`, in front of a continuation with any postcondition. -/
theorem WfK.ktBind {β : Type} {x : M α} {f : α → M β} {Q : β → St → Prop} (hx : WfK α x)
    (hf : ∀ a, KT (fun s => s.mem.Wf) (f a) Q) : KT (fun s => s.mem.Wf) (x >>= f) Q :=
  KT.bind hx hf

theorem KT.discard' {P : St → Prop} {x : M α} {Q : PUnit → St → Prop}
    (h : KT P x (fun _ s => Q () s)) : KT P (Functor.discard x) Q := by
  show KT P ((fun _ => PUnit.unit) <$> x) Q
  rw [map_eq_pure_bind]
  exact h.bind fun _ => KT.pure _ fun _ h => h

theorem kt_checkR_ok {p : Ptr} {n a : Nat} {acc : Mem.Access} {R : Mem → Prop} :
    KT (fun s => R s.mem) (checkR p n a acc)
      (fun _ s => R s.mem ∧ ∃ k, s.mem.check p n a acc = .ok k) := by
  rw [checkR_mem]
  refine KT.memRead fun s h r hr => ⟨h, ?_⟩
  cases hc : s.mem.check p n a acc with
  | error e => rw [hc] at hr; cases hr
  | ok k => exact ⟨k, rfl⟩

/-- **A store-back's read returns offsets of its range** (`storeBackRead`), changing no memory. -/
theorem kt_storeBackRead_range {p : Ptr} {n : Nat} {R : Mem → Prop} :
    KT (fun s => R s.mem) (storeBackRead p n)
      (fun ur s => R s.mem ∧ InRange p.off.toNat n ur) := by
  unfold storeBackRead
  split
  · exact KT.pure _ fun _ h => ⟨h, InRange.nil⟩
  · refine KT.bind (R := fun _ s => R s.mem) (KT.conseq KT.get (fun _ h => h) fun _ _ h => h.2)
      fun s₀ => ?_
    split
    · exact KT.pure _ fun _ h => ⟨h, InRange.nil⟩
    · split
      · exact (kt_checkEffect_range (p := .val p) (n := n) (wr := false) (R := R)).conseq
          (fun _ h => h) fun _ _ h => ⟨h.1, h.2 p rfl⟩
      · exact KT.pure _ fun _ h => ⟨h, fun y hy => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
          have := List.mem_range.mp hi
          omega⟩

/-- **A `writable` argument's store-back** (`abiCheck`): the write check of its `need` bytes, then
its read, whose mask is in the checked range, so inside the block. -/
theorem kt_abiStoreBack {p : Ptr} {need : Nat} :
    KT (fun s => s.mem.Wf) (Functor.discard (checkR p need 1 .write) >>= fun _ =>
      storeBackRead p need >>= fun ur => pure (ArgPre.storeBack p need ur)) ArgPost := by
  refine KT.bind (R := fun _ s => s.mem.Wf ∧ ∃ k, s.mem.meta? p.blk = some k ∧
    p.off.toNat + need ≤ k.size) (KT.discard' ?_) fun _ => ?_
  · refine (kt_checkR_ok (p := p) (n := need) (a := 1) (acc := .write)
      (R := fun mm => mm.Wf)).conseq (fun _ h => h) fun _ _ h => ⟨h.1, ?_⟩
    obtain ⟨k, hk⟩ := h.2
    have hc := (Mem.check_eq_ok_iff).mp hk
    exact ⟨k, hc.2.1, hc.2.2.2.2.2.1⟩
  refine KT.bind (kt_storeBackRead_range (R := fun mm => mm.Wf ∧ ∃ k, mm.meta? p.blk = some k ∧
    p.off.toNat + need ≤ k.size)) fun ur => KT.pure _ fun _ h => ⟨h.1.1, fun y hy => ?_⟩
  obtain ⟨k, hk, hb⟩ := h.1.2
  have := h.2 y hy
  exact ⟨k, hk, by omega⟩

theorem viewK_byvalBytes {p : PPtr} {n a : Nat} {ur : List Nat} :
    ViewK _ (LHeap.access w (.byvalBytes p n a ur) : M (List Byte)) := by
  simp only [access_mem, memAccess_byvalBytes]; exact ViewK.memRead

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_byvalBytes)

/-- **A `byval` copy's read of its source** (`abiCheck`): the post-read poison inside its block
(`kt_checkRead_range`), kept by the read of the bytes (`byvalBytes`, a memory read). -/
theorem kt_abiByvalRead {p : Ptr} {n al : Nat} :
    KT (fun s => s.mem.Wf) (checkRead (.val p) n >>= fun r =>
      LHeap.access w (.byvalBytes (.val p) n al r.1) >>= fun bs =>
        pure (ArgPre.copy n al bs r.2 p)) ArgPost := by
  refine KT.bind kt_checkRead_range fun r => ?_
  refine KT.bind (R := fun bs s => WfPz r.2 s ∧ bs.length ≤ n) ?_ fun bs =>
    KT.pure _ fun _ h => ⟨h.1.1, h.2, h.1.2⟩
  simp only [access_mem, memAccess_byvalBytes]
  exact KT.memRead fun _ h _ hb => ⟨h.1, Nat.le_of_eq (MemInst.byvalBytes_length hb)⟩

/-- A `byval` copy of no bytes reads nothing. -/
theorem kt_abiByvalNoRead {p : Ptr} {n al : Nat} :
    KT (fun s => s.mem.Wf) (LHeap.access w (.byvalBytes (.val p) n al []) >>= fun bs =>
        pure (ArgPre.copy n al bs none p)) ArgPost := by
  refine KT.bind (R := fun bs s => s.mem.Wf ∧ bs.length ≤ n) ?_ fun bs =>
    KT.pure _ fun _ h => ⟨h.1, h.2, fun _ hz => nomatch hz⟩
  simp only [access_mem, memAccess_byvalBytes]
  exact KT.memRead fun _ h _ hb => ⟨h, Nat.le_of_eq (MemInst.byvalBytes_length hb)⟩

theorem kt_argPost_val {v : Val} :
    KT (fun s => s.mem.Wf) (pure (ArgPre.val v) : M ArgPre) ArgPost :=
  KT.pure _ fun _ h => ⟨h, trivial⟩

theorem kt_argPost_refused {why : String} :
    KT (fun s => s.mem.Wf) (pure (ArgPre.refused why) : M ArgPre) ArgPost :=
  KT.pure _ fun _ h => ⟨h, trivial⟩

/-- A `byval` copy whose callee cannot read it: its bytes are poison, as many as the copy's. -/
theorem kt_abiByvalNone {n al : Nat} {p : Ptr} {x : M (List Byte)}
    (hx : KT (fun s => s.mem.Wf) x (fun bs s => s.mem.Wf ∧ bs.length ≤ n)) :
    KT (fun s => s.mem.Wf) (x >>= fun bs => pure (ArgPre.copy n al bs none p)) ArgPost :=
  hx.bind fun _ => KT.pure _ fun _ h => ⟨h.1, h.2, fun _ hz => nomatch hz⟩

theorem kt_poisonsLen {n : Nat} :
    KT (fun s => s.mem.Wf) (pure (Byte.poisons n) : M (List Byte))
      (fun bs s => s.mem.Wf ∧ bs.length ≤ n) :=
  KT.pure _ fun _ h => ⟨h, by simp⟩

theorem kt_map_poisons {β : Type} {n : Nat} {x : M β} (hx : WfK β x) :
    KT (fun s => s.mem.Wf) ((fun _ => Byte.poisons n) <$> x)
      (fun bs s => s.mem.Wf ∧ bs.length ≤ n) := by
  rw [map_eq_pure_bind]
  exact KT.bind hx fun _ => KT.pure _ fun _ h => ⟨h, by simp⟩

theorem kt_argPost_poisons {n al : Nat} {p : Ptr} :
    KT (fun s => s.mem.Wf) (pure (ArgPre.copy n al (Byte.poisons n) none p) : M ArgPre) ArgPost :=
  KT.pure _ fun _ h => ⟨h, show ArgOK _ _ from ⟨by simp, fun _ hz => nomatch hz⟩⟩

/-- The walk of a computation that returns a checked argument (`ArgPost`). -/
macro "argk_walk" : tactic => `(tactic| repeat' (first
  | with_reducible exact kt_abiByvalRead
  | with_reducible exact kt_abiStoreBack
  | with_reducible exact kt_argPost_val
  | with_reducible exact kt_argPost_refused
  | with_reducible exact kt_argPost_poisons
  | with_reducible exact kt_abiByvalNoRead
  | with_reducible refine kt_abiByvalNone ?_
  | with_reducible exact kt_poisonsLen
  | with_reducible refine kt_map_poisons ?_
  | with_reducible exact KT.ub _
  | with_reducible exact KT.unsupported _
  | with_reducible exact KT.throwIllFormed _
  | ((with_reducible change WfK _ _); wf_leaf)
  | ((with_reducible change WfK _ _); wf_struct)
  | with_reducible refine WfK.ktBind ?_ fun _ => ?_
  | split
  | dsimp only))

/-- A `byval` copy's read the caller's rights forbid (`byvalForbidden`): reads, then an error. -/
theorem viewK_byvalForbidden {p : Ptr} {n al : Nat} :
    ViewK Bool (byvalForbidden p n al : M Bool) := by
  unfold byvalForbidden
  simp only [checkForeign_mem]
  repeat' (first
    | view_struct
    | view_leaf)

theorem kt_abiCheck {what : String} {as : List ParamAttrs} {need : Nat} {p : Ptr} :
    KT (fun s => s.mem.Wf) (abiCheck what as need p) ArgPost := by
  unfold abiCheck
  simp only [pure_bind]
  -- `byvalForbidden` occurs only here: its leaf is given in this walk rather than registered with
  -- `view_leaf`, whose every failing attempt would try it.
  repeat' (first
    | with_reducible exact ViewK.wfK viewK_byvalForbidden
    | with_reducible refine WfK.ktBind (ViewK.wfK viewK_byvalForbidden) fun _ => ?_
    | argk_walk)

/-- What the check pass leaves for an argument the call does not act on (`argPre`): a value or a
refusal, nothing to bound. -/
theorem kt_argPost_argPre {what : String} {as : List ParamAttrs} {v : Val} :
    KT (fun s => s.mem.Wf) (pure (argPre what as v) : M ArgPre) ArgPost :=
  KT.pure _ fun _ h => ⟨h, by unfold argPre; split <;> (try split) <;> trivial⟩

theorem kt_checkAbi {what : String} {as : List ParamAttrs} {v : Val} :
    KT (fun s => s.mem.Wf) (checkAbi what as v) ArgPost := by
  unfold checkAbi
  repeat' (first
    | with_reducible exact kt_abiCheck
    | with_reducible exact kt_argPost_val
    | with_reducible exact kt_argPost_argPre
    | split)

theorem kt_checkArg {what : String} {as : List ParamAttrs} {v : Val} :
    KT (fun s => s.mem.Wf) (checkArg what as v) ArgPost := by
  unfold checkArg
  exact WfK.ktBind viewK_checkAttrsAll.wfK fun _ => kt_checkAbi

/-- **The check pass of a call's arguments** (`checkCallArgs`): each checked argument's bound,
kept by the checks of the later ones (they keep the blocks' sizes). -/
theorem kt_checkCallArgs {ρ : Env} {ps : List ParamAttrs} :
    ∀ (i : Nat) (as : List Arg),
      KT (fun s => s.mem.Wf) (checkCallArgs ρ ps i as) (fun xs s => ArgsPost xs s)
  | _, [] => by
    unfold checkCallArgs
    exact KT.pure _ fun _ h => ⟨h, fun _ hx => nomatch hx⟩
  | i, ⟨_, o, a⟩ :: as => by
    unfold checkCallArgs
    refine WfK.ktBind viewK_opdEval.wfK fun v => ?_
    refine KT.bind kt_checkArg fun x => ?_
    refine KT.bind (R := fun xs s => ArgsPost xs s ∧ ArgOK x s.mem) (KT.and
      ((kt_checkCallArgs (i + 1) as).conseq (fun _ h => h.1) fun _ _ h => h)
      (((keeps_checkCallArgs (ρ := ρ) (ps := ps) (i + 1) as).sizes (R := ArgOK x)
        fun _ _ h hs => h.sizes hs).conseq (fun _ h => h.2) fun _ _ h => h)) fun xs => ?_
    exact KT.pure _ fun _ h => ⟨h.1.1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.2
      · exact h.1.2 y hy⟩

/-- The arguments' bounds across a step that keeps `Mem.Wf` and `CallKept`. -/
theorem kt_argsPost {β : Type} {x : M β} (hw : WfK β x) (hk : Keeps x) {xs : List ArgPre} :
    KT (ArgsPost xs) x (fun _ s => ArgsPost xs s) :=
  hw.with hk (R := fun mm => ∀ y ∈ xs, ArgOK y mm) fun _ _ h hs y hy => (h y hy).sizes hs

theorem viewK_raiseRefused {pend : Option String} :
    ∀ xs : List ArgPre, ViewK _ (raiseRefused pend xs : M Unit)
  | [] => by unfold raiseRefused; view_walk
  | x :: xs => by
    cases x <;> unfold raiseRefused <;> repeat' (first
      | with_reducible exact viewK_raiseRefused xs
      | view_struct
      | view_leaf)

theorem viewK_checkStoreBacks : ∀ xs : List ArgPre, ViewK _ (checkStoreBacks xs : M Unit)
  | [] => by unfold checkStoreBacks; view_walk
  | x :: xs => by
    cases x <;> unfold checkStoreBacks <;> repeat' (first
      | with_reducible exact viewK_checkStoreBacks xs
      | view_struct
      | view_leaf)

theorem kt_chargeCopies {cfg : SemCfg} {n : Nat} {xs : List ArgPre} :
    KT (ArgsPost xs) (IR.chargeCopies cfg n) (fun _ s => ArgsPost xs s) :=
  KT.chargeCopies (fun _ _ h => h) fun _ h _ hm => by
    obtain rfl := charge_ok hm
    exact ⟨h.1.charge hm, fun y hy => (h.2 y hy).sizes (SizesKept.of_blocks rfl)⟩

/-- A note of a copy on the stack (`Stack.noteCopy`) or its drop (`Stack.dropCopy`): the list of
the pending calls' copies, not a block. -/
theorem viewK_setCopies {f : Mem → List (Nat × BlockId)} :
    ViewK Unit (IR.memWrite fun mm => .ok { mm with copies := f mm } : M Unit) :=
  ViewK.memWrite fun mm mm' h hm => by
    cases hm
    exact ⟨⟨h.nonnull, h.contents, h.owned, h.unique, h.placed.of_blocks rfl⟩, view_of_same rfl rfl⟩

theorem viewK_noteCopy {b : BlockId} : ViewK Unit (stackWrite (Stack.noteCopy b) : M Unit) := by
  rw [stackWrite_noteCopy]; exact viewK_setCopies

theorem keeps_noteCopy {b : BlockId} : Keeps (stackWrite (Stack.noteCopy b) : M Unit) := by
  rw [stackWrite_noteCopy]
  exact Keeps.memWrite fun mm mm' h => by cases h; exact callKept_setCopies _ _

theorem viewK_dropCopy {v : Val} : ViewK Unit (stackWrite (Stack.dropCopy v) : M Unit) := by
  rw [stackWrite_dropCopy]; exact viewK_setCopies

/-- **The write pass of a call's arguments** (`makeCopies`): each copy is a fresh block holding
its bytes (`Mem.Wf.allocCopy`, the bytes fitting it), then its source's post-read poison, inside
its block; each store-back writes its mask inside its block (`kt_storeBack_wf`). -/
theorem kt_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, KT (ArgsPost xs) (makeCopies pre xs) (fun _ s => s.mem.Wf)
  | [] => by unfold makeCopies; exact KT.pure _ fun _ h => h.1
  | .val v :: xs => by
    unfold makeCopies
    exact ((kt_makeCopies pre xs).conseq (fun _ h => ⟨h.1, fun y hy =>
      h.2 y (List.mem_cons_of_mem _ hy)⟩) fun _ _ h => h).bind fun _ => KT.pure _ fun _ h => h
  | .copy n al bs pz src :: xs => by
    unfold makeCopies
    dsimp only
    refine KT.intro fun s₀ ⟨hw₀, hargs⟩ => ?_
    obtain ⟨hl, hz₀⟩ := hargs _ (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, ArgOK y s₀.mem := fun y hy => hargs y (List.mem_cons_of_mem _ hy)
    let R : Mem → Prop := fun mm => (∀ z, pz = some z → z.InBlock mm) ∧ ∀ y ∈ xs, ArgOK y mm
    have hR : ∀ mm mm', R mm → SizesKept mm mm' → R mm' := fun _ _ h hs =>
      ⟨fun z hz => (h.1 z hz).sizes hs, fun y hy => (h.2 y hy).sizes hs⟩
    refine KT.conseq (P := fun s => s.mem.Wf ∧ R s.mem) ?_
      (fun _ h => by subst h; exact ⟨hw₀, hz₀, hxs⟩) fun _ _ h => h
    refine KT.bind (R := fun bs' s => (s.mem.Wf ∧ R s.mem) ∧ bs'.length ≤ n) ?_ fun bs' => ?_
    · split
      · exact KT.pure _ fun _ h => ⟨h, hl⟩
      · exact KT.unsupported _
    refine KT.intro fun s₁ ⟨h₁, hl'⟩ => ?_
    refine KT.conseq (P := fun s => s.mem.Wf ∧ R s.mem) ?_ (fun _ h => by subst h; exact h₁)
      fun _ _ h => h
    refine KT.bind (WfK.chooseInt.with Keeps.chooseInt hR) fun c => ?_
    simp only [access_mem, memAccess_allocCopy]
    refine KT.bind (R := fun _ s => s.mem.Wf ∧ R s.mem) (KT.liftMem fun s h q mm hm =>
      ⟨h.1.allocCopy hl' hm, hR _ _ h.2 (SizesKept.of_grel (callKept_allocCopy hm).grel)⟩)
      fun q => ?_
    refine KT.bind (R := fun _ s => s.mem.Wf ∧ R s.mem)
      (viewK_noteCopy.wfK.with keeps_noteCopy hR) fun _ => ?_
    refine KT.bind (R := fun _ s => ArgsPost xs s) (KT.and
      ((kt_poisonInits_wf pz).conseq (fun _ h => ⟨h.1, h.2.1⟩) fun _ _ h => h)
      ((keeps_poisonInits.sizes (R := fun mm => ∀ y ∈ xs, ArgOK y mm) fun _ _ h hs y hy =>
        (h y hy).sizes hs).conseq (fun _ h => h.2.2) fun _ _ h => h)) fun _ => ?_
    exact (kt_makeCopies pre xs).bind fun _ => KT.pure _ fun _ h => h
  | .storeBack p n mask :: xs => by
    unfold makeCopies
    refine KT.bind (R := fun _ s => ArgsPost xs s) ?_ fun _ =>
      (kt_makeCopies pre xs).bind fun _ => KT.pure _ fun _ h => h
    refine KT.and ((kt_storeBack_wf (.val p) n mask).conseq (fun _ h => ⟨h.1, fun q hq => by
      cases hq; exact h.2 _ (List.mem_cons_self ..)⟩) fun _ _ h => h) ?_
    have hk : Keeps (LHeap.access w (.storeBack (.val p) n mask) : M Unit) := by
      simp only [access_mem, memAccess_storeBack]
      exact Keeps.memWrite fun mm mm' h => by cases h; exact callKept_maskUnread _ _ _
    exact (hk.sizes (R := fun mm => ∀ y ∈ xs, ArgOK y mm) fun _ _ h hs y hy =>
      (h y hy).sizes hs).conseq (fun _ h y hy => h.2 y (List.mem_cons_of_mem _ hy))
      fun _ _ h => h
  | .refused _ :: _ => by
    unfold makeCopies
    exact KT.unsupported _

/-- **A call's arguments keep `Mem.Wf`** (`evalCallArgs`): the check pass returns each argument
with its bound (`kt_checkCallArgs`), the store-backs' checks and the copies' charge keep them,
and the write pass writes inside the blocks (`kt_makeCopies`). -/
theorem wfK_evalCallArgs {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs} {i : Nat}
    {as : List Arg} {pend : Option String} : WfK (List Val) (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs
  refine KT.bind (kt_checkCallArgs i as) fun pre => ?_
  refine KT.bind (kt_argsPost (viewK_checkStoreBacks pre).wfK (keeps_checkStoreBacks pre))
    fun _ => ?_
  refine KT.bind (kt_argsPost (viewK_raiseRefused pre).wfK (keeps_raiseRefused pre))
    fun _ => ?_
  exact KT.bind kt_chargeCopies fun _ => kt_makeCopies pre pre

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_evalCallArgs)

/-- The check pass of a call's arguments keeps `Mem.Wf` (`kt_checkCallArgs`), and so do the
store-backs' checks: the call-site checks of a call `beginCall` refuses (`Callee.resolve`). -/
theorem wfK_checkCallArgs {ρ : Env} {ps : List ParamAttrs} {i : Nat} {as : List Arg} :
    WfK (List ArgPre) (checkCallArgs ρ ps i as) :=
  (kt_checkCallArgs i as).conseq (fun _ h => h) fun _ _ h => h.1

theorem wfK_checkStoreBacks {xs : List ArgPre} : WfK Unit (checkStoreBacks xs) :=
  (viewK_checkStoreBacks xs).wfK

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_checkCallArgs)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_checkStoreBacks)
macro_rules
  | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_intrinsicExec _ _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_hideFrame _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_takeJump)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_blockQ)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkAttrsAll)

/-- An argument's end without a `byval` copy (`argAtExit`): its memory left dead made poison. -/
theorem wfK_argAtExit_noByval {a : ParamAttrs} {unwind : Bool} {x : Val} (hb : a.byval = none) :
    WfK Unit (argAtExit a unwind x : M Unit) := by
  unfold argAtExit
  simp only [hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  split
  · exact wfK_poisonArg _ _
  · exact Closed.pure _

theorem wfK_checkReturnedArgs_noByval {ret : Ty} {v : Val} :
    ∀ (args : List Arg) (xs : List Val), (∀ a ∈ args, a.attrs.byval = none) →
      WfK Unit (checkReturnedArgs ret v args xs : M Unit)
  | [], _, _ => by unfold checkReturnedArgs; exact Closed.pure _
  | _ :: _, [], _ => by unfold checkReturnedArgs; exact Closed.pure _
  | ⟨t, o, a⟩ :: as, x :: xs, h => by
    unfold checkReturnedArgs
    have hb := h _ (List.mem_cons_self ..)
    have ih := wfK_checkReturnedArgs_noByval (ret := ret) (v := v) as xs fun a' ha' =>
      h a' (List.mem_cons_of_mem _ ha')
    repeat' (first
      | exact wfK_argAtExit_noByval hb
      | exact ih
      | wf_struct
      | wf_leaf)

/-- **An intrinsic call's result** (`callResult`): no argument has a `byval` copy (`beginCall`
makes one `unsupported`). -/
theorem wfK_callResult_noByval {c : Call} {callee : ParamAttrs} {args : List Val} {v : Val}
    {late : CalleeLate} (h : ∀ a ∈ c.args, a.attrs.byval = none) :
    WfK Val (callResult c callee args v late : M Val) := by
  unfold callResult
  repeat' (first
    | with_reducible exact wfK_checkReturnedArgs_noByval _ _ h
    | wf_struct
    | wf_leaf)

/-- **`allocaStep`** keeps `Mem.Wf`: the charge, then the placement. -/
theorem wfK_allocaStep (cfg : SemCfg) (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (align : Nat) : WfK Val (allocaStep cfg ρ static sd t cw count align) := by
  unfold allocaStep
  simp only [stackWrite_charge]
  repeat' (first
    | wf_struct
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       exact h.charge hm)
    | (with_reducible refine WfK.liftMem fun _ _ _ h hm => ?_
       exact h.alloca hm)
    | wf_leaf)


/-- **`beginCall`** keeps `Mem.Wf`: the callee's lookups, the arguments (`wfK_evalCallArgs`), an
intrinsic (`wfK_intrinsicExec`) between a `tail` hide and reveal, and its result, its arguments
having no `byval` copy. -/
theorem wfK_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    WfK _ (beginCall cfg m fn ρ c) := by
  unfold beginCall
  repeat' (first
    | with_reducible exact KT.unsupported_bind _
    | with_reducible refine WfK.bind (viewK_vaTailTag _ _ _ _ _).wfK fun _ => ?_
    | (refine wfK_callResult_noByval ?_
       intro a ha
       have hg := List.any_eq_false.mp
         (Call.intrinsicWriteRefusal?_none ‹c.intrinsicWriteRefusal? = none›) a ha
       simp_all)
    | (refine wfK_callResult_noByval ?_
       intro a ha
       have hg := List.any_eq_false.mp
         (Bool.of_not_eq_true ‹¬(c.args.any fun a => a.attrs.byval.isSome) = true›) a ha
       simp_all)
    | wf_struct
    | wf_leaf)

/-! ## The C++ runtime's landing pads and `resume`'s check -/

theorem viewK_excBlock {what : String} {v : Val} : ViewK _ (Eh.excBlock what v : M Ptr) := by
  unfold Eh.excBlock; view_walk

theorem viewK_getField {p : Ptr} {o : Nat} {t : Ty} : ViewK _ (Eh.getField p o t : M Val) := by
  unfold Eh.getField; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_excBlock)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_getField)

theorem viewK_getPtrField {what : String} {p : Ptr} {o : Nat} :
    ViewK _ (Eh.getPtrField what p o : M Ptr) := by
  unfold Eh.getPtrField; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_getPtrField)

theorem viewK_thrownType {what : String} {p : Ptr} : ViewK _ (Eh.thrownType what p : M _) := by
  unfold Eh.thrownType; view_walk

theorem viewK_catches {m : Module} {h t : GlobalId} : ViewK _ (Eh.catches m h t : M Bool) := by
  unfold Eh.catches; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_thrownType)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_catches)

theorem viewK_firstCatch {m : Module} {t : GlobalId} :
    ∀ cs : List CatchClause, ViewK _ (Eh.firstCatch m t cs : M _)
  | [] => by unfold Eh.firstCatch; view_walk
  | .all :: _ => by unfold Eh.firstCatch; view_walk
  | .typeinfo _ :: cs => by
    unfold Eh.firstCatch
    repeat' (first
      | with_reducible exact viewK_firstCatch cs
      | view_struct
      | view_leaf)

theorem viewK_adjustedFor {m : Module} {p : Ptr} {c : CatchClause} :
    ViewK _ (Eh.adjustedFor m p c : M Val) := by
  unfold Eh.adjustedFor; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_firstCatch _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_adjustedFor)

/-- `resume`'s check of its payload reads the exception's block. -/
theorem viewK_checkResume {e : Val} : ViewK _ (Eh.checkResume e : M Unit) := by
  unfold Eh.checkResume; view_walk

/-- A field of an exception object written (`Eh.setField`): a `store` (`Mem.Wf.storeVia`). -/
theorem wfK_setField {p : Ptr} {o : Nat} {t : Ty} {v : Val} :
    WfK Unit (Eh.setField p o t v : M Unit) := by
  unfold Eh.setField
  simp only [access_mem, memAccess_store]
  exact WfK.memWrite fun _ _ h hm => h.storeVia hm

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkResume)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_setField)

/-- **A landing pad's selection** (`Eh.landing?`): reads, and the store of the adjusted pointer
into the exception object (`wfK_setField`). -/
theorem wfK_landing {m : Module} {lp : LandingPad} {e : Val} :
    WfK _ (Eh.landing? m lp e : M (Option Val)) := by
  unfold Eh.landing?; wf_walk

theorem wfK_padFor {m : Module} {fn : Func} {k : RetK} {e : Val} :
    WfK _ (padFor m fn k e : M (Option (Jump × Val))) := by
  unfold padFor
  repeat' (first
    | with_reducible exact wfK_landing
    | wf_struct
    | wf_leaf)

/-! ## One step of a defined function's frame -/

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_beginCall _ _ _ _ _)
macro_rules
  | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_allocaStep _ _ _ _ _ _ _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_leave _ _ _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkAttrs _ _ _)

/-- **One step of a defined function's frame keeps `Mem.Wf`** (`fnStep`): a call's beginning
(`wfK_beginCall`), an `alloca` (`wfK_allocaStep`), an instruction with its effect check and its
post-read poison (`kt_instStep`, `kt_exec_poisonInits`), a terminator (`wfK_leave`). -/
theorem wfK_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    WfK StepRes (fnStep cfg m fr) := by
  unfold IR.fnStep
  repeat' (first
    | (with_reducible refine kt_instStep _ _ fun _ _ => ?_)
    | ((with_reducible change WfK _ _); wf_struct)
    | wf_leaf)
  all_goals (dsimp only; refine kt_exec_poisonInits _ _ _ _ _ _ _ fun _ => ?_)
  all_goals (repeat' (first | ((with_reducible change WfK _ _); wf_struct) | wf_leaf))

/-! ## The resumption as the memory layer sees it -/

/-- **The layer's `freeCopy`** (`freeCopyRun`, `memOp stL id (Op.freeCopy v)`): behind its guard
(the block is marked as a copy) it ends the copy, dead, not freed (`Mem.Wf.freeCopy`). -/
theorem _root_.LLVM2Lean.IR.Mem.Wf.freeCopyRun {m m' : Mem} {v : Val} (hw : m.Wf)
    (h : MemInst.freeCopyRun m v = .ok ((), m')) : m'.Wf := by
  unfold MemInst.freeCopyRun at h
  split at h
  · split at h
    · cases h
      exact hw.freeCopy
    · cases h
  · cases h
    exact hw.freeCopy

theorem wfK_memOpL_freeCopy {v : Val} :
    WfK Unit (Memory.memOp stL id (Op.freeCopy v) : M Unit) := by
  refine KT.of_run fun o s hs => ?_
  rw [Memory.run_memOp]
  have h : Memory.MemModel.run (μ := Mem) (Op.freeCopy v) (stL.get s) =
      MemInst.freeCopyRun s.mem v := rfl
  rw [h]
  rcases hr : MemInst.freeCopyRun s.mem v with e | ⟨⟨⟩, m'⟩
  · exact trivial
  · exact hs.freeCopyRun hr

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_dropCopy)

/-- **An argument's end as the layer sees it** (`argAtExitL`): a copy's free through its guard,
else the memory left dead made poison. -/
theorem wfK_argAtExitL {a : ParamAttrs} {unwind : Bool} {x : Val} :
    WfK Unit (argAtExitL a unwind x) := by
  unfold argAtExitL
  split
  · exact WfK.bind wfK_memOpL_freeCopy fun _ => viewK_dropCopy.wfK
  · rename_i hb
    exact wfK_argAtExit_noByval (by simpa using hb)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_argAtExitL)

theorem wfK_checkReturnedArgsL {ret : Ty} {v : Val} :
    ∀ (args : List Arg) (xs : List Val), WfK Unit (checkReturnedArgsL ret v args xs)
  | [], _ => by unfold checkReturnedArgsL; exact Closed.pure _
  | _ :: _, [] => by unfold checkReturnedArgsL; exact Closed.pure _
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    unfold checkReturnedArgsL
    have ih := wfK_checkReturnedArgsL (ret := ret) (v := v) as xs
    repeat' (first
      | exact ih
      | wf_struct
      | wf_leaf)

theorem wfK_unwindCopiesL : ∀ (args : List Arg) (xs : List Val), WfK Unit (unwindCopiesL args xs)
  | [], _ => by unfold unwindCopiesL; exact Closed.pure _
  | _ :: _, [] => by unfold unwindCopiesL; exact Closed.pure _
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    unfold unwindCopiesL
    have ih := wfK_unwindCopiesL as xs
    repeat' (first
      | exact ih
      | wf_struct
      | wf_leaf)

theorem wfK_callResultL {c : Call} {callee : ParamAttrs} {args : List Val} {v : Val}
    {late : CalleeLate} : WfK Val (callResultL c callee args v late) := by
  unfold callResultL
  repeat' (first
    | with_reducible exact wfK_checkReturnedArgsL _ _
    | wf_struct
    | wf_leaf)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_callResultL)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_unwindCopiesL _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_unwindArgs _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_padFor)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_exitParams _ _ _ _ _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_popFrameM)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_releaseCopies _)

/-- **The resumption as the memory layer sees it keeps `Mem.Wf`** (`fnResumeL`): the charge given
back, a `tail` call's reveal, the result's checks and the arguments' ends (each `byval` copy's free
through its guard), the unwind's landing pad (`wfK_padFor`), the copies' frees and the frame's
end. -/
theorem wfK_fnResumeL (m : Module) (fr : FnFrame) (r : Ret) :
    WfK _ (fnResumeL m fr r) := by
  unfold fnResumeL
  repeat' (first
    | wf_struct
    | wf_leaf)

end
end LLVM2Lean.IR.CallKept



