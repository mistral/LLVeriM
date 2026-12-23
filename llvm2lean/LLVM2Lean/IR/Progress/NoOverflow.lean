import LLVM2Lean.IR.Sem.Exec
import FVM.Core.Effects.BudgetRel
import FVM.Core.Effects.Walk
import FVM.Core.Machine.StackLogic
import FVM.Core.Trace.View
import FVM.Core.Effects.Rets

/-!
# No run ends in `stackOverflow`: the property, and the memory operations' half

Without a budget no machine step raises `stackOverflow` (`noSO_mstep`, `Progress/Rule2.lean`): the
outcome is raised by a stack charge only (`Stack.charge`, directly or as `Mem.charge`), and a
charge without a budget never fails (`Budget.charge_none_ne`); everything else raises other
outcomes, or passes on outcomes that are not `stackOverflow`. This module states the property and
proves its half on `Except Outcome`.

* **The property** is the walker kit's (`FVM/Core/Effects/Walk.lean`) at the outcome
  `stackOverflow`: `NoSOAt x o` (no run at the oracles `o` ends in it, `SemM.NoThrowAt`) and, on
  `Except Outcome`, `ExNoSO` (`SemM.ExNoThrow`). `NoDivSO P x o` is the product of termination
  (`SemM.NoDiv`; docs: what LLVM2Lean takes from FVM, "Each frame step terminates") and the absence
  of the outcome under `P` (`SemM.Both`, `SemM.Guard`): one lemma per definition proves both
  (`Progress/Rule2.lean`). `NoSO x`, at every oracle, is what `noSO_mstep` states.
* **The walk** is `nodivso`: `semwalk` with the language's side conditions. A `throw` is a leaf
  when its outcome is another constructor (`Outcome.noConfusion`); the hypothesis
  `cfg.budget = none` (`nodivso_budget`) closes the charges; a content request at `Mem` is its
  site's memory operation (`access_mem`, `memAccess`).
* **The memory operations' half**: the memory wrappers (`memRead`, `memWrite`, `liftMem`,
  `liftExcept`) leave, under `P`, the goal that the `Except Outcome` computation they lift avoids
  `stackOverflow`. One `exNoSO_` lemma per memory operation closes it: its errors are classified by
  `IR/Memory/Budget.lean` (`Budget.MemErr`: UB, ill-formedness, unsupported, `oom`), and the two
  charges cannot fail without a budget (`exNoSO_charge_none`, `exNoSO_charge`,
  `exNoSO_pushFrameB`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

section NoSO

variable {α β γ : Type} {P : Prop} {o : Orc}

/-! ## The property -/

/-- **`x` is not the outcome `stackOverflow`** (`SemM.ExNoThrow` at the outcome). -/
abbrev ExNoSO (x : Except Outcome α) : Prop := SemM.ExNoThrow (· = Outcome.stackOverflow) x

/-- **No run of `x` at the oracles `o` ends in `stackOverflow`**, from any state
(`SemM.NoThrowAt` at the outcome). -/
abbrev NoSOAt (x : M α) (o : Orc) : Prop := SemM.NoThrowAt (· = Outcome.stackOverflow) x o

/-- **`x` terminates at the oracles `o`, and under `P` no run of it there ends in
`stackOverflow`**: the product of termination and the guarded absence of the outcome. -/
abbrev NoDivSO (P : Prop) (x : M α) (o : Orc) : Prop :=
  SemM.Both (fun _ y => SemM.NoDiv y o) (SemM.Guard P fun _ y => NoSOAt y o) α x

/-- **No run of `x` ends in `stackOverflow`**, at any oracle and from any state. -/
def NoSO (x : M α) : Prop := ∀ o s l s', x.run o s ≠ .ret l (.error .stackOverflow, s')

/-- `NoSO` is `NoSOAt` at every oracle. -/
theorem NoSO.of_noSOAt {x : M α} (h : ∀ o, NoSOAt x o) : NoSO x :=
  fun o s l s' hr => h o s l _ s' hr rfl

/-- An error the memory operations may raise (`Budget.MemErr`) is not `stackOverflow`. -/
theorem exNoSO_of_memErr {x : Except Outcome α} (h : ∀ e, x = .error e → Budget.MemErr e) :
    ExNoSO x := fun e he hso =>
  Budget.not_memErr_overflow ((show e = Outcome.stackOverflow from hso) ▸ h e he)

/-! ## The walk -/

/-- The hypothesis `cfg.budget = none`. -/
macro "nodivso_budget" : tactic => `(tactic| assumption)

/-- Prove `NoDivSO P x o` or `ExNoSO x` by walking `x` (`semwalk`, `FVM/Core/Effects/Walk.lean`)
down to registered leaves and hypotheses. The discharger closes the side conditions: a thrown
outcome that is not `stackOverflow`, the hypothesis `cfg.budget = none`, and a content request at
`Mem`, rewritten to its memory operation. Goals it cannot decompose are left open. -/
macro "nodivso" : tactic => `(tactic| semwalk (disch := first
  | exact fun h => Outcome.noConfusion h
  | nodivso_budget
  | simp only [access_mem, memAccess]))

/-! ## The product's rules at `M`, for term proofs -/

theorem noDivSO_pure (a : α) : NoDivSO P (pure a : M α) o :=
  SemM.Both.intro (SemM.noDiv_pure a o) (SemM.Guard.intro fun _ => SemM.noThrowAt_pure a)
theorem noDivSO_throw {e : Outcome} (he : e ≠ .stackOverflow) : NoDivSO P (throw e : M α) o :=
  SemM.Both.intro (SemM.noDiv_throw e o) (SemM.Guard.intro fun _ => SemM.noThrowAt_throw he)
theorem noDivSO_throwThe {e : Outcome} (he : e ≠ .stackOverflow) :
    NoDivSO P (throwThe Outcome e : M α) o := noDivSO_throw he
theorem noDivSO_choose (k : ChoiceKind) : NoDivSO P (choose k : M Nat) o :=
  SemM.Both.intro (SemM.noDiv_choose k) (SemM.Guard.intro fun _ => SemM.noThrowAt_choose k)
theorem noDivSO_bind {x : M α} {f : α → M β} (hx : NoDivSO P x o)
    (hf : ∀ a, NoDivSO P (f a) o) : NoDivSO P (x >>= f) o := SemM.both_bind hx hf
theorem noDivSO_map (g : α → β) {x : M α} (hx : NoDivSO P x o) : NoDivSO P (g <$> x) o :=
  SemM.both_map g hx
theorem noDivSO_mapM {f : α → M β} (hf : ∀ a, NoDivSO P (f a) o) (l : List α) :
    NoDivSO P (l.mapM f) o := SemM.both_mapM hf l
theorem noDivSO_forIn {f : α → γ → M (ForInStep γ)} (hf : ∀ a b, NoDivSO P (f a b) o)
    (l : List α) (b : γ) : NoDivSO P (forIn l b f) o := SemM.both_forIn hf l b
theorem noDivSO_foldlM {f : γ → α → M γ} (hf : ∀ b a, NoDivSO P (f b a) o) (l : List α)
    (b : γ) : NoDivSO P (l.foldlM f b) o := SemM.both_foldlM hf l b

/-- The semantics' `liftExcept` terminates, and raises no `stackOverflow` if the lifted result is
none. -/
@[semwalk] theorem noDivSO_liftExcept {x : Except Outcome α} (h : P → ExNoSO x) :
    NoDivSO P (liftExcept x) o := by
  cases x with
  | ok a => exact noDivSO_pure a
  | error e =>
    exact SemM.Both.intro (SemM.noDiv_throw e o)
      (SemM.Guard.intro fun hP => SemM.noThrowAt_throw (h hP e rfl))

/-! ## The memory operations -/


theorem exNoSO_deref (p : PPtr) (n : Nat := 0) (al : Nat := 1) : ExNoSO (Mem.deref p n al) :=
  exNoSO_of_memErr fun _ h => Budget.deref_memErr h
/-- The dereferences' UB of a bulk operation (`Mem.derefsUB`): UB or nothing. -/
theorem exNoSO_derefsUB (d s : PPtr) (n : Nat) : ExNoSO (Mem.derefsUB d s n) := by
  intro e he hso
  unfold Mem.derefsUB at he
  split at he <;> cases he <;> cases hso
theorem exNoSO_check (m : Mem) (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    ExNoSO (m.check p n a acc) := exNoSO_of_memErr fun _ h => Budget.check_memErr h
theorem exNoSO_alloc (m : Mem) (n a : Nat) (k : Kind) (l : Live) (c : Nat) {u lb : Bool}
    {sp : AddrSpace} : ExNoSO (m.alloc n a k l c u lb sp) :=
  exNoSO_of_memErr fun _ h => Budget.alloc_memErr h
theorem exNoSO_alloca (m : Mem) (n a : Nat) (d : Bool) (c : Nat) :
    ExNoSO (m.alloca n a d c) := exNoSO_of_memErr fun _ h => Budget.alloca_memErr h
theorem exNoSO_load (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : ExNoSO (m.load t p a) :=
  exNoSO_of_memErr fun _ h => Budget.load_memErr h
theorem exNoSO_store (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    ExNoSO (m.store t p v a) := exNoSO_of_memErr fun _ h => Budget.store_memErr h
/-- The address-space check fails only with UB or `unsupported` (`Mem.spaceCheck_error`). -/
theorem exNoSO_spaceCheck (m : Mem) (sp : AccSpace) (p : PPtr) : ExNoSO (m.spaceCheck sp p) := by
  intro e he hso
  rcases Mem.spaceCheck_error he with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    exact Outcome.noConfusion (show _ = Outcome.stackOverflow from hso)
theorem exNoSO_spaceCheck_bind {α : Type} (m : Mem) (sp : AccSpace) (p : PPtr)
    {x : Except Outcome α} (hx : ExNoSO x) : ExNoSO (do m.spaceCheck sp p; x) :=
  SemM.exNoThrow_bind (exNoSO_spaceCheck m sp p) fun _ => hx
theorem exNoSO_loadVia (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    ExNoSO (m.loadVia sp t p a) := by
  rw [Mem.loadVia_eq]; exact exNoSO_spaceCheck_bind m sp p (exNoSO_load m t p a)
theorem exNoSO_loadU (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : ExNoSO (m.loadU t p a) :=
  exNoSO_of_memErr fun _ h => Budget.loadU_memErr h
theorem exNoSO_loadViaU (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    ExNoSO (m.loadViaU sp t p a) := by
  rw [Mem.loadViaU_eq]; exact exNoSO_spaceCheck_bind m sp p (exNoSO_loadU m t p a)
/-- **The load with the address capture `bar` forbids** fails as `Mem.loadU` does, or with its own
refusal (`Mem.addrBarredRead`, `unsupported`): a memory error either way. -/
theorem exNoSO_loadUB (m : Mem) (bar : List (Nat × Nat)) (t : Ty) (p : PPtr) (a : Nat) :
    ExNoSO (m.loadUB bar t p a) := by
  refine exNoSO_of_memErr fun e h => ?_
  by_cases hb : ∀ q k, Mem.deref p t.storeSize a = .ok q → m.check q t.storeSize a .read = .ok k →
      Fixed.loadAddrBarred bar t (m.bytesOf k q t.storeSize) = false
  · rw [Mem.loadUB_of_unbarred hb] at h; exact Budget.loadU_memErr h
  · simp only [Classical.not_forall, Bool.not_eq_false] at hb
    obtain ⟨q, k, hd, hc, hbar⟩ := hb
    cases hs : t.storable with
    | false =>
      have hu : m.loadU t p a = .error e := by
        rw [← h]
        simp [Mem.loadU, Mem.loadUB, hd, hs, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw]
      exact Budget.loadU_memErr hu
    | true =>
      cases hr : Fixed.loadRefusal m.fixedOf t (m.bytesOf k q t.storeSize) with
      | some e' =>
        have hu : m.loadU t p a = .error e := by
          rw [← h]
          simp [Mem.loadU, Mem.loadUB, hd, hs, hc, hr, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw]
        exact Budget.loadU_memErr hu
      | none =>
        simp [Mem.loadUB, hd, hs, hc, hr, hbar, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at h
        subst h; exact Budget.memErr_uns _
theorem exNoSO_loadViaUB (m : Mem) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (p : PPtr)
    (a : Nat) : ExNoSO (m.loadViaUB bar sp t p a) := by
  unfold Mem.loadViaUB
  split
  · exact exNoSO_loadUB m bar t p a
  · exact exNoSO_spaceCheck_bind m _ p (exNoSO_loadUB m bar t p a)
theorem exNoSO_storeVia (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    ExNoSO (m.storeVia sp t p v a) := by
  rw [Mem.storeVia_eq]; exact exNoSO_spaceCheck_bind m sp p (exNoSO_store m t p v a)
theorem exNoSO_popFrame (m : Mem) : ExNoSO m.popFrame :=
  exNoSO_of_memErr fun _ h => Budget.popFrame_memErr h
theorem exNoSO_stacksave (m : Mem) (c : Nat) : ExNoSO (m.stacksave c) :=
  exNoSO_of_memErr fun _ h => Budget.stacksave_memErr h
theorem exNoSO_stackrestore (m : Mem) (tok : PPtr) : ExNoSO (m.stackrestore tok) :=
  exNoSO_of_memErr fun _ h => Budget.stackrestore_memErr h
theorem exNoSO_lifetime (m : Mem) (s : Bool) (p : PPtr) : ExNoSO (m.lifetime s p) :=
  exNoSO_of_memErr fun _ h => Budget.lifetime_memErr h
theorem exNoSO_malloc (m : Mem) (fam : Fam) (n a : Nat) (s : Bool) (c : Nat) :
    ExNoSO (m.malloc fam n a s c) := exNoSO_of_memErr fun _ h => Budget.malloc_memErr h
theorem exNoSO_free (m : Mem) (fam : Fam) (p : PPtr) : ExNoSO (m.free fam p) :=
  exNoSO_of_memErr fun _ h => Budget.free_memErr h
theorem exNoSO_memcpy (m : Mem) (d s : PPtr) (n : Nat) : ExNoSO (m.memcpy d s n) :=
  exNoSO_of_memErr fun _ h => Budget.memcpy_memErr h
theorem exNoSO_memmove (m : Mem) (d s : PPtr) (n : Nat) : ExNoSO (m.memmove d s n) :=
  exNoSO_of_memErr fun _ h => Budget.memmove_memErr h
theorem exNoSO_memset (m : Mem) (d : PPtr) (v : PVal 8) (n : Nat) : ExNoSO (m.memset d v n) :=
  exNoSO_of_memErr fun _ h => Budget.memset_memErr h
/-- The record check from the record requests' answers (`checkR`, `IR/Sem/HeapClass.lean`). -/
theorem exNoSO_checkRec (k? : Option Fixed) (l : Mem.Liveness) (p : Ptr) (n a : Nat)
    (acc : Mem.Access) : ExNoSO (Mem.checkRec k? l p n a acc) :=
  exNoSO_of_memErr fun _ h => Budget.checkRec_memErr h
/-- The C library's record check (`Libc.cArea`, `Mem.checkRecC`). -/
theorem exNoSO_checkRecC (k? : Option Fixed) (l : Mem.Liveness) (p : Ptr) (n a : Nat)
    (acc : Mem.Access) : ExNoSO (Mem.checkRecC k? l p n a acc) :=
  exNoSO_of_memErr fun _ h => Budget.checkRecC_memErr h

attribute [semwalk] exNoSO_deref exNoSO_derefsUB exNoSO_check exNoSO_spaceCheck exNoSO_alloc exNoSO_alloca
  exNoSO_load exNoSO_loadU exNoSO_store exNoSO_loadVia exNoSO_loadViaU exNoSO_storeVia
  exNoSO_loadUB exNoSO_loadViaUB
  exNoSO_popFrame exNoSO_stacksave
  exNoSO_stackrestore exNoSO_lifetime exNoSO_malloc exNoSO_free exNoSO_memcpy exNoSO_memmove
  exNoSO_memset exNoSO_checkRec exNoSO_checkRecC

theorem exNoSO_calloc (m : Mem) (k n : Nat) (s : Bool) (c : Nat) : ExNoSO (m.calloc k n s c) := by
  unfold Mem.calloc; nodivso
theorem exNoSO_realloc (m : Mem) (p : PPtr) (n : Nat) (s : Bool) (c : Nat) :
    ExNoSO (m.realloc p n s c) := by
  unfold Mem.realloc; nodivso
theorem exNoSO_allocCopy (m : Mem) (n a : Nat) (bs : List Byte) (c : Nat) :
    ExNoSO (m.allocCopy n a bs c) := by
  unfold Mem.allocCopy; nodivso
theorem exNoSO_allocGlobal (m : Mem) (n a : Nat) (ro : Bool) (c : Nat) {u : Bool} :
    ExNoSO (m.allocGlobal n a ro c u) := by
  unfold Mem.allocGlobal; nodivso
theorem exNoSO_byvalBytes (m : Mem) (src : PPtr) (n a : Nat) : ExNoSO (m.byvalBytes src n a) := by
  unfold Mem.byvalBytes; nodivso

attribute [semwalk] exNoSO_calloc exNoSO_realloc exNoSO_allocCopy exNoSO_allocGlobal
  exNoSO_byvalBytes

/-! ### Read-modify-writes (`IR/Memory/Atomic.lean`, `IR/Sem/Atomic.lean`) -/

theorem exNoSO_throwIllFormed (w : String) : ExNoSO (throwIllFormed w : Except Outcome α) :=
  SemM.exNoThrow_error nofun
attribute [semwalk] exNoSO_throwIllFormed
theorem exNoSO_asInt (w : Nat) (v : Val) : ExNoSO (v.asInt w : Except Outcome (PVal w)) := by
  unfold Val.asInt; nodivso
theorem exNoSO_asPtr (v : Val) : ExNoSO (v.asPtr : Except Outcome PPtr) := by
  unfold Val.asPtr; nodivso
attribute [semwalk] exNoSO_asInt exNoSO_asPtr
theorem exNoSO_ptrCmpxchgEq (rs : Recs) (a b : PPtr) : ExNoSO (ptrCmpxchgEq rs a b) := by
  intro e he hso
  rcases ptrCmpxchgEq_error he with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    exact Outcome.noConfusion (show _ = Outcome.stackOverflow from hso)
attribute [semwalk] exNoSO_ptrCmpxchgEq
theorem exNoSO_cmpxchgUpd (t : Ty) (cmp new : Val) (sp : Bool) (rs : Recs) (old : Val) :
    ExNoSO (cmpxchgUpd t cmp new sp rs old) := by
  unfold cmpxchgUpd cmpxchgEq; nodivso
theorem exNoSO_rmwIntUpd (op : RmwOp) (t : Ty) (v : Val) (rs : Recs) (old : Val) :
    ExNoSO (rmwIntUpd op t v rs old) := by
  unfold rmwIntUpd; nodivso
theorem exNoSO_rmwFpUpd (nd : NanDefault) (op : FBinOp) (f : FTy) (c : Nat) (v : Val) (rs : Recs)
    (old : Val) : ExNoSO (rmwFpUpd nd op f c v rs old) := by
  unfold rmwFpUpd; nodivso
/-- A read-modify-write on a block a `tail` call hides raises no `stackOverflow` when its update
raises none: the load's error, the update's, UB or `Mem.hiddenRead`. -/
theorem exNoSO_rmwHidden (m : Mem) (t : Ty) (p : PPtr) (q : Ptr) (a : Nat)
    {f : Mem.RmwUpd} (hf : ∀ rs v, ExNoSO (f rs v)) : ExNoSO (m.rmwHidden t p q a f) := by
  unfold Mem.rmwHidden
  refine SemM.exNoThrow_bind (exNoSO_load _ _ _ _) fun v =>
    SemM.exNoThrow_bind (hf _ v) fun r => ?_
  obtain ⟨_, w⟩ := r
  cases w with
  | some _ => exact SemM.exNoThrow_error nofun
  | none =>
    dsimp only
    split
    · exact SemM.exNoThrow_error nofun
    · exact SemM.exNoThrow_error fun h => by cases h

/-- A read-modify-write raises no `stackOverflow` when its update raises none. -/
theorem exNoSO_rmw (m : Mem) (t : Ty) (p : PPtr) (a : Nat)
    {f : Mem.RmwUpd} (hf : ∀ rs v, ExNoSO (f rs v)) :
    ExNoSO (m.rmw t p a f) := by
  unfold Mem.rmw
  refine SemM.exNoThrow_bind (exNoSO_deref p _ _) fun q => ?_
  split
  · exact exNoSO_rmwHidden m t p q a hf
  · refine SemM.exNoThrow_bind (exNoSO_check _ _ _ _ _) fun _ =>
      SemM.exNoThrow_bind (exNoSO_load _ _ _ _) fun v => SemM.exNoThrow_bind (hf _ v) fun _ => ?_
    nodivso
theorem exNoSO_recSpaceCheck (rs : Recs) (sp : AccSpace) (p : PPtr) :
    ExNoSO (recSpaceCheck rs sp p) := by
  unfold recSpaceCheck; nodivso
/-- An update behind the address-space check (`rmwVia`) raises no `stackOverflow` when the update
raises none. -/
theorem exNoSO_rmwVia (sp : AccSpace) (p : PPtr) {f : Mem.RmwUpd}
    (hf : ∀ rs v, ExNoSO (f rs v)) (rs : Recs) (old : Val) : ExNoSO (rmwVia sp p f rs old) := by
  unfold rmwVia
  split
  · exact hf rs old
  · exact SemM.exNoThrow_bind (exNoSO_recSpaceCheck rs _ p) fun _ => hf rs old
attribute [semwalk] exNoSO_rmw exNoSO_cmpxchgUpd exNoSO_rmwIntUpd exNoSO_rmwFpUpd exNoSO_rmwVia

/-! ### The charges, without a budget -/

theorem exNoSO_charge_none (m : Mem) (n : Nat) : ExNoSO (m.charge none n) := by
  rw [Budget.charge_none]; exact SemM.exNoThrow_ok _
attribute [semwalk] exNoSO_charge_none

/-- A charge under a budget that is `none` (`allocaStep`'s, at `cfg.budget`). -/
theorem exNoSO_charge {B : Option Nat} (hB : B = none) (m : Mem) (n : Nat) :
    ExNoSO (m.charge B n) := by
  rw [hB]; exact exNoSO_charge_none _ _
theorem exNoSO_pushFrameB {cfg : SemCfg} (hcfg : cfg.budget = none) (m : Mem) (f : Nat) :
    ExNoSO (m.pushFrameB cfg f) := by
  unfold Mem.pushFrameB; rw [hcfg]; exact exNoSO_charge_none _ _

attribute [semwalk] exNoSO_charge exNoSO_pushFrameB

/-- Giving stack bytes back never fails (`releaseCopies`). -/
theorem exNoSO_uncharge (m : Mem) (n : Nat) : ExNoSO (m.uncharge n) := SemM.exNoThrow_ok _
attribute [semwalk] exNoSO_uncharge


end NoSO

end LLVM2Lean.IR
