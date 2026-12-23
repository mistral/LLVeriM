import FVM.Core.Memory.Prog
import LLVM2Lean.IR.Spec.MemModel.Lens
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Memory.Model.LawsBulk
import LLVM2Lean.IR.Memory.Model.LawsRealloc
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# LLVM2Lean's memory adapters are `memOp`: the general forms and the sites outside the one map

The semantics' memory steps are the generic memory operation through the lens `stL`
(`MemModel.Lens`; docs: what LLVM2Lean takes from FVM, "The semantics' memory steps through the
lens"). The general forms: `liftMem` of the handler is `memOp` (`liftMem_run_eq`, `liftMem_eq`);
`memWrite` and `memRead` of a step the handler runs are too (`memWrite_run_eq`, `memRead_run_eq`); a
`memRead` whose answer and error are mapped is `memOp` with the error map as the lens's error
injection, then the answer mapped (`memRead_mapped_eq`); a `memRead` continues only with what it
read (`memRead_bind_congr`). A site that issues a request with an operation is that operation by one
theorem built on them (`memAccess_toOp`, `IR/Spec/MemModel/ToOp.lean`);
`IR/Spec/MemModel/Coverage.lean` is the table of the accesses that theorem leaves out, with their
lemma or class.

The lemmas here are for those accesses:

* `allocaStep`'s stack charge, on the lens before the request `alloca`: the operation `charge`
  (`memWrite_charge_eq`);
* the dead arguments' poison writes, requests of the access policy: the instance's `poisonArg`
  (`memWrite_poisonArg_eq`, `poisonParam_eq`);
* `freeCopy` of a `byval` copy at the call's end, whose guard reads the memory: `memOp` where the
  block is marked as a copy (`memWrite_freeCopy_eq`), so wherever it was marked at an earlier state
  and the global part has moved within `GRel` since, as the mark is a static field
  (`copyAt_of_grel`, `memWrite_freeCopy_of_grel`). The guard is discharged at every call
  instruction of the reference run (`callInst_freeCopy`, `IR/CallKept/Steps.lean`;
  `runAt_callInst_freeCopy`, `IR/CallKept/Owned.lean`);
* `ptrtoint`'s exposure at `Mem` (`StG.expose`): the held pointers, then `escape` (`expose_eq`);
* `pushFrameB`, `pushFrame` then `charge` up to the state an error carries (`errAt`): `memWrite`
  keeps the state before the step on any error, the sequence the one after the push when `charge`
  overflows. The two agree under `kindQE`, whose `exhausted` error asks nothing of the owned part:
  a `kindQE` triple of the sequence is one of the real step (`ltripleL_of_errAt`,
  `memWrite_pushFrameB_ltripleL`).
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel
variable {w : Who}

/-! ## The general forms -/

/-- `liftMem` of the handler is `memOp`, as programs (`liftMem_run_eq`). -/
theorem liftMem_eq {β : Type} (o : Op β) :
    (liftMem (MemModel.run (μ := Mem) o) : M β) = memOp stL id o :=
  SemM.ext fun orc s => liftMem_run_eq o orc s

/-- **`memWrite` of a step the handler runs** is `memOp`, run for run (`run_memWrite`,
`IR/Sem/RunSimp.lean`). -/
theorem memWrite_run_eq (o : Op Unit) (f : Mem → Except Outcome Mem)
    (hf : ∀ m, MemModel.run (μ := Mem) o m = unitAns (f m)) (orc : Orc) (s : St) :
    (memWrite f).run orc s = (memOp stL id o : M Unit).run orc s := by
  rw [run_memWrite, run_memOp, show stL.get s = s.mem from rfl, hf]
  cases f s.mem <;> rfl

/-- `memWrite` of a step the handler runs is `memOp`, as programs (`memWrite_run_eq`). -/
theorem memWrite_eq (o : Op Unit) (f : Mem → Except Outcome Mem)
    (hf : ∀ m, MemModel.run (μ := Mem) o m = unitAns (f m)) :
    (memWrite f : M Unit) = memOp stL id o :=
  SemM.ext (memWrite_run_eq o f hf)

/-- **`memRead` of an observer the handler runs** is `memOp`, run for run (`run_memRead`). -/
theorem memRead_run_eq {α : Type} (o : Op α) (f : Mem → Except Outcome α)
    (hf : ∀ m, MemModel.run (μ := Mem) o m = withMem m (f m)) (orc : Orc) (s : St) :
    (memRead f).run orc s = (memOp stL id o : M α).run orc s := by
  rw [run_memRead, run_memOp, show stL.get s = s.mem from rfl, hf]
  have hs : stL.set s.mem s = s := stL.set_get s
  cases f s.mem with
  | ok w => show T.ret [] (Except.ok w, s) = T.ret [] (Except.ok w, stL.set s.mem s); rw [hs]
  | error e => rfl

/-- `memRead` of an observer the handler runs is `memOp`, as programs (`memRead_run_eq`). -/
theorem memRead_eq {α : Type} (o : Op α) (f : Mem → Except Outcome α)
    (hf : ∀ m, MemModel.run (μ := Mem) o m = withMem m (f m)) :
    (memRead f : M α) = memOp stL id o :=
  SemM.ext (memRead_run_eq o f hf)

/-- **A `memRead` with its answer mapped by `φ` and its error by `ψ`** is `memOp` with `ψ` as the
error injection, then `φ` (`checkDerefBytes`, the record check `checkR`, a `byval` read mapped to
poison). -/
theorem memRead_mapped_eq {α β : Type} (o : Op α) (f : Mem → Except Outcome α)
    (hf : ∀ m, MemModel.run (μ := Mem) o m = withMem m (f m)) (g : Except Outcome α → Except Outcome β)
    (φ : α → β) (ψ : Outcome → Outcome) (hg : ∀ x, g x = (x.map φ).mapError ψ) :
    (memRead fun mm => g (f mm)) = (do let a ← (memOp stL ψ o : M α); pure (φ a)) := by
  apply SemM.ext
  intro orc s
  have hs : stL.set s.mem s = s := stL.set_get s
  cases h : f s.mem with
  | ok a =>
    have h₁ : (memOp stL ψ o : M α).run orc s = .ret [] (.ok a, s) := by
      rw [run_memOp, show stL.get s = s.mem from rfl, hf, h]
      show T.ret [] (_, stL.set s.mem s) = _
      rw [hs]
    rw [run_memRead, run_bind_ok h₁, h, hg]
    rfl
  | error e =>
    have h₁ : (memOp stL ψ o : M α).run orc s = .ret [] (.error (ψ e), s) := by
      rw [run_memOp, show stL.get s = s.mem from rfl, hf, h]
      rfl
    rw [run_memRead, run_bind_error h₁, h, hg]
    rfl

/-- **A `memRead` continues only with what it read**: two continuations that agree on the
answers `f` gives make the same program. -/
theorem memRead_bind_congr {α β : Type} {f : Mem → Except Outcome α} {k k' : α → M β}
    (h : ∀ m a, f m = .ok a → k a = k' a) : (memRead f >>= k) = (memRead f >>= k') := by
  apply SemM.ext
  intro orc s
  cases hf : f s.mem with
  | ok a =>
    have hr : (memRead f).run orc s = .ret [] (.ok a, s) := by rw [run_memRead, hf]
    rw [run_bind_ok hr, run_bind_ok hr, h s.mem a hf]
  | error e =>
    have hr : (memRead f).run orc s = .ret [] (.error e, s) := by rw [run_memRead, hf]
    rw [run_bind_error hr, run_bind_error hr]

/-! ## The sites the one map leaves out

A request with an operation (`CReq.toOp`) is that operation through the lens by one theorem
(`memAccess_toOp`, `IR/Spec/MemModel/ToOp.lean`). The lemmas here are for the accesses it leaves
out: `allocaStep`'s stack charge (on the lens, not a request), the dead arguments' poison writes
(the access policy's requests, which reach memory through the policy step) and `freeCopy`, whose
guard reads the memory. -/

section
variable (orc : Orc) (s : St)

/-- `allocaStep`'s stack charge, a step of its own before the placement (the request `alloca`). -/
theorem memWrite_charge_eq (B : Option Nat) (n : Nat) :
    (memWrite (·.charge B n)).run orc s = (memOp stL id (Op.charge B n) : M Unit).run orc s :=
  memWrite_run_eq _ _ (fun _ => rfl) orc s

/-- The request `poisonArg` at `Mem` (`argAtExit`), an access policy's write: the instance's
`poisonArg`. -/
theorem memWrite_poisonArg_eq (n : Option Nat) (v : Val) :
    (memWrite fun mm => .ok (mm.poisonArg n v)).run orc s =
      (memOp stL id (Op.poisonArg n v) : M Unit).run orc s :=
  memWrite_run_eq _ _ (fun _ => rfl) orc s

/-- `Frame.freeCopy`, of a block marked as a copy (`Mem.copyAt`, `freeCopyRun`'s guard). -/
theorem memWrite_freeCopy_eq {v : Val}
    (hv : ∀ q : Ptr, v = .ptr (.val q) → s.mem.copyAt q.blk = true) :
    (memWrite fun mm => .ok (mm.freeCopy v)).run orc s =
      (memOp stL id (Op.freeCopy v) : M Unit).run orc s := by
  have h : MemModel.run (μ := Mem) (Op.freeCopy v) s.mem = .ok ((), s.mem.freeCopy v) :=
    run_freeCopy hv
  rw [run_memWrite, run_memOp, show stL.get s = s.mem from rfl, h]
  rfl

/-- **`Frame.freeCopy` of a `byval` copy**: the block was marked as a copy at `m₀` (when made,
`run_allocCopy_copyAt`) and the global part moved within `GRel` since (every operation's
`glob_rel`, `GRel.trans`), so the guard holds (`copyAt_of_grel`: the mark is static). -/
theorem memWrite_freeCopy_of_grel {m₀ : Mem} {p : Ptr} (hc : m₀.copyAt p.blk = true)
    (hg : MemInst.GRel (globOf m₀) (globOf s.mem)) :
    (memWrite fun mm => .ok (mm.freeCopy (.ptr (.val p)))).run orc s =
      (memOp stL id (Op.freeCopy (.ptr (.val p))) : M Unit).run orc s :=
  memWrite_freeCopy_eq orc s fun q hq => by
    cases hq
    exact copyAt_of_grel hg hc

end

/-! ## `poisonParam`, `ptrtoint` -/

/-- **`poisonParam`** (`IR/Sem/Frame.lean`): `poisonArg` at the parameter's dead extent, or
nothing (`ParamAttrs.poisonMem`). -/
theorem poisonParam_eq (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    poisonParam a unwind x = match a.byval, x, a.deadExtent unwind with
      | none, some v, some n => (memOp stL id (Op.poisonArg n v) : M Unit)
      | _, _, _ => pure () := by
  rw [show poisonParam a unwind x = memWrite fun mm => .ok (a.poisonMem unwind x mm) from rfl]
  apply SemM.ext
  intro orc s
  unfold ParamAttrs.poisonMem
  rcases a.byval with _ | t <;> rcases x with _ | v <;> rcases a.deadExtent unwind with _ | n <;>
    first
    | exact memWrite_run_eq _ _ (fun _ => rfl) orc s
    | (rw [run_memWrite]; rfl)

/-- **`ptrtoint`'s exposure** (`StG.expose`, `IR/Sem/State.lean`; `castVal`, also in constant
evaluation): the pointers the environment holds (outside the memory), then the instance's
`escape` of the block. -/
theorem expose_eq (q : Ptr) :
    (modify (·.expose q) : M Unit) =
      (do modify fun s : St => s.noteHeld s.mem.meta? [q]
          (memOp stL id (Op.escape q.blk) : M Unit)) :=
  SemM.ext fun _ _ => rfl

/-! ## `pushFrameB` as two operations -/

/-- The run `r` with the state an error carries replaced by `s`. -/
def errAt {α : Type} (s : St) : T Event (Except Outcome α × St) → T Event (Except Outcome α × St)
  | .ret l (.error e, _) => .ret l (.error e, s)
  | r => r

/-- **`pushFrameB` is `pushFrame` then `charge`** as programs of `M`, up to the state a stack
overflow carries (`pushFrameB_eq` at the memory level). -/
theorem memWrite_pushFrameB_run (cfg : SemCfg) (f : Nat) (orc : Orc) (s : St) :
    (memWrite (·.pushFrameB cfg f)).run orc s =
      errAt s ((do
        (memOp stL id Op.pushFrame : M Unit)
        (memOp stL id (Op.charge cfg.budget (cfg.cost.push f)) : M Unit) : M Unit).run orc s) := by
  have hP : (memOp stL id Op.pushFrame : M Unit).run orc s =
      .ret [] (.ok (), s.setMem s.mem.pushFrame) := rfl
  rw [run_memWrite, run_bind_ok hP, T.prepend_nil, run_memOp,
    show stL.get (s.setMem s.mem.pushFrame) = s.mem.pushFrame from rfl]
  show (match s.mem.pushFrame.charge cfg.budget (cfg.cost.push f) with
    | .ok m => T.ret [] (Except.ok (), s.setMem m)
    | .error e => T.ret [] (Except.error e, s)) = _
  rw [show MemModel.run (μ := Mem) (Op.charge cfg.budget (cfg.cost.push f)) s.mem.pushFrame =
    unitAns (s.mem.pushFrame.charge cfg.budget (cfg.cost.push f)) from rfl]
  cases s.mem.pushFrame.charge cfg.budget (cfg.cost.push f) <;> rfl

/-! ## Triples across the state an error carries -/

section ErrAt

open Lean.Order Std.WP MProp

/-- **A `kindQE` triple of `y` is one of `x`** when `x` is `y` up to the state an error carries
(`hxy`, `errAt`) and every error of `y` that does not leave the state as it was is `exhausted`
(`hk`): `kindQE` asks nothing of the owned part on an `exhausted` error, so it holds at the state
before as well. -/
theorem ltripleL_of_errAt {α : Type} {x y : M α}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {κ : Outcome → ErrKind}
    {tp : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hxy : ∀ o s, x.run o s = errAt s (y.run o s))
    (hk : ∀ o s l e s', y.run o s = .ret l (.error e, s') → s' = s ∨ κ e = .exhausted)
    (hy : LTriple stL y P Q (kindQE κ tp) D) :
    LTriple stL x P Q (kindQE κ tp) D := by
  intro R
  refine ⟨fun o s hi hpre => ?_⟩
  have hw := (hy R).le_wp o s hi hpre
  obtain ⟨hwf, hown⟩ := hpre
  rw [wp_eq] at hw ⊢
  rw [hxy]
  revert hw
  cases hr : y.run o s with
  | div t => intro hw; exact hw
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok a => intro hw; exact hw
    | error e =>
      intro hw
      rcases hk o s l e s' hr with h | h
      · cases h; exact hw
      · exact ⟨hwf, own_mono (sep_mono fun r _ => kindQE_exhausted h s _ r) hown⟩

/-- `charge` fails only with a stack overflow. -/
theorem charge_error {B : Option Nat} {n : Nat} {m : Mem} {e : Outcome}
    (h : m.charge B n = .error e) : e = .stackOverflow := by
  unfold Mem.charge at h
  split at h
  · cases h
  · cases h; rfl

/-- `pushFrameB`'s two operations change the state an error carries only on `charge`'s
overflow. -/
theorem pushFrameB_seq_err (cfg : SemCfg) (f : Nat) (o : Orc) (s : St) (l : List Event)
    (e : Outcome) (s' : St)
    (h : ((do
        (memOp stL id Op.pushFrame : M Unit)
        (memOp stL id (Op.charge cfg.budget (cfg.cost.push f)) : M Unit) : M Unit).run o s) =
      .ret l (.error e, s')) :
    s' = s ∨ MemInst.kind e = .exhausted := by
  have hP : (memOp stL id Op.pushFrame : M Unit).run o s =
      .ret [] (.ok (), s.setMem s.mem.pushFrame) := rfl
  rw [run_bind_ok hP, T.prepend_nil, run_memOp,
    show stL.get (s.setMem s.mem.pushFrame) = s.mem.pushFrame from rfl,
    show MemModel.run (μ := Mem) (Op.charge cfg.budget (cfg.cost.push f)) s.mem.pushFrame =
      unitAns (s.mem.pushFrame.charge cfg.budget (cfg.cost.push f)) from rfl] at h
  cases h₂ : s.mem.pushFrame.charge cfg.budget (cfg.cost.push f) with
  | error e₂ =>
    rw [h₂] at h
    cases h
    exact .inr (by rw [charge_error h₂]; rfl)
  | ok m'' =>
    rw [h₂] at h
    cases h

/-- **`pushFrameB`'s `kindQE` triple from that of `pushFrame` then `charge`**
(`memWrite_pushFrameB_run`, `pushFrameB_seq_err`). -/
theorem memWrite_pushFrameB_ltripleL (cfg : SemCfg) (f : Nat)
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Unit → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {tp : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hy : LTriple stL (do
        (memOp stL id Op.pushFrame : M Unit)
        (memOp stL id (Op.charge cfg.budget (cfg.cost.push f)) : M Unit) : M Unit) P Q
      (kindQE MemInst.kind tp) D) :
    LTriple stL (memWrite (·.pushFrameB cfg f) : M Unit) P Q (kindQE MemInst.kind tp) D :=
  ltripleL_of_errAt (fun o s => memWrite_pushFrameB_run cfg f o s) (pushFrameB_seq_err cfg f) hy

end ErrAt

end LLVM2Lean.IR.MemInst
