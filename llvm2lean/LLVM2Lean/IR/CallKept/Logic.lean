import FVM.Core.Memory.Prog
import LLVM2Lean.IR.CallKept.Steps
import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The call rule: a fact a whole call keeps crosses a framed call

The generic program logic (`FVM.Core.Memory.Prog`) moves facts about the global part through
an operation by its modifies relation, and through unknown code by the instance's rely `GRel`
(`ViaRun.keeps`). Two guards a caller needs after a call are global but not `GRel`-stable: the
access guard `AccessOK` (its `hidden = false`) and `alloca`'s guard `frames ≠ []`
(`IR/Memory/Model/Sep.lean`). A whole call keeps them (`Module.call_kept`: `CallKept` from the
call's start to its end, for every call of every module). This module turns that into a rule of
the local triple through the lens `stL` (`IR/Spec/MemModel/Lens.lean`):

* `CallStable Φ`: `Φ` on the global part is kept by every pair related by `CallKept`; `AccessOK`
  and `frames ≠ []` are (`callStable_accessOK`, `callStable_frames_ne_nil`), and so are
  conjunctions and universal statements of such facts;
* `Module.call_stable`: a call keeps a `CallStable` fact, as a state triple (`KT`);
* **the call rule** `Module.call_rule`: any local triple of a call carries a `CallStable` fact from
  its precondition to its return (`LTriple.andTriple`); the frame, the errors and the divergence
  are the triple's. `Module.call_rule_accessOK` and `Module.call_rule_frames_ne_nil` are its two
  instances.

A `tail` call has hidden the caller's own stack blocks and its `byval` blocks before
`Module.call` starts, so `Module.call_rule_accessOK` cannot carry their access guard across it;
what crosses the callee is the caller's relation `CallerSusp` (`callStable_callerSusp`), from the
step that suspends the frame (`kt_fnStep_callerSusp`) to `fnResume`'s reveal
(`kt_fnResume_callKept`), composed on runs by `callInst_kept` (`IR/CallKept/Steps.lean`).

The rule has no hypothesis but the triple: the primitive obligations hold (`keepSteps`,
`IR/CallKept/Steps.lean`). What it does not give is the caller's ownership: a block the caller
keeps through the call is framed by the callee's triple (`LTriple.frame`), which is the callee's
contract. The steps around the call have local triples in `IR/CallKept/Local.lean`: the
callee's entry (`ltripleL_initFn`), the caller's resumption after a return when the call's
arguments end plainly (`ltripleL_fnResume_ret_callKept`, from the caller's whole-state triple of
the resume), and the pop of a frame that owns no block
(`ltripleL_popFrame`); `Mem.Wf`, which a callee's triple asks at its ends, is kept by those steps
and by every step of the semantics, so by a whole call (`Module.call_wf`,
`IR/CallKept/WfCall.lean`). A store after the call is `memOp` only where the effect check passes
the access unchanged (a rooted parameter or an `inrange` constant turns `StG.accessFree` off for
the rest of the run; the access policy's `policed` rule). The worked examples, a call followed by a
store into a block the caller owns, as a program shape and at the caller with the resume, are in
`LLVM2Lean/Tests/IR/CallKept/Logic.lean`.
-/

open Std.WP

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst FVM.Memory MProp
variable {w : Who}

/-! ## Facts a whole call keeps -/

/-- **A fact on the global part kept by every pair related by `CallKept`**: one that holds after a
call if it held before it. -/
def CallStable (Φ : Glob → Prop) : Prop := ∀ g g', CallKept g g' → Φ g → Φ g'

/-- The access guard is `CallKept`-stable (`CallKept.accessOK`). -/
theorem callStable_accessOK (q : Ptr) (n a : Nat) (acc : Mem.Access) :
    CallStable fun g => AccessOK g q n a acc :=
  fun _ _ h hA => h.accessOK hA

/-- `alloca`'s guard is `CallKept`-stable (`CallKept.frames_ne_nil`). -/
theorem callStable_frames_ne_nil : CallStable fun g => g.frames ≠ [] :=
  fun _ _ h hf => h.frames_ne_nil hf

theorem CallStable.and {Φ Ψ : Glob → Prop} (hΦ : CallStable Φ) (hΨ : CallStable Ψ) :
    CallStable fun g => Φ g ∧ Ψ g :=
  fun g g' h ⟨h₁, h₂⟩ => ⟨hΦ g g' h h₁, hΨ g g' h h₂⟩

/-- A family of stable facts, all of them (the access guard of every pointer in a list). -/
theorem CallStable.all {ι : Sort _} {Φ : ι → Glob → Prop} (hΦ : ∀ i, CallStable (Φ i)) :
    CallStable fun g => ∀ i, Φ i g :=
  fun g g' h hall i => hΦ i g g' h (hall i)

/-- A fact that does not read the global part. -/
theorem CallStable.const (p : Prop) : CallStable fun _ => p := fun _ _ _ h => h

/-- **The caller's relation at a suspension is stable** (`CallerSusp`, `IR/CallKept/Steps.lean`):
across a `tail` call it is what the callee keeps, from the suspension to the callee's end. -/
theorem callStable_callerSusp (m : Module) (fr : FnFrame) (g : Glob) :
    CallStable (CallerSusp m fr g) :=
  fun _ _ h hs => hs.callKept h

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Memory MemInst CallKept

variable {w : Who}

variable {cfg : SemCfg} {m : Module}

/-- **A call keeps a `CallStable` fact**, as a state triple: from `Module.call_kept`, with the
global part at the call's start as the snapshot. -/
theorem Module.call_stable (cfg : SemCfg) (m : Module) {Φ : Glob → Prop} (hΦ : CallStable Φ)
    (c : CallTarget) :
    KT (fun s => Φ (globOf s.mem)) (Module.call cfg m c) (fun _ s => Φ (globOf s.mem)) :=
  KT.intro fun s₀ h₀ => (Module.call_kept cfg m (globOf s₀.mem) c).conseq
    (fun s hs => by subst hs; rfl) (fun _ _ hk => hΦ _ _ hk h₀)

/-- **The call rule**: a local triple of a call, through the lens `stL`, carries a `CallStable`
fact on the global part from its precondition to its return. The owned memory, the frame, the
error assertion and the divergence postcondition are the triple's (`LTriple.andTriple` with
`Module.call_stable`). An unwinding is a return of `Module.call` (`Ret.unwind`) and gets the
fact; only an error (an `Outcome`) is not a return to the caller, so the fact is not asked
there. -/
theorem Module.call_rule {Φ : Glob → Prop} (hΦ : CallStable Φ)
    {c : CallTarget} {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple stL (Module.call cfg m c) (fun o s hi r => P o s hi r ∧ Φ (globOf s.mem))
      (fun v o s hi r => Q v o s hi r ∧ Φ (globOf s.mem)) QE D :=
  h.andTriple (D' := DivPost.partial) (Module.call_stable cfg m hΦ c)

/-- **The access guard across a call**, in the local triple. -/
theorem Module.call_rule_accessOK {c : CallTarget}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple stL (Module.call cfg m c) P Q QE D) (q : Ptr) (n a : Nat) (acc : Mem.Access) :
    LTriple stL (Module.call cfg m c)
      (fun o s hi r => P o s hi r ∧ AccessOK (globOf s.mem) q n a acc)
      (fun v o s hi r => Q v o s hi r ∧ AccessOK (globOf s.mem) q n a acc) QE D :=
  Module.call_rule (callStable_accessOK q n a acc) h

/-- **`alloca`'s guard across a call**, in the local triple. -/
theorem Module.call_rule_frames_ne_nil {c : CallTarget}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple stL (Module.call cfg m c) (fun o s hi r => P o s hi r ∧ s.mem.frames ≠ [])
      (fun v o s hi r => Q v o s hi r ∧ s.mem.frames ≠ []) QE D :=
  Module.call_rule callStable_frames_ne_nil h

end LLVM2Lean.IR
