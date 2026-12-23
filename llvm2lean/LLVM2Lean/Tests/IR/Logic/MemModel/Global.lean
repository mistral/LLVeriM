import LLVM2Lean.IR.Spec.MemModel.Global
import LLVM2Lean.IR.Memory.Model.Laws
import FVM.Core.Memory.Policy
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# Tests for `LLVM2Lean.IR.Spec.MemModel.Global`: LLVM's reads of the global part as unknown code

* **A settled read through `ViaRunOk.settled`**: a block's size, `gep`'s read (`blockSize?`), is not
  blind to the memory (`blockSize_not_blind`). As `gep` writes it, with a value for a block that
  does not exist, it is `readGlob` then the read (`blockSize_eq`, `blockSize_via`). With an error
  for a block that does not exist it is the settled read `readSettled` (`blockSize_settled`), so
  unknown code without an operation (`blockSize_settled_via`), and after any operations of any
  thread it answers the same (`blockSize_later`, by `readSettled_steps`).
* **A policy that reads the global part, through `readGlob`**: `aliveOnly` grants an access to a
  live block; it is not blind (`aliveOnly_not_blind`), and its step is unknown code all the same,
  `readGlob` being the observer (`aliveOnly_via`, by `ViaRun.ofPolicyObs`), which keeps every
  `GRel`-stable global fact (`aliveOnly_keeps`).
* **The Boolean reads**: a flag of an existing block is kept by the rely (`unnamedAt_kept`, by
  `statRd_getD_kept`); escape read as a Boolean is not (`not_settled_escapedBool`), and the note of
  the held pointers reads it through the global part (`noteHeld_glob`).
-/

open Lean.Order Std.WP

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Global

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel LLVM2Lean.IR.MemInst

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## A settled read: a block's size -/

/-- A state with the empty memory. -/
def s₁ : St := { mem := Mem.empty }

/-- A memory with a block `1` of size 8. -/
def m₂ : Mem :=
  { blocks := #[BlockMeta.null, { BlockMeta.null with size := 8 }], contents := ∅, frames := [] }

/-- **`blockSize?` is not blind to the memory**: so `ViaRun.pres` does not admit it. -/
theorem blockSize_not_blind : ¬ MemBlind stL (blockSize? 1 : M (Option Nat)) := by
  intro h
  have h1 : (blockSize? 1 : M (Option Nat)).run Orc.zero s₁ = .ret [] (.ok none, s₁) := rfl
  have h2 := h Orc.zero s₁ m₂ [] (.ok none) s₁ h1
  have h3 : (blockSize? 1 : M (Option Nat)).run Orc.zero (stL.set m₂ s₁) =
      .ret [] (.ok (some 8), stL.set m₂ s₁) := rfl
  rw [h3] at h2
  injection h2 with _ h2
  injection h2 with h2 _
  injection h2 with h2
  cases h2

/-- As `gep` writes it, the read is `readGlob` then the read (`getMem_bind_glob`). -/
theorem blockSize_eq (b : BlockId) :
    (blockSize? b : M (Option Nat)) =
      (memOp stL id Op.readGlob >>= fun g => pure (statRd (·.size) b g)) := by
  rw [← getMem_bind_glob, blockSize?_mem]
  simp only [size_glob]

/-- So it is unknown code through the operation `readGlob`. -/
theorem blockSize_via (b : BlockId) : ViaRun stL id (blockSize? b : M (Option Nat)) := by
  rw [blockSize_eq]; exact .bind _ _ (.op _) fun _ => .pure _

/-- The size read with an error for a block that does not exist. -/
def sizeOrErr (b : BlockId) (e : Outcome) : M Nat :=
  blockSize? b >>= fun n? => match n? with
    | some n => pure n
    | none => throw e

/-- **With an error for a block that does not exist, the size read is a settled read.** -/
theorem blockSize_settled (b : BlockId) (e : Outcome) :
    sizeOrErr b e = readSettled stL (statRd (·.size) b) e :=
  SemM.ext fun o s => by
    have h0 : (blockSize? b : M (Option Nat)).run o s =
        .ret [] (.ok (statRd (·.size) b (globOf s.mem)), s) := by
      rw [blockSize?_mem, ← size_glob]; rfl
    have h1 : (blockSize? b : M (Option Nat)).run o s =
        .ret [] (.ok (statRd (·.size) b (glob (stL.get s))), s) := h0
    rw [sizeOrErr, run_bind_ok h1, run_readSettled]
    cases statRd (·.size) b (glob (stL.get s)) <;> rfl

/-- **So it is unknown code with no operation** (`ViaRunOk.settled`, `settled_size`). -/
theorem blockSize_settled_via (b : BlockId) (e : Outcome) : ViaRun stL id (sizeOrErr b e) := by
  rw [blockSize_settled]; exact .settled _ _ (settled_size b)

/-- **After any operations of any thread, the size read answers the same** (`readSettled_steps`):
made at `s` or at `s'`, it gives `n`. -/
theorem blockSize_later {b : BlockId} {n : Nat} (e : Outcome) {s s' : St} (hw : s.mem.Wf)
    (h : statRd (·.size) b (globOf s.mem) = some n) (hs : Steps s.mem s'.mem) (o : Orc) :
    (sizeOrErr b e).run o s' = .ret [] (.ok n, s') := by
  rw [blockSize_settled]
  exact readSettled_steps (L := stL) (settled_size b) e hw h hs o

#guard (match (sizeOrErr 1 (.ub "no block")).run Orc.zero { mem := m₂ } with
  | .ret _ (.ok n, _) => n == 8 | _ => false)
#guard (match (sizeOrErr 1 (.ub "no block")).run Orc.zero s₁ with
  | .ret _ (.error (.ub _), _) => true | _ => false)

/-! ## A policy that reads the global part, through `readGlob` -/

/-- The policy component of the test: the `tagged` flag of `St`. -/
def tagA : Lens St Bool :=
  ⟨StG.tagged, fun p s => { s with tagged := p }, fun _ _ => rfl, fun s => by cases s; rfl,
    fun _ _ _ => rfl⟩

/-- The flag and the memory are disjoint components. -/
theorem tagA_disj : LensDisjoint stL tagA := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The requests of the test: an access to a block, answered by nothing. -/
inductive BlkReq : Type → Type
  | access (b : BlockId) : BlkReq Unit

/-- **A policy that reads the alive set**: an access to a block is granted while it is alive. -/
def aliveOnly : Policy Bool Glob BlkReq Outcome := fun p g r =>
  match r with
  | .access b => match g.blocks[b]? with
    | some k => if k.live = .alive then .ok (p, ()) else .error (.ub "a dead block")
    | none => .error (.ub "no such block")

/-- It reads the global part: two global parts give two verdicts. -/
theorem aliveOnly_not_blind : ¬ aliveOnly.Blind := by
  intro h
  have := h false ⟨#[BlockMeta.null], [], 0, 0, []⟩ ⟨#[], [], 0, 0, []⟩ (.access 0)
  simp [aliveOnly, BlockMeta.null] at this

/-- **Its step is unknown code all the same**, through the observer `readGlob`. -/
theorem aliveOnly_via (b : BlockId) :
    ViaRun stL id (policyStep stL tagA id aliveOnly (.access b) : M Unit) :=
  ViaRun.ofPolicyObs tagA_disj (rg := Op.readGlob) run_readGlob fun _ _ _ => rfl

/-- So it keeps every `GRel`-stable global fact, here a lower bound on the block count. -/
theorem aliveOnly_keeps (b k : Nat) :
    Triple (policyStep stL tagA id aliveOnly (.access b) : M Unit)
      (fun _ s _ => Wf (stL.get s) ∧ k ≤ (glob (stL.get s)).blocks.size)
      (fun _ _ s _ => Wf (stL.get s) ∧ k ≤ (glob (stL.get s)).blocks.size)
      (fun _ s _ => Wf (stL.get s) ∧ k ≤ (glob (stL.get s)).blocks.size, fun _ => True) :=
  (aliveOnly_via b).keeps (fun g => k ≤ g.blocks.size)
    (fun _ _ h (hr : MemInst.GRel _ _) => Nat.le_trans h hr.count) _ fun _ => admissible_const_true

#guard (match (policyStep stL tagA id aliveOnly (.access 1) : M Unit).run Orc.zero
    { mem := m₂ } with
  | .ret _ (.ok (), _) => true | _ => false)
#guard (match (policyStep stL tagA id aliveOnly (.access 1) : M Unit).run Orc.zero s₁ with
  | .ret _ (.error (.ub _), _) => true | _ => false)

/-! ## The Boolean reads -/

/-- **A flag of a block that exists is kept by the rely** (`statRd_getD_kept`). -/
theorem unnamedAt_kept {m m' : Mem} {b : BlockId} (hr : MemInst.GRel (globOf m) (globOf m'))
    (h : b < (globOf m).blocks.size) : m'.unnamedAt b = m.unnamedAt b := by
  rw [unnamedAt_glob, unnamedAt_glob]
  exact statRd_getD_kept _ hr h false

/-- Escape read as a Boolean is not settled, nor is a flag of a block that does not exist. -/
example : ¬ Settled Mem (fun g : Glob => (g.blocks[0]?).map (·.escaped)) := not_settled_escapedBool
example : ¬ Settled Mem (fun g : Glob => some ((statRd (·.unnamed) 1 g).getD false)) :=
  not_settled_unnamedBool

/-- The note of the held pointers depends on the memory only through its global part. -/
example (s : St) (mm : Mem) (qs : List Ptr) :
    s.noteHeld mm.meta? qs = s.noteHeld ({ mm with contents := ∅ } : Mem).meta? qs :=
  noteHeld_glob s rfl qs

end LLVM2Lean.Tests.IR.Logic.MemModel.Global
