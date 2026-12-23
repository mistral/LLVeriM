import LLVM2Lean.IR.Sem.Inst
import FVM.Core.Choice.Refine
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# Runs of the state primitives

What one run of each state primitive of `M` gives: `get` and `modify` (both `@[simp]`, by `rfl`:
the generic `SemM.run_get` and `SemM.run_modify` at `M`), `getMem`, `setMem` and `liftExcept`
(the generic `liftExcept` by `liftExcept_eq`), and the memory accessors `memRead`, `memWrite` and
`liftMem`, whose run is the memory function's result applied to the state; a read of the memory
whose result is unused is no step (`getMem_bind_const`). Also `Val.hasPoison_int_val`
(`@[simp]`): a defined integer holds no poison.

The program logic (`Logic/`), the refinement results (`Refine/`) and the stack-overflow bound
(`Progress/Budget`) rewrite with these. The module is kept out of the `IR.Sem` umbrella, so that
its `@[simp]` lemmas join only the simp sets of the modules that import it.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.SemM

variable {α : Type}

@[simp] theorem run_get (o : Orc) (s : St) : (get : M St).run o s = .ret [] (.ok s, s) := rfl

@[simp] theorem run_modify (f : St → St) (o : Orc) (s : St) :
    (modify f : M Unit).run o s = .ret [] (.ok (), f s) := rfl

/-- The semantics' `liftExcept` is the generic one, core's `liftExcept`, over every heap: the
walker's rules for it (`SemM.noDiv_liftExcept`, …) apply through this. -/
theorem liftExcept_eq {H : Type} [HeapView H] (x : Except Outcome α) :
    (liftExcept x : MG H α) = _root_.liftExcept x := by
  cases x <;> rfl

theorem run_getMem (o : Orc) (s : St) : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl

theorem run_setMem (m : Mem) (o : Orc) (s : St) :
    (setMem m : M Unit).run o s = .ret [] (.ok (), s.setMem m) := rfl

theorem run_liftExcept (x : Except Outcome α) (o : Orc) (s : St) :
    (liftExcept x : M α).run o s = .ret [] (x, s) := by
  cases x <;> rfl

theorem run_memWrite (f : Mem → Except Outcome Mem) (o : Orc) (s : St) :
    (memWrite f).run o s = match f s.mem with
      | .ok m => .ret [] (.ok (), s.setMem m)
      | .error e => .ret [] (.error e, s) := by
  simp only [memWrite]
  rw [run_bind_ok (run_getMem o s), T.prepend_nil]
  cases f s.mem with
  | ok m => rw [liftExcept_ok, pure_bind, run_setMem]
  | error e => rw [liftExcept_error, run_bind_error (run_throw _ _ _)]

theorem run_memRead (f : Mem → Except Outcome α) (o : Orc) (s : St) :
    (memRead f).run o s = .ret [] (f s.mem, s) := by
  simp only [memRead]
  rw [run_bind_ok (run_getMem o s), T.prepend_nil, run_liftExcept]

theorem run_liftMem (f : Mem → Except Outcome (α × Mem)) (o : Orc) (s : St) :
    (liftMem f).run o s = match f s.mem with
      | .ok (a, m) => .ret [] (.ok a, s.setMem m)
      | .error e => .ret [] (.error e, s) := by
  simp only [liftMem]
  rw [run_bind_ok (run_getMem o s), T.prepend_nil]
  cases f s.mem with
  | ok p =>
    obtain ⟨a, m⟩ := p
    rw [liftExcept_ok, pure_bind, run_bind_ok (run_setMem m o s), T.prepend_nil, run_pure]
  | error e => rw [liftExcept_error, run_bind_error (run_throw _ _ _)]

/-- Reading the memory without using it is no step at all. Not `@[simp]` here: `Refine/Inst` makes
it one for the refinement proofs. -/
theorem getMem_bind_const (x : M α) : (getMem >>= fun _ => x) = x :=
  SemM.ext fun o s => by rw [run_bind_ok (run_getMem o s), T.prepend_nil]

@[simp] theorem Val.hasPoison_int_val {w : Nat} (x : BitVec w) :
    (Val.int w (.val x)).hasPoison = false :=
  rfl

end LLVM2Lean.IR
