import LLVM2Lean.IR.Sem.HeapClass

/-!
# The OS entries run on the main thread only

The OS state is a field of each thread's state (`StG.os`), and the pool shares only the heap's
shared part between threads. So the OS entries run on one thread, the main thread outside any
launch, whose copy is then the process's OS state: on another thread, or in a GPU launch, an OS
entry is `unsupported` (`Sys.onMain`). A step sees only its own thread, so the gate reads the
running thread (`Who`), not whether other threads are live.

A module whose threads start outside it passes the gate while the process has other threads; that
gap is the one every environment step that calls back into the module has.
-/

namespace LLVM2Lean.IR
open FVM
namespace Sys

/-- **Whether the running thread may run an OS entry**: the main thread (`Tid.root`), outside any
launch. -/
def mainOnly (w : Who) : Bool := w.tid == .root && w.place.isNone

/-- The reason an OS entry outside the main thread gives. -/
def offMainMsg : String :=
  "a system call outside the main thread (the OS state is the main thread's alone)"

/-- **The main-thread gate of the OS entries**: `x` on the main thread outside any launch
(`mainOnly`), `unsupported` on another thread or in a launch. Reducible, so that a walk of the
code that calls it sees its branch. -/
@[reducible] def onMain [Who] {H α : Type} [HeapView H] (x : MG H α) : MG H α :=
  if mainOnly ‹Who› then x else unsupported offMainMsg

/-- The main thread of a sequential run passes the gate. -/
@[simp] theorem mainOnly_main : mainOnly Who.main = true := rfl

/-- On the main thread outside any launch the gate is the entry itself. -/
theorem onMain_of_mainOnly {H α : Type} [HeapView H] {w : Who} (h : mainOnly w = true)
    (x : MG H α) : onMain (H := H) x = x := by
  simp only [onMain, h, ite_true]

/-- On another thread, or in a launch, the gate is `unsupported`. -/
theorem onMain_of_not_mainOnly {H α : Type} [HeapView H] {w : Who} (h : mainOnly w = false)
    (x : MG H α) : onMain (H := H) x = unsupported offMainMsg := by
  simp only [onMain, h, Bool.false_eq_true, ite_false]

/-- The main thread of a sequential run runs its OS entries. -/
@[simp] theorem onMain_main {H α : Type} [HeapView H] (x : MG H α) :
    (haveI : Who := Who.main; onMain (H := H) x) = x :=
  onMain_of_mainOnly (w := Who.main) mainOnly_main x

/-- The gate writes nothing beside what the entry writes. -/
theorem fixes_onMain {H α τ : Type} [HeapView H] [Who] {f : StG H → τ} {x : MG H α}
    (hx : Fixes f x) : Fixes f (onMain x) := by
  unfold onMain; split
  · exact hx
  · exact Fixes.throw' _

end Sys
end LLVM2Lean.IR
