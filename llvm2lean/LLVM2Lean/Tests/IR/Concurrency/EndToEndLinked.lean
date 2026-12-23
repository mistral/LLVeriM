import LLVM2Lean.Tests.IR.Concurrency.EndToEnd
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Linked

/-! # EndToEnd, linked: the cross-thread and localization links from the start link

EndToEnd declares `printf`, which sets `errno`, so the start link adds the initial thread's `errno`
object (`e2e_linked_errno`): the root's address table names it from module initialisation on, and
each thread the root creates starts at a set-up of its own object. The start link accepts
EndToEnd (`e2e_link`, its parts decided); the linked module's conditions are decided on its IR
(`e2e_linked_conds`), with the start function as the root and `main` as its creating function
(`OneThreadFns`); `noXLink_linked` and `noLocLink_linked` give the two links of the linked
program's run, from the start function with no argument. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace LLVM2Lean.Tests.IR.Concurrency.EndToEndLinked

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- EndToEnd's linked module, the start link's output (`Start.linkOf`). -/
abbrev e2eLinked : Module := Start.linkOf LLVM2Lean.Tests.IR.Concurrency.EndToEnd.cjMod

/-- **The start link accepts EndToEnd**: no refusal, a `main` without parameters, a linked module
the checker accepts. -/
theorem e2e_link : Start.link LLVM2Lean.Tests.IR.Concurrency.EndToEnd.cjMod = .ok e2eLinked :=
  Start.link_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The link adds the initial thread's `errno` object**: EndToEnd declares `printf`. -/
theorem e2e_linked_errno : e2eLinked.noErrnoObj = false := by decide +kernel

/-- **The linked module's conditions**, each decided on its IR, from the start function: no
parameter rooted (`rootsNoParam`), one thread per function (`OneThreadFns`, with `main` as the
root's creating function), whole accesses to the globals (`WholeAccesses`), pointers only from the
globals and `alloca`s (`PtrsFromAlloca`), the fragment (`SumFrag`), a module that spawns, every
function with an entry block (`entryBlocks`). -/
structure E2eLinkedConds : Prop where
  roots : e2eLinked.rootsNoParam = true
  split : e2eLinked.OneThreadFns (Start.startFn e2eLinked) = true
  whole : e2eLinked.WholeAccesses = true
  ptrs : e2eLinked.PtrsFromAlloca (Start.startFn e2eLinked) = true
  frag : e2eLinked.SumFrag = true
  spawns : e2eLinked.spawns = true
  entry : e2eLinked.entryBlocks = true

theorem e2e_linked_conds : E2eLinkedConds :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- `main` is the linked module's creating function. -/
example : e2eLinked.creatorOf (Start.startFn e2eLinked) = 0 := by decide +kernel

theorem e2e_linked_noXViol (pick : Pick) :
    NoXViol sm race obs (Pg pick e2eLinked) (K0 pick e2eLinked (Start.startFn e2eLinked) []) :=
  noXLink_linked sm race obs e2e_link e2e_linked_conds.ptrs e2e_linked_conds.roots
    e2e_linked_conds.frag e2e_linked_conds.spawns e2e_linked_conds.entry pick

theorem e2e_linked_noLocUnsup (pick : Pick) :
    NoLocUnsup sm race obs (Pg pick e2eLinked) (K0 pick e2eLinked (Start.startFn e2eLinked) []) :=
  noLocLink_linked sm race obs e2e_link e2e_linked_conds.split e2e_linked_conds.whole
    e2e_linked_conds.ptrs e2e_linked_conds.frag e2e_linked_conds.spawns e2e_linked_conds.roots
    e2e_linked_conds.entry pick

end LLVM2Lean.Tests.IR.Concurrency.EndToEndLinked
