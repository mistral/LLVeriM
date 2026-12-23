import LLVM2Lean.Tests.CaseStudies.F7.CreateJoin
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Linked

/-! # CreateJoin, linked: the cross-thread and localization links from the start link

CreateJoin declares `printf`, which sets `errno`, so the start link adds the initial thread's `errno`
object (`cj_linked_errno`): the root's address table names it from module initialisation on, and
each thread the root creates starts at a set-up of its own object. The start link accepts
CreateJoin (`cj_link`, its parts decided); the linked module's conditions are decided on its IR
(`cj_linked_conds`), with the start function as the root and `main` as its creating function
(`OneThreadFns`); `noXLink_linked` and `noLocLink_linked` give the two links of the linked
program's run, from the start function with no argument. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.CreateJoinLinked

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- CreateJoin's linked module, the start link's output (`Start.linkOf`). -/
abbrev cjLinked : Module := Start.linkOf CaseStudies.F7.CreateJoin.cjMod

/-- **The start link accepts CreateJoin**: no refusal, a `main` without parameters, a linked module
the checker accepts. -/
theorem cj_link : Start.link CaseStudies.F7.CreateJoin.cjMod = .ok cjLinked :=
  Start.link_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The link adds the initial thread's `errno` object**: CreateJoin declares `printf`. -/
theorem cj_linked_errno : cjLinked.noErrnoObj = false := by decide +kernel

/-- **The linked module's conditions**, each decided on its IR, from the start function: no
parameter rooted (`rootsNoParam`), one thread per function (`OneThreadFns`, with `main` as the
root's creating function), whole accesses to the globals (`WholeAccesses`), pointers only from the
globals and `alloca`s (`PtrsFromAlloca`), the fragment (`SumFrag`), a module that spawns, every
function with an entry block (`entryBlocks`). -/
structure CjLinkedConds : Prop where
  roots : cjLinked.rootsNoParam = true
  split : cjLinked.OneThreadFns (Start.startFn cjLinked) = true
  whole : cjLinked.WholeAccesses = true
  ptrs : cjLinked.PtrsFromAlloca (Start.startFn cjLinked) = true
  frag : cjLinked.SumFrag = true
  spawns : cjLinked.spawns = true
  entry : cjLinked.entryBlocks = true

theorem cj_linked_conds : CjLinkedConds :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- `main` is the linked module's creating function. -/
example : cjLinked.creatorOf (Start.startFn cjLinked) = 0 := by decide +kernel

theorem cj_linked_noXViol (pick : Pick) :
    NoXViol sm race obs (Pg pick cjLinked) (K0 pick cjLinked (Start.startFn cjLinked) []) :=
  noXLink_linked sm race obs cj_link cj_linked_conds.ptrs cj_linked_conds.roots
    cj_linked_conds.frag cj_linked_conds.spawns cj_linked_conds.entry pick

theorem cj_linked_noLocUnsup (pick : Pick) :
    NoLocUnsup sm race obs (Pg pick cjLinked) (K0 pick cjLinked (Start.startFn cjLinked) []) :=
  noLocLink_linked sm race obs cj_link cj_linked_conds.split cj_linked_conds.whole
    cj_linked_conds.ptrs cj_linked_conds.frag cj_linked_conds.spawns cj_linked_conds.roots
    cj_linked_conds.entry pick

end CaseStudies.ThreadWalk.CreateJoinLinked
