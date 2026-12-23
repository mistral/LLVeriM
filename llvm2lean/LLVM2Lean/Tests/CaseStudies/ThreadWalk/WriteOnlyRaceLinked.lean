import LLVM2Lean.Tests.CaseStudies.F9.WriteOnlyRace
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Linked

/-! # WriteOnlyRace, linked: the cross-thread and localization links from the start link

WriteOnlyRace declares `printf`, which sets `errno`, so the start link adds the initial thread's `errno`
object (`wor_linked_errno`): the root's address table names it from module initialisation on, and
each thread the root creates starts at a set-up of its own object. The start link accepts
WriteOnlyRace (`wor_link`, its parts decided); the linked module's conditions are decided on its IR
(`wor_linked_conds`), with the start function as the root and `main` as its creating function
(`OneThreadFns`); `noXLink_linked` and `noLocLink_linked` give the two links of the linked
program's run, from the start function with no argument. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.WriteOnlyRaceLinked

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- WriteOnlyRace's linked module, the start link's output (`Start.linkOf`). -/
abbrev worLinked : Module := Start.linkOf CaseStudies.F9.WriteOnlyRace.worMod

/-- **The start link accepts WriteOnlyRace**: no refusal, a `main` without parameters, a linked module
the checker accepts. -/
theorem wor_link : Start.link CaseStudies.F9.WriteOnlyRace.worMod = .ok worLinked :=
  Start.link_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The link adds the initial thread's `errno` object**: WriteOnlyRace declares `printf`. -/
theorem wor_linked_errno : worLinked.noErrnoObj = false := by decide +kernel

/-- **The linked module's conditions**, each decided on its IR, from the start function: no
parameter rooted (`rootsNoParam`), one thread per function (`OneThreadFns`, with `main` as the
root's creating function), whole accesses to the globals (`WholeAccesses`), pointers only from the
globals and `alloca`s (`PtrsFromAlloca`), the fragment (`SumFrag`), a module that spawns, every
function with an entry block (`entryBlocks`). -/
structure WorLinkedConds : Prop where
  roots : worLinked.rootsNoParam = true
  split : worLinked.OneThreadFns (Start.startFn worLinked) = true
  whole : worLinked.WholeAccesses = true
  ptrs : worLinked.PtrsFromAlloca (Start.startFn worLinked) = true
  frag : worLinked.SumFrag = true
  spawns : worLinked.spawns = true
  entry : worLinked.entryBlocks = true

theorem wor_linked_conds : WorLinkedConds :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- `main` is the linked module's creating function. -/
example : worLinked.creatorOf (Start.startFn worLinked) = 0 := by decide +kernel

theorem wor_linked_noXViol (pick : Pick) :
    NoXViol sm race obs (Pg pick worLinked) (K0 pick worLinked (Start.startFn worLinked) []) :=
  noXLink_linked sm race obs wor_link wor_linked_conds.ptrs wor_linked_conds.roots
    wor_linked_conds.frag wor_linked_conds.spawns wor_linked_conds.entry pick

theorem wor_linked_noLocUnsup (pick : Pick) :
    NoLocUnsup sm race obs (Pg pick worLinked) (K0 pick worLinked (Start.startFn worLinked) []) :=
  noLocLink_linked sm race obs wor_link wor_linked_conds.split wor_linked_conds.whole
    wor_linked_conds.ptrs wor_linked_conds.frag wor_linked_conds.spawns wor_linked_conds.roots
    wor_linked_conds.entry pick

end CaseStudies.ThreadWalk.WriteOnlyRaceLinked
