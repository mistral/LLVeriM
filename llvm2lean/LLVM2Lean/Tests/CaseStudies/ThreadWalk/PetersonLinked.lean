import LLVM2Lean.Tests.CaseStudies.F8.Peterson
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Linked

/-! # Peterson, linked: the cross-thread and localization links from the start link

The start link accepts Peterson (`pt_link`, its parts decided); the linked module's conditions
are decided on its IR (`pt_linked_conds`), with the start function as the root and `main` as its
creating function (`OneThreadFns`); `noXLink_linked` and `noLocLink_linked` give the two links of
the linked program's run, from the start function with no argument. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.PetersonLinked

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- Peterson's linked module, the start link's output (`Start.linkOf`). -/
abbrev ptLinked : Module := Start.linkOf CaseStudies.F8.Peterson.ptMod

/-- **The start link accepts Peterson**: no refusal, a `main` without parameters, a linked module
the checker accepts. -/
theorem pt_link : Start.link CaseStudies.F8.Peterson.ptMod = .ok ptLinked :=
  Start.link_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The linked module's conditions**, each decided on its IR, from the start function: no
parameter rooted (`rootsNoParam`), one thread per function (`OneThreadFns`, with `main` as the
root's creating function), whole accesses to the globals (`WholeAccesses`), pointers only from the
globals and `alloca`s (`PtrsFromAlloca`), the fragment (`SumFrag`), a module that spawns, every
function with an entry block (`entryBlocks`). -/
structure PtLinkedConds : Prop where
  roots : ptLinked.rootsNoParam = true
  split : ptLinked.OneThreadFns (Start.startFn ptLinked) = true
  whole : ptLinked.WholeAccesses = true
  ptrs : ptLinked.PtrsFromAlloca (Start.startFn ptLinked) = true
  frag : ptLinked.SumFrag = true
  spawns : ptLinked.spawns = true
  entry : ptLinked.entryBlocks = true

theorem pt_linked_conds : PtLinkedConds :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- `main` is the linked module's creating function, and the start function no start routine. -/
example : ptLinked.creatorOf (Start.startFn ptLinked) = 2 := by decide +kernel

theorem pt_linked_noXViol (pick : Pick) :
    NoXViol sm race obs (Pg pick ptLinked) (K0 pick ptLinked (Start.startFn ptLinked) []) :=
  noXLink_linked sm race obs pt_link pt_linked_conds.ptrs pt_linked_conds.roots
    pt_linked_conds.frag pt_linked_conds.spawns pt_linked_conds.entry pick

theorem pt_linked_noLocUnsup (pick : Pick) :
    NoLocUnsup sm race obs (Pg pick ptLinked) (K0 pick ptLinked (Start.startFn ptLinked) []) :=
  noLocLink_linked sm race obs pt_link pt_linked_conds.split pt_linked_conds.whole
    pt_linked_conds.ptrs pt_linked_conds.frag pt_linked_conds.spawns pt_linked_conds.roots
    pt_linked_conds.entry pick

end CaseStudies.ThreadWalk.PetersonLinked
