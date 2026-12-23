import LLVM2Lean.Tests.CaseStudies.F8.Spinlock
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Linked

/-! # Spinlock, linked: the cross-thread link from the start link

The start link accepts Spinlock (`sl_link`, its parts decided); the linked module's conditions
are decided on its IR (`sl_linked_conds`), with the start function as the root and `main` as its
creating function (`RootApart`); `noXLink_linked` gives the cross-thread link of the linked
program's run, from the start function with no argument. The localization link takes
`noLocLink_armed_linked` with an `armAuto` invariant of the linked module, which
`ThreadWalk/SpinlockArm.lean` gives for the unlinked one only. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.SpinlockLinked

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- Spinlock's linked module, the start link's output (`Start.linkOf`). -/
abbrev slLinked : Module := Start.linkOf CaseStudies.F8.Spinlock.slMod

/-- **The start link accepts Spinlock**: no refusal, a `main` without parameters, a linked module
the checker accepts. -/
theorem sl_link : Start.link CaseStudies.F8.Spinlock.slMod = .ok slLinked :=
  Start.link_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The linked module's conditions**, each decided on its IR, from the start function: no
parameter rooted (`rootsNoParam`), the root's functions apart from the start routines'
(`RootApart`, with `main` as the root's creating function), whole accesses to the globals
(`WholeAccesses`), pointers only from the globals and `alloca`s (`PtrsFromAlloca`), the fragment
(`SumFrag`), a module that spawns, every function with an entry block (`entryBlocks`). -/
structure SlLinkedConds : Prop where
  roots : slLinked.rootsNoParam = true
  split : slLinked.RootApart (Start.startFn slLinked) = true
  whole : slLinked.WholeAccesses = true
  ptrs : slLinked.PtrsFromAlloca (Start.startFn slLinked) = true
  frag : slLinked.SumFrag = true
  spawns : slLinked.spawns = true
  entry : slLinked.entryBlocks = true

theorem sl_linked_conds : SlLinkedConds :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- `main` is the linked module's creating function. -/
example : slLinked.creatorOf (Start.startFn slLinked) = 3 := by decide +kernel

theorem sl_linked_noXViol (pick : Pick) :
    NoXViol sm race obs (Pg pick slLinked) (K0 pick slLinked (Start.startFn slLinked) []) :=
  noXLink_linked sm race obs sl_link sl_linked_conds.ptrs sl_linked_conds.roots
    sl_linked_conds.frag sl_linked_conds.spawns sl_linked_conds.entry pick

end CaseStudies.ThreadWalk.SpinlockLinked
