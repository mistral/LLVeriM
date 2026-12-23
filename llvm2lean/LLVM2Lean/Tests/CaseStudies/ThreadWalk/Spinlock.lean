import LLVM2Lean.Tests.CaseStudies.ThreadWalk.SpinlockArm
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mark

/-! # Spinlock's cross-thread and localization links

The module's conditions are decided (`sl_conds`); `hx` follows from `noXLink_of_rootsNoParam`,
`hloc` from `noLocLink_of_armedChildren` with the `armAuto` invariant (`sl_arm`,
`ThreadWalk/SpinlockArm`), and the chain theorem below takes neither. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.Spinlock

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **The module's conditions**, each decided on its IR: no parameter rooted (`rootsNoParam`,
`#guard`ed in its file), the root's functions apart from the start routines' (`RootApart`,
from `main`, function `3`), whole accesses to the globals (`WholeAccesses`), pointers only
from the globals and `alloca`s (`PtrsFromAlloca`), the fragment the per-move views cover
(`SumFrag`), a module that spawns, every function with an entry block (`entryBlocks`), the entry
function defined, the module well formed (`Module.wf`). -/
structure SlConds : Prop where
  roots : (CaseStudies.F8.Spinlock.slMod).rootsNoParam = true
  split : (CaseStudies.F8.Spinlock.slMod).RootApart 3 = true
  whole : (CaseStudies.F8.Spinlock.slMod).WholeAccesses = true
  ptrs : (CaseStudies.F8.Spinlock.slMod).PtrsFromAlloca 3 = true
  frag : (CaseStudies.F8.Spinlock.slMod).SumFrag = true
  spawns : (CaseStudies.F8.Spinlock.slMod).spawns = true
  entry : (CaseStudies.F8.Spinlock.slMod).entryBlocks = true
  main : ((CaseStudies.F8.Spinlock.slMod).funcs[3]?).isSome = true
  wf : (CaseStudies.F8.Spinlock.slMod).wf = .ok ()

/-- Each condition decided on the module's IR (`wf` through its checker, `Module.check_iff`, as
`Tests/IR/Syntax/Sound.lean` does). -/
theorem sl_conds : SlConds :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (Module.check_iff _).mp (by decide +kernel)⟩

theorem sl_noXViol (pick : Pick) : CaseStudies.F8.Spinlock.SlNoXViol sm race obs pick :=
  noXLink_of_rootsNoParam sm race obs sl_conds.ptrs sl_conds.roots sl_conds.frag sl_conds.spawns
    sl_conds.entry sl_conds.main sl_conds.wf (by simp) pick

theorem sl_noLocUnsup (pick : Pick) : CaseStudies.F8.Spinlock.SlNoLocUnsup sm race obs pick :=
  let ⟨_, hf, hi⟩ := sl_arm sm race obs pick
  noLocLink_of_armedChildren sm race obs sl_conds.split sl_conds.whole sl_conds.ptrs sl_conds.frag
    sl_conds.spawns sl_conds.roots sl_conds.entry sl_conds.main sl_conds.wf
 (by simp) pick _ hf hi

section Chains
variable {σ' μ' ε' E' C' R' : Type}
  {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
  {k₀' : Cfg σ' μ' E' C' R'} {obs' : E' → Option O} {src : Sourceless}
  {RF : List (Ev Event BAcc) → Prop}

open CaseStudies.F8.Spinlock in
theorem spinlock_tas_safe' (hseq : SlSeqSafe p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → SlRealizes sm race obs p k₀' obs' src pick)
    (hfree : ∀ pick, Pick.Redraw pick → SlScFree sm race obs src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → SlDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → SlSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → SlSimUnsupported sm race obs p k₀' RF pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    slMod.SafeThreads slMod.aa sm race obs {} 3 [] :=
  spinlock_tas_safe hseq hreal hfree hdrf hsim hsimU (fun pick _ => sl_noXViol sm race obs pick)
    (fun pick _ => sl_noLocUnsup sm race obs pick) hrule

end Chains

end CaseStudies.ThreadWalk.Spinlock
