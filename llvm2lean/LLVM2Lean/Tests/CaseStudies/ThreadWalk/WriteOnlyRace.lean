import LLVM2Lean.Tests.CaseStudies.F9.WriteOnlyRace
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mark

/-! # WriteOnlyRace's cross-thread and localization links

The module's conditions are decided (`conds`); `hx` follows from `noXLink_of_rootsNoParam`, `hloc`
from `noLocLink_of_oneThreadFns` and the chain theorem below takes
neither. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.WriteOnlyRace

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **The module's conditions**, each decided on its IR: no parameter rooted (`rootsNoParam`,
`#guard`ed in its file), one thread per function (`OneThreadFns`, from `main`, function
`0`), whole accesses to the globals (`WholeAccesses`), pointers only from the globals and
`alloca`s (`PtrsFromAlloca`), the fragment the per-move views cover (`SumFrag`), a module that
spawns, every function with an entry block (`entryBlocks`), the entry function defined, the module
well formed (`Module.wf`). -/
structure Conds : Prop where
  roots : (CaseStudies.F9.WriteOnlyRace.worMod).rootsNoParam = true
  split : (CaseStudies.F9.WriteOnlyRace.worMod).OneThreadFns 0 = true
  whole : (CaseStudies.F9.WriteOnlyRace.worMod).WholeAccesses = true
  ptrs : (CaseStudies.F9.WriteOnlyRace.worMod).PtrsFromAlloca 0 = true
  frag : (CaseStudies.F9.WriteOnlyRace.worMod).SumFrag = true
  spawns : (CaseStudies.F9.WriteOnlyRace.worMod).spawns = true
  entry : (CaseStudies.F9.WriteOnlyRace.worMod).entryBlocks = true
  main : ((CaseStudies.F9.WriteOnlyRace.worMod).funcs[0]?).isSome = true
  wf : (CaseStudies.F9.WriteOnlyRace.worMod).wf = .ok ()

/-- Each condition decided on the module's IR (`wf` through its checker, `Module.check_iff`, as
`Tests/IR/Syntax/Sound.lean` does). -/
theorem conds : Conds :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (Module.check_iff _).mp (by decide +kernel)⟩

theorem wor_noXViol (pick : Pick) :
    CaseStudies.F9.WriteOnlyRace.WorNoXViol sm race obs pick :=
  noXLink_of_rootsNoParam sm race obs conds.ptrs conds.roots conds.frag conds.spawns conds.entry
    conds.main conds.wf (by simp) pick

theorem wor_noLocUnsup (pick : Pick) :
    CaseStudies.F9.WriteOnlyRace.WorNoLocUnsup sm race obs pick :=
  noLocLink_of_oneThreadFns sm race obs conds.split conds.whole conds.ptrs conds.frag
    conds.spawns conds.roots conds.entry conds.main conds.wf
    (by simp) pick

section Chains
variable {σ' μ' ε' E' C' R' M' : Type} {p : Prog σ' μ' ε' E' C' R' M'}
  {k₀' : Cfg σ' μ' E' C' R'}
  {keep' drop' : Ev E' M' → Bool} {Mdl' : RunModel (Ev E' M')}

open CaseStudies.F9.WriteOnlyRace in
/-- **WriteOnlyRace's claim from the simulations of all consistent runs, `hx` and `hloc`
discharged**: `hx` by `noXLink_of_rootsNoParam`, `hloc` by
`noLocLink_of_oneThreadFns` (one thread per function, the runs whose create succeeds or fails
alike). -/
theorem wor_safe_of_simAll'
    (hseq : ∀ po, ¬ ReportsJ (Judge.ubAlways keep' drop' p po) Mdl' p po k₀')
    (hseqU : NoFault .unsupported keep' drop' Mdl' p k₀')
    (hsim : ∀ pick, Pick.Redraw pick → WorSimAll sm race obs p k₀' keep' drop' Mdl' pick)
    (hsimU : ∀ pick, Pick.Redraw pick →
      WorSimAllUnsupported sm race obs p k₀' keep' drop' Mdl' pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    worMod.SafeThreads worMod.aa sm race obs {} 0 [] :=
  wor_safe_of_simAll hseq hseqU hsim hsimU (fun pick _ => wor_noXViol sm race obs pick)
    (fun pick _ => wor_noLocUnsup sm race obs pick) hrule

end Chains

end CaseStudies.ThreadWalk.WriteOnlyRace
