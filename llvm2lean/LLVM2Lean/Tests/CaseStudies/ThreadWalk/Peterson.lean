import LLVM2Lean.Tests.CaseStudies.F8.Peterson
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mark

/-! # Peterson's cross-thread and localization links

The module's conditions are decided (`pt_conds`); `hx` follows from `noXLink_of_rootsNoParam`,
`hloc` from `noLocLink_of_oneThreadFns` and the chain theorem below takes
neither. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.Peterson

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **The module's conditions**, each decided on its IR: no parameter rooted (`rootsNoParam`,
`#guard`ed in its file), one thread per function (`OneThreadFns`, from `main`, function
`2`), whole accesses to the globals (`WholeAccesses`), pointers only from the globals and
`alloca`s (`PtrsFromAlloca`), the fragment the per-move views cover (`SumFrag`), a module that
spawns, every function with an entry block (`entryBlocks`), the entry function defined, the module
well formed (`Module.wf`). -/
structure PtConds : Prop where
  roots : (CaseStudies.F8.Peterson.ptMod).rootsNoParam = true
  split : (CaseStudies.F8.Peterson.ptMod).OneThreadFns 2 = true
  whole : (CaseStudies.F8.Peterson.ptMod).WholeAccesses = true
  ptrs : (CaseStudies.F8.Peterson.ptMod).PtrsFromAlloca 2 = true
  frag : (CaseStudies.F8.Peterson.ptMod).SumFrag = true
  spawns : (CaseStudies.F8.Peterson.ptMod).spawns = true
  entry : (CaseStudies.F8.Peterson.ptMod).entryBlocks = true
  main : ((CaseStudies.F8.Peterson.ptMod).funcs[2]?).isSome = true
  wf : (CaseStudies.F8.Peterson.ptMod).wf = .ok ()

/-- Each condition decided on the module's IR (`wf` through its checker, `Module.check_iff`, as
`Tests/IR/Syntax/Sound.lean` does). -/
theorem pt_conds : PtConds :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (Module.check_iff _).mp (by decide +kernel)⟩

theorem pt_noXViol (pick : Pick) : CaseStudies.F8.Peterson.PtNoXViol sm race obs pick :=
  noXLink_of_rootsNoParam sm race obs pt_conds.ptrs pt_conds.roots pt_conds.frag pt_conds.spawns
    pt_conds.entry pt_conds.main pt_conds.wf (by simp) pick

theorem pt_noLocUnsup (pick : Pick) :
    CaseStudies.F8.Peterson.PtNoLocUnsup sm race obs pick :=
  noLocLink_of_oneThreadFns sm race obs pt_conds.split pt_conds.whole pt_conds.ptrs
    pt_conds.frag pt_conds.spawns pt_conds.roots pt_conds.entry pt_conds.main pt_conds.wf
    (by simp) pick

section Chains
variable {σ' μ' ε' E' C' R' : Type}
  {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
  {k₀' : Cfg σ' μ' E' C' R'} {obs' : E' → Option O} {src : Sourceless}
  {RF : List (Ev Event BAcc) → Prop}

open CaseStudies.F8.Peterson in
/-- **Peterson's claim on the plain route, `hx` and `hloc` discharged**. -/
theorem peterson_sc_safe' (hseq : PtSeqSafe p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → PtRealizes sm race obs p k₀' obs' src pick)
    (hfree : ∀ pick, Pick.Redraw pick → PtScFree sm race obs src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → PtDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → PtSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → PtSimUnsupported sm race obs p k₀' RF pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    ptMod.SafeThreads ptMod.aa sm race obs {} 2 [] :=
  peterson_sc_safe hseq hreal hfree hdrf hsim hsimU (fun pick _ => pt_noXViol sm race obs pick)
    (fun pick _ => pt_noLocUnsup sm race obs pick) hrule

end Chains

end CaseStudies.ThreadWalk.Peterson
