import LLVM2Lean.Tests.CaseStudies.F7.CreateJoin
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mark

/-! # CreateJoin's cross-thread and localization links

The module's conditions are decided (`conds`); `hx` follows from `noXLink_of_rootsNoParam`, `hloc`
from `noLocLink_of_oneThreadFns` and the chain theorem below takes
neither. -/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.CreateJoin

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **The module's conditions**, each decided on its IR: no parameter rooted (`rootsNoParam`,
`#guard`ed in its file), one thread per function (`OneThreadFns`, from `main`, function
`0`), whole accesses to the globals (`WholeAccesses`), pointers only from the globals and
`alloca`s (`PtrsFromAlloca`), the fragment the per-move views cover (`SumFrag`), a module that
spawns, every function with an entry block (`entryBlocks`), the entry function defined, the module
well formed (`Module.wf`). -/
structure Conds : Prop where
  roots : (CaseStudies.F7.CreateJoin.cjMod).rootsNoParam = true
  split : (CaseStudies.F7.CreateJoin.cjMod).OneThreadFns 0 = true
  whole : (CaseStudies.F7.CreateJoin.cjMod).WholeAccesses = true
  ptrs : (CaseStudies.F7.CreateJoin.cjMod).PtrsFromAlloca 0 = true
  frag : (CaseStudies.F7.CreateJoin.cjMod).SumFrag = true
  spawns : (CaseStudies.F7.CreateJoin.cjMod).spawns = true
  entry : (CaseStudies.F7.CreateJoin.cjMod).entryBlocks = true
  main : ((CaseStudies.F7.CreateJoin.cjMod).funcs[0]?).isSome = true
  wf : (CaseStudies.F7.CreateJoin.cjMod).wf = .ok ()

/-- Each condition decided on the module's IR (`wf` through its checker, `Module.check_iff`, as
`Tests/IR/Syntax/Sound.lean` does). -/
theorem conds : Conds :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (Module.check_iff _).mp (by decide +kernel)⟩

/-- **The module with `worker`'s `memory(...)` set to `e`** (function `1`, the thread's routine,
which takes a pointer). -/
def cjModMem (e : MemEffects) : Module :=
  { CaseStudies.F7.CreateJoin.cjMod with
    funcs := CaseStudies.F7.CreateJoin.cjMod.funcs.modify 1 fun fn =>
      { fn with attrs := { fn.attrs with mem := e } } }

/-- **A `memory(readwrite, errnomem: none)` routine meets the call condition**: argument memory has
other memory's right (`MemEffects.splitsArgmem`), whatever `errnomem` is, so the module still roots
no parameter (`rootsNoParam`). -/
theorem cjModMem_errnomem_none : (cjModMem { errnomem := .none }).rootsNoParam = true := by
  decide

/-- **`memory(argmem: write)` does not meet it**: argument memory has a right of its own. -/
theorem cjModMem_argmem_write :
    (cjModMem { argmem := .write, inaccessiblemem := .none, errnomem := .none, other := .none
      }).rootsNoParam = false := by
  decide

theorem cj_noXViol (pick : Pick) :
    CaseStudies.Kit.Threads.NoXLink CaseStudies.F7.CreateJoin.cjMod 0 [] sm race obs pick :=
  noXLink_of_rootsNoParam sm race obs conds.ptrs conds.roots conds.frag conds.spawns conds.entry
    conds.main conds.wf (by simp) pick

theorem cj_noLocUnsup (pick : Pick) :
    CaseStudies.F7.CreateJoin.CjNoLocUnsup sm race obs pick :=
  noLocLink_of_oneThreadFns sm race obs conds.split conds.whole conds.ptrs conds.frag
    conds.spawns conds.roots conds.entry conds.main conds.wf
    (by simp) pick

section Chains
open FVM.Memory FVM.Memory.MemModel CaseStudies.Kit.Threads
variable {σ' μ' ε' E' C' R' : Type} {Blk Cell Info Γ : Type} {Op : Type → Type} {Err' : Type}
  [MemModel μ' Blk ByteLoc Cell Info Γ Op Err']
  {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
  {k₀' : Cfg σ' μ' E' C' R'}
  {obs' : E' → Option O} {src : Sourceless} {RF : List (Ev Event BAcc) → Prop}

open CaseStudies.F7.CreateJoin in
/-- **CreateJoin's claim through the chain, `hx` and `hloc` discharged**: `hx` by
`noXLink_of_rootsNoParam`, `hloc` by `noLocLink_of_oneThreadFns` (one thread per function). -/
theorem cj_safe' (hp : SeqProof p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → CjRealizes sm race obs p k₀' obs' src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → CjDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → CjSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → CjSimUnsupported sm race obs p k₀' RF pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    CjSafe sm race obs :=
  cj_safe hp hreal hdrf hsim hsimU (fun pick _ => cj_noXViol sm race obs pick)
    (fun pick _ => cj_noLocUnsup sm race obs pick) hrule

end Chains

end CaseStudies.ThreadWalk.CreateJoin
