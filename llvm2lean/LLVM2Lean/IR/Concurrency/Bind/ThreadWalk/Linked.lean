import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mark

/-!
# ThreadWalk's theorems for a linked program

A linked program runs from the start link's start function with no argument (`IR.runProgram`,
`Module.SafeThreads`), so ThreadWalk's theorems apply to it with `f₀ := Start.startFn lm` and
`args := []`: the run's start is `K0 pick lm (Start.startFn lm) []`, the entry set-up of the start
function. The start function (`Start.startFunc`) is one block that calls `main` and returns; it
creates nothing, so the root's creating function is `main` (`Module.creatorOf`), which the start
function reaches once (`Module.OnceVia`).

- `Start.linkOf`, `Start.link_ok_of`: the link's output from its parts, each decided, so that
  `decide +kernel` settles a case study's link (`Start.link` itself is not decided: `Module` has
  no decidable equality).
- `Start.link_startFn`, `Start.link_wf_ok'`: the start function is defined, the linked module well
  formed.
- `noXLink_linked`, `noLocLink_linked`, `noLocLink_armed_linked`: the theorems of
  `ThreadWalk/Mark.lean` and `ThreadWalk/Mix.lean` for the linked module, from the start function.
  They hold with the link's `errno` object (the link adds one when the module declares a function
  that sets `errno`, such as `printf`) and with `__libc_single_threaded` (the link gives it the
  initialiser `1`): every thread the root creates then starts at a set-up of its own `errno`
  object, and `pthread_create` reads and clears the flag.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.Start

/-- **The start link's output, total**: `linkWith` of `main` and the start function when `main`
exists and the start function can call it, `m` otherwise (`link`). -/
def linkOf (m : Module) (signedChar : Bool := false) : Module :=
  match mainOf? m with
  | some (f, main) =>
    match startFunc m.decls.size f main (startOps m main) (envGlobals m signedChar) with
    | some start => linkWith m main start signedChar
    | none => m
  | none => m

/-- **The start link accepts `m`**, from its decided parts: no refusal (`refusal?`), a `main` the
start function can call (`mainOf?`, `startFunc`), and a linked module the checker accepts
(`Module.check`). -/
theorem link_ok_of {m : Module} {sc : Bool} (hr : (refusal? m).isNone = true)
    (hs : (mainOf? m).any (fun p =>
      (startFunc m.decls.size p.1 p.2 (startOps m p.2) (envGlobals m sc)).isSome) = true)
    (hwf : (linkOf m sc).check = true) :
    link m sc = .ok (linkOf m sc) := by
  have hwf' := (Module.check_iff _).mp hwf
  unfold linkOf at hwf' ⊢
  unfold link
  rw [Option.isNone_iff_eq_none.mp hr]
  rcases hm : mainOf? m with _ | ⟨f, main⟩
  · rw [hm] at hs; cases hs
  · rw [hm] at hs hwf'
    simp only [Option.any_some] at hs hwf' ⊢
    rcases hst : startFunc m.decls.size f main (startOps m main) (envGlobals m sc) with _ | start
    · rw [hst] at hs; cases hs
    · rw [hst] at hwf'
      simp only [hwf']

/-- **The linked module's start function is defined**: the link appends it (`linkWith`). -/
theorem link_startFn {m lm : Module} {sc : Bool} (h : link m sc = .ok lm) :
    (lm.funcs[startFn lm]?).isSome = true := by
  unfold link at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          simp [startFn, linkWith]
        · cases h

/-- **The linked module is well formed** (`link_wf`, its check's value `()`). -/
theorem link_wf_ok' {m lm : Module} {sc : Bool} (h : link m sc = .ok lm) : lm.wf = .ok () := by
  obtain ⟨u, hu⟩ := link_wf h
  cases u
  exact hu

end LLVM2Lean.IR.Start

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **No cross-thread violation, for a linked program**: `noXLink_of_rootsNoParam` from the start
link's start function, with no argument. -/
theorem noXLink_linked {m lm : Module} {sc : Bool} (hl : Start.link m sc = .ok lm)
    (hp : lm.PtrsFromAlloca (Start.startFn lm) = true)
    (hr : lm.rootsNoParam = true) (hfr : lm.SumFrag = true) (hsp : lm.spawns = true)
    (hen : lm.entryBlocks = true) (pick : Pick) :
    NoXViol sm race obs (Pg pick lm) (K0 pick lm (Start.startFn lm) []) :=
  noXLink_of_rootsNoParam sm race obs hp hr hfr hsp hen (Start.link_startFn hl)
    (Start.link_wf_ok' hl) (by simp) pick

/-- **The one-thread-per-function route, for a linked program**: `noLocLink_of_oneThreadFns`
from the start link's start function, with no argument; `OneThreadFns` reads `main` as the root's
creating function. -/
theorem noLocLink_linked {m lm : Module} {sc : Bool} (hl : Start.link m sc = .ok lm)
    (h : lm.OneThreadFns (Start.startFn lm) = true) (hw : lm.WholeAccesses = true)
    (hp : lm.PtrsFromAlloca (Start.startFn lm) = true) (hfr : lm.SumFrag = true)
    (hsp : lm.spawns = true) (hrt : lm.rootsNoParam = true) (hen : lm.entryBlocks = true)
    (pick : Pick) :
    NoLocUnsup sm race obs (Pg pick lm) (K0 pick lm (Start.startFn lm) []) :=
  noLocLink_of_oneThreadFns sm race obs h hw hp hfr hsp hrt hen (Start.link_startFn hl)
    (Start.link_wf_ok' hl) (by simp) pick

/-- **The armed-children route, for a linked program**: `noLocLink_of_armedChildren` from the
start link's start function, with no argument, given the case's `armAuto` invariant. -/
theorem noLocLink_armed_linked {m lm : Module} {sc : Bool} (hl : Start.link m sc = .ok lm)
    (h : lm.RootApart (Start.startFn lm) = true) (hw : lm.WholeAccesses = true)
    (hp : lm.PtrsFromAlloca (Start.startFn lm) = true) (hfr : lm.SumFrag = true)
    (hsp : lm.spawns = true) (hrt : lm.rootsNoParam = true) (hen : lm.entryBlocks = true)
    (pick : Pick) (ArmInv : Tid → ThrG pick → ArmQ → Prop)
    (harm : ∀ po, ((armAuto (O := O)).comap (llvmBinding sm race obs).plab).Follows
      (JU pick lm po) (Pg pick lm) po ArmInv (fun _ _ _ => True))
    (harmI : ∀ t th, (K0 pick lm (Start.startFn lm) []).get t = some th →
      ∃ q₀, (armAuto (O := O)).init t q₀ ∧ ArmInv t th.own q₀) :
    NoLocUnsup sm race obs (Pg pick lm) (K0 pick lm (Start.startFn lm) []) :=
  noLocLink_of_armedChildren sm race obs h hw hp hfr hsp hrt hen (Start.link_startFn hl)
    (Start.link_wf_ok' hl) (by simp) pick ArmInv harm harmI

end LLVM2Lean.IR.ThreadWalk
