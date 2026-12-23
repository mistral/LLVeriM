import Equiv.Whole.F6
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.ProvMonoF6
import Equiv.Whole.ProvGe2Defs

/-!
# Vellvm's provenance counter is at least `2` on every F6 run

`provGe2_of_run`: at every `Reach6` position, Vellvm's provenance counter (`state_provenance`) is
at least `2`, which is the body of `ProvGe2 p F` (`OtherIntrF6.ProvGe2`, `ArgvSealedF6.ProvGe2`;
one shared definition, `ProvGe2Defs`). It is the fact that the next
allocation id is not one of `argv`'s two (`RelF6.ArgvAid`).

Proof:
* **Entry.** `EntryPinF4` gives `VEntryF3` or `VEntryF4` at `s0`, and either one has
  `vo2 : VOnly … 2` and `inv.prov : ProvBound μ s0.1`, so `2 ≤ prov s0`. `VMainEntry`'s varargs
  `Alloca` and `Store` do not decrease the counter (`ProvMonoF6.prov_le_of_mem`), and `callStV`
  keeps the `Store`'s state.
* **Steps.** No `VStep6` decreases the counter:
  - `instr`, `jump`, and `LibCallStep.intr` are `RunsTo` runs;
  - `ret` is a `RunsTo` run, then `retSt` (which keeps the callee's counter), then a `RunsTo` run;
  - `call` is pinned by `CallPin` to `callSt x.st …`, whose varargs `allocaSt` takes
    `next_provenance`;
  - `LibCallStep.io` is a `VRun` with `IO_stdout` output (`OutTo`).

  Each run is monotone by `RunProvMono F`: a `VRun (mcfg_ctx F)` run that returns, possibly
  through output events, does not decrease the counter. That is the runner lift of
  `ProvMonoF6.prov_le_of_mem`/`prov_le_of_intr`.
  `provGe2_of_run` takes it as the premise `hM`. The lift is `ProvMonoF6.runProvMono`
  (`ProvMonoRunF6.lean`), and the premise-free close is
  `provGe2_reach6 p F := provGe2_of_run p F (runProvMono F)`, at the end of that file.

No `InF6` premise: the bound holds on every `Reach6` run.
-/

namespace Equiv.Whole.ProvGe2F6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VStep RunsTo VMainEntry CallPin)
open Equiv.Whole.GlueF4 (LibCallStep EntryPinF4 OutTo)
open Equiv.Whole.F6 (VStep6 VSteps6 Reach6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- Vellvm's provenance counter in a fused state, as a natural number. -/
abbrev pv (s : FusedS) : Nat := s.1.state_provenance.toNat

/-- **Named premise: `VRun (mcfg_ctx F)` does not decrease the provenance counter** on a run that
returns, possibly after output events (`OutTo`). It is discharged by the runner lift. -/
def RunProvMono (F : FTab) : Prop :=
  ∀ {X : Type} (t : CFGtop X) (s : FusedS) (w : Equiv.Out) (s' : FusedS) (x : X),
    OutTo (VRun (mcfg_ctx F) t s) w (Ret (s', x)) → pv s ≤ pv s'

/-- A `RunsTo` run does not decrease the counter. -/
theorem runsTo_mono {F : FTab} (hM : RunProvMono F) {X : Type} {t : CFGtop X} {s s' : FusedS} {x : X}
    (h : RunsTo F t s x s') : pv s ≤ pv s' :=
  hM t s {} s' x (OutTo.of_TauTo (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h))

/-- `callSt` takes the varargs block's id: the counter goes up by one. -/
theorem pv_callSt (s : FusedS) (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) :
    pv s < pv (callSt s df args) :=
  Equiv.Ops.next_provenance_toNat_gt s.1.state_provenance

/-- A pinned call step raises the counter (`CallPin`, `pv_callSt`). -/
theorem call_mono {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : Equiv.Whole.RunHypF3.VInstrT}
    {c : code dtyp} (hc : x.top.code = i :: c) (hcall : Equiv.Whole.RunHypF3.isCall i = true)
    (hP : CallPin q F x y) : pv x.st ≤ pv y.st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hP i c hc hcall
  exact Nat.le_of_lt (pv_callSt _ _ _)

/-- **No `VStep6` decreases the counter.** -/
theorem vstep6_mono {q : mcfg dtyp} {F : FTab} (hM : RunProvMono F) {x y : VPos}
    (h : VStep6 q F x y) : pv x.st ≤ pv y.st := by
  obtain ⟨⟨hS, -, hP⟩ | ⟨hL, -⟩, -⟩ := h
  · cases hS with
    | instr fr i c cs s s' log log' hc hnc hR _ => exact runsTo_mono hM hR
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall =>
      exact call_mono (x := ⟨fr, cs, s, log⟩) hc hcall hP
    | jump fr cs s s' s'' log tgt b hc hT hb hph =>
      exact Nat.le_trans (runsTo_mono hM hT) (runsTo_mono hM hph)
    | ret fr cl cs s s2 s3 log v fm hc hT hfm hk =>
      have h2 : pv (retSt cl.st s2 fm) ≤ pv s3 := runsTo_mono hM hk
      exact Nat.le_trans (runsTo_mono hM hT) h2
  · cases hL with
    | intr fr i c cs s s' log log' n hc hn hR _ => exact runsTo_mono hM hR
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hni hlk hld =>
      obtain ⟨h1, k', h2, h3⟩ := hrun (VRunner (mcfg_ctx F) Unit) rfl (libCallLaw_VRunner _ _) Ret
      simp only [VRunner, VRun_ret, bind_ret_r] at h1 h2 h3
      exact hM _ _ _ _ _ (OutTo.pre (h1.trans h2) (.out (OutTo.of_TauTo h3)))

/-- **No `VSteps6` run decreases the counter.** -/
theorem vsteps6_mono {q : mcfg dtyp} {F : FTab} (hM : RunProvMono F) {x y : VPos}
    (h : VSteps6 q F x y) : pv x.st ≤ pv y.st := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hxy _ ih => exact Nat.le_trans (vstep6_mono hM hxy) ih

/-- **The pinned entry state has counter at least `2`**: `argv`'s two ids are Vellvm-only and
below the counter (`VEntryF3`/`VEntryF4`'s `vo2` and `inv.prov`). -/
theorem two_le_entry {q : mcfg dtyp} {s0 : FusedS} (h : EntryPinF4 q s0) : 2 ≤ pv s0 := by
  rcases h with ⟨⟨⟨μ, hV⟩, -⟩, -⟩ | ⟨⟨⟨μ, hV⟩, -⟩, -⟩
  · exact hV.inv.prov.2 _ hV.vo2.1
  · exact hV.inv.prov.2 _ hV.vo2.1

/-- `@main`'s entry (`VMainEntry`: push, varargs `Alloca`, `Store`) does not decrease the
counter. -/
theorem mainEntry_mono {q : mcfg dtyp} {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)}
    {s0 : FusedS} {x0 : VPos} (h : VMainEntry q F fv a s0 x0) : pv s0 ≤ pv x0.st := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := h
  have h1 := Equiv.Whole.ProvMonoF6.prov_le_of_mem _ _ _ _ hA
  have h2 := Equiv.Whole.ProvMonoF6.prov_le_of_mem _ _ _ _ hS
  exact Nat.le_trans h1 h2

/-- **`ProvGe2` (the shared definition, `ProvGe2Defs`) from the runner lift**: Vellvm's provenance
counter is at least `2` at every `Reach6` position. With `runProvMono F : RunProvMono F`
`provGe2_reach6 p F := provGe2_of_run p F (runProvMono F)` has no premises
(`ProvMonoRunF6.lean`). -/
theorem provGe2_of_run (p : Equiv.Fragment.Prog) (F : FTab) (hM : RunProvMono F) :
    Equiv.Whole.ProvGe2Defs.ProvGe2 p F := by
  rintro x ⟨fv, a, s0, x0, -, hE, hS, hP, -⟩
  exact Nat.le_trans (two_le_entry hP) (Nat.le_trans (mainEntry_mono hE) (vsteps6_mono hM hS))

end Equiv.Whole.ProvGe2F6
