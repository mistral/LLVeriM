import Equiv.Whole.LibEndsF4Reached
import Equiv.Whole.LibOkExactF4Stmt

/-!
# The callee's real run from an ending callee pair

`StepF4'` guards `call_sim`
by the callee's real run: `(Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 = .ret l (.ok (.ret w), s2)`.
The guard is the start of the run that `LibOk'`'s `ReachL` follows into the callee. This file gives
that run from what the glue already has at a call: a callee entry pair that ends (`GlueF4.EndsF4`
at `entryL4`), through `EndsF4.sem` and `GlueF3.callL_eqR` / `GlueF1.callL_eq`.

* `callRun_of_restL`: any segment `cl` whose rest is the call's run (`callL … = restL m o cl`, the
  shape at the `FnF4*` sites: `callL_eq` then `restL_entryL4`) and that ends by `.ret` gives the
  callee's real run returning `w` in `s'`, with events whose output is `wo`. `callRunUb_of_restL`
  is its `.ub` twin.
* `callRun_of_endsF4` / `callRunUb_of_endsF4`: at `entryL4` with `entryOKr` (`EndsF4.callRet`'s
  premises, unrooted pointer arguments).
* `callRun_of_endsF4a`: at `entryL4` with `entryOKa` (the `FnF4Glue`/`FnF4PtrGlue`/
  `FnF4AggParamsProof`/`FnF4PtrLocalProof` sites).
* `callSimGuard_of_endsF4` / `callSimGuard_of_endsF4a`: the same, in exactly the shape of the
  premise of `GlueF3.StepF3G'`'s `call_sim` (`LibOkExactF4Stmt`), without the events
  conjunct.
* `stepF3G'_of_stepF3G`: `StepF3G` implies `StepF3G'` (only the premise is dropped);
  `stepF4'_of_stepF4`: `StepF4` off its alternative 7 (`¬ ExcusedL4 o cl`) implies `StepF4'`.

**Rule 6** (`putchar.ll`, the program of `LibEndsF4Reached`):
* instance `putchar_callRun_main0`: at every `LibOk` oracle, `@main`'s real entry pair after
  `initModule` ends (`LibEndsF4Reached.putchar_endsF4_main0`), and `callRun_of_endsF4a`'s
  hypotheses hold there (`entryOKa`, `NorecOK` by kernel evaluation), so `@main`'s real call
  returns with output `OK\n`. `putchar_callRun_main0_zero` closes it at `Orc.zero`.
* mutation `not_putchar_callRun_orcW`: at `orcW 1` (not `LibOk`), no real run of the same call
  returns with output `OK\n` (`LibEndsF4Reached.call_orcW_prefix`). So the conclusion is not
  implied for free: the ending pair, which `orcW 1` lacks, carries it.

All standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Equiv.Whole.CallSimRunF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.GlueF1 (SegV SegL entryL entryMainV restL callL)
open Equiv.Whole.GlueF3 (mainPos0 callL_eqR ArgsOKrP)
open Equiv.Whole.GlueF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The callee's real run -/

/-- **The callee's real run from an ending segment**: if the call's run is the rest of a segment
`cl` (`hcall`) and the pair at `cl` ends by `.ret` with value `w`, state `s'` and output `wo`, then
the call returns `w` in `s'` after events whose output is `wo`. -/
theorem callRun_of_restL {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap} {x : VPos}
    {cv : SegV} {cl : SegL} {g : FnId} {vs : List Val} {tys : List Ty} {s1 : St}
    {v : dvalue} {w : Val} {st' : FusedS} {s' : St} {μ' : MemMap} {y : VPos} {wo : Out}
    (hcall : callL m o g vs tys s1 = restL m o cl)
    (hE : EndsF4 q F m o μ x cv cl (.ret v w st' s' μ' y wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none) := by
  obtain ⟨-, -, -, ⟨l, hl, hev⟩, -⟩ := hE.sem
  exact ⟨l, hcall.trans hl, hev⟩

/-- `callRun_of_restL`'s `.ub` twin: the call ends in UB `msg'` in `s'` after events whose output
is `wo`. -/
theorem callRunUb_of_restL {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} {g : FnId} {vs : List Val} {tys : List Ty} {s1 : St}
    {msg : string} {msg' : String} {s' : St} {wo : Out}
    (hcall : callL m o g vs tys s1 = restL m o cl)
    (hE : EndsF4 q F m o μ x cv cl (.ub msg msg' s' wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
        .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none) := by
  obtain ⟨-, l, hl, hev⟩ := hE.sem
  exact ⟨l, hcall.trans hl, hev⟩

/-- **A segment whose own run returns**: if `cl`'s run under the real calls returns `r` in `s`
after `l` (no jump left), its rest returns `r` in `s` after `l`. -/
theorem restL_of_run_ret {m : Module} {o : Orc} {cl : SegL} {l : List Event} {r : Ret} {s : St}
    (h : cl.run (haveI : Who := Who.main; Module.call {} m) = .ret l (.ok (.inr r), s)) :
    restL m o cl = .ret l (.ok r, s) := by
  unfold restL; rw [h, T.ret_bind]
  show T.prepend l (T.ret [] _) = _
  rw [T.prepend_ret, List.append_nil]

/-- **The callee's real run from its entry segment's run**: at
an `entryOKa` entry, if the entry segment's run under `declFix m (Module.call {} m)` returns `w`
in `s2` directly (`.inr`), the real call returns `w` in `s2` after the same events. The general
case (the segment jumps first) is `callRun_of_endsF4a`, through `EndsF4.sem`'s `restL`. -/
theorem callRun_of_entryRun {m : Module} {o : Orc} {g : FnId} {fng : Func} {vs : List Val}
    {tys : List Ty} {s1 : St} {n : Nat} {l : List Event} {w : Val} {s2 : St}
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true)
    (hnr : NorecOK m g s1)
    (h : (entryL m o g fng vs s1 n).run (declFix m (haveI : Who := Who.main; Module.call {} m)) =
      .ret l (.ok (.inr (.ret w)), s2)) :
    (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
      .ret l (.ok (.ret w), s2) := by
  rw [declFix_call] at h
  exact (Equiv.Whole.GlueF1.callL_eq m o n hg hok hnr).trans (restL_of_run_ret h)

/-- **The callee's real run at a callee entry** (`EndsF4.callRet`'s premises): a defined callee
`g` entered through `entryOKr` whose entry pair `entryL4 m o g fng vs s1 n` ends by `.ret` returns
`w` in `s'` on LLVM2Lean's real call, after events whose output is `wo`. This is `StepF4'`'s
`call_sim` guard. -/
theorem callRun_of_endsF4 {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    {n : Nat} {v : dvalue} {w : Val} {st' : FusedS} {s' : St} {μ' : MemMap} {y : VPos} {wo : Out}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1)
    (hE : EndsF4 q F m o μ x cv (entryL4 m o g fng vs s1 n) (.ret v w st' s' μ' y wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none) :=
  callRun_of_restL ((callL_eqR m o n hg hok hrn hA hnr).trans (restL_entryL4 m o g fng vs s1 n).symm) hE

/-- `callRun_of_endsF4`'s `.ub` twin. -/
theorem callRunUb_of_endsF4 {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    {n : Nat} {msg : string} {msg' : String} {s' : St} {wo : Out}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1)
    (hE : EndsF4 q F m o μ x cv (entryL4 m o g fng vs s1 n) (.ub msg msg' s' wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
        .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none) :=
  callRunUb_of_restL ((callL_eqR m o n hg hok hrn hA hnr).trans (restL_entryL4 m o g fng vs s1 n).symm) hE

/-- **The callee's real run at an `entryOKa` entry** (the `FnF4*` sites, whose `hcall` is
`callL_eq` then `restL_entryL4`). -/
theorem callRun_of_endsF4a {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    {n : Nat} {v : dvalue} {w : Val} {st' : FusedS} {s' : St} {μ' : MemMap} {y : VPos} {wo : Out}
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true)
    (hnr : NorecOK m g s1)
    (hE : EndsF4 q F m o μ x cv (entryL4 m o g fng vs s1 n) (.ret v w st' s' μ' y wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none) :=
  callRun_of_restL ((Equiv.Whole.GlueF1.callL_eq m o n hg hok hnr).trans
    (restL_entryL4 m o g fng vs s1 n).symm) hE

/-- `callRun_of_endsF4a`'s `.ub` twin. -/
theorem callRunUb_of_endsF4a {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    {n : Nat} {msg : string} {msg' : String} {s' : St} {wo : Out}
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true)
    (hnr : NorecOK m g s1)
    (hE : EndsF4 q F m o μ x cv (entryL4 m o g fng vs s1 n) (.ub msg msg' s' wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩ : M Ret)).run o s1 =
        .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none) :=
  callRunUb_of_restL ((Equiv.Whole.GlueF1.callL_eq m o n hg hok hnr).trans
    (restL_entryL4 m o g fng vs s1 n).symm) hE

/-! ## `StepF3G'`'s `call_sim` guard -/

/-- **`StepF3G'`'s `call_sim` guard** from an ending `entryOKr` callee pair: `callRun_of_endsF4`
in exactly the shape of the premise `GlueF3.StepF3G'` adds to `call_sim` (alternative 4). -/
theorem callSimGuard_of_endsF4 {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    {n : Nat} {v : dvalue} {w : Val} {st' : FusedS} {s2 : St} {μ' : MemMap} {y : VPos} {wo : Out}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1)
    (hE : EndsF4 q F m o μ x cv (entryL4 m o g fng vs s1 n) (.ret v w st' s2 μ' y wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1) =
      .ret l (.ok (.ret w), s2) :=
  let ⟨l, h, _⟩ := callRun_of_endsF4 (tys := tys) hg hok hrn hA hnr hE
  ⟨l, h⟩

/-- `callSimGuard_of_endsF4` at an `entryOKa` entry (`callRun_of_endsF4a`). -/
theorem callSimGuard_of_endsF4a {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {μ : MemMap}
    {x : VPos} {cv : SegV} {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
    {n : Nat} {v : dvalue} {w : Val} {st' : FusedS} {s2 : St} {μ' : MemMap} {y : VPos} {wo : Out}
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true)
    (hnr : NorecOK m g s1)
    (hE : EndsF4 q F m o μ x cv (entryL4 m o g fng vs s1 n) (.ret v w st' s2 μ' y wo)) :
    ∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1) =
      .ret l (.ok (.ret w), s2) :=
  let ⟨l, h, _⟩ := callRun_of_endsF4a (tys := tys) hg hok hnr hE
  ⟨l, h⟩

/-- **`StepF3G` implies `StepF3G'`**: the alternatives are verbatim, except that `StepF3G'`'s
`call_sim` has one more premise (the callee's real run), which is dropped. -/
theorem stepF3G'_of_stepF3G {Ss S1 : VPos → VPos → Prop}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} {keepG : St → St → Prop}
    {logK : MemMap → VPos → Mem → Prop}
    (h : Equiv.Whole.GlueF3.StepF3G Ss S1 F m o R μ x cv cl κ keepG logK) :
    Equiv.Whole.GlueF3.StepF3G' Ss S1 F m o R μ x cv cl κ keepG logK := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, x1, hs, hc, hlg, hR, hcs⟩ := h
    refine .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, x1, hs, hc, hlg, hR,
      ?_⟩)))
    intro μ' v w st2 fm s2 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 _
    exact hcs μ' v w st2 fm s2 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  · exact .inr (.inr (.inr (.inr h)))

/-- **`StepF4` off alternative 7 implies `StepF4'`**: alternatives 1-5 through
`stepF3G'_of_stepF3G`, 5', 6 and 8 verbatim; alternative 7 (`ExcusedL4`) is excluded by `h7`. -/
theorem stepF4'_of_stepF4 {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : StepF4 F m o q R μ x cv cl) (h7 : ¬ ExcusedL4 o cl) : StepF4' F m o q R μ x cv cl := by
  rcases h with h | h | h | h | h
  · exact .inl (stepF3G'_of_stepF3G h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact absurd h h7
  · exact .inr (.inr (.inr h))

/-! ## Rule 6: `putchar.ll` -/

section Putchar
open Equiv.Whole.ExamplesRunF4
open Equiv.Whole.LibEndsF4Putchar
open Equiv.Whole.LibEndsF4Reached

/-- `@main` of `putchar.ll` is not re-entered from `initModule`'s state (kernel: no active call). -/
theorem norec_putchar {o : Orc} {s1 : St}
    (hi : (haveI : Who := Who.main; (initModule F4_putcharM : M Unit).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1))) : NorecOK F4_putcharM 0 s1 := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_F4_putchar corrP_F4_putchar
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hi
  exact NorecOK.of_not_mem (by simp [hQ.1])

/-- `@main`'s entry check `entryOKa` (no arguments) holds in `putchar.ll` (kernel). -/
theorem entryOKa_putchar : Equiv.Sim.L.entryOKa F4_putcharM F4_putcharM.funcs[0] [] {} = true := by
  decide +kernel

/-- **Rule 6, instance**: at every `LibOk` oracle, `putchar.ll`'s real entry pair after
`initModule` ends (`putchar_endsF4_main0`) and meets `callRun_of_endsF4a`'s other hypotheses, so
`@main`'s real call returns after events whose output is `OK\n`. -/
theorem putchar_callRun_main0 (o : Orc) (hok : LibOk F4_putcharM "putchar.ll" o) :
    ∃ (s1 : St) (w : Val) (s' : St) (l : List Event),
      (haveI : Who := Who.main;
        (initModule F4_putcharM : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      (haveI : Who := Who.main; (Module.call {} F4_putcharM ⟨.fn 0, [], [], {}⟩ : M Ret)).run o s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = ({ out := [79, 75, 10] }, none) := by
  obtain ⟨_, _, _, _, _, _, s1, _, _, -, hi, w, _, s', _, _, hE⟩ := putchar_endsF4_main0 o hok
  obtain ⟨l, hl, hev⟩ := callRun_of_endsF4a (tys := []) rfl entryOKa_putchar (norec_putchar hi) hE
  exact ⟨s1, w, s', l, hi, hl, hev⟩

/-- The instance at `Orc.zero`. -/
theorem putchar_callRun_main0_zero :
    ∃ (s1 : St) (w : Val) (s' : St) (l : List Event),
      (haveI : Who := Who.main;
        (initModule F4_putcharM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      (haveI : Who := Who.main;
        (Module.call {} F4_putcharM ⟨.fn 0, [], [], {}⟩ : M Ret)).run Orc.zero s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = ({ out := [79, 75, 10] }, none) :=
  putchar_callRun_main0 Orc.zero (libOk_zero _ _)

/-- **Rule 6, mutation**: at `orcW 1` (not `LibOk`), after the real `initModule`, no run of
`@main`'s real call returns after events whose output is `OK\n`: every finished call emits a
prefix of `out 1 [], out 1 [75], out 1 [10]` (`call_orcW_prefix`). So `callRun_of_endsF4a`'s
conclusion fails there, and with it the ending pair (`not_putchar_endsF4_orcW`). -/
theorem not_putchar_callRun_orcW {s1 : St}
    (hi : (haveI : Who := Who.main;
      (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } =
        .ret [] (.ok (), s1)))
    (w : Val) (s' : St) (l : List Event) :
    ¬ ((haveI : Who := Who.main;
        (Module.call {} F4_putcharM ⟨.fn 0, [], [], {}⟩ : M Ret)).run (LibIOF4Examples.orcW 1) s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = ({ out := [79, 75, 10] }, none)) := by
  rintro ⟨hc, hev⟩
  obtain ⟨l', hl'⟩ := call_orcW_prefix hi hc
  have hpre : l = [] ∨ l = [Event.out 1 []] ∨ l = [Event.out 1 [], Event.out 1 [75]] ∨
      l = [Event.out 1 [], Event.out 1 [75], Event.out 1 [10]] := by
    match l, hl' with
    | [], _ => exact .inl rfl
    | [a], h => simp at h; exact .inr (.inl (by rw [h.1]))
    | [a, b], h => simp at h; exact .inr (.inr (.inl (by rw [h.1, h.2.1])))
    | [a, b, c], h => simp at h; exact .inr (.inr (.inr (by rw [h.1, h.2.1, h.2.2.1])))
    | _ :: _ :: _ :: _ :: _, h => simp at h
  rcases hpre with rfl | rfl | rfl | rfl <;> revert hev <;> decide +kernel

/-- The mutation closed: a real post-`initModule` state at `orcW 1` from which `@main`'s real call
never returns with output `OK\n`. -/
theorem not_putchar_callRun_orcW_closed : ∃ s1 : St, (haveI : Who := Who.main;
    (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } =
      .ret [] (.ok (), s1)) ∧
    ∀ w s' l, ¬ ((haveI : Who := Who.main;
        (Module.call {} F4_putcharM ⟨.fn 0, [], [], {}⟩ : M Ret)).run (LibIOF4Examples.orcW 1) s1 =
        .ret l (.ok (.ret w), s') ∧ L.events l = ({ out := [79, 75, 10] }, none)) := by
  obtain ⟨s1, hi⟩ := init_orcW
  exact ⟨s1, hi, not_putchar_callRun_orcW hi⟩

end Putchar

end Equiv.Whole.CallSimRunF4
