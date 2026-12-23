import Equiv.Whole.CallDefWildF6
import Equiv.Whole.CallDef6ResumeWProof
import Equiv.Whole.CallLibF6
import Equiv.Whole.TermStepF6

/-!
# The call and ret classes at `wild := true`

Call/ret classes (the `op`/`alloca` classes are `OpStepWildF6`). F6a's
`CallStepF6.callStep6` (with `CallDefF6.callDef6`, `CallLibF6.callPuts6`/`callPutchar6`) and
`TermStepF6.termStep6` give `RelF6Lock.CallStep6`/`TermStep6` at the default `wild := false`. Neither
is monotone in `wild`: at `true` the premise `Mid6 … true`/`AtTermF6 … true` admits a wildcard leaf
`(a, none)` and `noprov` locals (`RelF6.LeafProv6 true`, `RelF6.NoprovOk6 true = True`), and the
conclusion is `StepF6 … true` over `R_F6R … true`.

## The `StepF6` delta (`GlueF6Step`)

`StepF6` and its return key are generalised in place over `(wild : Bool := false)`; the `false`
instances are unchanged, so every F6a statement and call site is unchanged:

| name | at `wild` | at `true` |
|------|-----------|-----------|
| `GlueF6Step.LiveValF6 … wild` | first conjunct `RelF6.LeafProv6 wild p` | admits `(a, none)` |
| `GlueF6Step.RetLive6 … wild`, `RetMemPtrs6 … wild` | `LiveValF6 … wild`, `MemPtrsLive6 … wild` | |
| `GlueF6Step.RetK6 … wild` | `RetLive6 … wild`, `RetMemPtrs6 … wild` | |
| `GlueF6Step.RetValOk6 w wild` | `false`: `valNoprov w = false` | `True` |
| `GlueF6Step.StepF6 … wild` | `MemF6 … wild`, `RetK6 … wild`, `RetValOk6 · wild` | |
| `EndsF6 … wild`, `NoEndF6 … wild` | the ret arm at `RetValOk6 · wild`, `MemF6 … wild`, `RetK6 … wild` | |
| `RelF6Lock.CallStep6`/`TermStep6`, `blockLockF6_of_steps`, `GlueF6.BlockLock6` | `StepF6 … wild` | |
| `CallStepF6.CallDef6`/`CallLibAt6`/`CallPuts6`/`CallPutchar6` | from `Mid6 … wild` to `StepF6 … wild` over `R_F6R … wild` | |
| `TermStepF6.RetProd6` | from `AtTermF6 … wild`: `RetValOk6 v wild ∧ RetLive6 … wild` | |

At `true`, `RetValOk6` is `True`: a function may return an `inttoptr` result (a stamped or unstamped
`noprov` pointer), which F6a's `noprov`-free return excluded. `LiveValF6 … true` admits Vellvm's
wildcard leaf `(a, none)` for the same value.

## Statements

| name | kind | content |
|------|------|---------|
| `callDef6W` | theorem | `CallDef6 … true`, from `CorrWith`, `InF6` |
| `callPuts6W` | theorem | `CallPuts6 … true`, from `CorrWith`, `InF6`, `PutsArgv6` (`callPuts6`'s premises) |
| `callPutchar6W` | theorem | `CallPutchar6 … true`, from `CorrWith`, `InF6` |
| `callStep6W` | theorem | `CallStep6 … true`, by `CallStepF6.callStep6` (generalised over `wild`) |
| `termStep6W` | theorem | `TermStep6 … true`, from `CorrWith`, `InF6` and `RetProd6 … true` (`termStep6`'s premises) |

The premises are exactly F6a's (`callDef6` without its parts (a)/(c), which are proved at `true`
as part of the proof). `RetProd6 … true` is a named premise, as at F6a.

**Proof plan**. `callStep6`'s
dispatch reads only `Mid6`'s code, so it is generalised as is. The arms are the F6a proofs with the
locals invariant at `true`:
* `callDef6W`: `CalleeEntryF6.R_F6_callee_entry6` and `CallDefF6Ret.CallDef6Resume` at `MemF6 … true`
  (`ArgsLiveF6` with `LeafProv6 true` arguments); the resume reads `RetValOk6 w true = True`, so the
  `noprov` return value enters the caller's locals, which `NoprovOk6 true = True` allows.
* `callPuts6W`/`callPutchar6W`: the library calls read no pointer leaf of the locals beyond the
  argument (`puts`' string pointer, which `PutsStrF6` reads through `PtrRel`); their output is `i32`.
  `puts`' operand is `@g` (`libArgsOkD`), so its argument is read by `CallF6.args_sim6L`, which asks
  `NoNoprov ρ` only at a local operand (there is none at `wild := true`).
* `termStep6W`: `termStep6`'s `ret`/`jump`/UB split, with `atTerm_ret6` at `MemF6 … true` (`MemF6.pop`
  reads no provenance) and `liveF6_jump5` at `LiveF6 … true`.

Status: `termStep6W` is proved (`TermStepF6.termStep6`, generalised over `{wild}` with its helpers
`lockF6_pop`, `MemF6.pop`, `liveF6_jump5`, `memPtrsLive6_pop` and `atTerm_ret6`; `AtTermF6`'s F6a
`MemF6` is weakened by `MemF6.weaken`). `callPuts6W` and `callPutchar6W` are proved
(`CallLibF6.callPuts6`/`callPutchar6`, generalised over `{wild}` with `liveF6_resume_same`; `Mid6`'s
`MemF6` slot is F6a's at every `wild`). `callDef6W` is `CallDefWildF6.callDef6W_of`, with part (c) proved by
`CallDef6ResumeWProof.callDef6ResumeW_true`; `callStep6W` is proved from the three call arms.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open LLVM2Lean.IR FVM
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.RelF6Lock (CallStep6 TermStep6)
open Equiv.Whole.CallStepF6 (CallDef6 CallPuts6 CallPutchar6)
open Equiv.Whole.TermStepF6 (RetProd6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallStepWildF6

section Classes
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The call of a definition at `wild := true`, at a standard request map** (`CallStepF6.CallDef6 …
true (Rq := Rq)`): `CallDefWildF6.callDef6W_ofRq` with
part (c) discharged. `F6.RqStd Rq` gives `Rq x = Rq6 x = []` at the call (a call of a definition is
not a `malloc` head) and at the resume (the resumed `ret` has empty code, so `headMalloc` is `none`). -/
theorem callDef6WRq {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CallDef6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.CallDefWildF6.callDef6W_ofRq p ws m F genv o hRqS hC hp
    Equiv.Whole.CallDef6ResumeWProof.callDef6ResumeW_true

/-- **The call of a definition at `wild := true`** (`CallStepF6.CallDef6 … true`): `CallDefF6.callDef6`
at the full-F6 invariant; `callDef6WRq` at `Rq6` (`F6.rqStd_rq6`). -/
theorem callDef6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    CallDef6 p ws m F genv o true :=
  callDef6WRq p ws m F genv o Equiv.Whole.F6.rqStd_rq6 hC hp

/-- **`puts(@g)` at `wild := true`** (`CallStepF6.CallPuts6 … true`): `CallLibF6.callPuts6` at the
full-F6 invariant, under the same `argv` premise. -/
theorem callPuts6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) :
    CallPuts6 p ws m F genv o true :=
  Equiv.Whole.CallLibF6.callPuts6 p ws m F genv o (wild := true) hC hp hargv

/-- **`putchar(x)` at `wild := true`** (`CallStepF6.CallPutchar6 … true`): `CallLibF6.callPutchar6`
at the full-F6 invariant. -/
theorem callPutchar6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    CallPutchar6 p ws m F genv o true :=
  Equiv.Whole.CallLibF6.callPutchar6 p ws m F genv o (wild := true) hC hp

/-- **The call step at `wild := true`** (`RelF6Lock.CallStep6 … true`), by `CallStepF6.callStep6`'s
dispatch from the three call arms. -/
theorem callStep6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) :
    CallStep6 p ws m F genv o true :=
  Equiv.Whole.CallStepF6.callStep6 p ws m F genv o hp (callDef6W p ws m F genv o hC hp)
    (callPuts6W p ws m F genv o hC hp hargv) (callPutchar6W p ws m F genv o hC hp)

/-- **The terminator step at `wild := true`** (`RelF6Lock.TermStep6 … true`): `TermStepF6.termStep6`
at the full-F6 invariant, from the returned value's `RetProd6 … true`. -/
theorem termStep6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hRP : RetProd6 p ws m F genv o true) :
    TermStep6 p ws m F genv o true :=
  Equiv.Whole.TermStepF6.termStep6 p ws m F genv o hC hp hRP

/-- **The call step at `wild := true`, at `{Rq}{Ad}{Bx}` from the two library arms** (`RelF6Lock.CallStep6
… true (Rq := Rq) (Ad := Ad) (Bx := Bx)`): `CallStepF6.callStep6`'s dispatch, with the call of a
definition from `callDef6WRq` (any `[AdCarry Ad E New]`, any `Bx`: it has no excused arm) and the
`puts`/`putchar` arms as hypotheses at the same `(Ad)(Bx)`. Their excused arms have type
`Bad6 → Bx`. It takes no `RunHypF6`. -/
theorem callStep6W_of (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hPuts : CallPuts6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hPutchar : CallPutchar6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    CallStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.CallStepF6.callStep6 p ws m F genv o hp (callDef6WRq p ws m F genv o hRqS hC hp) hPuts hPutchar

/-- **The call step at `wild := true`, at `{Rq}{Ad}`** (`RelF6Lock.CallStep6 … true (Rq := Rq)
(Ad := Ad)`): `callStep6W_of` with `CallLibF6.callPuts6_rq` and `callPutchar6_rq`,
which hold at every `[AdCarry Ad E New]` (`puts` reads addresses through `AdCarry.read` off the
exemption `E`, so its `argv` premise is `PutsExcept6 E`, which is `PutsArgv6` at the default).
At any excuse predicate `Bx`: `putchar` never
takes the excused alternative, and `puts` excuses at its own head `x` (`BadPutsByte`,
`BadUnnamedPuts`), so `hBB` turns `¬ Bx` at a reached `@puts` head into `¬ Bad6` (`hBB` is the
identity at the default `Bx := Bad6`; at the aa route's `Bad6AA` it comes from
`CallLibF6.libIntr_putsHead`, since a `@puts` head is not a `malloc` head). It takes no `RunHypF6`.
`callStep6W` is the instance at the defaults (example below). -/
theorem callStep6W_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hBB : ∀ x i c, Equiv.Whole.F6.Reach6 p F x → x.top.code = i :: c → Equiv.Whole.CallLibF6.PutsHead i →
      ¬ Bx x → ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x) :
    CallStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  callStep6W_of p ws m F genv o hC hp hRqS
    (Equiv.Whole.CallLibF6.callPuts6_rq p ws m F genv o (wild := true) hC hp hargv hRqS hBB)
    (Equiv.Whole.CallLibF6.callPutchar6_rq p ws m F genv o (wild := true) hC hp hRqS)

/-- **The call step at `wild := true`, at `{Rq}{Ad}{Bx}`, with `puts`' exemption split**
(`callStep6W_rq` over `CallLibF6.callPuts6_scan`): the global's bytes avoid `E₀` (`PutsExcept6`), the
bytes `puts` reads avoid `E₁` (`PutsScanOk`), and `E ⊆ E₀ ∪ E₁`. At `AdAA R K` this is `PutsArgv6`
plus `PutsScanOk R` (`TermStepF6AdAA.callStep6W_AdAA`). -/
theorem callStep6W_scan (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {E₀ E₁ : N → Prop}
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E₀ p F)
    (hscan : Equiv.Whole.PutsStrF6.PutsScanOk E₁ p F) (hEs : ∀ a, E a → E₀ a ∨ E₁ a)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hBB : ∀ x i c, Equiv.Whole.F6.Reach6 p F x → x.top.code = i :: c → Equiv.Whole.CallLibF6.PutsHead i →
      ¬ Bx x → ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x) :
    CallStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  callStep6W_of p ws m F genv o hC hp hRqS
    (Equiv.Whole.CallLibF6.callPuts6_scan p ws m F genv o (wild := true) hC hp hargv hscan hEs hRqS hBB)
    (Equiv.Whole.CallLibF6.callPutchar6_rq p ws m F genv o (wild := true) hC hp hRqS)

/-- `callStep6W` is `callStep6W_rq` at the defaults (`Rq6`, `AddrAgreeNoArgv`, `Bad6`). -/
example (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) :
    CallStep6 p ws m F genv o true :=
  callStep6W_rq p ws m F genv o hC hp hargv Equiv.Whole.F6.rqStd_rq6 (fun _ _ _ _ _ _ hn => hn)

/-- **The terminator step at `wild := true`, at `{Rq}{Ad}{Bx}`** (`RelF6Lock.TermStep6 … true (Rq := Rq)
(Ad := Ad) (Bx := Bx)`): `TermStepF6.termStep6Rq` at a standard request map and any
`[AdCarry Ad E New]`. The terminator step never takes `StepF6`'s excused alternative, so `Bx` is free;
its one `Ad` read is `MemF6.pop`'s `AdCarry.popFrame`. It takes no `RunHypF6` (nothing to generalise to
`RunHypF6X`). `termStep6W` is the instance at the defaults (example below). -/
theorem termStep6W_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hRP : RetProd6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    TermStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.TermStepF6.termStep6Rq p ws m F genv o hRqS hC hp hRP

/-- `termStep6W` is `termStep6W_rq` at the defaults (`Rq6`, `AddrAgreeNoArgv`, `Bad6`). -/
example (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hRP : RetProd6 p ws m F genv o true) :
    TermStep6 p ws m F genv o true :=
  termStep6W_rq p ws m F genv o hC hp Equiv.Whole.F6.rqStd_rq6 hRP

end Classes

/-! ## Rule 6: the `wild` delta is load-bearing -/

/-- **Instance**: at `wild := true` a returned `noprov` pointer (an `inttoptr` result) is
`RetValOk6`. -/
theorem retValOk6W_noprov : Equiv.Whole.GlueF6Step.RetValOk6 (.ptr (.noprov 0)) true := trivial

/-- **Mutation**: at the default `wild := false` the same value is not `RetValOk6`
(`GlueF6Step.not_retValOk6_noprov`), so the delta changes the return key. -/
theorem not_retValOk6F_noprov : ¬ Equiv.Whole.GlueF6Step.RetValOk6 (.ptr (.noprov 0)) false :=
  Equiv.Whole.GlueF6Step.not_retValOk6_noprov

/-- **Instance**: a wildcard leaf `(a, none)` meets `LiveValF6`'s provenance conjunct at `true`. -/
theorem leafProv6W_none (q : Equiv.Bridge.VPtr) (h : q.2 = none) : Equiv.Whole.RelF6.LeafProv6 true q :=
  .inr (.inr h)

/-- **Mutation**: at `false` it does not. -/
theorem not_leafProv6F_none (q : Equiv.Bridge.VPtr) (h : q.2 = none) :
    ¬ Equiv.Whole.RelF6.LeafProv6 false q := by
  rintro (⟨_, h'⟩ | h') <;> rw [h] at h' <;> cases h'

end Equiv.Whole.CallStepWildF6
