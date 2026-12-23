import Equiv.Whole.GlueF6
import Equiv.Whole.PtrOpI2PF6
import Equiv.Whole.F6Full
import Equiv.Whole.F6EntryF0

/-!
# `equiv_F6` over full F6 (with `inttoptr`), the glue skeleton

`GlueF6.equiv_F6_of_parts` and
`equiv_F6a_of_parts` close `F6.equiv_F6_stmt`/`equiv_F6a_stmt` from a block lock at `R_F6R` with the
F6a block invariant (`InvF6 … false`). That relation is not invariant on full F6: an `inttoptr`
result is a `noprov` local of `ρ`, which `InvF6 … false` rejects (`RelF6.NoprovOk6 false`;
`RelF6WildExamples.not_noprovOk6_noprov`). Full F6's lock is at `wild := true`.

**What this adds** (all at default `false` in the existing files, so F6a's text is unchanged):
* `RelF6.R_F6 … (wild : Bool := false)`, with `InvF6 … wild` in both arms, and
  `RelF6.R_F6.weaken`/`R_F6.toWild`;
* `GlueF6Step.AtTermF6 … (wild : Bool := false)` and `GlueF6Step.R_F6R … (wild : Bool := false)`,
  with `R_F6R.weaken`;
* `GlueF6.BlockLock6 p ws m (wild : Bool := false)`; the two E3 keys `e3_main0_F6_key` and
  `e3_main_argc_F6_key` now take `BlockLock6 p ws m wild` at any `wild`. The entries
  (`R_F6_main_entry0`/`R_F6_entry_argc`) stay at `false` and are moved to `wild` by `R_F6.toWild`.

**This file**: `equiv_F6_of_lock`, `F6.equiv_F6_stmt` from the entry and oracle parts (the same
`hOf`/`hE0`/`hEA`/`hLib`/`hTI`/`hTS` as `equiv_F6_of_parts`) and the full-F6 lock
`BlockLock6 p ws m true` over `InF6`, as a named premise `hBL`. There is no `hpa.2`
(`noIntToPtr`): `hBL` is asked at every `InF6` program.

**Run hypotheses**: the full-F6 statement of record is
`F6Full.equiv_F6F_stmt`, which is `F6.equiv_F6_stmt` (`F6Full.equiv_F6F_iff`). `F6.RunHypF6`
carries clause 7, `NoInboundsWild` (an `inbounds` gep off a nonzero wildcard base, D-0007 case B),
so every premise here is at `RunHypF6`; read clause 7 with `F6Full.noInboundsWild_of_runHypF6`.
`equiv_F6F_of_lock`/`equiv_F6F_of_parts` conclude it, and their lock/parts premises may use
`NoInboundsWild`. `equiv_F6_of_lock` is the same theorem concluding `F6.equiv_F6_stmt`.

**The parts** (`StepParts6F`, `blockLockF6F_of_parts`, `equiv_F6F_of_parts`), using
`RelF6Lock.blockLockF6_of_steps {wild}`,
`WalkStepF6.walk_step6 {wild}`/`intrStep6_of_split {wild}`:
* Every code class gives `WalkStepF6.OpStep6 … true` etc.
  (`ptrOp` = `PtrOpI2PF6.ptrOpSimF6` of `PtrOpSimNIW6` and `I2PSim6`); the intrinsics give
  `MemIntrStep6`/`OtherIntrStep6` at `true`.
* The call and terminator steps give `RelF6Lock.CallStep6 … true` and `TermStep6 … true`.
  `CallDef6`/`CallLibAt6`/`RetProd6` have no `wild` yet, so `StepParts6F` asks for the two
  lock-layer steps.
**The memory lock at `wild`**. `wild` is threaded into the direct `MemF6`/`LockF6` conjunct too:
`R_F6`/`Mid6` pass `wild` to `AtBlockF6`/`MidBlockF6` (`MemF6 … wild`), `AtTermF6` has `MemF6 … wild`,
and `R_F6.weaken`/`Mid6.weaken` compose `AtBlockF6.weaken`/`MidBlockF6.weaken` with `.mono`. So
`BlockLock6 … true` admits a stored wildcard pointer byte (`PtrBytesOk … true`), and the store/memintr
fields of `StepParts6F` are no longer refuted by the lock's form.
`stepParts6F_of_F6` has type `∀ p ws m, InF6 p → CorrP p m →
CorrWith ws (lower p) m → RunHypF6 p → StepParts6F p ws m` (F6a's `stepParts6_of_F6` without
`hpa.2`).

**Entry**: the entry parts are `GlueF6`'s, at `InF6`; the `NoPtrGlob6`-free entry is
`equiv_F6a_of_general'`. Nothing about the entry changes with `inttoptr` (the entry pair is at
`false` and weakens).

**Rule 6.** The new parameter is the block invariant's `wild`; its instance and mutation are
`RelF6WildExamples.noprovOk6_wild` (a `noprov` local meets `NoprovOk6 true`) and
`not_noprovOk6_noprov` (it fails `NoprovOk6 false`), so `R_F6 … true` admits a state that
`R_F6 … false` rejects. `equiv_F6_of_lock`'s premises are `equiv_F6_of_parts`'s with `hS` replaced
by `hBL`; at F6a `blockLockF6_of_parts` gives `hBL` at `false`, and `R_F6.toWild` is the bridge.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith CorrP FnWit VDef)
open Equiv.Whole.F6 (Entry6 oracleOf6 Reach6 RunHypF6 AddrAdmissible Req6 Rq6 VStep6 OracleFrom6 initAns6)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.F6Full (equiv_F6F_stmt)
open Equiv.Whole.F6EntryF0 (F0)
open Equiv.Whole.GlueF6 (EntryOfF6 EntryMain0F6 EntryArgcF6 LibOk6Stmt TickInit6Stmt TickSetup6Stmt
  BlockLock6 BlockLock6At blockLock6_iff_at e3_main0_F6_key e3_main_argc_F6_key e3_main0_F6_key_gen e3_main_argc_F6_key_gen StartsInit6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF6Full

/-! ## The lock glue at any run hypothesis, oracle and request map

`equiv_F6_of_lock`'s assembly with
the program-level inputs as parameters: the run hypothesis `RH` (`RunHypF6`; the relocation
route's `RunHypF6AA`), the oracle `O` (`oracleOf6`) and the request map `Rq` (`Rq6`) of the oracle
invariant. The entry parts `hOf`/`hE0`/`hEA` are taken at `RH` directly, so an instance decides how
they follow from `RH` (`RunHypF6` gives them from `AddrAdmissible`, its second clause). The oracle
enters only through `hO` (the chosen entry's `StartsInit6` and `OracleFrom6 … Rq`) and `hLib`;
`hNB` is the excused alternatives' `¬ Bad6` along the run. The entry parts `hE0`/`hEA` give `MemF6`
at the entry agreement `Ad0 p`, moved to the run's `Ad p` by `hAd0` (`hAC`: `Ad p` is an `AdCarry`). `equiv_F6_of_lock`/`equiv_F6F_of_lock` are
this at `RunHypF6`, `oracleOf6` and `Rq6`. -/

/-- **`equiv_F6`'s observation at any run hypothesis, oracle and request map**: the conclusion of
`F6.equiv_F6_stmt` at the oracle `O p m file`, from the entry and oracle parts at `RH` and the lock
`BlockLock6At … (F0 p) wild (Rq := Rq p)` at the chosen entry's table only. `hO` names that entry:
it returns `e` with `e.1 = F6EntryF0.F0 p` (`RelocTestAA.F0`), which every oracle built on
`Classical.choose (∃ e, Entry6 p e)` gives (`F6EntryF0.oracleFrom6_oracleOf6_F0` /
`_oracleOf6AA_F0`). A lock at every table (`BlockLock6`) gives this one by `BlockLock6.at`. -/
theorem equiv_F6_of_lock_gen (RH : Equiv.Fragment.Prog → Prop)
    (O : Equiv.Fragment.Prog → Module → String → Orc) (Rq : Equiv.Fragment.Prog → VPos → List Req6)
    {wild : Bool} {Ad Ad0 : Equiv.Fragment.Prog → PtrMap → Mem → Prop}
    {E : Equiv.Fragment.Prog → N → Prop} {New : Equiv.Fragment.Prog → N → Z → BlockMeta → Prop}
    {Bx : Equiv.Fragment.Prog → Equiv.Whole.RunHypF3.FTab → VPos → Prop}
    (hAC : ∀ p, RelF6.AdCarry (Ad p) (E p) (New p))
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → RH p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → RH p → EntryMain0F6 p m (Ad := Ad0 p))
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → RH p → FileOk file →
      EntryArgcF6 p m file (Ad := Ad0 p))
    (hNB : ∀ p, Equiv.Fragment.InF6 p → RH p → ∀ F x, Reach6 p F x → ¬ Bx p F x)
    (hNG : ∀ p, Equiv.Fragment.InF6 p → RH p → ∀ F x cv, Reach6 p F x →
      ¬ Equiv.Whole.RunHypF3.ExcusedVG (F6.VSteps6 (Equiv.Corr.lower p) F) F x cv)
    (hAd0 : ∀ p, RH p → ∀ ι mem, Ad0 p ι mem → Ad p ι mem)
    (hO : ∀ p m file, Equiv.Fragment.InF6 p → RH p → (∃ e, Entry6 p e) →
      ∃ e, Entry6 p e ∧ e.1 = F0 p ∧ StartsInit6 m e.2.2.2.1 (O p m file) ∧
        OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) (Rq p) (O p m file) e.2.2.2.2
          (initAns6 m e.2.2.2.1).length)
    (hLib : ∀ p m file, Equiv.Fragment.InF6 p → RH p → LibOk m file (O p m file))
    (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hBL : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RH p → BlockLock6At p ws m (F0 p) wild (Rq := Rq p) (Ad := Ad p) (Bx := Bx p)) :
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Fragment.InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RH p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (O p m file))) := by
  intro ι p m file hp hc hfile hav hrun
  haveI := hAC p
  obtain ⟨hE, df, f, fn, hdf, -, -, hn, hcc, hra, hpa, hfa, hmi, hfn, -, ⟨b0, hb0⟩, hcase⟩ :=
    hOf p m hp hc hrun
  obtain ⟨ws, hcw⟩ := hc.1
  have hB := hBL p ws m hp hc hcw hrun
  have hL := hLib p m file hp hrun
  obtain ⟨e, he, hF0, hstart, hOF⟩ := hO p m file hp hrun hE
  rw [← hF0] at hB
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact ⟨f, _, Glue.startL_main0 hmi hfn hty,
      e3_main0_F6_key_gen ι p ws m file hp hcw (hNB p hp hrun) (hNG p hp hrun) (hAd0 p hrun) e he _ hstart hOF df b0 f fn hdf hmi
        hfn hb0 hcc hra hpa hfa hargs hty hok (hE0 p m hp hc hrun) hTI hL hB⟩
  · exact ⟨f, _, Glue.startL_argv hmi hfn hty,
      e3_main_argc_F6_key_gen ι p ws m file hp hcw (hNB p hp hrun) (hNG p hp hrun) (hAd0 p hrun) e he _ hstart hOF df b0 f fn hdf
        hmi hfn hb0 hn hcc hra hpa hfa hlen hty hfile (hav f fn hmi hfn hty) hlpa hnr hsp hmem
        (hEA p m file hp hc hrun hfile) hTS hL hB⟩

/-- **`equiv_F6_of_lock_gen` at `RunHypF6`, `oracleOf6` and `Rq6`** is `F6.equiv_F6_stmt` (the
instantiation `equiv_F6_of_lock`/`equiv_F6F_of_lock` use): `hOf`/`hE0`/`hEA` through
`AddrAdmissible` (`hrun.2.1`), `hNB` by `runHypF6_not_bad6`, `hO` by
`F6EntryF0.oracleFrom6_oracleOf6_F0`, the lock at `F0 p` by `BlockLock6.at`. -/
theorem equiv_F6_of_lock_rq6 {wild : Bool}
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hBL : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → BlockLock6 p ws m wild) :
    F6.equiv_F6_stmt :=
  equiv_F6_of_lock_gen RunHypF6 oracleOf6 (fun _ => Rq6) (Ad := fun _ => RelF6.AddrAgreeNoArgv)
    (Ad0 := fun _ => RelF6.AddrAgreeNoArgv) (Bx := fun p F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F)
    (fun _ => RelF6.adCarry_default) (fun p m hp hc hr => hOf p m hp hc hr.2.1) (fun p m hp hc hr => hE0 p m hp hc hr.2.1)
    (fun p m file hp hc hr hf => hEA p m file hp hc hr.2.1 hf)
    (fun _ _ hr _ _ hx => GlueF6Step.runHypF6_not_bad6 hr hx)
    (fun _ _ hr _ _ cv hx => GlueF6Bx.not_excusedVG_of_runHypF6X ((F6.runHypF6_iff_X _).1 hr) hx cv)
    (fun _ _ _ _ h => h)
    (fun _ m file hp _ hE => F6EntryF0.oracleFrom6_oracleOf6_F0 hp m file hE)
    (fun p m file hp hr => hLib p m file hp hr.2.1) hTI hTS fun p ws m hp hc hcw hr =>
      (hBL p ws m hp hc hcw hr).at _

/-- **`equiv_F6` from the full-F6 lock** (`GlueF6.equiv_F6_of_parts`' assembly with the lock at
`wild := true` as the named premise `hBL`, over `InF6`; no `noIntToPtr`). Since `wild` is not
threaded into the block invariant's memory conjunct, `hBL` is not dischargeable for an `InF6`
program that stores an `inttoptr` result. -/
theorem equiv_F6_of_lock
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hBL : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → BlockLock6 p ws m true) :
    F6.equiv_F6_stmt :=
  equiv_F6_of_lock_rq6 hOf hE0 hEA hLib hTI hTS hBL

/-- **`equiv_F6F` from the full-F6 lock**: `equiv_F6_of_lock` at the full-F6 run hypotheses
`RunHypF6` (with clause 7 `NoInboundsWild`), concluding the full-F6
statement of record `F6Full.equiv_F6F_stmt`. The lock `hBL` may use `NoInboundsWild` (the gep class
at `true` discharges `GepWildExcused` from it). -/
theorem equiv_F6F_of_lock
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hBL : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → BlockLock6 p ws m true) :
    equiv_F6F_stmt :=
  equiv_F6_of_lock_rq6 hOf hE0 hEA hLib hTI hTS hBL

/-! ## The full-F6 step parts (the G4 / G8 interface) -/

/-- **The step parts, full F6** (`GlueF6.StepParts6` at `wild := true`): the per-class code steps
(`WalkStepF6`; `ptrOp` from `PtrOpI2PF6.ptrOpSimF6` of `PtrOpSimNIW6` and
`I2PSim6`), and the call and terminator steps, at every `F`, `genv` and oracle that never answers
`1`. The call and terminator fields are the lock layer's `RelF6Lock.CallStep6`/`TermStep6`
at `true`: `CallStepF6.CallDef6`/`CallLibAt6` and `TermStepF6.RetProd6` have no `wild` binder
yet, so the lock-layer fields are used instead of the split into
`callDef`/`callPuts`/`callPutchar`/`retProd` (as in `StepParts6`). Every field is about programs
with `RunHypF6`, the full-F6 run hypotheses (with clause 7). The nine fields are `op`/`alloca`,
`ptrOp` (`ptrOpSimW6` at `EnvRel6`), `load`/`store`, `memIntr`, `otherIntr`, and
`callStep`/`termStep`. -/
structure StepParts6F (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (Rq : VPos → List Req6 := Rq6) (Ad : PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) :
    Prop where
  op : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.OpStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  ptrOp : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.PtrOpStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  alloca : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.AllocaStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  load : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.LoadStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  store : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.StoreStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  memIntr : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.MemIntrStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  otherIntr : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.OtherIntrStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  callStep : ∀ F genv o, (∀ n, o.int n ≠ 1) → RelF6Lock.CallStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  termStep : ∀ F genv o, (∀ n, o.int n ≠ 1) → RelF6Lock.TermStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)

/-- **The full-F6 block lock from its parts**: `RelF6Lock.blockLockF6_of_steps` at `wild := true`
with `WalkStepF6.walk_step6` and `intrStep6_of_split`. -/
theorem blockLockF6F_of_parts (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hS : StepParts6F p ws m Rq Ad Bx) :
    BlockLock6 p ws m true (Rq := Rq) (Ad := Ad) (Bx := Bx) := fun F genv o hLO =>
  RelF6Lock.blockLockF6_of_steps p ws m F genv o hC
    (WalkStepF6.walk_step6 p ws m F genv o (hS.op F genv o hLO) (hS.ptrOp F genv o hLO)
      (hS.alloca F genv o hLO) (hS.load F genv o hLO) (hS.store F genv o hLO)
      (WalkStepF6.intrStep6_of_split p ws m F genv o (hS.memIntr F genv o hLO)
        (hS.otherIntr F genv o hLO)))
    (hS.callStep F genv o hLO) (hS.termStep F genv o hLO)

/-- `StepParts6F` at its defaults is the one at `Rq6`, `AddrAgreeNoArgv` and `Bad6 (lower p)`. -/
example (p ws m) : StepParts6F p ws m =
    StepParts6F p ws m (Rq := Rq6) (Ad := RelF6.AddrAgreeNoArgv)
      (Bx := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

/-- `blockLockF6F_of_parts` at the three named defaults concludes `BlockLock6 … true` at its defaults. -/
example (p ws m) (hC : CorrWith ws (Equiv.Corr.lower p) m) (hS : StepParts6F p ws m) :
    BlockLock6 p ws m true :=
  blockLockF6F_of_parts (Rq := Rq6) (Ad := RelF6.AddrAgreeNoArgv)
    (Bx := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) p ws m hC hS

/-! ## The step parts at one table -/

/-- **The step parts at one table `F`**: `StepParts6F`'s nine fields at a fixed
`F`, for every `genv` and oracle that never answers `1`. Same parameters as `StepParts6F` (`Rq`, `Ad`,
`Bx`, passed by name), with `F` after `m`. `StepParts6F = ∀ F, StepParts6FAt … F` up to the field
maps (`stepParts6F_iff_at`), and `blockLock6At_of_partsAt` is `blockLockF6F_of_parts` at that `F`. -/
structure StepParts6FAt (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Equiv.Whole.RunHypF3.FTab)
    (Rq : VPos → List Req6 := Rq6) (Ad : PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) :
    Prop where
  op : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.OpStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  ptrOp : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.PtrOpStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  alloca : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.AllocaStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  load : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.LoadStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  store : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.StoreStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  memIntr : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.MemIntrStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  otherIntr : ∀ genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.OtherIntrStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  callStep : ∀ genv o, (∀ n, o.int n ≠ 1) → RelF6Lock.CallStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)
  termStep : ∀ genv o, (∀ n, o.int n ≠ 1) → RelF6Lock.TermStep6 p ws m F genv o true
    (Rq := Rq) (Ad := Ad) (Bx := Bx F)

/-- **`StepParts6F` is `StepParts6FAt` at every table** (field by field). -/
theorem stepParts6F_iff_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop} :
    StepParts6F p ws m Rq Ad Bx ↔ ∀ F, StepParts6FAt p ws m F Rq Ad Bx :=
  ⟨fun h F => ⟨h.op F, h.ptrOp F, h.alloca F, h.load F, h.store F, h.memIntr F, h.otherIntr F,
      h.callStep F, h.termStep F⟩,
    fun h => ⟨fun F => (h F).op, fun F => (h F).ptrOp, fun F => (h F).alloca, fun F => (h F).load,
      fun F => (h F).store, fun F => (h F).memIntr, fun F => (h F).otherIntr, fun F => (h F).callStep,
      fun F => (h F).termStep⟩⟩

/-- `StepParts6F` gives `StepParts6FAt` at any table. -/
theorem StepParts6F.at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop}
    (h : StepParts6F p ws m Rq Ad Bx) (F : Equiv.Whole.RunHypF3.FTab) :
    StepParts6FAt p ws m F Rq Ad Bx :=
  stepParts6F_iff_at.mp h F

/-- **The full-F6 block lock at one table from the parts at that table**: `blockLockF6F_of_parts`
pointwise in `F` (`RelF6Lock.blockLockF6_of_steps` with `WalkStepF6.walk_step6` and
`intrStep6_of_split`, at `wild := true`). -/
theorem blockLock6At_of_partsAt (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    {F : Equiv.Whole.RunHypF3.FTab}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hS : StepParts6FAt p ws m F Rq Ad Bx) :
    BlockLock6At p ws m F true (Rq := Rq) (Ad := Ad) (Bx := Bx) := fun genv o hLO =>
  RelF6Lock.blockLockF6_of_steps p ws m F genv o hC
    (WalkStepF6.walk_step6 p ws m F genv o (hS.op genv o hLO) (hS.ptrOp genv o hLO)
      (hS.alloca genv o hLO) (hS.load genv o hLO) (hS.store genv o hLO)
      (WalkStepF6.intrStep6_of_split p ws m F genv o (hS.memIntr genv o hLO)
        (hS.otherIntr genv o hLO)))
    (hS.callStep genv o hLO) (hS.termStep genv o hLO)

/-- `blockLockF6F_of_parts` is `blockLock6At_of_partsAt` at every table. -/
example (p ws m) {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx : Equiv.Whole.RunHypF3.FTab → VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hS : StepParts6F p ws m Rq Ad Bx) :
    BlockLock6 p ws m true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  blockLock6_iff_at.mpr fun F => blockLock6At_of_partsAt p ws m hC (hS.at F)

/-- `StepParts6FAt` at its defaults is the one at `Rq6`, `AddrAgreeNoArgv` and `Bad6 (lower p)`. -/
example (p ws m F) : StepParts6FAt p ws m F =
    StepParts6FAt p ws m F (Rq := Rq6) (Ad := RelF6.AddrAgreeNoArgv)
      (Bx := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

/-- **`equiv_F6F` from its parts** (the full-F6 headline skeleton, G10): the entry and oracle parts
as in `GlueF6.equiv_F6_of_parts`, and the full-F6 step parts `hS : StepParts6F` over `InF6` and
`RunHypF6`. There is no `noIntToPtr` premise (`hpa.2`). `hS` is the G4/G8 deliverable
`stepParts6F_of_F6 : ∀ p ws m, InF6 p → CorrP p m → CorrWith ws (lower p) m → RunHypF6 p →
StepParts6F p ws m`. -/
theorem equiv_F6F_of_parts
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6F p ws m) :
    equiv_F6F_stmt :=
  equiv_F6F_of_lock hOf hE0 hEA hLib hTI hTS fun p ws m hp hc hcw hr =>
    blockLockF6F_of_parts p ws m hcw (hS p ws m hp hc hcw hr)

/-- **`equiv_F6` from the full-F6 step parts at any run hypothesis, oracle and request map**:
`equiv_F6_of_lock_gen` at `wild := true` with the lock `blockLock6At_of_partsAt` from
`hS : StepParts6FAt … (F0 p) (Rq p) (Ad p) (Bx p)` (the parts at the chosen entry's table only), so `Ad`/`Ad0`/`Bx` and the premises `hAC`/`hNB`/`hNG`/`hAd0`
are `equiv_F6_of_lock_gen`'s. `hOf`/`hE0`/`hEA` stay separate hypotheses at `RH` (not projected from
it), so a run hypothesis other than `RunHypF6` plugs in here; `equiv_F6F_of_parts` is the
`RunHypF6`/`oracleOf6`/`Rq6` instance (`equiv_F6F_of_parts_rq6` below). -/
theorem equiv_F6_of_parts_gen (RH : Equiv.Fragment.Prog → Prop)
    (O : Equiv.Fragment.Prog → Module → String → Orc) (Rq : Equiv.Fragment.Prog → VPos → List Req6)
    {Ad Ad0 : Equiv.Fragment.Prog → PtrMap → Mem → Prop}
    {E : Equiv.Fragment.Prog → N → Prop} {New : Equiv.Fragment.Prog → N → Z → BlockMeta → Prop}
    {Bx : Equiv.Fragment.Prog → Equiv.Whole.RunHypF3.FTab → VPos → Prop}
    (hAC : ∀ p, RelF6.AdCarry (Ad p) (E p) (New p))
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → RH p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → RH p → EntryMain0F6 p m (Ad := Ad0 p))
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → RH p → FileOk file →
      EntryArgcF6 p m file (Ad := Ad0 p))
    (hNB : ∀ p, Equiv.Fragment.InF6 p → RH p → ∀ F x, Reach6 p F x → ¬ Bx p F x)
    (hNG : ∀ p, Equiv.Fragment.InF6 p → RH p → ∀ F x cv, Reach6 p F x →
      ¬ Equiv.Whole.RunHypF3.ExcusedVG (F6.VSteps6 (Equiv.Corr.lower p) F) F x cv)
    (hAd0 : ∀ p, RH p → ∀ ι mem, Ad0 p ι mem → Ad p ι mem)
    (hO : ∀ p m file, Equiv.Fragment.InF6 p → RH p → (∃ e, Entry6 p e) →
      ∃ e, Entry6 p e ∧ e.1 = F0 p ∧ StartsInit6 m e.2.2.2.1 (O p m file) ∧
        OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) (Rq p) (O p m file) e.2.2.2.2
          (initAns6 m e.2.2.2.1).length)
    (hLib : ∀ p m file, Equiv.Fragment.InF6 p → RH p → LibOk m file (O p m file))
    (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RH p → StepParts6FAt p ws m (F0 p) (Rq p) (Ad p) (Bx p)) :
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Fragment.InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RH p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (O p m file))) :=
  equiv_F6_of_lock_gen RH O Rq (wild := true) (Ad := Ad) (Ad0 := Ad0) (Bx := Bx) hAC hOf hE0 hEA
    hNB hNG hAd0 hO hLib hTI hTS
    fun p ws m hp hc hcw hr => blockLock6At_of_partsAt p ws m hcw (hS p ws m hp hc hcw hr)

/-- **`equiv_F6_of_parts_gen` at `RunHypF6`, `oracleOf6` and `Rq6` is `equiv_F6F_of_parts`' lock
route**: the same instantiation as `equiv_F6_of_lock_rq6`, concluding `F6.equiv_F6_stmt`. -/
theorem equiv_F6F_of_parts_rq6
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6F p ws m) :
    F6.equiv_F6_stmt :=
  equiv_F6_of_parts_gen RunHypF6 oracleOf6 (fun _ => Rq6) (Ad := fun _ => RelF6.AddrAgreeNoArgv)
    (Ad0 := fun _ => RelF6.AddrAgreeNoArgv) (Bx := fun p F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F)
    (fun _ => RelF6.adCarry_default) (fun p m hp hc hr => hOf p m hp hc hr.2.1) (fun p m hp hc hr => hE0 p m hp hc hr.2.1)
    (fun p m file hp hc hr hf => hEA p m file hp hc hr.2.1 hf)
    (fun _ _ hr _ _ hx => GlueF6Step.runHypF6_not_bad6 hr hx)
    (fun _ _ hr _ _ cv hx => GlueF6Bx.not_excusedVG_of_runHypF6X ((F6.runHypF6_iff_X _).1 hr) hx cv)
    (fun _ _ _ _ h => h) (fun _ m file hp _ hE => F6EntryF0.oracleFrom6_oracleOf6_F0 hp m file hE)
    (fun p m file hp hr => hLib p m file hp hr.2.1) hTI hTS fun p ws m hp hc hcw hr =>
      (hS p ws m hp hc hcw hr).at _

/-- **The F6a lock is the `wild := false` instance** (consistency check of the generalisation):
`GlueF6.equiv_F6_of_parts`' lock `blockLockF6_of_parts` is `BlockLock6 p ws m false`, the default. -/
example (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS : GlueF6.StepParts6 p ws m) : BlockLock6 p ws m false :=
  GlueF6.blockLockF6_of_parts p ws m hC hp hS

end Equiv.Whole.GlueF6Full
