import Equiv.Whole.ArgvStrLink
import Equiv.Whole.GlueF6FullNoArgc
import Equiv.Whole.LibOkExact

/-!
# The L–L simulation on two names: statements

`ArgvFileIndep6` (`GlueF6FullNoArgc`) compares two LLVM2Lean runs of the same module at the same
oracle (`oracleOf6` ignores the name): argc `@main` entered with `argv[0]` naming `"todo"` and
`file`. Their entry states are related (`ArgvStrEq sb`, `mainSetupL_strEq`), with the string
block `sb = s1.mem.blocks.size` (`s1` is `initModule`'s state). `blockOf2_eq_sb` links `sb` to
Vellvm's id 2. This file states the lock-step of the two machines and the whole-run equality it
gives.

**The relation.** `MCfgStrEq sb x x'`: the same machine component (frames, call targets, results);
`ArgvStrEq sb` states; and `StrBound sb`: on the `file` side the string block has a record of size
at most `2^32` (`FileOk`: `len + 1 ≤ 2^32`). `ArgvStrEq` leaves `sb`'s size free; the bound keeps
the block inside the reserved region below `argvLow + 2^33`, where `argv`'s array starts.

**The statements.**
* `StepStrSim m o sb P`: from an `MCfgStrEq sb` pair whose `"todo"` side satisfies `P`, one
  `machineT {}` step of each side emits the same events and gives related results (`StepStrRel`:
  configurations `MCfgStrEq sb`, ends with the same result and `ArgvStrEq sb` states), or both
  diverge with the same stream.
* `StepStrSimStmt`: `StepStrSim` at `oracleOf6 p m "todo"`, `sb = s1.mem.blocks.size` and
  `P = ReachL m f (argcArgsL "todo") o`, for an argc `@main` under `InF6`, `CorrP` and `RunHypF6`.
  The guard is on the `"todo"` run only: its configurations are the ones R_F6's lock reaches, which
  supply the facts the step reads (below). The `file` side is constrained only by the relation.
* `EntryStrStmt`: the two set-ups (`mainSetupG` with `argcArgsL "todo"` and `argcArgsL file`) emit
  the same events and return the same call, from `MCfgStrEq s1.mem.blocks.size` states
  (`mainSetupL_strEq` plus the bound).
* `ObsStrEqStmt`: the two runs show the same `ObsL`.
* `argvFileIndep6_of_obsStrEq` (proved here): `ObsStrEqStmt → ArgvFileIndep6`, by rewriting (the
  oracle is the same, `oracleOf6`'s `_file`).

**Proof obligations.**
1. `obsStrEq_of`: `StepStrSimStmt → EntryStrStmt → ObsStrEqStmt`. Generic: `runL` is `finish <$>`
   the set-up then `runM (sem {} m) = iter (mstep …)`; at fixed oracles `SemM.run_iter` makes it
   `iter (machineT {} m o)`; `iter_sim` (fvm `Core/Iteration/Laws.lean`) on the pairs
   `ReachL … x ∧ MCfgStrEq sb x x'`, after projecting the result's state away (`ObsL` and `finish`
   read only the result and the events). When `initModule` fails at `o`, both runs fail before
   `argvSetupL`, at the same events.
2. `EntryStrStmt`: `mainSetupL_strEq` at `oracleOf6`'s entry (`Entry6` exists under `InF6 ∧ CorrP`:
   `EntryF6Ptr.entry_of_F6p EntryF6VEntry.vEntry6`; `oracleOf6_entry` gives the `initAns6` prefix),
   and the string block's record in `setupMem` (size `len + 1`).
3. `StepStrSimStmt`, the per-step proof. At a `ReachL` configuration of the `"todo"` run it needs
   R_F6's lock facts (`R_F6R`: `MemF6`, `PtrRel`, injectivity, `Reach6`), and it uses:
   * accesses and operands off `sb` (`accessBlk_ne_str6`, `opdBlk_ne_str6`, with
     `ι.blockOf 2 = some (sb, 16)` from `blockOf2_eq_sb` at the **same** `μ0` and the **same**
     oracle as R_F6's entry);
   * the memory primitives off `sb` (`MemStrEq.writeBytes`, `modifyMeta_ne`, `newBlock`);
   * `Mem.place` under `AddrAdmissible` (every answer reached is `PlaceOk`, below `argvLow`, so it
     is disjoint from `sb` on both sides; `decode` then returns it on both sides);
   * free's single allocation id from `FreeOk` (`RunHypF4At`'s last clause);
   * the exclusion of the thread-library readers of `mark` (`Mem.heap`, `HeapReg.newer`/`since`);
   * the reached instance: an argc `@main` at a name other than `"todo"`, with a step that writes
     off `sb`.
   The link from `ReachL` to R_F6's lock points is the first lemma of that proof.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx FileOk mainSetupG runL)
open Equiv (ObsL)
open Equiv.Whole.GlueF6Full (argcArgsL ArgvFileIndep6)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **The `file` side's string block is bounded**: it has a record, of size at most `2^32` (`FileOk`
gives `len + 1 ≤ 2^32`). -/
def StrBound (sb : BlockId) (m : Mem) : Prop :=
  ∃ k, m.meta? sb = some k ∧ k.size ≤ 2 ^ 32

/-- **Two machine configurations on two names**: the same machine component, `ArgvStrEq sb` states,
and the `file` side's string block bounded. -/
def MCfgStrEq (sb : BlockId) (x x' : MCfg) : Prop :=
  x'.1 = x.1 ∧ ArgvStrEq sb x.2 x'.2 ∧ StrBound sb x'.2.mem

/-- **Two ends on two names**: the same result (or outcome), `ArgvStrEq sb` states. -/
def EndStrEq (sb : BlockId) (r r' : MEnd) : Prop :=
  r'.1 = r.1 ∧ ArgvStrEq sb r.2 r'.2

/-- **Two results of a machine step**: related configurations, or related ends. -/
def StepStrRel (sb : BlockId) : MCfg ⊕ MEnd → MCfg ⊕ MEnd → Prop
  | .inl x, .inl x' => MCfgStrEq sb x x'
  | .inr r, .inr r' => EndStrEq sb r r'
  | _, _ => False

/-- **One machine step keeps the relation** (module docstring): from `MCfgStrEq sb` configurations
whose `"todo"` side satisfies `P`, the two steps emit the same events and give `StepStrRel sb`
results, or both diverge with the same stream. -/
def StepStrSim (m : Module) (o : Orc) (sb : BlockId) (P : MCfg → Prop) : Prop :=
  ∀ x x', P x → MCfgStrEq sb x x' →
    (∀ l y, machineT {} m o x = .ret l y →
      ∃ y', machineT {} m o x' = .ret l y' ∧ StepStrRel sb y y') ∧
    (∀ d, machineT {} m o x = .div d → machineT {} m o x' = .div d)

/-- **The per-step simulation at an argc `@main` of an F6 program** (module docstring): at
`oracleOf6 p m "todo"`, the string block `s1.mem.blocks.size` of `initModule`'s run, and over the
configurations the `"todo"` run reaches. A `Prop`; nothing assumes it. -/
def StepStrSimStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      StepStrSim m (oracleOf6 p m "todo") s1.mem.blocks.size
        (ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo"))

/-- **The two set-ups** (module docstring): at `oracleOf6 p m "todo"`, after `initModule`'s run to
`s1`, `mainSetupG` with `argcArgsL "todo"` and with `argcArgsL file` emit the same events and return
the same call, from `MCfgStrEq s1.mem.blocks.size` start configurations. A `Prop`; nothing assumes
it. -/
def EntryStrStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func) (file : String),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p → FileOk file →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∃ (c : CallTarget) (sA sB : St),
        (mainSetupG m f (argcArgsL "todo")).run (oracleOf6 p m "todo") St.init =
          .ret l (.ok c, sA) ∧
        (mainSetupG m f (argcArgsL file)).run (oracleOf6 p m "todo") St.init =
          .ret l (.ok c, sB) ∧
        MCfgStrEq s1.mem.blocks.size (.call c rootStack, sA) (.call c rootStack, sB)

/-- **The two runs show the same thing** (module docstring): at an argc `@main` of an F6 program,
LLVM2Lean's run on a `FileOk` name and its run on `"todo"`, each at `oracleOf6`, have the same
`ObsL`. A `Prop`; nothing assumes it. -/
def ObsStrEqStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func) (file : String),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p → FileOk file →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ObsL (runL m f (argcArgsL file) (oracleOf6 p m file)) =
      ObsL (runL m f (argcArgsL "todo") (oracleOf6 p m "todo"))

/-- `oracleOf6` does not read the name. -/
theorem oracleOf6_file (p : Equiv.Fragment.Prog) (m : Module) (file : String) :
    oracleOf6 p m file = oracleOf6 p m "todo" := rfl

/-- **`ArgvFileIndep6` from the whole-run equality**: the agreement transfers by rewriting. -/
theorem argvFileIndep6_of_obsStrEq (h : ObsStrEqStmt) : ArgvFileIndep6 := by
  intro ι p m file f fn oV hp hc hR hF hmi hf hty _ hA
  rw [h p m f fn file hp hc hR hF hmi hf hty]
  exact hA

end Equiv.Whole.ArgvStrEq
