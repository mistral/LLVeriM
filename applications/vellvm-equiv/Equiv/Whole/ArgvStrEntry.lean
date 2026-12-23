import Equiv.Whole.ArgvStrSim
import Equiv.Whole.MemPtrsEntry6Init
import Equiv.Whole.EntryF6VEntry

/-!
# `EntryStrStmt`: the entry

`ArgvStrSim.EntryStrStmt` says that at `oracleOf6`, after `initModule`'s run to `s1`, the two set-ups
`mainSetupG m f (argcArgsL "todo")` and `mainSetupG m f (argcArgsL file)` emit the same events,
return the same call, and give `MCfgStrEq s1.mem.blocks.size` start configurations. This file proves
it.

**Route.** `mainSetupL_strEq`'s proof (`ArgvStrEq`), with two changes:
* `LowOcc s1.mem` comes from `MemPtrsEntry6Init.lowOcc_initModule6` (the F6 form, from `Corr`'s
  global relation) instead of `lowOcc_initModule` (which needs `ModF4`, an F4 fact);
* the closed form `argvSetupL_high` is kept, so `StrBound` (the `file` side's string block has
  size `len + 1 ≤ 2^32`) is read off `setupMem` (`strBound_setupMem`).

The oracle's facts come from the chosen entry (`F6.oracleFrom6_oracleOf6`, `Entry6` from
`EntryF6Ptr.entry_of_F6p EntryF6VEntry.vEntry6`), and `¬ BadPlaceInit` from `RunHypF6`'s clause 1
(`AddrAdmissible`, its first half, at that entry).

**Main results.**
* `strBound_setupMem`: `setupMem`'s string block is `StrBound` for a `FileOk` name.
* `entryStr_of_low`: the conclusion of `EntryStrStmt` at **any** oracle whose two answers after
  `initModule` are `argvLow` and `argvLow + 2^33`, from a `LowOcc` state after `initModule`. The
  rule-6 instance `ArgvStrSimExamples.entry_mainargs` is this lemma at `oM`, and the mutation
  `not_memStrEq_zero` (at `Orc.zero`) is a failure of its answer premises.
* `entryStrStmt : EntryStrStmt`.

Standard axioms only.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (mainIdx FileOk mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)
open Equiv.Whole.MemF6InitArgvHigh (LowOcc)

/-- **`setupMem`'s string block is bounded** for a `FileOk` name. -/
theorem strBound_setupMem (m : Mem) (file : String) (hF : FileOk file) (a0 a1 : Nat) :
    StrBound m.blocks.size (setupMem m file a0 a1) := by
  refine ⟨gMeta (file.toUTF8.toList.length + 1) 8 false a0, ?_, ?_⟩
  · simp [setupMem, pushG, Mem.meta?, Array.getElem?_push, Mem.blocks_writeBytes]
  · simp only [gMeta]; unfold FileOk at hF; omega

/-- `mainSetupG` at `argcArgsL file` is `mainSetupL`. -/
theorem mainSetupG_argcArgsL (m : Module) (f : FnId) (file : String) :
    (mainSetupG m f (argcArgsL file) : M CallTarget) = Equiv.Sim.L.mainSetupL m f file := rfl

/-- **The two set-ups from a low state** (`EntryStrStmt`'s conclusion at any oracle): if
`initModule` returns `s1` with every alive range below `argvLow`, and the oracle's next two integer
answers are `argvLow` and `argvLow + 2^33`, then for any `FileOk` name the set-ups on `"todo"` and
on `file` emit `initModule`'s events, return the same call and give `MCfgStrEq s1.mem.blocks.size`
start configurations. -/
theorem entryStr_of_low {m : Module} {f : FnId} {o : Orc} {l : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    (hl : LowOcc s1.mem) (h0 : o.int s1.ticks.int = argvLow)
    (h1 : o.int (s1.ticks.int + 1) = argvLow + 2 ^ 33) (file : String) (hF : FileOk file) :
    ∃ (c : CallTarget) (sA sB : St),
      (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, sA) ∧
      (mainSetupG m f (argcArgsL file)).run o St.init = .ret l (.ok c, sB) ∧
      MCfgStrEq s1.mem.blocks.size (.call c rootStack, sA) (.call c rootStack, sB) := by
  letI : Who := Who.main
  have hT : FileOk "todo" := Equiv.Whole.GlueF6Full.fileOk_todo'
  have hA := argvSetupL_high "todo" o s1 hl hT h0 h1
  have hB := argvSetupL_high file o s1 hl hF h0 h1
  exact ⟨_, _, _, mainSetupL_run hi hA, mainSetupL_run hi hB,
    rfl, ⟨rfl, setupMem_strEq s1.mem "todo" file hT hF⟩, strBound_setupMem _ _ hF _ _⟩

/-- **`EntryStrStmt`**: at an argc `@main` of an F6 program, under `CorrP` and `RunHypF6`, at
`oracleOf6`. The entry exists (`entry_of_F6p`); `oracleOf6` starts with `initAns6` at the chosen
entry (`oracleFrom6_oracleOf6`); `AddrAdmissible` refutes `BadPlaceInit` there; so `initModule`'s
state is `LowOcc` (`lowOcc_initModule6`), and its next two answers are `argv`'s
(`initAns6_argv`, after `initTicks m` ticks). -/
theorem entryStrStmt : EntryStrStmt := by
  intro p m f fn file hp hc hR hF hmi hf hty l s1 hi
  letI : Who := Who.main
  have hE : ∃ e, Equiv.Whole.F6.Entry6 p e :=
    (Equiv.Whole.EntryF6Ptr.entry_of_F6p Equiv.Whole.EntryF6VEntry.vEntry6 p m hp hc).1
  obtain ⟨e, he, ho, -⟩ := Equiv.Whole.F6.oracleFrom6_oracleOf6 hp m "todo" hE
  have hbad : ¬ Equiv.Whole.F6.BadPlaceInit (Equiv.Corr.lower p) e.2.2.2.1 :=
    hR.2.1.1 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 he.1 he.2.1
      he.2.2.2.2.2
  have hl := Equiv.Whole.MemPtrsEntry6Init.lowOcc_initModule6
    (Equiv.Whole.MemPtrsEntry6Init.hR_of_corr hc.1) hbad he.2.2.2.1 ho hi
  have ht : s1.ticks.int = 0 + Equiv.Whole.F6OracleTick.initTicks m := by
    have := (Equiv.Whole.F6OracleTick.kt_initModule_tick m 0).run
      (o := oracleOf6 p m "todo") (s := St.init) rfl
    rw [hi] at this; exact this
  rw [Nat.zero_add] at ht
  obtain ⟨c0, c1⟩ := Equiv.Whole.MemF6InitArgvHigh.initAns6_argv hmi hf hty e.2.2.2.1 ho
  exact entryStr_of_low hi hl (by rw [ht, c0]) (by rw [ht, c1]) file hF

end Equiv.Whole.ArgvStrEq
