import Equiv.Whole.RelF6EntryProof
import Equiv.Whole.RelF6Lock
import Equiv.Whole.GlueF6FullParts

/-!
# The defaulted request map and address agreement of F6's relation

`RelF6.R_F6`, `GlueF6Step.RetK6`, `GlueF6Step.R_F6R` and `RelF6Lock.Mid6` take a request map
`Rq` (default `F6.Rq6`), and `RelF6.MemF6` an address agreement `Ad` (default `AddrAgreeNoArgv`).
At the defaults they are the existing definitions, by `rfl` at applied terms (a function-level `rfl`
does not elaborate, since `optParam` stays in the type). The three entry lemmas
`RelF6EntryProof.R_F6_main_entry0`/`R_F6_entry_argc`/`R_F6_callee_entry` give the entry pair at any
`Rq` whose oracle invariant holds at the entry.

`Ad` is reachable only through direct `MemF6` users: `AtBlockF6`/`MidBlockF6`/`R_F6` carry `MemF6`
at the default `Ad`. Whether the relocation route threads `Ad` further or makes `MemF6`'s lemmas
generic in `Ad` is stated where `Ad` first becomes non-default.

The headline `equiv_F6F_stmt` is `rfl`-equal to its text (copied verbatim
below, `F6Full.lean:56`); that check is a pin of the text only, since the statement does not mention
`R_F6`/`MemF6`. The check that bites is `example : equiv_F6F_stmt := GlueF6FullParts.equiv_F6F`
together with the full build: the whole F6 proof elaborates through the parametrised definitions.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.RelF6RqParamExamples

open Equiv.Whole

/-- `R_F6R` at the default is `R_F6R` at `Rq6`. -/
example (p ws m F genv o μ x cv cl wild) :
    GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild =
      GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild F6.Rq6 := rfl

/-- `R_F6` at the default is `R_F6` at `Rq6`. -/
example (q ws m F genv o μ x cv cl wild) :
    RelF6.R_F6 q ws m F genv o μ x cv cl wild = RelF6.R_F6 q ws m F genv o μ x cv cl wild F6.Rq6 := rfl

/-- `RetK6` at the default is `RetK6` at `Rq6`. -/
example (q F o μ y s wild) :
    GlueF6Step.RetK6 q F o μ y s wild = GlueF6Step.RetK6 q F o μ y s wild F6.Rq6 := rfl

/-- `MemF6` at the default is `MemF6` at `AddrAgreeNoArgv`. -/
example (μ σ m wild) : RelF6.MemF6 μ σ m wild = RelF6.MemF6 μ σ m wild RelF6.AddrAgreeNoArgv := rfl

/-- At any `Rq`, `R_F6R`'s first conjunct is `R_F6` at that `Rq` (`wild` left at its default). -/
example (Rq : RunHypF3.VPos → List F6.Req6) (p ws m F genv o μ x cv cl)
    (h : GlueF6Step.R_F6R p ws m F genv o μ x cv cl (Rq := Rq)) :
    RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ x cv cl (Rq := Rq) := h.1

/-- **`R_F6`'s unfolding at any `Rq`**: both oracle clauses (`AtBlockF6`'s and `MidBlockF6`'s) read
`Rq`, i.e. the parameter is used in the body. This is an unfolding, not a semantic statement. -/
example (Rq : RunHypF3.VPos → List F6.Req6) (q ws m F genv o μ x cv cl wild) :
    RelF6.R_F6 q ws m F genv o μ x cv cl wild Rq =
      (RunHypF3.SegAt F cv x ∧
        ∃ (d : Equiv.Corr.VDef) (w : Equiv.Corr.FnWit), RelF1.HeadF1 q ws m F genv w d cv cl ∧
          GlueF4.GlobalsInv μ q genv cl.s0 ∧ GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧
          GlueF4.LibTable q F genv ∧
          (RelF6.AtBlockF6Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl
              (F6.OracleFrom6 (F6.VStep6 q F) Rq o x)
              (fun ρ mem => RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild ∨
            RelF6.MidBlockF6Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
              (F6.OracleFrom6 (F6.VStep6 q F) Rq o x)
              (fun ρ mem => RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild)) := rfl

/-! ## `Ad`, `Bx` and `RunHypF6X`

`AtBlockF6`, `MidBlockF6`, `R_F6`, `Mid6`, `StepF6`, `AtTermF6` and `R_F6R` take an address agreement
`Ad` (default `AddrAgreeNoArgv`); `ExcusedV6`, `StepF6Lib` and `StepF6` an excuse predicate `Bx`
(default `Bad6 q F`); `RunHypF6X Adm p` is `RunHypF6`'s text with clause 1 replaced by `Adm`. At the
defaults each is the existing definition, by `rfl` at applied terms. -/

/-- `R_F6` at the default `Ad` is `R_F6` at `AddrAgreeNoArgv`. -/
example (q ws m F genv o μ x cv cl wild Rq) :
    RelF6.R_F6 q ws m F genv o μ x cv cl wild Rq =
      RelF6.R_F6 q ws m F genv o μ x cv cl wild Rq RelF6.AddrAgreeNoArgv := rfl

/-- `R_F6R` at the default `Ad` is `R_F6R` at `AddrAgreeNoArgv`. -/
example (p ws m F genv o μ x cv cl wild Rq) :
    GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild Rq =
      GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild Rq RelF6.AddrAgreeNoArgv := rfl

/-- `StepF6` at the defaults is `StepF6` at `AddrAgreeNoArgv` and `Bad6 q F`. -/
example (F m o q R μ x cv cl wild) :
    GlueF6Step.StepF6 F m o q R μ x cv cl wild =
      GlueF6Step.StepF6 F m o q R μ x cv cl wild F6.Rq6 RelF6.AddrAgreeNoArgv (GlueF6Step.Bad6 q F) := rfl

/-- `ExcusedV6` at the default is `ExcusedV6` at `Bad6 q F`. -/
example (q F x cv) :
    GlueF6Step.ExcusedV6 q F x cv = GlueF6Step.ExcusedV6 q F x cv (GlueF6Step.Bad6 q F) := rfl

/-- **`R_F6`'s unfolding at any `Ad`**: both `MemF6` locks (`AtBlockF6`'s and `MidBlockF6`'s) read
`Ad`, i.e. the parameter is used in the body. An unfolding, not a semantic statement. -/
example (Ad) (q ws m F genv o μ x cv cl wild Rq) :
    RelF6.R_F6 q ws m F genv o μ x cv cl wild Rq Ad =
      (RunHypF3.SegAt F cv x ∧
        ∃ (d : Equiv.Corr.VDef) (w : Equiv.Corr.FnWit), RelF1.HeadF1 q ws m F genv w d cv cl ∧
          GlueF4.GlobalsInv μ q genv cl.s0 ∧ GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧
          GlueF4.LibTable q F genv ∧
          (RelF6.AtBlockF6Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl
              (F6.OracleFrom6 (F6.VStep6 q F) Rq o x)
              (fun ρ mem => RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad ∨
            RelF6.MidBlockF6Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
              (F6.OracleFrom6 (F6.VStep6 q F) Rq o x)
              (fun ρ mem => RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad)) :=
  rfl

/-- The class-step defs at the default `Ad`/`Bx` are the defs at `AddrAgreeNoArgv` and `Bad6`
(`RelF6Lock.WalkStep6`, `CallStep6`, `TermStep6`; `WalkStepF6.WalkStep6On`; `WalkOkF6.CodeStep6`;
`WalkLibF6.LibStep6`). -/
example (p ws m F genv o wild Rq) :
    RelF6Lock.WalkStep6 p ws m F genv o wild Rq =
      RelF6Lock.WalkStep6 p ws m F genv o wild Rq RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

example (p ws m F genv o wild) :
    RelF6Lock.CallStep6 p ws m F genv o wild =
      RelF6Lock.CallStep6 p ws m F genv o wild F6.Rq6 RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

example (p ws m F genv o wild) :
    RelF6Lock.TermStep6 p ws m F genv o wild =
      RelF6Lock.TermStep6 p ws m F genv o wild F6.Rq6 RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

example (p ws m F genv o P wild Rq) :
    WalkStepF6.WalkStep6On p ws m F genv o P wild Rq =
      WalkStepF6.WalkStep6On p ws m F genv o P wild Rq RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

example (p ws m F genv o P wild Rq) :
    WalkOkF6.CodeStep6 p ws m F genv o P wild Rq =
      WalkOkF6.CodeStep6 p ws m F genv o P wild Rq RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

example (p ws m F genv o P wild Rq) :
    WalkLibF6.LibStep6 p ws m F genv o P wild Rq =
      WalkLibF6.LibStep6 p ws m F genv o P wild Rq RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

/-- `CallStep6`'s and `TermStep6`'s `Rq`, `Ad` and `Bx` are used in the body: the hook is
`R_F6R … wild Rq Ad` and the step `StepF6 … wild (Rq := Rq) (Ad := Ad) (Bx := Bx)` (an unfolding). -/
example (p ws m F genv o wild Rq Ad Bx) :
    RelF6Lock.TermStep6 p ws m F genv o wild Rq Ad Bx =
      ∀ {μ x w d cv cl},
        Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl →
        GlueF4.GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
        GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
        GlueF4.LibTable (Equiv.Corr.lower p) F genv → F6.Reach6 p F x →
        GlueF6Step.AtTermF6 (Equiv.Corr.lower p) μ F m o genv w d
            (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) x cv cl
            (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) wild Ad →
        GlueF6Step.StepF6 F m o (Equiv.Corr.lower p)
          (fun μ x cv cl => GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild Rq Ad) μ x cv cl
          wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := rfl

/-- `EndsF6.sem` at any `Ad`: an `EndsF6 … wild Ad` end gives `SemF6 … wild Ad`, whose `ret` case
carries `MemF6 … wild Ad`. `SemF6`'s defaulted `Rq` precedes its `ResF4` argument, so
a positional `res` needs `Rq` named (here at the default `F6.Rq6`); `EndsF6`'s `Rq` is a trailing
index and needs nothing. -/
example {q F m o wild} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ x cv cl res}
    (h : EndsF6.EndsF6 q F m o wild Ad μ x cv cl res) :
    EndsF6.SemF6 F m o q μ x cv cl wild Ad (Rq := F6.Rq6) res :=
  EndsF6.EndsF6.sem h

/-- `RunHypF6` is `RunHypF6X` at `AddrAdmissible p`. -/
example (p) : F6.RunHypF6 p ↔ F6.RunHypF6X (F6.AddrAdmissible p) p := Iff.rfl

/-- `RunHypF6X`'s clause 1 is its `Adm` argument (the other clauses are `RunHypF6`'s). -/
example (Adm : Prop) (p) (h : F6.RunHypF6X Adm p) : Adm := h.2.1

/-- **`equiv_F6F`'s statement is unchanged**: `F6Full.equiv_F6F_stmt` is, by `rfl`, its text on
main before the parameters (`F6Full.lean:56`, copied verbatim, at `oracleOf6`). -/
example : Equiv.Whole.F6Full.equiv_F6F_stmt =
    (∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → Equiv.Whole.FileOk file →
      GlueF3.ArgcFileOk m file → F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (F6.oracleOf6 p m file)))) := rfl

/-- **The headline's type**: `equiv_F6F` still proves `equiv_F6F_stmt`; with the full build, this is
the check that the parameters break no proof. -/
example : Equiv.Whole.F6Full.equiv_F6F_stmt := GlueF6FullParts.equiv_F6F

end Equiv.Whole.RelF6RqParamExamples
