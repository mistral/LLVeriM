import Equiv.Whole.WalkStepF6
import Equiv.Whole.WalkOkF6
import Equiv.Whole.WalkLibF6
import Equiv.Whole.TermStepF6
import Equiv.Whole.CallStepF6
import Equiv.Whole.CallStepWildF6
import Equiv.Whole.TermStepF6RetW
import Equiv.Whole.StoreNoBVF6W
import Equiv.Whole.OtherIntrWildF6

/-!
# The defaulted request map of F6's class steps

The class-step definitions take the request map `Rq` of `RelF6RqParamExamples` (default `F6.Rq6`,
after `wild`, passed by name): `RelF6Lock.WalkStep6`, `WalkStepF6.WalkStep6On` and its eight class
aliases (`OpStep6` … `OtherIntrStep6`), `WalkOkF6.CodeStep6` and `WalkLibF6.LibStep6`. In each,
`Rq` replaces the literal `Rq6` in the oracle clause (`Mid6`'s, or `OracleFrom6 … Rq …`) and in the
request count `(Rq x).length`, and nowhere else. No definition takes an `RqStd` premise.

At the defaults they are the existing definitions, by `rfl` at applied terms (below). The full build
is the check that bites: every existing use, all at the default, elaborates unchanged.

`F6.RqStd Rq` (`Rq x = Rq6 x` at every head that is not a `malloc` call) is the hypothesis the
producer theorems of the non-malloc classes take; `F6.rqStd_rq6` discharges it at the default.
The unfolding examples show that `CodeStep6`'s oracle premise and count read `Rq`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.RqStdExamples

open Equiv.Whole

/-- `WalkStep6` at the default is `WalkStep6` at `Rq6`. -/
example (p ws m F genv o wild) :
    RelF6Lock.WalkStep6 p ws m F genv o wild = RelF6Lock.WalkStep6 p ws m F genv o wild F6.Rq6 := rfl

/-- `WalkStep6On` at the default is `WalkStep6On` at `Rq6`. -/
example (p ws m F genv o P wild) :
    WalkStepF6.WalkStep6On p ws m F genv o P wild = WalkStepF6.WalkStep6On p ws m F genv o P wild F6.Rq6 :=
  rfl

/-- The eight class aliases at the default are the aliases at `Rq6`. -/
example (p ws m F genv o wild) :
    WalkStepF6.OpStep6 p ws m F genv o wild = WalkStepF6.OpStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.PtrOpStep6 p ws m F genv o wild = WalkStepF6.PtrOpStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.AllocaStep6 p ws m F genv o wild = WalkStepF6.AllocaStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.LoadStep6 p ws m F genv o wild = WalkStepF6.LoadStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.StoreStep6 p ws m F genv o wild = WalkStepF6.StoreStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.IntrStep6 p ws m F genv o wild = WalkStepF6.IntrStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.MemIntrStep6 p ws m F genv o wild = WalkStepF6.MemIntrStep6 p ws m F genv o wild F6.Rq6 ∧
    WalkStepF6.OtherIntrStep6 p ws m F genv o wild = WalkStepF6.OtherIntrStep6 p ws m F genv o wild F6.Rq6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CodeStep6` at the default is `CodeStep6` at `Rq6`. -/
example (p ws m F genv o P wild) :
    WalkOkF6.CodeStep6 p ws m F genv o P wild = WalkOkF6.CodeStep6 p ws m F genv o P wild F6.Rq6 := rfl

/-- `LibStep6` at the default is `LibStep6` at `Rq6`. -/
example (p ws m F genv o P wild) :
    WalkLibF6.LibStep6 p ws m F genv o P wild = WalkLibF6.LibStep6 p ws m F genv o P wild F6.Rq6 := rfl

/-- `StoreNoBVR6` at the default is `StoreNoBVR6` at `Rq6`. -/
example (p ws m F genv o wild) :
    MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild = MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild F6.Rq6 :=
  rfl

/-- **The bridges reach a non-default `Rq`**: a `CodeStep6` producer at any `Rq` gives its
`WalkStep6On` at the same `Rq` (`walkStep6On_of_simW`); likewise `LibStep6` (`walkStep6On_of_lib`).
The class-step chain does not pass through a literal `Rq6`. -/
example (Rq : RunHypF3.VPos → List F6.Req6) (p ws m F genv o) (wild : Bool)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq))
    (P : RunHypF3.VInstrT → Prop) (hPc : ∀ i, P i → GlueF4.libIntr? i = none)
    (h : WalkOkF6.CodeStep6 p ws m F genv o P wild (Rq := Rq)) :
    WalkStepF6.WalkStep6On p ws m F genv o P wild (Rq := Rq) :=
  WalkOkF6.walkStep6On_of_simW p ws m F genv o hC hP hF6 hrun hMPS hSBR hPc h

example (Rq : RunHypF3.VPos → List F6.Req6) (p ws m F genv o) (wild : Bool)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (P : RunHypF3.VInstrT → Prop) (hPc : ∀ i, P i → ∃ n, GlueF4.libIntr? i = some n)
    (h : WalkLibF6.LibStep6 p ws m F genv o P wild (Rq := Rq)) :
    WalkStepF6.WalkStep6On p ws m F genv o P wild (Rq := Rq) :=
  WalkLibF6.walkStep6On_of_lib p ws m F genv o hC hP hF6 hrun hMPS hPc h

/-- `StoreNoBVR6` at the default `Ad` is `StoreNoBVR6` at `AddrAgreeNoArgv`. -/
example (p ws m F genv o wild Rq) :
    MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild Rq =
      MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild Rq RelF6.AddrAgreeNoArgv := rfl

/-- **The bridges reach a non-default `Ad` and `Bx`**:
a `CodeStep6` producer at any `Rq`, `Ad`, `Bx` gives its `WalkStep6On` at the same three
(`walkStep6On_of_simW`); likewise `LibStep6` (`walkStep6On_of_lib`). No `AdCarry` class: neither
bridge reads `MemF6`'s `addr` field. -/
example (Rq : RunHypF3.VPos → List F6.Req6) (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop)
    (Bx : RunHypF3.VPos → Prop) (p ws m F genv o) (wild : Bool)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq) (Ad := Ad))
    (P : RunHypF3.VInstrT → Prop) (hPc : ∀ i, P i → GlueF4.libIntr? i = none)
    (h : WalkOkF6.CodeStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStepF6.WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  WalkOkF6.walkStep6On_of_simW p ws m F genv o hC hP hF6 hrun hMPS hSBR hPc h

example (Rq : RunHypF3.VPos → List F6.Req6) (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop)
    (Bx : RunHypF3.VPos → Prop) (p ws m F genv o) (wild : Bool)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (P : RunHypF3.VInstrT → Prop) (hPc : ∀ i, P i → ∃ n, GlueF4.libIntr? i = some n)
    (h : WalkLibF6.LibStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStepF6.WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  WalkLibF6.walkStep6On_of_lib p ws m F genv o hC hP hF6 hrun hMPS hPc h

/-- `OpStep6` at `Rq` is `WalkStep6On` at the same `Rq` (the alias passes it through). -/
example (Rq : RunHypF3.VPos → List F6.Req6) (p ws m F genv o wild) :
    WalkStepF6.OpStep6 p ws m F genv o wild (Rq := Rq) =
      WalkStepF6.WalkStep6On p ws m F genv o (fun i => WalkStepF6.cls6 i.1.2 = .op) wild (Rq := Rq) := rfl

/-- `RqStd` holds at the default. -/
example : F6.RqStd F6.Rq6 := F6.rqStd_rq6

/-- **`RqStd` is a real constraint** (mutation): the constant-empty map is not standard at any
position whose head is an `alloca`, since `Rq6` asks for its placement there. -/
example (x : RunHypF3.VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (t : Vellvm.Syntax.DynamicTypes.dtyp) (anns)
    (md : Equiv.Corr.VMd) (c : Vellvm.Syntax.LLVMAst.code Vellvm.Syntax.DynamicTypes.dtyp)
    (hx : x.top.code = ((.IId id, .INSTR_Alloca t anns), md) :: c) :
    ¬ F6.RqStd (fun _ => []) := by
  intro h
  have hm : GlueF4.headMalloc x = none := by simp [GlueF4.headMalloc, hx]
  have := h x hm
  simp [F6.Rq6, hx] at this

/-! ## The block lock at any `Rq` (commit (2)) -/

/-- `RetProd6`, `CallDef6` and `CallLibAt6` at the default are those at `Rq6`. -/
example (p ws m F genv o wild) :
    TermStepF6.RetProd6 p ws m F genv o wild = TermStepF6.RetProd6 p ws m F genv o wild F6.Rq6 := rfl
example (p ws m F genv o wild) :
    CallStepF6.CallDef6 p ws m F genv o wild = CallStepF6.CallDef6 p ws m F genv o wild F6.Rq6 := rfl
example (p ws m F genv o g wild) :
    CallStepF6.CallLibAt6 p ws m F genv o g wild = CallStepF6.CallLibAt6 p ws m F genv o g wild F6.Rq6 := rfl

/-- **The lock composes at any `Rq`**: the three call arms give `CallStep6` at `Rq`
(`callStep6`); at a standard `Rq` the return producer gives `TermStep6` at `Rq` (`termStep6Rq`);
with `WalkStep6` at `Rq`, `R_F6R … wild Rq` is closed under `StepF6 … (Rq := Rq)`
(`blockLockF6_of_steps`). -/
example (p ws m F genv o) (wild : Bool) (Rq : RunHypF3.VPos → List F6.Req6) (hRqS : F6.RqStd Rq)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hW : RelF6Lock.WalkStep6 p ws m F genv o wild (Rq := Rq))
    (hDef : CallStepF6.CallDef6 p ws m F genv o wild (Rq := Rq))
    (hPuts : CallStepF6.CallPuts6 p ws m F genv o wild (Rq := Rq))
    (hPutchar : CallStepF6.CallPutchar6 p ws m F genv o wild (Rq := Rq))
    (hRP : TermStepF6.RetProd6 p ws m F genv o wild (Rq := Rq)) :
    ∀ μ x cv cl, GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild Rq →
      GlueF6Step.StepF6 F m o (Equiv.Corr.lower p)
        (fun μ x cv cl => GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild Rq) μ x cv cl wild (Rq := Rq) :=
  RelF6Lock.blockLockF6_of_steps p ws m F genv o hC hW
    (CallStepF6.callStep6 p ws m F genv o hp hDef hPuts hPutchar)
    (TermStepF6.termStep6Rq p ws m F genv o hRqS hC hp hRP)

/-! ## The producers at any `Rq` -/

/-- **The full-F6 lock's producers at a standard `Rq`**: `StoreNoBVR6` (any `Rq`, `storeNoBVR6W_of_inF6`),
the definition call (`callDef6WRq`, from `RqStd`) and the return producer (any `Rq`, `retProd6WRq`)
are all available at the same `Rq` at `wild := true`. With `callPuts6`/`callPutchar6` at `Rq`
they close `CallStep6`/`TermStep6` at `Rq`. -/
example (p ws m F genv o) (Rq : RunHypF3.VPos → List F6.Req6) (hRqS : F6.RqStd Rq)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) ∧
    CallStepF6.CallDef6 p ws m F genv o true (Rq := Rq) ∧
    TermStepF6.RetProd6 p ws m F genv o true (Rq := Rq) :=
  ⟨StoreNoBVF6W.storeNoBVR6W_of_inF6 hC hp F genv o true,
   CallStepWildF6.callDef6WRq p ws m F genv o hRqS hC hp,
   TermStepF6RetW.retProd6WRq p ws m F genv o hC hp⟩

/-- The terminator step at a standard `Rq` and `wild := true` from the producer above
(`termStep6Rq` ∘ `retProd6WRq`). -/
example (p ws m F genv o) (Rq : RunHypF3.VPos → List F6.Req6) (hRqS : F6.RqStd Rq)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    RelF6Lock.TermStep6 p ws m F genv o true (Rq := Rq) :=
  TermStepF6.termStep6Rq p ws m F genv o hRqS hC hp (TermStepF6RetW.retProd6WRq p ws m F genv o hC hp)

/-- The originals keep their statements: they are the `Rq6` instances. -/
example (p ws m F genv o) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) :
    CallStepF6.CallDef6 p ws m F genv o true ∧ TermStepF6.RetProd6 p ws m F genv o true ∧
    TermStepF6.RetProd6 p ws m F genv o ∧ MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true :=
  ⟨CallStepWildF6.callDef6W p ws m F genv o hC hp, TermStepF6RetW.retProd6W p ws m F genv o hC hp,
   TermStepF6Ret.retProd6 p ws m F genv o hC hp, StoreNoBVF6W.storeNoBVR6_true_of_inF6 hC hp F genv o⟩

/-! ## The other-intrinsic class at `{Rq}`

`OtherIntrF6.MallocArm6` and `OtherIntrF6.FreeHeadArm6` are `LibStep6` restricted to a `malloc` or
`free` head, with `wild`, `Rq`, `Ad`, `Bx` defaulted and passed by name. At the defaults they are
`LibStep6` at those classes (`rfl` below). `libStep6_other_of_arms` assembles the class from the two
arms at every `Rq`/`Ad`/`Bx`; `freeHeadArm6Rq`/`freeHeadArm6WRq` give the `free` arm at a standard
`Rq` (default `Ad`/`Bx`), with `hrun` at `RunHypF6X Adm` for any `Adm`. -/

/-- `MallocArm6` at the defaults is `LibStep6` at the `malloc` class. -/
example (p ws m F genv o) (wild : Bool) :
    OtherIntrF6.MallocArm6 p ws m F genv o wild =
      WalkLibF6.LibStep6 p ws m F genv o
        (fun i => GlueF4.libIntr? i = some (string.ofString "malloc")) wild := rfl

/-- `FreeHeadArm6` at the defaults is `LibStep6` at the `free` class. -/
example (p ws m F genv o) (wild : Bool) :
    OtherIntrF6.FreeHeadArm6 p ws m F genv o wild =
      WalkLibF6.LibStep6 p ws m F genv o
        (fun i => GlueF4.libIntr? i = some (string.ofString "free")) wild := rfl

/-- `FreeSiteF6.FreeArm6` (one `free` operand form) at the default `Rq` is its `Rq6` text. -/
example (p ws m F genv o A) (wild : Bool) :
    FreeSiteF6.FreeArm6 p ws m F genv o A wild = FreeSiteF6.FreeArm6 p ws m F genv o A wild F6.Rq6 :=
  rfl

/-- **The class at a standard `Rq`, any `wild`/`Ad`/`Bx`, from the two arms.** -/
example (p ws m F genv o) {wild : Bool} {Rq : RunHypF3.VPos → List F6.Req6}
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {Bx : RunHypF3.VPos → Prop}
    (hc : Equiv.Corr.CorrP p m) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hMal : OtherIntrF6.MallocArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hFree : OtherIntrF6.FreeHeadArm6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStepF6.OtherIntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  OtherIntrF6.otherIntrStep6_of_arms p ws m F genv o hc hC hp hrun hMPS hMal hFree

/-- **The `free` arm at a standard `Rq`, `wild := true`, from `RunHypF6X` at any `Adm`**; with a
`malloc` arm at the same `Rq`, `OtherIntrStep6 … true (Rq := Rq)`, with no `RunHypF6` anywhere. -/
example (p ws m F genv o) {Rq : RunHypF3.VPos → List F6.Req6} (hRqS : F6.RqStd Rq) {Adm : Prop}
    (hc : Equiv.Corr.CorrP p m) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrunX : F6.RunHypF6X Adm p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hAS : PtrOpStepF6.ArgvSealedOpd p F)
    (hMal : OtherIntrF6.MallocArm6 p ws m F genv o true (Rq := Rq)) :
    WalkStepF6.OtherIntrStep6 p ws m F genv o true (Rq := Rq) :=
  OtherIntrF6.otherIntrStep6_of_arms p ws m F genv o hc hC hp hrunX hMPS hMal
    (OtherIntrWildF6.freeHeadArm6WRq p ws m F genv o hc hC hp hrunX hAS hRqS)

/-- The originals keep their statements (the `Rq6` instances, `malloc` arm `mallocArm6`). -/
example (p ws m F genv o) (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hrun : F6.RunHypF6 p) (hprov : ProvGe2Defs.ProvGe2 p F) (hAS : PtrOpStepF6.ArgvSealedOpd p F)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F) (hMPSW : MemPtrsCodeF6.MemPtrsCode6 p F true) :
    WalkStepF6.OtherIntrStep6 p ws m F genv o ∧ WalkStepF6.OtherIntrStep6 p ws m F genv o true ∧
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ WalkStepF6.memIntrName6 n = false) :=
  ⟨OtherIntrF6.otherIntrStep6 p ws m F genv o hc hC hp hrun hMPS hprov hAS,
   OtherIntrWildF6.otherIntrStep6W p ws m F genv o hc hC hp hrun hMPSW hprov hAS,
   OtherIntrF6.libStep6_heap p ws m F genv o hc hC hp hrun hprov hAS⟩

/-- The `{Rq}{Ad}{Bx}` wrapper `otherIntrStep6W_rq` at the defaults (`Rq6`, `AddrAgreeNoArgv`,
`Bad6`) gives `otherIntrStep6W`'s statement, from the default arms. -/
example (p ws m F genv o) (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hrun : F6.RunHypF6 p) (hprov : ProvGe2Defs.ProvGe2 p F) (hAS : PtrOpStepF6.ArgvSealedOpd p F)
    (hMPSW : MemPtrsCodeF6.MemPtrsCode6 p F true) :
    WalkStepF6.OtherIntrStep6 p ws m F genv o true :=
  OtherIntrWildF6.otherIntrStep6W_rq p ws m F genv o hc hC hp hrun hMPSW F6.rqStd_rq6
    (fun _ _ h => h) (FreeSiteF6.freeZeroOk_of_sealed p F hAS _)
    (OtherIntrF6.mallocArm6 p ws m F genv o hC hp hprov)

/-- `RqStd` mutation at the class level: the `malloc` arm cannot come from `RqStd` (it constrains
only non-`malloc` heads), which is why `MallocArm6` is a named hypothesis. At a `malloc` head an
`RqStd` map is unconstrained: `fun x => if headMalloc x = none then Rq6 x else []` is `RqStd`. -/
example : F6.RqStd (fun x => if GlueF4.headMalloc x = none then F6.Rq6 x else []) := by
  intro x hx; simp [hx]

end Equiv.Whole.RqStdExamples
