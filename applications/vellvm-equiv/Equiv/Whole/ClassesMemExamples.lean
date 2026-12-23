import Equiv.Whole.MemIntrF6W
import Equiv.Whole.F6NonMallocAA
import Equiv.Whole.RelF6AdCarryExamples

/-!
# The memory-intrinsic class layer at `{Rq}{Ad}{Bx}`

The memory-intrinsic producers have generic versions (`memIntr_libStep6_ad`, `memIntr_libStep6W_ad`
and the wrapper `memIntrStep6W_rq`) that take `{Adm} (hrun : RunHypF6X Adm p)`, a standard request
map `{Rq} (hRqN : RqStd Rq)`, an address agreement with an `AdCarry Ad E New` instance and any
excuse predicate `Bx`. The site lemmas under them (`MemIntrSim6`, `MemIntrRest6`/`6W`,
`memIntr_sim6E`/`EW`) take the same `Ad`. The originals keep their names and statements and are
these at the defaults (`RunHypF6`, `Rq6`, `AddrAgreeNoArgv`, `Bad6`).

* The originals as instances: `memIntrStep6W` and `memIntr_libStep6W` follow from the generic
  versions at the defaults.
* Generic use (rule 6): `memIntrStep6W_rq` at the relocation route's `AdAA R K` (`adCarry_AA`), at
  `Rq6AA`, and at the excuse `Bx := fun _ => False`, which shows the class step never takes the
  excuse (its `¬ Bad6` facts come from `RunHypF6X`'s clauses at the reached head).
* Mutation: at `RelF6AdCarryExamples`' relocated state the default `Ad` fails
  (`AdCarryExamples.default_ad_fails`) while `AdAA R K` holds (`aa_ok`). So the default-`Ad`
  originals do not apply there, and the `Ad`-generic versions are needed.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.ClassesMemExamples

open Equiv.Whole
open LLVM2Lean.IR (Module Mem)

set_option autoImplicit false

/-- **The original wrapper is the default instance** of `memIntrStep6W_rq`. -/
example (p ws m F genv o) {wild : Bool} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hrun : F6.RunHypF6 p) (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild) :
    WalkStepF6.MemIntrStep6 p ws m F genv o wild :=
  MemIntrF6.memIntrStep6W_rq p ws m F genv o hc hC hp hrun F6.rqStd_rq6 hMPS

/-- **The original layer lemma is the default instance** of `memIntr_libStep6W_ad`. -/
example (p ws m F genv o) {wild : Bool} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hrun : F6.RunHypF6 p) :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ WalkStepF6.memIntrName6 n = true) wild :=
  MemIntrLib6.memIntr_libStep6W_ad p ws m F genv o hc hC hp hrun F6.rqStd_rq6

section Generic

attribute [local instance] RelF6.adCarry_AA

/-- **The memory-intrinsic step on the relocation route**: `AdAA R K`, `Rq6AA`, any `Bx`, from
`RunHypF6X Adm` at any `Adm`. -/
example (p ws m F genv o) {wild : Bool} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Adm : Prop} (hrun : F6.RunHypF6X Adm p) (R : N → Prop) (K : Int)
    (Bx : RunHypF3.VPos → Prop) (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild) :
    WalkStepF6.MemIntrStep6 p ws m F genv o wild F6OracleAA.Rq6AA (RelF6.AdAA R K) Bx :=
  MemIntrF6.memIntrStep6W_rq p ws m F genv o hc hC hp hrun
    (F6OracleAA.rqStd_rq6AA : F6.RqStd F6OracleAA.Rq6AA) hMPS

/-- **No excuse is taken**: the step holds at `Bx := fun _ => False`, so the class never routes
an F6 position to `ExcusedV6`; `¬ BadDangling`/`¬ BadWild`/`¬ BadIntrAccess` are read from
`RunHypF6X` at the reached head. -/
theorem memIntrStep6W_noExcuse (p ws m F genv o) {wild : Bool} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Adm : Prop} (hrun : F6.RunHypF6X Adm p) (R : N → Prop) (K : Int)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild) :
    WalkStepF6.MemIntrStep6 p ws m F genv o wild F6OracleAA.Rq6AA (RelF6.AdAA R K) (fun _ => False) :=
  MemIntrF6.memIntrStep6W_rq p ws m F genv o hc hC hp hrun
    (F6OracleAA.rqStd_rq6AA : F6.RqStd F6OracleAA.Rq6AA) hMPS

/-- **The `wild := false` layer lemma on the relocation route** (`memIntr_libStep6_ad`). -/
example (p ws m F genv o) (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Adm : Prop} (hrun : F6.RunHypF6X Adm p) (R : N → Prop) (K : Int) (Bx : RunHypF3.VPos → Prop) :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ WalkStepF6.memIntrName6 n = true) false
      F6OracleAA.Rq6AA (RelF6.AdAA R K) Bx :=
  MemIntrLib6.memIntr_libStep6_ad p ws m F genv o hc hC hp hrun
    (F6OracleAA.rqStd_rq6AA : F6.RqStd F6OracleAA.Rq6AA)

open Equiv.Whole.RelF6.AddrExceptExamples in
/-- **Mutation**: at the relocated state (`R := (· = 3)`, allocation `3` at `24 + K`), `AdAA R K`
holds and the default `AddrAgreeNoArgv` does not. A `MemF6 … AddrAgreeNoArgv` premise, which the
default-`Ad` originals need, is therefore unavailable there, and the `AdAA` instance above is
needed. -/
theorem default_ad_unavailable :
    RelF6.AdAA R K μR.ι (heapAt (24 + K)) ∧
      ¬ RelF6.AddrAgreeNoArgv μR.ι (heapAt (24 + K)) :=
  ⟨RelF6.AdCarryExamples.aa_ok, RelF6.AdCarryExamples.default_ad_fails⟩

end Generic

end Equiv.Whole.ClassesMemExamples
