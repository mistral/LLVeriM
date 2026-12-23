import Equiv.Whole.F4
import Equiv.Whole.GlueF5

/-!
# The flagship theorem for F5: the statement

**Status: proved.** `equiv_F5_stmt` is the statement of `equiv_F5` as a `Prop`.
`equiv_F5` is proved against it in `Whole/GlueF5E3.lean` (`theorem equiv_F5 : equiv_F5_stmt`), and
`#print axioms equiv_F5` lists only `propext`, `Classical.choice` and `Quot.sound`. Nothing here is
assumed: `ExamplesRunF5F6` takes `equiv_F5_stmt` as a hypothesis of its eleven corpus instances.

```
equiv_F5 : InF5 p → scalarParamsD5 p → CorrP p m → FileOk file → ArgcFileOk m file → RunHypF4 p →
  E3 ι p m file
```

* **Notion: `E3`** (`CLAIMS.md`, "The main theorems"): some oracle
  gives LLVM2Lean's run Vellvm's observation. Not E1, not E2: the sign and payload of a NaN result
  are LLVM2Lean's choice (`pick`, `Sem/Float.lean:92`, among several candidates), Vellvm makes one
  of them (**D-0011**, `Differences/D0011.lean`: `vellvm_mem_cands`; `D0011Conv.lean`: `ext_e3`,
  `trunc_e3`). Witness that E2 is too strong: `D-0011.ll` is in F5 and meets every premise, and at
  `Orc.zero` LLVM2Lean returns 0 where Vellvm returns 1 (`D0011Prog.D0011_llvm2lean`,
  `Sim/Examples/D0011.obs_D0011`).
* **Why `LibOk` is not lost.** F4's lock (`RelF4Lock.blockLockF4_of_sim`) needs `∀ n, o.int n ≠ 1`.
  The witness oracle can keep it: LLVM2Lean's candidate decoder is cyclic (FVM `decList d ds n =
  (d :: ds)[n % (ds.length + 1)]`, `fvm/FVM/Core/Choice/Decoders.lean:99`; llvm2lean's `decCand`,
  `Sem/Float.lean:65`, read by `pick`, `:92`), so a NaN pick wanted at index `i` is answered by `i`,
  or by `i + len` when `i = 1`; every other read is answered `0` as in F4. So E3's oracle is a
  `LibOk` oracle and F5 does not require an exact-`LibOk` result.
* **Run hypotheses: `GlueF4.RunHypF4`, unchanged.** F5 adds no library call and no memory
  operation, so F4's machine (`Reach4`, `VStep4`, `LibCallStep`) and its six clauses read F5's runs
  as they are. The one exclusion of `Sim.InstrFloat.E3Ok` that is not syntactic would be
  `ItofpFits` (**D-0033**: `uitofp`/`sitofp` of an operand outside the 32-bit (`float`) or 64-bit
  (`double`) range Vellvm converts); `opF5` admits `[su]itofp` only from at most 32 bits to `float`
  and at most 64 to `double`, and `GlueF5.itofpFits_of_width` shows every such operand fits. So no
  run hypothesis is added for it, and `D-0033.ll` (`i33`/`i65` sources) is not in F5
  (`Whole.F5Mutations.not_inF5_D0033`). `E3Ok`'s other clauses (no fast-math flags, D-0034; no `contract`,
  D-0040; no `frem`) are `opF5`'s.
* **Parameters**: `Equiv.Corr.scalarParamsD5`, F4's `Corr.scalarParamsD` with `float`/`double` added
  (F5's `protoX 5`). Its own instance (a `double` parameter, failing `scalarParamsD`) and mutation
  (an aggregate parameter) are `Corr.ScalarParamsF5Examples`.
* **`argv[0]`**: F3's `GlueF3.ArgcFileOk m file` (H13), as F4.
* **Rule 6.** Instances: the eleven F5 corpus pairs, `ExamplesRunF5F6.agree_F5_*`, with every
  premise proved (`runHyp_F5_*` by `GlueF5.runHypF4_callFree`). Mutations: `F5/mut fadd_fp80`
  (`Examples.P3dF5.not_inF5_F5_mut_fadd_fp80`: an `x86_fp80` `fadd` is not F5), `D-0033.ll` (not
  F5, `F5Mutations.not_inF5_D0033`), and `D-0011.ll` (all premises hold, E3 is needed: see
  above).
* **F5 does not subsume F4.** On the F4 programs inside F5, `equiv_F5` (E3) says less than
  `equiv_F4` (`E1ok`); `equiv_F4` stays the headline for them.
-/

namespace Equiv.Whole

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF5)
open Equiv.Corr (CorrP)

/-- **The statement of `equiv_F5`** (floats; E3 under F4's run hypotheses). See the module
docstring. A `Prop`, proved; nothing assumes it. -/
def equiv_F5_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF5 p → Equiv.Corr.scalarParamsD5 p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → GlueF4.RunHypF4 p → E3 ι p m file

end Equiv.Whole
