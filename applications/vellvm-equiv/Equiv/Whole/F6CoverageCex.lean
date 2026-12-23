import Equiv.FragmentXMono
import Equiv.Corr.Literal

/-!
# F4/F5 runs that F4's run hypotheses admit but `RunHypF6` excludes (evidence for the coverage
statements of `Whole/F6.lean`)

`uafAlignedP` is `useafterfree.ll` with `align 4` on its store and load
(`data/f6-cov/uaf_aligned.ll`). It is in F4 and F5. On its run every clause of
`GlueF4.RunHypF4` holds: the access is in range, aligned and inside the logged `malloc` block (the
log keeps freed blocks, `logAfterLib`), and the `free` is valid (`FreeOk`). But the `load` reads a
freed block, so `F6.BadDangling` holds at it and `F6.NoDanglingObs` fails. Both sides are UB on it
(Vellvm "use after free" UB, LLVM2Lean `ub` "use after free", the differential runs `e3`,
oracle `24,0,0,0,0,48`), so `equiv_F4` covers it.

`nullLoadP` (`data/f6-cov/null_load.ll`) loads through the constant `null` (`atomX`'s `EXP_Null`,
allowed from F3). It is in F4, F5 and F6. Vellvm's `null` has provenance `nil_prov = some []`, so
`VPtr.aid? = none` and `F6.BadWild` holds at the load, while every `RunHypF3.Bad` clause reads the
address through `ptrOf`, which is `none` there, so `RunHypF4` holds. So a `NoDanglingObs` premise
alone does not repair the coverage statements: `NoWildAccess` fails too. Both sides are UB on it
(Vellvm UB, LLVM2Lean `ub` "null pointer dereference", the differential runs `e3`, oracle
`24,0,0,0,0,48`).

`storeIllTypedP` (`data/f6-cov/store_illtyped.ll`) is not LLVM: it stores the pointer local
`%q = getelementptr i8, ptr %p, i64 -2^63` at type `i64`. `f4?`/`f5?` check constructs, not types
(`FragmentX`: "well-typedness … come from `Corr`"), so it is in F4 and F5. The derived clauses
(`StoreInRange`, `NoUnnamedAddrObs`'s load arm) rest on typing that only `CorrP p m` gives; on this
run the stored leaf would be below 0 (`BadStoreRange`), which is not proved here.

`unnamedIcmpP` (`data/f6-cov/unnamed_icmp.ll`, from F4's `global_const.ll`) is not LLVM either: it
compares `%q = getelementptr inbounds [4 x i16], ptr @k, i64 0, i64 3` at type `i64`, where `@k` is an
`unnamed_addr constant`. It is in F4 and F5. At the `icmp`, `BadUnnamedObs`'s first arm would hold (the
operand is a pointer with `@k`'s aid, `UnnamedAid`) on a run with no access; the run facts are not
proved here. It is why `NoUnnamedAddrObs` is expected to need the typing of `CorrP p m`.

Hence `runHypF6_of_F4_stmt` and `runHypF6_of_F5_stmt` take `CorrP p m`, `NoWildAccess p` and
`NoDanglingObs p` as premises. This file proves the fragment facts; `F6CoverageCexRun` proves the
run facts `not_noWildAccess_nullLoad` (`nullLoad_reach_bad`) and `not_noDanglingObs_uafAligned`
(`uafAligned_reach_bad`). `RunHypF4` on these runs remains a run-level fact.
-/

namespace Equiv.Whole.F6CoverageCex

open Equiv.Fragment

def uafAlignedP : Prog := vellvm_ast% "data/f6-cov/uaf_aligned.ll.v.ast"

theorem inF4_uafAligned : InF4 uafAlignedP := by decide +kernel
theorem inF5_uafAligned : InF5 uafAlignedP := by decide +kernel

def nullLoadP : Prog := vellvm_ast% "data/f6-cov/null_load.ll.v.ast"

theorem inF4_nullLoad : InF4 nullLoadP := by decide +kernel
theorem inF5_nullLoad : InF5 nullLoadP := by decide +kernel
theorem f6_nullLoad : Equiv.FragX.f6? nullLoadP = true := by decide +kernel

def storeIllTypedP : Prog := vellvm_ast% "data/f6-cov/store_illtyped.ll.v.ast"

theorem inF4_storeIllTyped : InF4 storeIllTypedP := by decide +kernel
theorem inF5_storeIllTyped : InF5 storeIllTypedP := by decide +kernel

def unnamedIcmpP : Prog := vellvm_ast% "data/f6-cov/unnamed_icmp.ll.v.ast"

theorem inF4_unnamedIcmp : InF4 unnamedIcmpP := by decide +kernel
theorem inF5_unnamedIcmp : InF5 unnamedIcmpP := by decide +kernel

end Equiv.Whole.F6CoverageCex
