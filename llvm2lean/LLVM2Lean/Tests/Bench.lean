import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.Tests.Bench.B1.Aait13
import LLVM2Lean.Tests.Bench.B1.Libass261
import LLVM2Lean.Tests.Bench.B1.Libfixmath20
import LLVM2Lean.Tests.Bench.B1.Libfixmath26
import LLVM2Lean.Tests.Bench.B1.Sgdk295
import LLVM2Lean.Tests.Bench.B1.Sgdk295RoundedInt
import LLVM2Lean.Tests.Bench.B1.Snappy242
import LLVM2Lean.Tests.Bench.B1.Zstd2779
import LLVM2Lean.Tests.Bench.B1.Zstd3362
import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B2.Sum
import LLVM2Lean.Tests.Bench.B2.SumCaller
import LLVM2Lean.Tests.Bench.B2.WriterCaller
import LLVM2Lean.Tests.Bench.B2.Main
import LLVM2Lean.Tests.Bench.B2.AddAll
import LLVM2Lean.Tests.Bench.B2.Find
import LLVM2Lean.Tests.Bench.B2.StrLen
import LLVM2Lean.Tests.Bench.B2.Copy
import LLVM2Lean.Tests.Bench.B2.CopyExact
import LLVM2Lean.Tests.Bench.B2.BinSearch
import LLVM2Lean.Tests.Bench.B2.BinSearchO2
import LLVM2Lean.Tests.Bench.B2.BinSearchApplies
import LLVM2Lean.Tests.Bench.B2.ArrMax
import LLVM2Lean.Tests.Bench.B2.ArrMaxDouble
import LLVM2Lean.Tests.Bench.B2.ArrMaxTests
import LLVM2Lean.Tests.Bench.B2.FindTests
import LLVM2Lean.Tests.Bench.B2.ArrMaxDoubleTests
import LLVM2Lean.Tests.Bench.B2.ListLen
import LLVM2Lean.Tests.Bench.B2.ListLenTests
import LLVM2Lean.Tests.Bench.OwnTests.Store
import LLVM2Lean.Tests.Bench.OwnTests.Concrete
import LLVM2Lean.Tests.Bench.OwnTests.AllocaPop
import LLVM2Lean.Tests.Bench.OwnTests.StrLenConcrete
import LLVM2Lean.Tests.Bench.OwnTests.StrLenFast
import LLVM2Lean.Tests.Bench.OwnTests.TwiceBody
import LLVM2Lean.Tests.Bench.OwnTests.StoredInts
import LLVM2Lean.Tests.Bench.OwnTests.Writers
import LLVM2Lean.Tests.Bench.OwnTests.Writers64
import LLVM2Lean.Tests.Bench.OwnTests.Noalias
import LLVM2Lean.Tests.Bench.OwnTests.WriterCaller
import LLVM2Lean.Tests.Bench.OwnTests.Main
import LLVM2Lean.Tests.Bench.OwnTests.Body.Call
import LLVM2Lean.Tests.Bench.OwnTests.Body.Applies

/-!
# User-level proofs of benchmark programs

Proofs about concrete programs with the program logic (`LLVM2Lean.IR.Spec`), as a user of the
semantics would write them; the programs are in `bench/`. Outside the `LLVM2Lean` namespace. The
axiom gate (`scripts/axioms.sh`) covers these too, admitting beside Lean's three standard axioms
only the reviewed `bv_decide` certificates that `scripts/axioms.sh` lists, as `layers.toml` does.

`LLVM2Lean/Tests/Bench/B1/<Case>.lean`: benchmark B1 (`bench/b1/README.md`), one module per case of
nine end-to-end LLVM-to-Lean verification examples, bug fixes from open-source projects.

`LLVM2Lean/Tests/Bench/B2/<Name>.lean`: benchmark B2 (`bench/b2/README.md`), functions with pointer
arguments, memory and loops, compiled by Clang's default `-O1`; total correctness and UB-freedom,
each contract usable from any caller that lets the function's accesses pass (`StG.CallerPasses`;
naming in `LLVM2Lean/Tests/Bench/B2/Common.lean`).
`LLVM2Lean/Tests/Bench/B2/SumCaller.lean`: Clang's `-O1` `twice`, proved with `sum`'s contract at its call.
`LLVM2Lean/Tests/Bench/B2/WriterCaller.lean`: Clang's `-O1` callers of the writers `add_all` and `copy`,
through their modifies clauses (`St.WritesOnlyR`), keeping their facts about memory outside the
written bytes.
`LLVM2Lean/Tests/Bench/B2/CopyExact.lean`: `copy` under the exact `noalias` check (`SemCfg.exact`), native
over owned memory, its parameters' ledgers read through the access policy (`WriterInvNA`); its call
(`copy_rel`) and the exact facade (`copy_safeX`), with `Mem.Wf`.
`LLVM2Lean/Tests/Bench/B2/Main.lean`: a whole `-O1` program, `main` calling `sum` on a constant array,
native over owned memory (the constant's bytes owned, `sum` through `sum_call_bytes`); the call
(`main_rel`, `main_spec`) with `Mem.Wf`, and the program's run from module initialisation
(`main_run`), whose facts about the constant are proved (`init_pre`).
-/
