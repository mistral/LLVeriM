import LLVM2Lean.Tests.Frontend.Lexer
import LLVM2Lean.Tests.Frontend.Parser
import LLVM2Lean.Tests.Frontend.Printer
import LLVM2Lean.Tests.Frontend.Metadata
import LLVM2Lean.Tests.Frontend.Strip
import LLVM2Lean.Tests.Frontend.AliasMd
import LLVM2Lean.Tests.Frontend.LLDef
import LLVM2Lean.Tests.Frontend.Asm
import LLVM2Lean.Tests.Frontend.ToExpr

/-!
# Tests of the `.ll` front end

One file per module of `LLVM2Lean/Frontend/`. `LLVM2Lean/Tests/Frontend/RoundTrip.lean` is the round-trip
driver (a function the `ll-roundtrip` executable runs, not a test module) and
`LLVM2Lean/Tests/Frontend/roundtrip.sh` runs it over a corpus.
-/
