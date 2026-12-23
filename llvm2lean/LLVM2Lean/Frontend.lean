import LLVM2Lean.Frontend.Raw
import LLVM2Lean.Frontend.Lexer
import LLVM2Lean.Frontend.Parser
import LLVM2Lean.Frontend.Printer
import LLVM2Lean.Frontend.Metadata
import LLVM2Lean.Frontend.Strip
import LLVM2Lean.Frontend.Sha256
import LLVM2Lean.Frontend.Verified

/-!
# The front end (docs: reading a module, "From text to a module")

`.ll` text → `Raw.Module` (`parseModule`) → `.ll` text (`print`), and `Raw.Module` → `IR.Module`
(`elaborate`, `LLVM2Lean.Frontend.Elab`: dominator tree, names → de Bruijn levels, phis → block
parameters; docs: reading a module, "Elaboration"; reading a module, "Phis as block parameters").
Every module `elaborate` accepts is meant to pass `Module.wf`; the elaborator is untrusted, the
checker is the gate. `strip` removes the alias metadata the elaborator drops (the strip contract,
`Frontend.Strip`); `verifiedText`, `verifiedDigest` and `buildRecipe` are the stripped module's
text, its SHA-256 and how to build it (`Frontend.Verified`). `ll_def`/`ll_def_file`/
`ll_module%`/`ll_module_file%` (`Frontend.LLDef`, imported on its own, as `Frontend.Elab` is)
elaborate `.ll` text or files at elaboration time into module literals via `Lean.ToExpr`
(`Frontend.ToExpr`) for proofs.
-/
