import LLVM2Lean.Frontend.Elab.Module
import LLVM2Lean.Frontend.Parser

/-!
# The elaborator

(docs: reading a module, "Phis as block parameters"; reading a module, "Dominator-scoped
environments"; reading a module, "Elaboration")

`elaborate : Raw.Module → Except String IR.Module` translates the parser's raw AST, faithful to
the `.ll` text, into the semantic core syntax: names become indices and dominator-scoped de Bruijn
levels, phis become block parameters and jump arguments, named types are resolved, constants are
typed, attributes and value metadata become records, and every construct outside the fragment is
rejected with a message naming it (rejected, never dropped; docs: reading a module, "What the front
end refuses").

The elaborator is untrusted: `IR.Module.wf` is the gate after it (docs: reading a module,
"Elaboration"). One module per step: `Elab/Types` (types), `Elab/Float` (FP literals as bits),
`Elab/Consts` (constants), `Elab/Intrinsics` (intrinsic names), `Elab/Attrs` (attributes, value
metadata), `Elab/Cfg` (reverse post-order, dominators), `Elab/Asm` (the inline assembly read as calls), `Elab/Func` (bodies), `Elab/DefaultLayout`
(LangRef's default data layout against x86-64's), `Elab/Module` (indices, globals, declarations).
-/

namespace LLVM2Lean.Frontend
open FVM

/-- Elaborate a parsed module. -/
def elaborate (m : Raw.Module) : Except String IR.Module := Elab.elabModule m

/-- Elaborate with options (`Elab.Options`: coverage measurement, the proof modes, the GPU mode). -/
def elaborateWith (opts : Elab.Options) (m : Raw.Module) : Except String IR.Module :=
  Elab.elabModule m opts

/-- Parse and elaborate `.ll` text. -/
def elaborateText (src : String) : Except String IR.Module := do
  elaborate (← parseModule src)

end LLVM2Lean.Frontend
