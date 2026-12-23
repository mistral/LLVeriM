import LLVM2Lean.Frontend.Parser.Module

/-!
# The `.ll` parser

`LLVM2Lean.Frontend.parseModule : String → Except String Raw.Module`, one module per grammar area:
`Parser/Basic` (state, tokens, errors), `Parser/Types`, `Parser/Values` (constants, constant
expressions, metadata), `Parser/Attributes`, `Parser/Instructions`, `Parser/Function` (headers,
blocks, implicit numbering) and `Parser/Module` (top-level entities, attribute groups).

Provenance: a new transcription of LLVM's own grammar (`llvm/lib/AsmParser/LLLexer.cpp` and
`LLParser.cpp` at `llvmorg-23.1.3`; citations `LLParser.cpp:n` are to that tag), with no line
scanner. Its only policy checks refuse constructs it does not parse: `uselistorder` directives,
Windows exception handling, target extension types, `ptrauth` constants, `riscv_vls_cc` and
module summaries.
-/
