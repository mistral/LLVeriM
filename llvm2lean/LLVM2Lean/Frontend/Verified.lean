import LLVM2Lean.Frontend.Parser
import LLVM2Lean.Frontend.Printer
import LLVM2Lean.Frontend.Strip
import LLVM2Lean.Frontend.Sha256

/-!
# The verified module: its text, its digest, its build (the strip contract, `Frontend.Strip`)

A proof about a module `M` holds for a binary built from `strip M` (`Frontend/Strip.lean`).
`verifiedText` is the text `llvm2lean-run --emit-verified` writes for `M`, `print (strip M)`, and
`verifiedDigest` its SHA-256. A proof file that elaborates `M` from text (`ll_def`) can name the
built file with `#guard (verifiedDigest src).toOption == some "<the digest the build recorded>"`:
evaluated when the file is elaborated, it checks that the text the build compiled is the stripped
text of the module the theorem is about. Nothing checks it otherwise: the step from that text to
the binary is the build's (`buildRecipe`), and LLVM's code generation is trusted (docs: limits, "The
trusted base").
-/

namespace LLVM2Lean.Frontend

/-- The verified module of a parsed module: `print (strip M)`. -/
def verifiedTextOf (m : Raw.Module) : String := print (strip m)

/-- The verified module of `.ll` text (`llvm2lean-run --emit-verified` without its checks). -/
def verifiedText (src : String) : Except String String := verifiedTextOf <$> parseModule src

/-- The SHA-256 of the verified module of `.ll` text, as `--emit-verified` reports it. -/
def verifiedDigest (src : String) : Except String String :=
  (sha256Hex ·.toUTF8) <$> verifiedText src

/-- **How to build the verified module `out`** so that the binary is the program the proof is
about. `llc` compiles the module for its own triple and layout (code generation only). `clang`
on a `.ll` file replaces the module's triple and layout with the host's, with only a warning
(`-Woverride-module`), so it needs `--target`; and it re-optimises the module, so it needs the two
`-mllvm` options under which the inliner and loop versioning add no scoped alias metadata (the
alias metadata `strip` removed cannot come back otherwise: Clang's code generation alone writes
TBAA). Both checked with LLVM 23.1.3 (an ELF x86-64 object, also on an arm64 host). -/
def buildRecipe (out : String) : List String :=
  [s!"llc -O2 -filetype=obj {out} -o {out}.o",
   s!"clang --target=x86_64-unknown-linux-gnu -O2 -mllvm -enable-noalias-to-md-conversion=false \
     -mllvm -loop-version-annotate-no-alias=false -c {out} -o {out}.o"]

end LLVM2Lean.Frontend
