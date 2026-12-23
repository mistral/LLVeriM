import LLVM2Lean.IR.Syntax.Gpu
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Syntax.Builtin
import LLVM2Lean.IR.Syntax.Call
import LLVM2Lean.IR.Syntax.Env
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Syntax.Loop
import LLVM2Lean.IR.Syntax.AliasMd
import LLVM2Lean.IR.Syntax.Sound
import LLVM2Lean.IR.Syntax.Slice
import LLVM2Lean.IR.Syntax.LocKept

/-!
# The syntax of the supported LLVM fragment

The root of the IR syntax modules: the embedding of LLVM IR the front end produces, and the checker
in front of the semantics.

* `Syntax.Ast`: the core syntax (types, constants, instructions, terminators, functions, modules).
* `Syntax.Gpu`: the GPU constructs of the `nvptx64` instance.
* `Syntax.Builtin`: which declarations are built-in library functions (`Decl.builtin?`).
* `Syntax.Call`: calls at a type other than the callee's (the K&R shapes).
* `Syntax.Env`: dominator-scoped environments.
* `Syntax.Wf`: the well-formedness checker (`Module.wf`).
* `Syntax.Loop`: the loops that owe progress (`llvm.loop.mustprogress`).
* `Syntax.AliasMd`: the alias metadata of a module, its static table.
* `Syntax.Sound`: the static soundness of the checker.
* `Syntax.Slice`: the static slice of an `inttoptr`.
* `Syntax.LocKept`: the globals GlobalOpt keeps, exempt from the localization refusal.
-/
