import LLVM2Lean.IR.Sjlj.Prim
import LLVM2Lean.IR.Sjlj.Sem
import LLVM2Lean.IR.Sjlj.Progress
import LLVM2Lean.IR.Sjlj.Capture
import LLVM2Lean.IR.Sjlj.Hooks
import LLVM2Lean.IR.Sjlj.Exec
import LLVM2Lean.IR.Sjlj.Refine

/-!
# Non-local jumps

The C library's `setjmp` and `longjmp` families, and TinyGo's pair, as LLVM's frame semantics under
the generic jump wrapper (`FrameWrap.withJump`, through its records layer):

- `LLVM2Lean.IR.Sjlj.Prim`: the primitives by name, where they take effect (`siteOK`), the module
  the wrapper runs (`Module.forJumps`) and the operation a call requests (`classify`);
- `LLVM2Lean.IR.Sjlj.Sem`: `semJ`, transparency for a module that declares no primitive
  (`callJ_eq`), and the refinement of two jumping modules under a hypothesis on their bodies
  (`callJ_refines`, whose `HooksRefinedBy` no theorem discharges yet);
- `LLVM2Lean.IR.Sjlj.Progress`: the safety claims over the jump machine for any bodies
  (`SafeCallAtJ`, `SafeCallJ`, `SafeCallWithinJ`) and LLVM's, at `bodies m` (`SafeCallAtJL`,
  `SafeCallJL`, `SafeCallWithinJL`), each equal to the claim without jumps in a module that declares
  no primitive (`safeCallJ_iff`, `safeCallJL_iff` and the like);
- `LLVM2Lean.IR.Sjlj.Capture`: the static analyses the landing reads (the local objects, LLVM's
  capture scan, the calls that may write an object, the scope rule's levels);
- `LLVM2Lean.IR.Sjlj.Hooks`: the bodies of the record hooks (what `setjmp` writes, what a jump
  reads, the watch, the landing, the passing) and `semJL`, the semantics with them;
- `LLVM2Lean.IR.Sjlj.Refine`: the bodies and the hooks relocatable, every call of `semJL`
  relocatable at `Mem` with no hypothesis (`Module.reloc_callJ`), and the call-graph predicate
  (`CallClosed`) that gives `JumpFreeOn` on the calls into a set of functions closed under direct
  calls (`jumpFreeOn_of_callClosed`, `semJL_refines_callsIn`);
- `LLVM2Lean.IR.Sjlj.Exec`: the executable driver of `semJL` (`ExecJ.run`, `runPJ`) and its
  adequacy, with the alias tap's over the jump machine (`AATap.loopPJ_done`).
-/
