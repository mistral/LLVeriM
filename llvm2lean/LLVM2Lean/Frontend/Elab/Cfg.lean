import FVM.Libraries.FrontendKit.Cfg

/-!
# Control-flow graph: reverse post-order, dominators

(docs: reading a module, "The dominator tree as a certificate"; reading a module, "Elaboration")

The elaborator numbers the reachable blocks of a function in reverse post-order from the entry and
computes immediate dominators with the toolkit's `FVM.FrontendKit.Cfg` (`FrontendKit/Cfg.lean`), on
the graph of raw block indices (`Elab.rawSuccs`). In reverse post-order every block's immediate
dominator precedes it, which is what the checker requires (`idom l < l`, `IR.Syntax.Wf`);
unreachable blocks get no number and are dropped (dominance is undefined for them, docs: reading a
module, "Unreachable blocks"). Nothing here is trusted: the checker verifies the certificate
(`Func.dominates` per edge).

The toolkit's names are re-exported here under the elaborator's namespace.
-/

namespace LLVM2Lean.Frontend.Elab
export FVM.FrontendKit (Cfg postorder intersect dominators)
end LLVM2Lean.Frontend.Elab

namespace LLVM2Lean.Frontend.Elab.Cfg
export FVM.FrontendKit.Cfg (order labelOf idom preds build dominates)
end LLVM2Lean.Frontend.Elab.Cfg
