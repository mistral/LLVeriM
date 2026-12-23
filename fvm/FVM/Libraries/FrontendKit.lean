import FVM.Libraries.FrontendKit.Sha256
import FVM.Libraries.FrontendKit.Cfg
import FVM.Libraries.FrontendKit.Check
import FVM.Libraries.FrontendKit.Literal
import FVM.Libraries.FrontendKit.Loops
import FVM.Libraries.FrontendKit.Table

/-!
# A front end's toolkit

A library beside the core, for the front ends of its language instances: the pieces that any front
end placing a verified checker in front of a semantics needs, whatever its language. The core does
not import it.

* `Sha256`: the SHA-256 digest of a program text (FIPS 180-4), so that a proof file can name the
  text a build compiled. Imports nothing.
* `Cfg`: reverse post-order numbering and immediate dominators on an abstract control-flow graph,
  untrusted: the instance's checker verifies the certificate. Its equations of `Cfg.build` and
  `postorder` are provisional. Imports nothing.
* `Check`: the checking monad a well-formedness checker is written in, with the `simp` lemmas its
  soundness proof reads it by; `Check.allOk_flatten` is provisional. Imports nothing.
* `Literal`: a checked program as a closed term of a proof file, each of its parts a reducible
  literal with a lookup lemma by `rfl`. The only module that imports `Lean`: it is meta code.
* `Loops`: natural loops and reducibility on an abstract control-flow graph, given a dominance
  test (`Cfg.dominates` computes one), for analyses that count a loop's iterations, such as the
  keys of barrier calls. Imports nothing.
* `Table`: strings coded as numbers, lookups in coded tables and Boolean checks on lists, so
  that a proof file's facts about a literal table run fast in the kernel by `decide +kernel`,
  through a checker proved sound once. Provisional. Imports nothing.
-/
