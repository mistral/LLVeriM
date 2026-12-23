import FVM.Core.Choice.Decoders
import FVM.Core.Choice.DecoderSpecs
import FVM.Core.Choice.Refine
import FVM.Core.Choice.Congruence
import FVM.Core.Choice.Partial
import FVM.Core.Choice.RelocWalk

/-!
# The choice layer

Decoders from an oracle's answer into the allowed set of each choice, refinement on the semantic
monad, and its congruence (docs: choice layer).

* `Choice.Decoders`: each choice decoded into its allowed set, generic in the base monad (it
  imports `Effects.Oracle` only); a decoder onto the set protects the model (`decode_complete`); the
  exact specification of a decoded choice (`decode_spec_exact`);
* `Choice.DecoderSpecs`: the specifications over the allowed values, on `SemM`: soundness
  (`decode_spec`), the `@[spec]` lemmas of the decoders' commands, `either_spec`, `chooseDef_spec`;
  completeness as triples (`decode_complete_wp`);
* `Choice.Refine`: `RefinedBy U Rv Rs` (for every environment oracle, start states related by `Rs`
  and target internal oracle, some source internal oracle under which the source's run matches the
  target's or ends with an outcome of the class `U`, read as any behaviour), `refines_trans`;
  `Reloc` (met by the basic commands, closed under `bind` and `iter`; admissible, `reloc_adm`);
  `refines_refl`; `Beh`, `beh_of_refines`, `refines_of_beh`; safety along a refinement
  (`triple_of_refines`); `not_refl_readTick`;
* `Choice.Congruence`: `refines_bind`, `refines_map`, `refines_iter` and `refines_callBig` (loops
  and calls in lockstep, calls through the machine), and `reloc_callBig`;
* `Choice.Partial`: partial decoders, onto an allowed set computed during the run that may be empty
  (`PartialDecoder`: landing, onto, and `none` only on the empty set); it imports nothing;
* `Choice.RelocWalk`: `Reloc` in the walker's kit (`reloc_closed` and the registered rules), kept
  apart so that the modules that import refinement do not load the walker.
-/
