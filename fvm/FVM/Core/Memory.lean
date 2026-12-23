import FVM.Core.Memory.ErrKind
import FVM.Core.Memory.Model
import FVM.Core.Memory.Sep
import FVM.Core.Memory.SepTactic
import FVM.Core.Memory.Bridge
import FVM.Core.Memory.ProgBare
import FVM.Core.Memory.ProgUnknown
import FVM.Core.Memory.Prog
import FVM.Core.Memory.ProgTotal
import FVM.Core.Memory.ProgTerm
import FVM.Core.Memory.ProgPartial
import FVM.Core.Memory.Pres
import FVM.Core.Memory.Thread
import FVM.Core.Memory.Lowering
import FVM.Core.Memory.Policy
import FVM.Core.Memory.Settled
import FVM.Core.Memory.Measure
import FVM.Core.Memory.VCGen
import FVM.Core.Memory.Concrete
import FVM.Core.Memory.LoopInv
import FVM.Core.Memory.Body
import FVM.Core.Memory.BodyCall
import FVM.Core.Memory.BodyWalk
import FVM.Core.Memory.InPlace
import FVM.Core.Memory.Integration

/-!
# The memory layer

A memory is a deterministic, state-passing handler `run : Op β → μ → Except Err (β × μ)` whose
choices are decoded arguments of the request. The interface adds observers for cells, block
records (what can be owned of a block apart from its cells) and an unowned global part, footprints
that depend on the state, an invariant, a rely on the global part, error kinds, and laws in three
type classes. The separation logic over it is generic: a fixed view of the whole memory with
fractional permissions, frame preservation and each request's local spec from the frame laws
alone, responses independent of the context from read determinism, and a program logic on `SemM`
through a lens from the language state to the memory (docs: memory layer). Everything is in the
namespace `FVM.Memory`; a language gives `MemModel` and `LawfulMemModel` for its own state type.

* `Memory.ErrKind`: the error kinds `ErrKind` (`ub`, `trap`, `exhausted`, `unsupported`; an
  ill-formed program, unless the language's definition makes it undefined, and a failure of the
  model itself are `unsupported`), `ErrKind.allowed`
  (`ErrKind.ne_ub_of_allowed`, `ErrKind.ne_unsupported_of_allowed`), `ErrKind.allowedTerm` (the
  kinds a termination claim allows: `trap`);
* `Memory.Model`: `MemModel` (data), `LawfulMemModel` (frame laws), `ReadDetMemModel` (read
  determinism), `CoherentMemModel` (coherence, `fresh`); `Footprint`, `Footprint.empty`,
  `EffectAgree`, `OutcomeAgree`; the facts on effects `EffectAgree.of_id`,
  `EffectAgree.of_sameView`, `EffectAgree.of_pre`, `not_created`;
* `Memory.Sep`: `Perm`, `Frag`, `Res`, `MProp` with `∗` (unit `emp`: `emp_sep`, `sep_emp`); the view
  `view m`; its parts: `InView c b m` (context and owned part compose to the view), `ViewPart a m`,
  `ViewPart.split`, `ViewPart.of_join`, `sep_conv`; coverage `Covers`; the new owned part
  `Res.after`; `ownPt`, `cellPt`, `recPt`; more separation facts (`sep_mono`, `sep_mono_l`,
  `sep_swap`, `sep_ac`, `sep_exists_l`) and the separating conjunction over a list, `sepAll`;
* `Memory.Bridge`: stated through `InView` and `ViewPart`: frame preservation
  `frame_preservation_w`, `frame_preservation`; guarded locality `LocalG`, `LocalG.of_spec_w`,
  `LocalG.of_spec`; `transport`, `LocalG.of_rep`, `frame_outcome_kept`; the induced action
  `Induced`, `ox_frame`, `induced_det`, `ox_frame_covering`;
* `Memory.ProgBare`: `own` (over `InView`), `wp_mono`; the program logic on the bare state:
  `memOpBare`, `LTripleBare` and its rules, `kindEPost`, `no_ubBare`;
* `Memory.ProgUnknown`: `Lens`, two lenses onto disjoint components `LensDisjoint`, `memOp`,
  `MemPres`, `MemBlind` (a step whose runs that return neither read nor write the memory),
  `MemIndep`; settled reads `readSettled` (`readSettled_steps`); unknown code `ViaRunOk` (one
  inductive, by its leaves: the requests and the other steps it admits) and its instance `ViaRun`
  (every request, other steps blind to the memory), and what unknown code keeps
  (`ViaRunOk.keepsI`, proved once; `ViaRun.keeps_inv`, `ViaRun.rely_inv`);
* `Memory.Settled`: reads of the global part that the rely keeps (`Settled`), `Steps`,
  `settled_run`, `settled_steps`, `settled_const`, `settled_map`, `settled_bind`, `settled_getD`;
* `Memory.Prog`: the local triple `LTriple` and its rules (`frame`, `bind`, `exists`, `decode`,
  `emit`, `iter_inv` (Floyd's partial rule, beside every assertion), `runBM` (a control-flow graph),
  `rec` (a recursive function), `tryCatch`, `memOp`, `memOpF`, `memOpK`, `ofSpec`); error kinds
  `kindQE`,
  `no_ub`, `no_ub_mem`; automated by `lvcgen` (`VCGen`);
* `Memory.ProgTotal`: the total rules of the local triple, for any divergence postcondition: loops
  `LTriple.iter_total` (a measure on the loop state) and `LTriple.iter_total_ghost` (a ghost measure
  in the invariant), control-flow graphs `LTriple.runBM_total`, `LTriple.runBM_total_ghost`,
  `LTriple.runBM_total_entry`, from blocks proved apart `LTriple.runBM_total_of` (a block's
  postcondition `blockPost`, its contract `BlockTriple`), from an entry block that never jumps
  `LTriple.runBM_one`, recursive functions `LTriple.rec_total`, `LTriple.rec_total_ghostMeasure` (from the
  unfolding equation); each with a measure into a well-founded order, `hwf : WellFounded rel` first
  (`LTriple.iter_total_wf`, `LTriple.iter_total_ghost_wf`, `LTriple.runBM_total_wf`,
  `LTriple.runBM_total_ghost_wf`, `LTriple.runBM_total_entry_wf`, `LTriple.rec_total_wf`,
  `LTriple.rec_total_ghostMeasure_wf`, `blockPostWF`, `BlockTripleWF`, `LTriple.runBM_total_of_wf`), the `Nat`
  rules their instances; a graph from its blocks with a ghost index, for a measure that reads the
  state, `blockPostG`, `BlockTripleG`, `LTriple.runBM_total_of_ghost_wf`, `LTriple.runBM_total_of_ghost`;
* `Memory.ProgTerm`: the error assertion by kind for termination, `termQE` (`exhausted` excluded
  too), its request rule `LTriple.memOpTerm` (`memOp_termQE`; a specification under a guard that
  leaves room, `LocalG.narrow`), `no_badTerm`, `no_badTerm_mem`, and termination from a total
  local triple under it, `LTriple.terminatesTerm`;
* `Memory.ProgPartial`: the rules of the local triple at `DivPost.partial`, `LTriple.iter_partial`,
  `LTriple.runBM_partial`, `LTriple.rec_partial`; a graph from blocks proved apart with no measure
  (a block's postcondition `blockPostP`, its contract `BlockTripleP`), `LTriple.runBM_of` (any
  admissible divergence postcondition), `LTriple.runBM_partial_of`, `LTriple.runBM_partial_entry`;
  recursive functions with contracts indexed by a logical call, `LTriple.rec_ghost`,
  `LTriple.rec_partial_ghost`, their motive `LTriple.admissible_family`; a program below another
  in `SemM`'s order meets its partial triples, `LTriple.of_le_partial`;
* `Memory.Pres`: steps that leave the memory alone: `MemPres L x` is the walker's `Fixes L.get x`
  (`memPres_iff_fixes`), its closure rules (`MemPres.bind`, `pure`, `throw`, `tryCatch`, `ite`,
  `set`, `modify`, `emit`, `choose`, …), the write-back of the state read `MemPres.get_set`, and
  `mem_pres` (the walker); the lift of plain triples `LTriple.ofPresR` (at every owned part) and
  `LTriple.ofPresWP` (a transformer-style specification), `MemPres.triple_from` (the memory kept
  from a known start); a step through the `wp` of a smaller program `LTriple.ofWP`,
  `LTriple.ofWP_bind`; facts on the state across a step that keeps it, `triple_of_fixes`,
  `LTriple.keepFact`, and a request that keeps the state `fixes_memOp`;
* `Memory.Thread`: the running thread's state in the language state, behind a lens disjoint from
  the memory's: `getT`, `setT`, the threaded access `memOpT`; `LTriple.getT`, `LTriple.setT`,
  `LTriple.memOpT`; unknown code `memBlind_getT`, `memBlind_setT`, `ViaRun.memOpT`, `ThreadOk`,
  `ViaRunOk.keepsJ`, `ViaRunOk.keepsT`, `ViaRunT` (an instance of `ViaRunOk`), `ViaRunT.keepsJ`;
* `Memory.Lowering`: a memory over the shared part of a split state: `Lens.comp`; `MemSplit` (a
  state made of a shared part and a thread part; `sharedL`, `threadL`, disjoint); a lowered
  request `Low` (`Low.plain` at a fixed thread part, `Low.thr` taking and answering the thread's
  part; `Low.run`); `Lowering` and its memory `Lowering.model`; the laws at an invariant
  (`FrameLawsAt`, `ReadDetAt`, `CoherentAt`) and the transfer `Lowering.lawful`,
  `Lowering.readDet`, `Lowering.coherent` under `Lowering.Fits`;
* `Memory.Policy`: an access policy around the handler, its state behind a lens disjoint from the
  memory's, answering each policy request at that request's own type: `Policy`, `policyStep`
  (`run_policyStep`, `run_policyStep_error`, `wp_policyStep`, `memPres_policyStep`; a policy that
  does not read the global part, `Policy.Blind`, `memBlind_policyStep`, `ViaRun.ofPolicy`); any
  policy through observing requests (a memory request for each policy request), `policyStepAt`,
  `policyStepObs`, `ViaRun.observePolicy`, the global part being one case (`observe_policyStepAt`,
  `ViaRun.ofPolicyObs`); two checks with both verdicts before either write, `Policy.both`
  (`policyStep_both`, `run_policyStepAt_both`); the rules `LTriple.policy`, `LTriple.policy_eq`,
  `LTriple.policyThen`, `LTriple.policed`;
* `Memory.SepTactic`: the separation tactics `sep_frame`, `sep_norm`, `sep_elim`, `sep_entail`,
  and the lemmas they use (`pure_sep`, `sep_pure`, …); `grind`'s budget in `sep_entail`, the
  option `sep_entail.grindHeartbeats`;
* `Memory.VCGen`: `lvcgen`, a symbolic executor for local triples: the rules `vc_hyp`, `vc_or`,
  `vc_spec`, `vc_spec_bind`, `vc_pure_bind`, `vc_ite`, `vc_dite`, `vc_bind_ite`, `vc_bind_dite`,
  raising `vc_throw`, `vc_throw_bind`, the total loops with an assertion beside them
  `vc_iter_total_fr`, `vc_runBM_total_fr` (`invariants [step => (I, m)]`, keyed by loop, or
  positional), and their forms with a measure into a well-founded order `vc_iter_total_wf_fr`,
  `vc_runBM_total_wf_fr` (`step => (I, m, hwf)`, `VCGen.LoopSpec`); specifications `@[lspec]`, and
  triples given as terms (`specs [h]`); definitions unfolded in every entailment `@[lvcgen_unfold]`;
  the facts on the state kept across a step that keeps it, `@[lkeeps]` (`vc_spec_keep`,
  `vc_spec_bind_keep`); plain triples `@[lspec_pres]`, as the `wp` of a smaller program,
  deterministic or guarded steps (`vc_det_wp`, `vc_guard_det`), or lifted (`vc_pres`,
  `vc_pres_bind`, `vc_pres_bind_sp`); the configuration `VCGen.Config`, built once per run
  (`Config.make`), with the goal tags `Config.endTag`, `Config.stepTag`; the options
  `lvcgen.skipClashing` and `lvcgen.elimNew` (each hypothesis taken apart once per walk,
  `elimStep`);
* `Memory.Measure`: `@[lvcgen_measure]`, a measure on a graph's jumps defined by pattern matching,
  rewritten by its equations in every walk (`VCGen.measureNames`, read by `Config.make`), the
  functions it applies to its reads of the arguments unfolded with it (`VCGen.readers`), both
  irreducible elsewhere; a literal index of a literal array, `VCGen.getD_toArray_cons_zero`,
  `VCGen.getD_toArray_cons_succ`;
* `Memory.Concrete`: tests at a concrete state: a triple that applies, `Applies` (`Applies.toWp`),
  a memory built in steps `buildFrom` (`buildFrom_keep`), guards and answers decided by evaluation
  (`decExistsSomeAnd`, `decEqOk`, `decExistsOk`), the splitter of side facts `Sides.close`, and
  `concrete_applies` (closers `concrete_leaf`);
* `Memory.LoopInv`: a cut map from its functional part, the facts on the state and the owned
  resource, `cutOf`, `LTriple.of_cutOf_false`;
* `Memory.Body`: the body view, a body proved over the whole state beside one assertion, the owned
  memory one hypothesis `Body L R As Φ s` (the invariant, `R` beside the atoms `As` of a literal
  list, `sepList`, the facts `Φ`); a local triple as a plain triple at an atom's position,
  `LTriple.bodySpecAt` (`LTriple.bodySpec`, `LTriple.bodySpec0`); the local triple from the body,
  `LTriple.ofBody`, a control-flow graph `LTriple.runBM_body` with the cut map `cutBody`; entry and
  exit `Body.ofPre`, `Body.toPost` (`…1`, `Body.of`, `Body.to`); one request's frame lemma over the
  whole memory, `LocalG.body_ok`, `LocalG.body_err`;
* `Memory.BodyCall`: the body view's other steps: a new atom in front, `LTriple.bodySpecNew`; atoms
  dropped, `LTriple.bodySpecDrop`; the answer free, `LTriple.bodySpecV`, `LTriple.bodySpec0V`; a
  callee's local triple at an atom's position, `LTriple.bodySpecCall`, `LTriple.bodySpecCallAt`
  (each with its `…Lit` form for the walk);
* `Memory.BodyWalk`: the body walk (`BodyWalk.start`, `BodyWalk.Config.make`), a deterministic
  walker over a body's whole state: backward rules over `wp` for the semantic monad and a block
  monad over it (`bw_*`, `bw_block_*`), a function of one block `LTriple.runBM_one_body`,
  `LTriple.bodySpecAtLit`; a block stated from its cut entry opened first (`BodyWalk.openEntry`,
  `bw_pre_*`); specifications from a discrimination tree (those given to the walk, then
  `@[bwalk_spec]`, then `@[lspec_pres]`; one with a closed side condition decided false skipped), a
  closed unfold set `@[bwalk_unfold]`, no solver; what no rule closes is a VC, `vc1`, `vc2`, …;
* `Memory.InPlace`: a request updated in place in compiled code: the memory taken out of the state
  `Lens.take` (not inlined), a request split into a check and a write `Splits` (`Splits.of_ok`),
  the request as its check, then its write on the memory taken out, `memOpInPlace`
  (`run_memOpInPlace`), and the equation `memOp_eq_inPlace` from which a language proves the
  `@[csimp]` lemma of its own access function; a threaded access in place, `memOpTInPlace`, and
  its equation `memOpT_eq_inPlace`.

`ErrKind`, `Model`, `Sep`, `SepTactic`, `Bridge` and `Settled` import no other layer. The program
logic (`ProgBare`, `ProgUnknown`, `Prog`, `ProgTotal`, `ProgTerm`, `ProgPartial`, `Pres`, `Thread`,
`Policy`, `VCGen`) also imports the semantic monad (`FVM.Core.Effects.Monad`), the decoders
(`FVM.Core.Choice.Decoders`), the loop operator (`FVM.Core.Iter`), the Floyd and control-flow-graph
rules (`FVM.Core.Logic.{Floyd,Jumps}`) and the trace base's admissibility
(`FVM.Core.Trace.Partial`), so the layer is higher than the choice layer (`scripts/layers.py`);
`Pres` imports what a computation keeps (`FVM.Core.Effects.Fixes`), `Lowering` imports
`ProgUnknown`, for its lenses, `InPlace` imports `Thread`, for the threaded access, and
`Integration`, the rules used together over any lawful memory, imports `Prog`. The tactics
(`SepTactic`, `Measure`, `VCGen`, `Concrete`, `BodyWalk`) import `Lean`. The instances are not
here. The tests `FVM/Tests/Core/Memory/` are one per module (those of `Pres` with `ProgTotal`'s,
those of `BodyCall` with `Body`'s), most of them on a toy instance
(`FVM/Tests/Core/Memory/Toy.lean`), those of `InPlace` on an array memory of their own;
`Integration`, which only names the core module's theorems; and `VCGenBench`, a benchmark of
`lvcgen`.
-/
