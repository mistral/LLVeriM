import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool
import FVM.Libraries.Concurrency.PoolLogic
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.IEEEFloat
import FVM.Libraries.FrontendKit
import FVM.Libraries.Memory.WeakModels
import FVM.Libraries.Memory.Races
import FVM.Libraries.Memory.Binding
import FVM.Libraries.Memory.Product
import FVM.Libraries.SyncObjects
import FVM.Libraries.GpuKit
import FVM.Libraries.OS

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open FVM.Memory.WeakModels

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Credits" =>
%%%
tag := "credits"
%%%

FVM takes most of its ideas from earlier work: on programs with loops and recursion, program
logics and abstract machines, oracles, refinement, separation logic, concurrent programs and their
schedules, and Lean itself. This chapter credits that work, one entry per idea, in a section for
each part of the core, then of the libraries, that takes ideas from other work. An entry's title
links to the section of this manual that explains the idea; *Source* says where the idea comes
from, and *Changed* what FVM does differently, in the words of this manual.
{ref "credits-original-to-fvm"}[Original to FVM] lists the ideas for which no earlier source was
found.

A work is cited by author and year, and the {ref "credits-references"}[References] give each in
full, and software with the revision that was read. A module of FVM credits the same sources in a
paragraph headed *Credits* of its documentation, which cites the section of this chapter that holds
the entry.

# Lean
%%%
tag := "credits-lean"
number := false
htmlSplit := .never
%%%

{ref "background-a-loop-as-a-least-fixpoint"}[*Least fixpoints of monotone functions*] (see also
{ref "base-layer-recursion-through-a-loop"}[Recursion through a loop]). *Source:* Lean's
`partial_fixpoint`, by Joachim Breitner, in Lean since version 4.17, which generates the unfolding
equation and the fixpoint induction principle of each definition. It follows Isabelle's
`partial_function` (Krauss, 2010).

*Changed:* nothing in the mechanism, which defines every loop and every call of FVM. FVM adds what
generic code needs to use it: the type class {name}`FVM.BindAdm`; the instance
{name}`FVM.instMonoBindExceptTCCPO`, which restates core's {name Lean.Order.MonoBind}`MonoBind` for
{name}`ExceptT` in the form that instance search finds; and monotonicity lemmas registered for
`partial_fixpoint`, so that a recursive call may sit inside a loop ({name}`FVM.monotone_iter`),
inside the big-step frame step ({name}`FVM.monotone_bigStep`), under {name}`tryCatch`
({name}`FVM.monotone_tryCatch_ExceptT`) or under {name}`withReader`
({name}`FVM.monotone_withReader`). The functions whose least fixpoints FVM takes need only be
monotone, not continuous.

{ref "background-the-program-logic-in-general"}[*Triples, weakest preconditions and `vcgen`*].
*Source:* `Std.WP`, by Vladimir Gladshtein and Sebastian Graf, and `vcgen`, by Sebastian Graf, both
part of Lean. Triples go back to Hoare (1969), weakest preconditions to Dijkstra (1975).

*Changed:* nothing. FVM uses both as they are, with their instances for {name}`Option`,
{name}`ExceptT`, {name}`StateT` and {name}`ReaderT`, and adds what they lack for loops that are
least fixpoints: admissible partial-correctness triples, and rules for {name}`FVM.iter`
({ref "credits-the-program-logic-layer"}[The program-logic layer]). It also adds an instance for
the trace base, {name}`FVM.T.instWPMonad`
({ref "bases-weakest-preconditions-on-the-trace-base"}[Weakest preconditions on the trace
base]).

{ref "logic-layer-well-founded-measures"}[*Well-founded orders*]. *Source:* Lean's
{name}`WellFounded`, with induction along a well-founded relation, and the lexicographic order on
pairs, {name}`Prod.Lex`, with its well-foundedness, {name}`Prod.lex`.

*Changed:* nothing. {name}`FVM.Measure.lexNat` is {name}`Prod.Lex` of the order of {name}`Nat` with
itself, its relation written with `<` so that the decreases of a proof are plain inequalities.

{ref "building-a-language-running-fast"}[*Updates in place, and a value taken out before its
update*]. *Source:* compiled Lean code updates a value in place when it holds the only reference
to it (Ullrich and de Moura, 2019); a `@[csimp]` lemma, an equation between two constants, has
Lean's compiler run the second wherever a later definition calls the first; and the
implementation of Lean's {name}`Array.modifyM`, {name}`Array.modifyMUnsafe`, installed by
`@[implemented_by]`, replaces an element by a placeholder before it updates the element, so that
the element stays unshared.

*Changed:* the placeholder is a value of the memory's type, the model's initial memory, and the
form in place of a request is proved equal to the request ({name}`FVM.Memory.memOp_eq_inPlace`)
rather than installed unproved, and the request checks first, with the memory still in the state,
so that a request that fails leaves the state as it was. A language installs it with a `@[csimp]`
lemma of its own.

# The base and iteration layers
%%%
tag := "credits-the-base-and-iteration-layers"
number := false
htmlSplit := .never
%%%

{ref "background-why-divergence-is-the-bottom"}[*A program's meaning in a monad, with divergence as
a run with no value*]. *Source:* computations as monads, Moggi (1991); monads built from
transformers, Liang, Hudak and Jones (1995).

*Changed:* the monad carries an order, Lean's {name Lean.Order.CCPO}`CCPO`, in which loops and
calls are least fixpoints. What FVM asks of it is stated as type classes, each lifted through
{name}`ExceptT`, {name}`StateT` and {name}`ReaderT` one transformer at a time, so every monad
built from these transformers over a suitable base meets them
({ref "background-what-each-layer-needs"}[What each layer needs]); the result views that the
machine layer asks of a base are lifted through {name}`StateT` only.

{ref "base-layer-a-loop-is-a-step-function"}[*One loop operator*]. *Source:* the `iter` combinator
of Interaction Trees (Xia et al., 2020), with which Vellvm gives the control-flow graphs of LLVM
their meaning (Zakowski et al., 2021). The operator is Elgot's iteration (Elgot, 1975).

*Changed:* in Interaction Trees a loop is a tree, possibly infinite, with one silent step per
iteration, and its laws hold up to `eutt`, an equivalence that ignores silent steps.
{name}`FVM.iter` is a least fixpoint in the monad's order, so a loop that never ends is a
divergence, the bottom over {name}`Option`, and its laws hold with `=`.

{ref "iteration-layer-fvmiterationlaws"}[*The laws of `iter`*] (see also
{ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code], which names the
five together). *Source:* the laws `IterUnfold`, `IterNatural`, `IterDinatural` and `IterCodiagonal`
of Interaction Trees (Xia et al., 2020). Uniformity, which Interaction Trees leave open, is a law of
complete Elgot monads (Goncharov, Schröder, Rauch and Piróg, 2017; Simpson and Plotkin, 2000). The
laws go back to iteration theories (Bloom and Ésik, 1993), and the name of the rolling rule, this
manual's name for dinaturality, to the fixed-point calculus (Mathematics of Program Construction
Group, 1995).

*Changed:* each law holds with `=`, in every lawful monad with the base layer's type classes, and
is proved from the unfolding equation, fixpoint induction and the prefixed-point rule. Interaction
Trees prove theirs up to `eutt`.

{ref "background-proof-principles"}[*Fixpoint induction and the prefixed-point rule*]. *Source:*
fixpoint induction, de Bakker and Scott (1969); the prefixed-point rule, Park (1969).

*Changed:* Lean generates fixpoint induction for each definition by `partial_fixpoint`, and FVM
proves the prefixed-point rule for {name}`FVM.iter` from it. An equation between two loops is not
an admissible property, so FVM proves every such equation as `⊑` both ways, with the two
principles.

{ref "iteration-layer-solving-one-loop-at-a-time"}[*Solving a system of equations one unknown at a
time*]. *Source:* Bekić (1969).

*Changed:* FVM states it for Lean's {name}`Lean.Order.fix` over a product of two chain-complete
orders ({name}`FVM.bekic`), and proves it from the unfolding equation, fixpoint induction and
monotonicity, with no continuity.

{ref "iteration-layer-when-two-loops-are-equal"}[*Lockstep simulation and sequencing*] (see also
{ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code]). *Source:* lockstep
simulation, the lemma `eutt_iter_gen` of Interaction Trees (Xia et al., 2020); sequencing, the lemma
`denote_ocfg_app` of Vellvm (Zakowski et al., 2021), for the control-flow graphs of LLVM.

*Changed:* both are equations with `=`, in every lawful monad with the base layer's type classes,
where the sources relate the two sides up to `eutt`. In lockstep simulation, the two steps are
related by one computation that runs both. Sequencing holds of every loop whose state is a sum of
two parts, the second of which never jumps back into the first, not only of a control-flow graph.

{ref "iteration-layer-running-a-loop-with-fuel"}[*Running a loop with fuel*]. *Source:* the
approximants of a least fixpoint, Kleene (1952).

*Changed:* FVM defines the loop by `partial_fixpoint`, not as the supremum of its approximants,
and uses the approximants to run the loop and to observe it. The bottom out of fuel is computable
({name}`FVM.Stuck`), so an unrolling reduces by `rfl` and `decide`, which {name}`FVM.iter` does
not.

# The program-logic layer
%%%
tag := "credits-the-program-logic-layer"
number := false
htmlSplit := .never
%%%

{ref "logic-layer-floyd-rules-for-iter"}[*Cut points and measures*]. *Source:* Floyd's inductive
assertions, with a cut point on every cycle, and his well-founded functions for termination (Floyd,
1967).

*Changed:* FVM's Floyd rules ({name}`FVM.iter_partial`, {name}`FVM.iter_total`,
{name}`FVM.runBM_partial`, {name}`FVM.runBM_total`) are theorems about {name}`FVM.iter` and the loop
over a graph's blocks built on it, in every monad with a {name Std.WP.WPMonad}`WPMonad` instance
(the partial rules also need {name}`FVM.PartialWP`), and their premise is the triple of one step,
which `vcgen` proves with one verification condition per edge. The measure is a {name}`Nat` function
of the loop state, or, in the rules' well-founded forms ({name}`FVM.iter_total_wf`,
{name}`FVM.runBM_total_wf`, {name}`FVM.rec_total_wf`), a function into any type with a well-founded
relation that the proof supplies, as Floyd's well-founded sets allow
({ref "logic-layer-well-founded-measures"}[Well-founded measures]). In a control-flow graph every
block entry is a cut point, so every cycle meets one.

{ref "logic-layer-the-rules-in-vcgen"}[*The loop rule of `Std.WP`*]. *Source:*
{name Std.WP.Spec.repeatM}`Spec.repeatM`, the rule of Lean's `Std.WP` for {name}`repeatM` loops: an
invariant and a measure, which `vcgen invariants` fills, and a proof by induction on the measure
with the loop's unfolding equation.

*Changed:* the rule is restated for {name}`FVM.iter` ({name}`FVM.Spec.iter_total`,
{name}`FVM.Spec.iter_total_wf`), and its measure is a function of the loop state, into {name}`Nat`
or into a type with a well-founded relation, where the measure of
{name Std.WP.Spec.repeatM}`Spec.repeatM` may depend on the monad's state. A measure that reads a
state the loop changes is the index of the invariant of the rule's ghost form,
{name}`FVM.iter_total_ghost`, or {name}`FVM.iter_total_ghost_wf` in a well-founded order.

{ref "logic-layer-admissible-triples"}[*Partial correctness without a measure*]. *Source:* Velvet's
type class `WPPartial`, with its instances, its lemmas `admissible_triple` and
`admissible_pi_triple`, and its loop rule `forInLoop_partial` (Velvet). They descend from the
partial monad algebras of Loom (Gladshtein, Pîrlea, Zhao, Kurin and Sergey, 2026).

*Changed:* FVM states admissibility directly, under a side condition `divOK` that relates the
precondition to the exception postcondition ({name}`FVM.PartialWP`), where Velvet asks, for every
postcondition, for a condition on the weakest precondition at the supremum of every chain and at
the bottom. The direct form is what gives the trace base its instance, {name}`FVM.T.instPartialWP`,
whose divergence postcondition reads the whole trace of a run that never ends
({ref "bases-admissibility-decides-the-proof-method"}[Admissibility decides the proof method]).

{ref "background-partial-and-total-correctness"}[*Partial or total correctness, a choice of
divergence postcondition*]. *Source:* Loom (Gladshtein et al., 2026, section 5): partial and total
correctness as a choice of what holds on divergence, and a total rule valid in any monad.

*Changed:* the choice is the divergence part of a `Std.WP` exception postcondition: {name}`True` for
partial correctness, {name}`False` for total correctness.

{ref "logic-layer-jumps-as-exceptions"}[*Jumps as exceptions*]. *Source:* the proof rules for jumps
of Floyd (1967) and of Clint and Hoare (1972). In Lean, the verification-condition generator for x64
code of Kraken (pull request 166, by Sebastian Graf) treats jumps as exceptions whose postcondition
is the target's assertion.

*Changed:* the exception also carries the arguments of the target, of a type the language chooses
({name}`FVM.jump`). A control-flow graph runs as one loop over its blocks ({name}`FVM.runBM`): the
one loop is Vellvm's, and driving it by jumps thrown as exceptions, so that the Floyd rules for
control-flow graphs are the rules for {name}`FVM.iter`, is FVM's own
({ref "credits-original-to-fvm"}[Original to FVM]).

{ref "logic-layer-contracts-of-recursive-functions"}[*Contracts of recursive functions*]. *Source:*
contracts as `@[spec]` theorems proved from the definition, and recursion with the contract as the
induction hypothesis, follow Velvet's workflow (Velvet). The rule for recursive procedures is
Hoare's (1971).

*Changed:* {name}`FVM.rec_partial` takes the fixpoint induction principle that `partial_fixpoint`
generates, so it applies to every recursive definition, and to a group of mutually recursive
functions once they are written as one function over their calls.

# The machine layer
%%%
tag := "credits-the-machine-layer"
number := false
htmlSplit := .never
%%%

{ref "machine-layer-the-big-step-as-a-least-fixpoint"}[*One fixpoint for all calls*]. *Source:* the
`mrec` operator of Interaction Trees (Xia et al., 2020), with which Vellvm ties the calls of an LLVM
program together (Zakowski et al., 2021).

*Changed:* {name}`FVM.callBig` is a least fixpoint over calls, which the library builds from the
frame semantics' call-free primitives. A language writes no recursion of its own and proves no
monotonicity lemma: {name}`FVM.monotone_bigStep` is proved once.

{ref "machine-layer-the-machine"}[*Call, run and return configurations*]. *Source:* the states
`Callstate`, `State` and `Returnstate` of CompCert's semantics of Clight, its subset of C (Leroy,
2009; CompCert).

*Changed:* the configurations ({name}`FVM.MState`) are generic: they serve every frame semantics,
where Clight's serve one language.

{ref "machine-layer-why-the-machine-equals-the-big-step"}[*The machine runs a call by the big
step*]. *Source:* CompCert's `eval_funcall_steps`, which derives the machine steps of a Clight call
from its big-step evaluation (CompCert).

*Changed:* an equation instead of an implication. CompCert proves one direction, and treats
divergence in a separate theorem. {name}`FVM.runM_call` covers results, exceptions and divergence
at once, for every frame semantics, as a consequence of {name}`FVM.runM_eq_denM`.

{ref "machine-layer-why-the-machine-equals-the-big-step"}[*The stack as the continuation of the big
step*]. *Source:* defunctionalisation (Reynolds, 1972), and the functional correspondence between
evaluators and abstract machines (Ager, Biernacki, Danvy and Midtgaard, 2003), which derives a
machine from an evaluator by a transformation to continuation-passing style followed by
defunctionalisation.

*Changed:* FVM transforms no program. It derives both the big step and the machine from one frame
semantics, and proves them equal by fixpoint induction ({name}`FVM.runM_eq_denM`).

{ref "machine-layer-a-budget-as-a-parameter"}[*A resource budget*] (see also
{ref "effects-layer-one-computation-under-two-budgets"}[One computation under two budgets]).
*Source:* the stack bounds of Quantitative CompCert (Carbonneaux, Hoffmann, Ramananandro and Shao,
2014), whose semantics measures the stack a program uses, with a cost for each frame.

*Changed:* the budget is a parameter of the frame semantics, and going beyond it is an outcome of
its own, an overflow. The bounded and the unbounded versions of a computation are related
({name}`FVM.SemM.BudgetRel`) rule by rule on the language's definitions, with a lemma at each place
that charges the resource and none elsewhere, and the high-water mark is asked never to go down
only after a charge, within one machine step. The resource, and what each frame costs, are the
language's choice.

{ref "machine-layer-the-monad-semb-and-its-base"}[*The order of the transformers*]. *Source:* the
observation that reordering transformers can change the meaning of a program, Liang, Hudak and Jones
(1995), whose example is continuations against a reader (their environment transformer `EnvT`).

*Changed:* FVM puts exceptions outside the state, in {name}`FVM.SemB` and in the semantic monad of
the effects layer, so that an outcome keeps the state at the throw, which the outcome
postcondition reads.

{ref "machine-layer-bounded-checks"}[*Bounded checks and the unwinding assertion*]. *Source:*
bounded unrolling and the unwinding assertion of CBMC (Clarke, Kroening and Lerda, 2004), which
checks that a loop never needs more than its bound.

*Changed:* FVM states in Lean what a bounded check means, for a loop that is a least fixpoint, on
every base with a result view, and proves it ({name}`FVM.SemB.bounded_bug_real`,
{name}`FVM.SemB.bounded_sound`). `vcgen` proves the unwinding assertion like any other triple
({name}`FVM.SemB.stuck_spec_total`).

{ref "machine-layer-time-travel"}[*Time travel*]. *Source:* the section "Time Travel" of LLVM's
guide to undefined behaviour (LLVM).

*Changed:* the guide explains time travel for undefined behaviour. FVM states it for any class of
outcomes, picked by a predicate: an outcome of the class may be read as any behaviour, even one
without the events that came before it, or as an exception that ends the run and keeps them, and
programs are proved with the second reading. The theorem that the two readings agree on every
specification that excludes some behaviour is FVM's own ({ref "credits-original-to-fvm"}[Original to
FVM]).

# The trace layer
%%%
tag := "credits-the-trace-layer"
number := false
htmlSplit := .never
%%%

{ref "bases-why-a-divergence-keeps-its-partial-trace"}[*A base that keeps the events of a run that
never ends*]. *Source:* Vellvm's interpretation of interaction trees, which handles memory, locals
and the stack, and re-emits external calls unchanged, so that they stay in the meaning of a program
(Zakowski et al., 2021; Vellvm). For the order: the complete partial order of terminated lazy lists,
where a finite list that ends with the bottom is below its extensions and an infinite list is
maximal, used for least fixpoints of recursive functions on lazy lists (Lochbihler and Hölzl, 2014;
Coinductive).

*Changed:* the events are in the value of a monad, the trace base {name}`FVM.T`. Its partial stream
may have gaps and is ordered index by index, and the base has every type class of the layers
({ref "credits-original-to-fvm"}[Original to FVM]). A least fixpoint keeps an infinite trace, with
no coinductive type and no equivalence up to silent steps.

{ref "trace-layer-classifying-runs"}[*Three kinds of run*]. *Source:* the behaviours of a program in
CompCert, which terminates, diverges, reacts or goes wrong, and its predicates on step sequences
`star`, `forever`, `forever_silent` and `forever_reactive` (CompCert); termination, divergence and
going wrong, each with a trace, in Leroy (2009).

*Changed:* a run without gaps halts, diverges silently or diverges eventfully, and FVM reads its
kind off one value, the least fixpoint in the trace base ({name}`FVM.T.classify`), and relates it
to the step sequence. A run that ends with an outcome halts; it is not a fourth kind. The names
differ: FVM's {name}`FVM.TStep.Diverges` is CompCert's `forever`, and CompCert's behaviour
`Diverges` is FVM's silent divergence.

{ref "trace-layer-adequacy-of-the-machine"}[*Adequacy of the machine*]. *Source:* the adequacy of a
denotational semantics with respect to an operational one, Plotkin (1977); a divergence that is
exactly an infinite sequence of steps, Leroy and Grall (2009).

*Changed:* the machine and the run of its event step are both least fixpoints built from one frame
semantics, and adequacy is an equation between them ({name}`FVM.SemT.runM_run_eq`), proved once for
every frame semantics whose primitives never diverge.

{ref "bases-four-divergence-postconditions"}[*Divergence postconditions on the whole trace*].
*Source:* safety and liveness, Alpern and Schneider (1985). Partial and total correctness as a
choice of what holds on divergence come from Loom ({ref "credits-the-program-logic-layer"}[The
program-logic layer]).

*Changed:* the properties of the whole trace of a run that never ends, a liveness property such as
eventful divergence or a safety property such as a predicate on every event, are divergence
postconditions of `Std.WP` ({name}`FVM.DivPost`), so `vcgen` carries them through a program like any
other component of an exception postcondition, and whether one is admissible decides how a loop is
proved ({name}`FVM.T.not_adm_wp_eventful`, {name}`FVM.T.adm_wp_always`).

{ref "trace-layer-activations-that-owe-progress"}[*Progress and return requirements of
activations*]. *Source:* the function attributes `mustprogress` and `willreturn` of LLVM's language
reference; for the excuse, LLVM pull request 90510, which clarifies that a loop that never ends in a
function without `mustprogress` is well defined, even when a function with it calls it (LLVM); and
the forward-progress rule of C++, which `mustprogress` models (C++, `[intro.progress]`).

*Changed:* the requirements are predicates of the language on activations, `owes`, `exempt` and
`owesReturn`, read on any event step with a depth. The wording of the language reference leaves
open whether only the direct callee, exempt and never returning, excuses its caller, so FVM has
both readings ({name}`FVM.Excuse`). The rule that proves the absence of silent divergence one
activation at a time is FVM's own ({ref "credits-original-to-fvm"}[Original to FVM]). Steps that
emit nothing may count as progress too, as C++'s rule counts, besides I/O, volatile accesses and
atomic and synchronisation operations other than atomic modify-writes: a language picks them by a
predicate on states ({name}`FVM.TStep.QuietAbove`). A requirement may bind one region of an
activation, as C's rule for iteration statements and LLVM's loop metadata `llvm.loop.mustprogress`
bind one loop (C11; LLVM): a language gives the region by a predicate
({name}`FVM.TStep.QuietIn`).

{ref "trace-layer-finding-a-silent-cycle"}[*Finding a silent cycle*]. *Source:* the cycle-finding
algorithm of Brent (1980), whose reference state jumps ahead at every power of two.

*Changed:* a second run of the cycle found checks it, and the check alone makes a hit a proof of a
silent divergence of an activation ({name}`FVM.TStep.detect_sound`), so the search needs no
proof.

{ref "trace-layer-terminating-step-sequences"}[*Terminating step sequences*]. *Source:* Floyd's
well-founded functions for termination (Floyd, 1967); a lasso, a finite stem followed by a cycle, as
the witness that a program has a run that never ends (Gupta, Henzinger, Majumdar, Rybalchenko and
Xu, 2008).

*Changed:* the measure rule is stated on an event step, whose state is the whole configuration, and
a step that leaves must not leave with a result that the language counts as bad
({name}`FVM.TStep.terminates_of_measure_wf`). Gupta et al. enumerate lasso-shaped paths of a
program and prove that one can repeat forever; FVM's lasso is one run that comes back to a state,
found among the states of a run with fuel and checked by running it again, so that a hit proves
that the run diverges ({name}`FVM.TStep.check_lasso`).

{ref "trace-layer-safe-step-sequences"}[*Safe step sequences*]. *Source:* Floyd's inductive
assertions (Floyd, 1967): a property that holds at the start and that every step keeps holds at
every point that the run reaches.

*Changed:* the rule is stated on an event step, whose state is the whole configuration, and its
property may read the step from a state, so it also judges the ends of the run
({name}`FVM.TStep.always_end_iff`).

# The effects layer
%%%
tag := "credits-the-effects-layer"
number := false
htmlSplit := .never
%%%

{ref "effects-layer-internal-choices-and-environment-answers"}[*Choices read from an oracle*].
*Source:* safety at every oracle, in the oracle semantics of Hobor, Appel and Zappa Nardelli (2008);
an oracle for the results of external calls, in CompCert's deterministic external world (CompCert)
and CakeML's oracle for foreign calls (CakeML).

*Changed:* CompCert and CakeML use the oracle for the answers of the outside world only, where a
proof may assume something of the oracle, such as CompCert's deterministic external world. FVM
also reads the internal choices from an oracle, the internal oracle, and a triple must hold at
every internal oracle. Each oracle is read by index, through a counter in the state
({ref "credits-original-to-fvm"}[Original to FVM]).

{ref "effects-layer-proving-termination"}[*Termination at every oracle*]. *Source:* total
correctness under nondeterminism, in Dijkstra's weakest preconditions for guarded commands: the
program reaches its postcondition, and so ends, whichever way each of its choices goes (Dijkstra,
1975).

*Changed:* the choices are read from oracles, and termination is a judgement on the machine's run
at every oracle ({name}`FVM.Terminates`), which is exactly the total-correctness weakest
precondition of the big step from a call when the primitives never diverge
({name}`FVM.terminates_iff_wp_total`). The language names the bad outcomes, the ends that do not
count as termination, and should count the exhaustion of a resource among them.

# The choice layer
%%%
tag := "credits-the-choice-layer"
number := false
htmlSplit := .never
%%%

{ref "choice-layer-matching-runs"}[*Refinement with the source's internal choices existential*].
*Source:* the refinement check of Alive2 (Lopes, Lee, Hur, Liu and Regehr, 2021; Alive2), which
asks, for every resolution of the target's internal choices, for one of the source's, and reads
undefined behaviour of the source as any behaviour.

*Changed:* one resolution of the source matches the whole run of the target, its events and loops
included ({name}`FVM.SemM.RefinedBy`); and the environment answers are shared.

{ref "choice-layer-outcomes-read-as-any-behaviour"}[*Outcomes read as any behaviour in the
relation*]. *Source:* VeIR's refinement `Interp.isRefinedBy` (VeIR), under which a source with
undefined behaviour leaves the target unconstrained; and `cutUB` (Vellvm), with which Vellvm's
refinement between its infinite and its finite memory model cuts off a run of the source at
undefined behaviour.

*Changed:* the class of outcomes is a parameter `U`, which sets how much a refinement says: every
target refines a source that, from every start state and under every environment oracle, reaches an
outcome of the class under some resolution of its internal choices
({ref "choice-layer-the-strength-of-a-refinement"}[The strength of a refinement]).

{ref "choice-layer-safety-along-a-refinement"}[*Behaviour sets, and safety along a refinement*]
(see also {ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]).
*Source:* the behaviours of a program in CompCert, and the corollary of a backward simulation that,
from a safe source, every behaviour of the target is one of the source's (Leroy, 2009; CompCert).

*Changed:* a program's behaviour set holds every behaviour when the program reaches an outcome of
the class `U` under some resolution of its internal choices; the target's triple keeps the source's
divergence postcondition, whichever it is, under side conditions: the outcome postcondition excludes
the class `U`, a target start state that meets the precondition has a related source start state
that meets it under every internal oracle, and the postconditions carry over along the relations
({name}`FVM.SemM.triple_of_refines`).

{ref "choice-layer-congruence"}[*Congruence through bind, loops and calls*]. *Source:* Vellvm's
lemmas `ruttc_bind`, `ruttc_iter` and `ruttc_interp_mrec` (Vellvm), on a relation that adds cut-offs
to `rutt` of Interaction Trees (Interaction Trees), which relates trees with different events and
results.

*Changed:* the source's choices form an explicit oracle, built from the target's run, so fixpoint
induction proves statements with only universal quantifiers. Refinement through calls follows from
the machine's equality with the big step and congruence through loops, with no fixpoint argument of
its own ({ref "credits-original-to-fvm"}[Original to FVM]).

# The memory layer
%%%
tag := "credits-the-memory-layer"
number := false
htmlSplit := .never
%%%

{ref "memory-layer-permissions-and-resources"}[*The separating conjunction, its unit and the frame
rule*] (see also {ref "memory-layer-the-local-triple"}[The local triple]). *Source:* the spatial
conjunction and the frame rule of O'Hearn, Reynolds and Yang (2001); the name separating
conjunction, and `emp`, the empty heap, as its neutral element, from Reynolds (2002, §1 and §3).

*Changed:* the resources are the cells and records of any memory model, and an owned part is a
part of the view of the whole state. The local triple ({name}`FVM.Memory.LTriple`) is defined
beside every assertion, so the frame rule follows from the definition, and the local triple keeps
the assertion beside a run that ends with an error too.

{ref "memory-layer-permissions-and-resources"}[*Fractional permissions, with agreement on the
value*]. *Source:* fractional permissions, where a write needs the whole permission and a fraction
allows reads (Boyland, 2003); in separation logic, heaps that combine where they agree on the
values, their permissions adding up (Bornat, Calcagno, O'Hearn and Parkinson, 2005).

*Changed:* one permission per cell and per record of any memory model, and none on the global
part, which is never owned. The resource algebra is fixed
({ref "memory-layer-the-fixed-resource-algebra"}[The fixed resource algebra]).

{ref "memory-layer-from-the-laws-to-locality"}[*The frame property of a request, derived from
footprint laws*] (see also {ref "memory-layer-the-induced-action"}[The induced action]). *Source:*
local actions, whose frame property makes the frame rule sound (Yang and O'Hearn, 2002). Their frame
property is assumed of each primitive command in Abstract Separation Logic (Calcagno, O'Hearn and
Yang, 2007); of each axiom, for every environment view, in Views (Dinsdale-Young, Birkedal, Gardner,
Parkinson and Yang, 2013); and of the actions of each memory model, as the over-approximate (OX)
clause of its Instance Property 2, with `ok`, `err` and `miss` as the ways an action ends, in the
compositional symbolic execution of Lööw et al. (2025). The proof follows CompCert's `Separation.v`
(CompCert): there an assertion is kept by any change of the memory outside its footprint, so each
operation's rule keeps the frame, which the operation leaves unchanged.

*Changed:* the frame property is derived, for every request of every lawful model at once, from the
frame laws of a total, deterministic handler, instead of being assumed for each action
({name}`FVM.Memory.ox_frame`); and it is stated on the view of the whole state, with fractional
permissions and a global part that is never owned.

{ref "memory-layer-read-determinism-and-transport"}[*Determinism constancy, relative to the global
part*]. *Source:* determinism constancy, of a local function whose result on a safe state composed
with any other state is that other state composed with its result on the first; with it, the
footprints of a local function are its smallest safe states (Raza and Gardner, 2009, Definition 6.3
and Lemma 6.4, in the journal version only).

*Changed:* stated relative to the global part, which no owned part holds
({name}`FVM.Memory.transport`), and derived from read determinism, a law of the memory model.

{ref "memory-layer-the-laws"}[*Read determinism*]. *Source:* the extensional meaning of a read
effect: a computation that does not read some locations makes an identical change to states that
differ only there (Benton, Kennedy, Hofmann and Beringer, 2006, Lemma 9); and the read effects of
specifications with pure methods: two terminating executions from states that agree on the locations
read end in states that agree on the locations written or freshly allocated (Banerjee, Naumann and
Nikouei, 2018).

*Changed:* a law that a memory model proves when its proofs need it
({name}`FVM.Memory.ReadDetMemModel`), stated with its footprint at the state, which also fixes the
error, the footprint, the new global part and the created items. Created items agree up to equality,
not up to a renaming, so where a model puts a new item is an argument of the request, or is read
from the global part or from a cell or record that the request reads.

{ref "memory-layer-memory-models"}[*The rely*] (see also {ref "memory-layer-unknown-code"}[Unknown
code]). *Source:* the rely condition of rely-guarantee reasoning: a predicate of two states that the
changes made by the other processes satisfy, reflexive and transitive (Jones, 1983).

*Changed:* a relation on the global part of a memory model only, which every successful request
of a lawful model meets from an invariant state, whatever code makes it
({name}`FVM.Memory.LawfulMemModel.glob_rel`).

{ref "memory-layer-a-lens-onto-the-memory"}[*Lenses*]. *Source:* the very well-behaved lenses of
bidirectional programming, whose laws are GetPut, PutGet and PutPut (Foster, Greenwald, Moore,
Pierce and Schmitt, 2007).

*Changed:* nothing in the laws. A lens ({name}`FVM.Memory.Lens`) reads and replaces one component
of the state, through which {name}`FVM.Memory.memOp` runs a memory's handler, and two disjoint
lenses ({name}`FVM.Memory.LensDisjoint`) reach the memory and the thread's state.

{ref "memory-layer-the-symbolic-executor"}[*Symbolic execution with separation logic*]. *Source:*
symbolic execution with separation logic, which runs a procedure call through its specification and
infers the frame axiom, the part of the symbolic state that the specification does not use (Berdine,
Calcagno and O'Hearn, 2005).

*Changed:* the specifications that `lvcgen` runs through are local triples over any memory model,
tagged `@[lspec]`; the assertion left open in a specification receives the atoms left over once the
others cancel up to definitional equality. A specification whose precondition the tactics do not
prove in full is skipped, without a message: the next one is tried, then the program unfolded one
step; what they cannot prove at the end of the program, or in a specification's hypotheses, is
left to the caller.

# IEEE floating point
%%%
tag := "credits-ieee-floating-point"
number := false
htmlSplit := .never
%%%

{ref "ieee-float"}[*Formats, rounding, exceptions and operations*]. *Source:* IEEE 754-2019, which
the code cites by clause: the formats (§3.4, §3.6), rounding (§4.3), the operations (§5, §9.6), NaNs
(§6.2) and the exceptions (§7).

*Changed:* the standard leaves some choices to the implementation: when an underflow detects
tininess, whether `fma(0, ∞, qNaN)` signals the invalid exception, and which NaN a NaN result is.
The library leaves each to the language: the first two in its flag options
({name}`FVM.IEEEFloat.Config`, which defines both of the standard's ways of detecting tininess), the
third in its NaN policy ({name}`FVM.IEEEFloat.NaNPolicy`).

{ref "ieee-float-rounding-in-every-mode"}[*Values and rounding from Lean's model*] (see also
{ref "ieee-float-encodings-and-values"}[Encodings and values]). *Source:* Lean's model of binary
floating point, `Float.Model` (Lean), whose formats, decoding and encoding the library uses as they
are. Each operation's case structure, and `round` and `normalize`, follow Lean's
`Float.Model.UnpackedFloat` (Lean 4 v4.35.0, `src/Init/Data/Float/Model/Unpacked/`, Copyright (c)
2026 Lean FRO, LLC, Apache License 2.0).

*Changed:* Lean rounds to nearest, ties to even, only (toward zero in its conversion to an integer).
The library rounds in the five modes from Lean's significand truncated at the format's last position
and the accuracy of the dropped part, computes the exception flags, and proves that at ties to even
its rounding, its arithmetic and its conversion from an integer agree with Lean's, and its
conversion between formats with Lean's rounding, since Lean has none ({name}`FVM.IEEEFloat.Agree`).

{ref "ieee-float-minimum-maximum-and-their-latitude"}[*The minimum and maximum of IEEE 754-2008*].
*Source:* IEEE 754-2008, §5.3.1 (minNum and maxNum) and §6.2 (a signalling NaN operand).

*Changed:* IEEE 754-2019 replaced minNum and maxNum by minimumNumber and maximumNumber (§9.6). The
library keeps the older operations as one rule among those a language may state
({name}`FVM.IEEEFloat.MinMaxRule.ieee2008`).

{ref "ieee-float-encodings-and-values"}[*The format bfloat16*]. *Source:* the bfloat16 (Brain
Floating Point) format, first introduced in Google's DistBelief and TensorFlow, as Kalamkar et al.
(2019) describe it.

*Changed:* nothing; the library gives it as one more format ({name}`FVM.IEEEFloat.bfloat16`), with
every operation.

{ref "ieee-float-exception-flags-and-the-implementations-options"}[*RISC-V's defaults*]. *Source:*
the F extension of the RISC-V unprivileged specification (RISC-V), whose choices are the defaults of
{name}`FVM.IEEEFloat.Config`, and whose rounding-mode field encodes the modes in the order of the
constructors of {name}`FVM.IEEEFloat.RoundingMode`.

*Changed:* nothing in the order of the modes; the defaults are only defaults, which a language sets
for itself.

{ref "ieee-float-what-is-proved-and-what-is-tested"}[*The tests' oracles*]. *Source:* Berkeley
SoftFloat, release 3e (SoftFloat), which implements RISC-V's floating point in the emulator of
sail-riscv, and whose RISC-V specialization fixes the canonical NaN and the results of conversions
out of range; sail-riscv (sail-riscv), the formal model of RISC-V, for the instructions `fmin.s`,
`fmax.s`, `fminm.s` and `fmaxm.s`.

*Changed:* neither oracle runs in the tests: each expected result is written into the test, as the
standard fixes it or, where the standard leaves it open, as SoftFloat's RISC-V specialization does,
and sail-riscv's instructions are transcribed bit by bit as Lean functions on 32-bit operands,
without the register accesses (their NaN-boxing, and Zfinx's integer registers).

{ref "ieee-float-flushing-subnormal-numbers-to-zero"}[*Flushing subnormal numbers to zero*].
*Source:* IEEE 754-2019's subnormal numbers, its two ways of detecting tininess, and its underflow
and inexact flags, as the library gives them ({ref "ieee-float-encodings-and-values"}[Encodings and
values], {ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
implementation's options]).

*Changed:* the standard defines no flushing; flushing subnormal operands and results to zero is a
mode of instruction sets outside it, which differ in which results they flush, the sign of the zero
and the flags. The library leaves each difference to the language, with no default
({name}`FVM.IEEEFloat.Flush`).

{ref "ieee-float-rounding-error"}[*How close a rounded value is*]. *Source:* IEEE 754-2019's
rounding to nearest, whose result is a nearest value of the format, so within half a unit in the
last place of the exact value; and its relative form, the usual model of floating-point error,
`fl(v) = v · (1 + δ)` with `|δ| ≤ 2^-p`.

*Changed:* proved at roundTiesToEven only, on Lean's {name}`Rat`: within half a unit in the exact
value's last place in the format, in any range ({name}`FVM.IEEEFloat.roundAcc_rne_abs`), relative
in the normal range ({name}`FVM.IEEEFloat.roundAcc_rne_rel`), and an infinite result only from a
magnitude at least the largest finite magnitude plus half a unit in its last place
({name}`FVM.IEEEFloat.roundAcc_rne_overflow`).

{ref "ieee-float-what-is-proved-and-what-is-tested"}[*Rounding a value of the format*].
*Source:* IEEE 754-2019's rounding to nearest (§4.3.1): a value of the format is its own nearest
value, so rounding returns it.

*Changed:* proved at roundTiesToEven only: for a cut that describes such a value and only drops
bits ({name}`FVM.IEEEFloat.roundAcc_rne_exact`), and so for the exact quotient and the exact root
that the format represents ({name}`FVM.IEEEFloat.div_rne_exact`,
{name}`FVM.IEEEFloat.sqrt_rne_exact`).

# The front-end toolkit
%%%
tag := "credits-the-front-end-toolkit"
number := false
htmlSplit := .never
%%%

{ref "frontend-kit-naming-a-program-text"}[*SHA-256*]. *Source:* SHA-256 as the Secure Hash
Standard, FIPS 180-4, defines it (NIST, 2015): the padding, the message schedule, the 64 rounds and
their constants. Two of NIST's SHA-256 examples, to which the standard points (FIPS 180-4, Appendix
A.2), are among the tests; the other tests' digests were computed independently.

*Changed:* only messages of whole bytes are hashed; the standard also defines messages of any
number of bits.

{ref "frontend-kit-dominators-as-a-certificate"}[*Immediate dominators by iteration*]. *Source:* the
iterative algorithm of Cooper, Harvey and Kennedy (2006), with its `intersect` walk.

*Changed:* every loop stops after a number of rounds bounded by the size of the graph, so
{name}`FVM.FrontendKit.dominators` and {name}`FVM.FrontendKit.intersect` are total. Nothing in them
is trusted: the language's checker verifies the certificate they produce, so an error can only make
a correct program rejected.

{ref "frontend-kit-natural-loops-and-reducibility"}[*Natural loops*]. *Source:* the natural loop of
a back edge, an edge whose head dominates its tail (Aho, Lam, Sethi and Ullman, 2006, §9.6.6).

*Changed:* the search is bounded by a fuel ({name}`FVM.FrontendKit.Loops.inLoop`). As in the source,
the natural loops of the loop-closing jumps into one header are taken together, as that header's
loop.

{ref "frontend-kit-natural-loops-and-reducibility"}[*Reducibility*]. *Source:* the characterisations
of reducible flow graphs of Hecht and Ullman (1974), among them a split of the edges into an acyclic
flow graph and edges whose head dominates their tail.

*Changed:* the split is the caller's: {name}`FVM.FrontendKit.Loops.reducible` takes the forward
edges, meant to be the jumps whose target does not dominate their source, neither computes nor
checks them, and asks that they form no cycle on the blocks that a search bounded by a fuel reaches
from the first. No theorem relates the test to reducibility.

{ref "frontend-kit-tables-checked-by-the-kernel"}[*Checkers run by the kernel*]. *Source:* proof by
reflection: a decision procedure written as a function of the logic, proved sound once, and run by
the logic's own evaluation on each instance (Boutin, 1997).

*Changed:* the function runs on numbers that code the instance's strings
({name}`FVM.FrontendKit.stringCode`), since the kernel compares numbers natively, while it
compares two strings by unfolding each to its characters and encoding both to UTF-8.

# Graphs and models
%%%
tag := "credits-graphs-and-memory-models"
number := false
htmlSplit := .never
%%%

The models of the library {ref "graph-models"}[Weak memory models] have a section of their own,
{ref "credits-graph-models"}[Weak memory models].

{ref "graphs-and-models-models-in-a-relational-language"}[*The relational language of models*].
*Source:* the cat language of herd, in which a model is a set of constraints on the relations of a
candidate execution (Alglave, Maranget and Tautschnig, 2014).

*Changed:* a fragment ({name}`FVM.Concurrency.Cat`): difference and complement only inside static
relations, which a prefix keeps exact; an update is one event, and a read-modify-write may also be
a read and a write that their modes pair ({name}`FVM.Concurrency.RE.rmw`); a flag raised on a
prefix stays raised.

{ref "graphs-and-models-models-in-a-relational-language"}[*Prefix-closure of relations used
positively*]. *Source:* the observation of Kater that a model whose primitive relations are used
only positively is prefix-closed (Kokologiannakis, Lahav and Vafeiadis, 2023).

*Changed:* proved once for FVM's fragment of cat ({name}`FVM.Concurrency.Cat`), whose static
relations may use difference and complement ({name}`FVM.Concurrency.Cat.prefixClosed`).

{ref "graphs-and-models-closed-prefixes-and-the-construction"}[*Prefix-closed and extensible graph
models*] (see also {ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]). *Source:*
the prefix-closedness and the extensibility of GenMC's graph models (Kokologiannakis, Raad and
Vafeiadis, 2019, Def. 3.4 and 3.5).

*Changed:* no blocking events; extensibility is proved, not assumed: once for the fragment of cat,
for every model whose axioms are acyclicity or irreflexivity of expressions with no edge leaving a
new sink, a bound read off each expression's form ({name}`FVM.Concurrency.Cat.cons_of_sink`), then
per model for SC, RC11 and coherence-only, by checking that bound.

{ref "graphs-and-models-events-of-an-instruction-set"}[*Event kinds of an instruction set*].
*Source:* the concurrency interface of the Sail specifications of instruction sets, which tells an
explicit access from an instruction fetch and from an access of a translation-table walk, and has
outcomes for cache and TLB maintenance and for exceptions (Sail); instruction fetches as events of
an axiomatic model, ordered after earlier writes by cache maintenance, barriers and context
synchronisation (Simner et al., 2020); the accesses of translation-table walks and TLB maintenance
as events (Simner et al., 2022); the entry into an exception and the return from it, and
context-synchronising events (Simner et al., 2025).

*Changed:* the kind is a classifier of the access mode, explicit by default, and the label type does
not change: a system event is a fence label with no location ({name}`FVM.Concurrency.Lab.isSystem`);
a fence orders finer classes read off the kinds ({name}`FVM.Concurrency.RE.fencedOfKind`); the
orders that would read a maintenance operation's location, and the models themselves, are left out.

{ref "graphs-and-models-accesses-outside-coherence"}[*Accesses outside coherence*]. *Source:* the
`unordered` ordering of LLVM, whose reads see the values that happens-before allows and obey none of
the coherence rules of its `monotonic` ordering (LLVM, "Memory Model for Concurrent Operations" and
"Atomic Memory Ordering Constraints"); the unordered accesses of WebAssembly, which obey the same
rules of what a read may see (Watt, Rossberg and Pichon-Pharabod, 2019).

*Changed:* a classifier of the mode, coherent by default; a model's coherence axioms filtered to
coherent events ({name}`FVM.Concurrency.RE.coherentOn`); what a read may see stated as two axioms
over the model's happens-before ({name}`FVM.Concurrency.Cat.visibilityAxioms`), which a coherence
axiom over happens-before implies.

{ref "graphs-and-models-accesses-outside-coherence"}[*Bookkeeping accesses*]. *Source:* the Fence-SC
order of the PTX memory model, an order between its sequentially consistent fences (Lustig,
Sahasrabuddhe and Giroux, 2019).

*Changed:* no relation of the graph: a language may encode such an order as the coherence order of a
reserved location, whose writes it marks as bookkeeping accesses
({name}`FVM.Concurrency.ModeClass.bookkeeping`), so that a model's relations about the program's
accesses leave them out ({name}`FVM.Concurrency.RE.programEvents`).

{ref "graphs-and-models-scopes-places-and-proxies"}[*Scopes, places and proxies*]. *Source:* the PTX
memory model: the scope of an access, and the morally strong pairs of accesses, which ask, among
other conditions, that each access's scope include the other's thread; proxies, and the proxy fences
that order accesses across them (NVIDIA, chapter "Memory Consistency Model"; Lustig,
Sahasrabuddhe and Giroux, 2019; Lustig, Cooksey and Giroux, 2022).

*Changed:* scope inclusion and proxies are folded into the apartness of modes, which synchronisation
already reads ({name}`FVM.Concurrency.Scoped`); the issuing thread's place is in the mode, and
agrees with the thread numbers through a geometry when the language stamps it
({name}`FVM.Concurrency.RE.den_inScope_of_placesAgree`); a proxy fence's order is a relation along
an order that the model chooses ({name}`FVM.Concurrency.RE.bridgedBy`).

{ref "graphs-and-models-sequential-consistency"}[*Sequential consistency*]. *Source:* sequential
consistency, in which the result of every run is that of some interleaving of the threads'
operations, each thread's in its program's order (Lamport, 1979), as Dat3M's `cat/sc.cat` writes it.

*Changed:* one event per update, whose atomicity is an axiom; program order, with the
thread-creation, join and barrier edges ({name}`FVM.Concurrency.SC.cat`).

{ref "graphs-and-models-accesses-wider-than-a-location"}[*Accesses wider than a location*].
*Source:* mixed-size accesses in axiomatic memory models, in which an access covers several bytes
and a read may take its bytes from several writes (Flur et al., 2017).

*Changed:* events per location grouped into accesses by their modes; no tearing is a predicate of
the graph that a model adds to the part it checks step by step
({name}`FVM.Concurrency.Graph.NoTear`); update atomicity among joint sources is a variant of a
model, whose relations take a reading of the joint sources as an argument
({name}`FVM.Concurrency.SC.catJ`, {name}`FVM.Concurrency.JointRel`).

{ref "graphs-and-models-whole-accesses-in-a-models-order"}[*Whole accesses in a model's order*].
*Source:* the mixed-size model of Arm in herdtools7 (`aarch64.cat`), which composes its observed
order with the relation between the events of one single-copy-atomic access (`obs ; sca-class?`);
single-copy atomicity of mixed-size accesses (Flur et al., 2017).

*Changed:* any relation of any model of the relational language can be lifted, with the access
groups an argument of the lift ({name}`FVM.Concurrency.RE.liftAccess`); the edges inside an access
are dropped, so the lifted relation may include program order; coherence stays per location.

# The pool
%%%
tag := "credits-the-pool-layer"
number := false
htmlSplit := .never
%%%

{ref "pool-layer-models-of-runs"}[*Safety properties of runs*]. *Source:* safety properties, named
by Lamport (1977), and defined by Alpern and Schneider (1985) on infinite executions: a property
that, when an execution violates it, some finite prefix of the execution violates whatever follows.

*Changed:* runs may be finite, the definition is stated with the prefixes of run logs, and the
empty run must be accepted, so the model that rejects every run is not one
({name}`FVM.Concurrency.IsSafety`). That a model of runs is a safety property exactly when a check
of each event against the events before it decides it is FVM's statement
({name}`FVM.Concurrency.pastDetermined_iff`).

{ref "pool-layer-events-and-runs"}[*Models of whole runs*] (see also
{ref "pool-layer-models-of-runs"}[Models of runs]). *Source:* the candidate executions of
axiomatic memory models, which gather the events, program order, dependencies, the reads-from
relation and coherence, and which a model accepts or rejects (Alglave, Maranget and Tautschnig,
2014, §3).

*Changed:* a run is a sequence of events in the order in which they were logged, finite or
infinite; the choices of reads-from and coherence ride on the events; and a model is any predicate
on runs, not a set of constraints on relations ({name}`FVM.Concurrency.RunModel`).

{ref "pool-layer-fairness"}[*Fairness under a criterion, weak and strong*] (see also the criteria in
{ref "pool-layer-fvmconcurrencypoolfair"}[`FVM.Libraries.Concurrency.Pool.Fair`]). *Source:* weak
and strong fairness, which Lehmann, Pnueli and Stavi (1981) call justice and fairness. Weak fairness
under a criterion is the semi-fairness of Sorensen, Evrard and Donaldson (2018, Eq. (2)), which is
weak fairness for the criterion that selects every thread and no fairness for the one that selects
none. The criteria {name FVM.Concurrency.Criterion.started}`started`,
{name FVM.Concurrency.Criterion.hsa}`hsa` and {name FVM.Concurrency.Criterion.lobe}`lobe` are
theirs: occupancy-bound execution, HSA and LOBE (Eqs. (3), (4) and (6)).

*Changed:* a criterion is a predicate on the schedule, the enabled threads, the step and the
thread, in place of a formula of temporal logic ({name}`FVM.Concurrency.Criterion`), and fairness
under a criterion has a strong form ({name}`FVM.Concurrency.StrongFair`), which the source does not
have. The criterion of occupancy-bound execution is named after what it selects, the threads
scheduled at least once.

{ref "pool-layer-termination-of-pool-runs"}[*Fair termination*]. *Source:* the termination of every
fair computation, after Lehmann, Pnueli and Stavi (1981), who call weak fairness justice and give
methods for termination under it; the well-founded rule under justice, rule WELL-J of Manna and
Pnueli (draft, 1996, chapter 1, "Response", §1.4).

*Changed:* fairness is weak fairness under a criterion, of the one run that a pool oracle gives
({name}`FVM.Concurrency.PoolTerminatesFair`). The library's rules for it are termination at every
pool oracle ({name}`FVM.Concurrency.PoolTerminates.fair`) and the fair measure rule
({name}`FVM.Concurrency.fairEnd_of_helper_wf`), in the form of rule WELL-J, for the criterion that
selects every thread: ranks in any well-founded order, which no step raises and a step of the
helper lowers, the helper free to change whenever the rank falls. One rank serves every
configuration and one helper, a thread chosen in each, stands for the helpful transitions, where
the source gives each helpful assertion a rank of its own; a distance of the helper's own, which
may be zero, counts its moves within one rank. The rule at natural-number ranks is its instance
{name}`FVM.Concurrency.fairEnd_of_helper`.

{ref "pool-layer-fairness"}[*Machine closure*]. *Source:* machine closure of a specification whose
safety part is a state machine and whose supplementary property is a liveness or fairness condition:
every finite behaviour of the machine extends to a behaviour that also meets the supplementary
property (Abadi and Lamport, 1991).

*Changed:* stated for schedules ({name}`FVM.Concurrency.MachineClosed`). The consequence, that a
property decided by a finite prefix of the schedule holds at some admissible schedule exactly when
it holds at some admissible fair one, is FVM's statement ({name}`FVM.Concurrency.safety_indep`).

{ref "pool-layer-truncation-and-arbitrary-continuation"}[*The guarantee for a program without
undefined behaviour*]. *Source:* the guarantee of CompCert for a safe source, none of whose
behaviours goes wrong: every behaviour of the compiled program is one of the source's (Leroy, 2009,
property (2)).

*Changed:* the compiled program is any program whose steps agree with the source's, except a step
that ends in an error of error kind {name FVM.Memory.ErrKind.ub}`ub`, which it may end with any
next step of the thread instead of the error, after the same events and in the same state. Safe
means that the pool, run under arbitrary continuation, the rule that lets anything follow undefined
behaviour, reports no undefined behaviour for a model of runs. The programs are pools of threads,
and only the finite run logs that the model accepts are compared, not whole runs that never end, for
a program whose memory-event hook emits nothing for an unchanged memory
({name}`FVM.Concurrency.arb_sound`).

{ref "pool-layer-each-threads-facts-along-every-judged-run"}[*Automata with data*]. *Source:*
finite-memory automata, which read words over an infinite alphabet, keep some of the letters read
in finitely many registers, and compare later letters with them (Kaminski and Francez, 1994).

*Changed:* the states are any type, in place of a finite control and registers, so a state holds
whatever data a thread's facts need, such as the values its reads returned; an automaton reads one
thread's events, from starts that depend on the thread; and FVM decides nothing about it
({name}`FVM.Concurrency.ThreadAuto`).

{ref "pool-layer-each-threads-facts-along-every-judged-run"}[*Each thread proved alone*].
*Source:* the proof of a parallel program from a proof of each of its processes alone, whose
assertions no statement of another process falsifies: interference freedom (Owicki and Gries,
1976).

*Changed:* a thread's assertion is an invariant of its own part of its entry at a state of its
automaton, which the thread's moves follow ({name}`FVM.Concurrency.ThreadAuto.Follows`), and
interference freedom holds of every program: another thread's move changes no thread's own part
({name}`FVM.Concurrency.StepCase.other`), and the invariant does not read the shared memory, the
values a thread reads being its automaton's data. What is proved is a property of each thread's
events in every log of a run with silenced threads ({name}`FVM.Concurrency.RunJ.accepts`), not a
postcondition.

{ref "pool-layer-common-thread-re-orderings"}[*Traces*]. *Source:* traces, the classes of words
equal up to swaps of adjacent independent letters (Mazurkiewicz, 1977).

*Changed:* the relation, {name}`FVM.Concurrency.SameCommon`, is defined by the order of the events
about each thread, and two events are independent when they are about no common thread. The
direction proved is that related run logs differ by such swaps
({name}`FVM.Concurrency.SameCommon.swapEq`).

{ref "pool-layer-systems-of-local-moves"}[*Independent moves*]. *Source:* independent transitions,
which neither enable nor disable each other and commute, with the sufficient condition that their
active processes, and the objects they access, are disjoint; and the theorem that the sequences of
transitions of one trace lead from a state to the same state (Godefroid, 1996; in the thesis it
revises, Definition 3.1 and Theorem 3.10).

*Changed:* independence follows from locality: a move touches its thread and the threads its
events name, or, for whole moves, any indices such as keys of the memory. States agree up to a
relation for each thread instead of being equal. A move may emit several events: the closure under
common-thread re-orderings, which may separate them, needs at most one event per move, and the
re-orderings of whole moves need no such bound. A system whose independent moves commute
({name}`FVM.Concurrency.SwapSys`) takes its independence as given rather than from footprints, as
two operations of one barrier phase need, which add to one count.

{ref "pool-layer-the-barrier-object"}[*Barriers whose members drop out*]. *Source:* phasers, whose
phase advances when every task registered on it has signalled, from which a task drops its
registration, at its end among other ways, and on which a task may signal a phase without waiting
for it (Shirako, Peixotto, Sarkar and Scherer, 2008).

*Changed:* the barrier keeps no list of its members, only the number a phase waits for, fixed when
it is created unless an arrival of the phase names another; no thread registers, and a member
leaves only by dropping ({name}`FVM.Concurrency.Bar.drop`), after which it counts as arrived. The
same object serves strict barriers.

{ref "pool-layer-barrier-operations-that-commute"}[*Operations that commute on a shared object*].
*Source:* backward commutativity of operations on abstract data types: an operation that follows
another may come first instead, from every state in which the two run in that order, ending in the
same state (Weihl, 1988).

*Changed:* the operations are a barrier's arrivals and drops, which commute exactly when neither,
counted first, completes the phase ({name}`FVM.Concurrency.BarOp.commute`,
{name}`FVM.Concurrency.BarOp.commute_iff`); the end states are equal up to the order of the phase's
arrivals and of the members gone, not equal. The pool's
barrier moves commute alike ({name}`FVM.Concurrency.Cfg.barMove_commute`).

{ref "pool-layer-the-barrier-object"}[*Barrier divergence*] (see also
{ref "pool-layer-uniform-arrivals"}[Uniform arrivals]). *Source:* barrier divergence, the threads of
a group reaching different barriers, which is undefined behaviour, and freedom from it, which
GPUVerify verifies (Betts, Chong, Donaldson, Qadeer and Thomson, 2012).

*Changed:* the dynamic instance of a barrier is a key that the language supplies, checked at the
arrival that makes a divergence visible; with exit order, a member that leaves while others arrive
is a fault too; and freedom from divergence follows from uniform arrivals
({name}`FVM.Concurrency.no_diverge`), and these from properties of each thread's steps
({name}`FVM.Concurrency.no_diverge_of_good`, {name}`FVM.Concurrency.no_diverge_of_phSteps`).

{ref "pool-layer-fvmconcurrencypooltid"}[*Codes of thread ids*]. *Source:* the numbering of the
pairs of positive integers along diagonals, `λ = μ + (μ+ν−1)(μ+ν−2)/2` (Cantor, 1878, §8).

*Changed:* the pairing numbers the pairs of natural numbers from `0`, and the code of the `k`-th
child of `t` is Cantor's number of the pair of `enc t + 1` and `k + 1`, nested along the tree
({name}`FVM.Concurrency.Tid.enc`), with a decoder proved to invert it.

{ref "pool-layer-fvmconcurrencypoolrun"}[*The seeded scheduler*]. *Source:* SplitMix (Steele, Lea
and Flood, 2014): its golden gamma `0x9e3779b97f4a7c15`, the odd integer closest to `2⁶⁴/φ`, and its
mixing function `mix64variant13`, Stafford's variant 13 of the finaliser of MurmurHash3; in the
generator splitmix64, which adds the gamma to its state and mixes the result with that function
(splitmix64).

*Changed:* at pool step `n`, the scheduler of seed `N > 0` answers the `n`-th output of splitmix64
seeded with `N`, computed from the seed directly, as the mix of `N + (n + 1)·γ`
({name}`FVM.Concurrency.seedSched`).

# The pool logic
%%%
tag := "credits-the-pool-logic"
number := false
htmlSplit := .never
%%%

{ref "pool-logic-the-shared-resource"}[*The shared resource*]. *Source:* the resource invariants of
concurrent separation logic: a resource that no process owns, which a process takes on entering a
critical region and must re-establish on leaving it (O'Hearn, 2007).

*Changed:* one shared resource for the whole pool, around every step, since a step of the pool is
atomic ({name}`FVM.Concurrency.PSpec`); there are no critical regions in the program, and a lock is
any program whose steps move resources in and out of the shared resource.

{ref "pool-logic-guarantees-and-stability"}[*Guarantees and stability*]. *Source:* the guarantee
condition of rely-guarantee reasoning, which a process's steps satisfy and which the other
processes' rely conditions include (Jones, 1983); and its combination with separation, in which the
interference is described on the shared state only (Vafeiadis and Parkinson, 2007).

*Changed:* a thread's rely is not given: it is the other threads' guarantees. A guarantee is asked
of a step only from the thread's own assertion, beside the shared resource, and stability is asked
only for resources that stay part of the view.

{ref "pool-logic-join-permissions"}[*Join permissions*]. *Source:* the join handle of the spawn
library of Iris: spawning returns a handle for the postcondition of the spawned code, and joining
consumes it and returns that postcondition (Iris, `iris_heap_lang/lib/spawn.v`).

*Changed:* the logic keeps the permissions as ghost state beside the configuration, not as
resources ({name}`FVM.Concurrency.Perms`); a permission names a specification index, not a
postcondition; and permissions move only at a spawn, never through the memory: a join consumes
the permission it uses, and those a finished thread still holds are lost.

{ref "pool-logic-barriers-and-the-phase-rule"}[*The phase rule*]. *Source:* the barriers of a
concurrent separation logic for Pthreads-style barriers: a barrier synchronises a fixed number of
threads, and its definition gives, for each state of the barrier, the transitions out of it, each
with as many pairs as the barrier has threads, of a precondition that a thread hands in at a call
and a postcondition that it takes out. A call uses one pair, the preconditions are precise, and
the sum of the preconditions must equal that of the postconditions except for the barrier's state,
which moves to the transition's next state, so the threads redistribute their resources through
the barrier (Hobor and Gherghina, 2011).

*Changed:* each slot has its own pair at each phase, so a call chooses none and no precision is
asked; what the members hand in at a phase need only entail what they take out
({name FVM.Concurrency.BarProtocol.phase_rule}`phase_rule`); a barrier's states are a line of
phases, whose number its barrier protocol fixes when it is created
({name}`FVM.Concurrency.BarProtocol`), not a graph of transitions; and the right to arrive is a
slot, ghost state held by one thread and passed at a spawn, not a share of the barrier owned as a
resource.

{ref "pool-logic-barriers-and-the-phase-rule"}[*Levels against a stuck pool*]. *Source:* the global
wait order of deadlock-free channels and locks: each lock and channel has a wait level, and a
thread may receive on a channel only if the channel's level is above those of the locks it holds
and of the channels on which it owes a send (Leino, Müller and Smans, 2010, §3).

*Changed:* the obligation is a slot of a barrier whose phases are not over, the obligation to
arrive, and the order is reversed: a thread waits at a phase only if every other such slot it holds
has its next phase at a higher level ({name}`FVM.Concurrency.BarView.LevelOk`). A level belongs to
each phase, not to a barrier, so a thread may alternate between barriers with levels rising along
its order. Rendezvous have levels on the same scale, one per meeting, never decreasing along each
member's meetings: a slot with a meeting ahead is an obligation too, a thread waits at a meeting
only if every other rendezvous slot it holds has every meeting ahead of it at a higher level
({name}`FVM.Concurrency.RdvView.LevelOk`), and a thread waits at a phase or a meeting only if every
obligation of the other kind it holds has its next phase, or every meeting ahead of it, at a higher
level ({name}`FVM.Concurrency.BarCross`, {name}`FVM.Concurrency.RdvCross`).

{ref "pool-logic-rendezvous-and-the-meeting-rule"}[*The meeting rule*]. *Source:* the barriers of
Hobor and Gherghina (2011), as for the phase rule.

*Changed:* a rendezvous's meetings are named by their member lists rather than counted in phases,
and they pass values: what a member hands in depends on the payload it brings, and what it takes
out on the meeting's gather, for every choice of payloads
({name FVM.Concurrency.RdvProtocol.rule}`RdvProtocol.rule`); and the slots are named by the
members' thread ids.

{ref "pool-logic-agreed-groups"}[*Agreed groups*]. *Source:* counting permissions, tokens counted
against a total that come back to one holder, who then owns the whole resource again (Bornat,
Calcagno, O'Hearn and Parkinson, 2005).

*Changed:* a token is no share of the cells: they stay in full in the ghost state, a member's
step borrows them whole and leaves each at its old value or at the group's, and the holder of every
token closes the group and gets the cells back
({ref "pool-logic-agreed-groups"}[Agreed groups]). Closed at a meeting, a group needs no token: the
right to write is the right to arrive at the closing meeting
({ref "pool-logic-agreed-groups-closed-at-a-meeting"}[Agreed groups closed at a meeting]).

# Weak memory models
%%%
tag := "credits-graph-models"
number := false
htmlSplit := .never
%%%

{ref "graph-models-rc11-and-coherence-only"}[*RC11 and its two release sequences*]. *Source:* RC11
(Lahav, Vafeiadis, Kang, Hur and Dreyer, 2017), as Dat3M's `cat/rc11.cat` writes it, with the
definitions of herdtools7's `rc11.cat`;
{name FVM.Memory.WeakModels.RC11.rs11}`rs11` is RC11's form of the release sequence of the C11 and
C++11 standards, and {name FVM.Memory.WeakModels.RC11.rs20}`rs20` the release sequence of C++20,
weakened by the proposal P0982R1 (Boehm, Giroux and Vafeiadis, 2018).

*Changed:* one event per update; program order, with the thread-creation, join and barrier edges,
in the SC order and in the no-thin-air axiom; synchronisation only between accesses whose modes
are not apart; the release sequence a parameter; the causal axiom of graphs and models added
({name}`FVM.Memory.WeakModels.RC11.cat`).

{ref "graph-models-the-orderings-of-c11"}[*The orderings of atomic accesses*]. *Source:* the memory
orders of the atomics of the C11 standard (ISO/IEC 9899:2011, §7.17.3).

*Changed:* the consume ordering is left out; a language maps it onto acquire
({name}`FVM.Memory.WeakModels.C11Ord`).

{ref "graph-models-rvwmo-an-ordering-model"}[*RVWMO*]. *Source:* the RVWMO memory model of the
RISC-V unprivileged specification (RISC-V, chapter "RVWMO Memory Consistency Model"), as
herdtools7's `riscv.cat` and `riscv-defs.cat` write it; which annotations are RCsc, sequentially
consistent, as the specification says: those of AMOs, of load-reserved and store-conditional, and
of the load-acquire and store-release of its Zalasr extension (RISC-V, `zalasr.adoc`).

*Changed:* rule 2 of the preserved program order is left out: FVM's fragment of cat cannot state it,
and it is redundant under the coherence axiom ({name}`FVM.Memory.WeakModels.Rvwmo.acyclic_rule2`);
the causal axiom of graphs and models is added. herd7's `riscv-defs.cat` counts as RCsc only
annotated AMOs and exclusive accesses; the library reads RCsc through the classifier
{name FVM.Concurrency.ModeClass.sc}`sc`, and the derivation of that classifier from an instruction
set's access strengths, which its RVWMO module documents, follows the specification, Zalasr's
load-acquire and store-release included. The litmus suite keeps herd7's reading of its `lw.aq` and
`sw.rl`, and checks Zalasr's reading on two tests. For accesses wider than a location, the main
axiom is lifted over whole accesses, preserved program order included, as the specification orders
memory operations ({name}`FVM.Memory.WeakModels.Rvwmo.catAcc`); it is compared with herd7's
mixed-size model of Arm, and with the mixed-size variants of the specification's own discussion of
RVWMO.

{ref "graph-models-tso-total-store-order"}[*TSO*]. *Source:* the x86-TSO model of x86 processors
(Owens, Sarkar and Sewell, 2009), as herdtools7's `x86tso.cat` writes it, and the Ztso extension of
the RISC-V unprivileged specification (RISC-V, chapter "Ztso"), as herdtools7's `riscv-tso.cat`
and `riscv-tso-defs.cat` write it: RVWMO's preserved program order with every load ordered before
every later access and every access before every later store.

*Changed:* as RVWMO, rule 2 of the preserved program order is left out (RVWMO's argument that it
is redundant carries over, but no theorem states it for TSO), and the causal axiom of graphs and
models is added; x86's locked instructions are updates, events that read and write, and
its `mfence` the fence that orders every pair ({name}`FVM.Memory.WeakModels.Tso.cat`).

{ref "graph-models-the-litmus-suite"}[*The litmus suite*]. *Source:* Dat3M, with its cat files for
RC11, SC and the C11 model; herd7 and diycross7 of herdtools7; litmus-tests-riscv, whose RISC-V
tests the suite renders with their recorded herd and Flat verdicts; the C11 model of Batty, Owens,
Sarkar, Sewell and Weber (2011), with the SC axiom of Batty, Donaldson and Wickerson (2016); the
coherence tests of Alglave, Maranget and Tautschnig (2014, §4.3); and, for the verdicts derived by
hand, the memory model of the C++ working draft N5054.

*Changed:* the suite is translated into Lean, one `#guard` per test and model, and every
disagreement with a tool is explained in the suite's module doc.

# Races along a run
%%%
tag := "credits-races-along-a-run"
number := false
htmlSplit := .never
%%%

{ref "races-how-the-pass-works"}[*The clock pass*]. *Source:* the "happened before" relation, an
irreflexive partial order on the events of a distributed system: the least transitive relation that
orders the events of each process and each sending of a message before its receipt (Lamport, 1978);
and its computation by vector clocks, one count per process, which a receipt merges by taking the
greater of each pair (Fidge, 1988; Mattern, 1989). Whether one event happened before another is read
off one entry of the clocks, the one of the first event's process (Fidge, 1988, relation EA1).

*Changed:* threads that share a memory, not processes that exchange messages: a clock passes on at
a spawn, a join, a barrier phase and a rendezvous meeting, and from a write to a read that reads it,
through accesses and fences, as the classifiers of the access modes decide
({name}`FVM.Memory.Races.HbRun.step`). A clock counts only the threads it has seen, since threads
are spawned along the run. The run is read as
sequentially consistent, and no theorem relates the pass to a model's happens-before.

# Bindings
%%%
tag := "credits-bindings"
number := false
htmlSplit := .never
%%%

{ref "bindings-what-a-binding-is"}[*A decoder that always has an answer*]. *Source:* the read- and
write-extensibility of GenMC's graph models: a consistent execution extended by a read stays
consistent for some choice of the write it reads from, or of none, and one extended by a write that
no event follows in program order or reads-from stays consistent (Kokologiannakis, Raad and
Vafeiadis, 2019, Def. 3.5).

*Changed:* an obligation of a binding's decoder, read on the logs its guessing memory reaches: every
request of a thread that no event has joined has a choice that keeps the log consistent with the
model's step-checked part ({name}`FVM.Memory.Binding.Binding.Lawful`).

{ref "bindings-what-a-race-does"}[*Racing reads*] (see also {ref "bindings-the-race-rule"}[The race
rule]). *Source:* the memory model for concurrent operations of LLVM's language reference: a read of
a byte _may see_ a write to that byte unless another write to it comes between them in
happens-before, or the read happens before the write; two accesses form a data race when at least
one writes, they overlap, happens-before orders neither, and they are not both atomic accesses of
exactly the same bytes, or one of them names a scope whose target-specific requirements they do
not meet; and a read returns an undefined value when two accesses among it and the writes it may see
form a data race (LLVM).

*Changed:* what a race does is a parameter of a binding, with the order races are measured with,
which accesses act together, what a racing read reads and the error a race ends the run in
({name}`FVM.Memory.Binding.RaceRule`). Under the race rule a racing read names no source and carries
a label the language allows, and the model is asked to accept the graph once each racing read is
given some value and some source; races are judged on the whole run; a read that no write happens
before, unless it races, is left to the model.

{ref "bindings-drf-sc"}[*DRF-SC*] (see also {ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is
proved]). *Source:* the data-race-free-0 model: a program obeys it when, in every execution on an
idealized system that runs every access atomically and in program order, happens-before orders all
conflicting accesses, among other conditions, and hardware weakly ordered with respect to it appears
sequentially consistent to such programs (Adve and Hill, 1990, Def. 2 and 3). For C++, a program
whose consistent executions have no data race behaves sequentially consistently, and a program with
an execution that has a data race has a sequentially consistent execution with one, built from the
longest race-free prefix of a total order of the execution and the access that follows it (Boehm and
Adve, 2008, Theorems 7.1 and 8.1). For RC11, if every race in every SC-consistent execution of a
program is between SC accesses, the program's outcomes under RC11 are those under SC (Lahav,
Vafeiadis, Kang, Hur and Dreyer, 2017, §8, Theorem 4).

*Changed:* the condition is on modes, every atomic, releasing or acquiring event SC or an access to
an ordered location, rather than on racing pairs; races of either kind, apart races included; a
program given by the label functions of its graphs, closed under closed prefixes and receptive at a
thread's last plain read ({name}`FVM.Memory.Binding.GraphProg`); the witness of a race built from a
minimal racy closed prefix of the graph rather than from a total order; and under the race rule, the
witness is the execution itself with another coherence order
({name}`FVM.Memory.Binding.drf_sc_ruleA`).

{ref "bindings-drf-sc-for-any-race-measure"}[*DRF-SC for any race measure*]. *Source:* the
graph-level step of RC11's DRF-SC, which shows that the union of program order and communication is
acyclic in a consistent execution whose races are all between SC accesses: each of its edges is in
happens-before or between two SC accesses, and happens-before between two SC accesses is a path of
the partial SC order `psc`, which RC11 asks to be acyclic (Lahav, Vafeiadis, Kang, Hur and Dreyer,
2017, §8, Theorem 4).

*Changed:* five laws of any order races are measured with, and of an order among the events that may
conflict unordered without a race, in place of RC11's happens-before and `psc`
({name}`FVM.Memory.Binding.DrfLaws`); and the step from one graph to a program as two hypotheses,
graph-level DRF-SC of the model under the measure and a race witness for the program
({name}`FVM.Memory.Binding.GraphProg.drf_sc_of_witness`).

{ref "bindings-race-freedom-by-program-order"}[*Race freedom by program order*]. *Source:* DRF-SC:
a program whose conflicting accesses are all ordered has only sequentially consistent executions
(Adve and Hill, 1990); and SC per location, herd's uniproc condition
`acyclic (po|loc ∪ rf ∪ co ∪ fr)` (Alglave, Maranget and Tautschnig, 2014).

*Changed:* the order is program order, thread creation, joins and barriers included. The model's
part is one obligation, communication along program order on the graphs race-free by program order
({name}`FVM.Concurrency.Graph.CommPo`), which SC per location gives; from it, each read has one
source, fixed by the event set ({name}`FVM.Concurrency.Graph.rf_eq_of_shape`).

{ref "bindings-time-stamped-executions"}[*Time-stamped executions*]. *Source:* the valid executions
of WebAssembly's memory model: events carry time stamps in a total order, inside which lies a
happens-before order given with the execution; each read takes each byte from one write, under
happens-before consistency (the read does not happen before the write, the write happens before the
read if the two synchronise, and no write of that byte comes between them in happens-before) and a
condition on the last sequentially consistent write visible to it; there is no coherence order; and
a valid execution with no data race is sequentially consistent (Watt, Rossberg and Pichon-Pharabod,
2019, Fig. 16 and Prop. 6.1).

*Changed:* over any events and locations, with any symmetric and transitive relation of
synchronising pairs in place of the sequentially consistent accesses
({name}`FVM.Memory.Binding.StampedExec`); a read that is not racing, as the race rule counts racing
reads, takes the latest write before it in the time stamps' order
({name}`FVM.Memory.Binding.StampedExec.read_tot_latest`); and an execution whose data races are all
at locations a language exempts is sequentially consistent at every other location
({name}`FVM.Memory.Binding.StampedExec.drf_sc_except`).

{ref "bindings-from-the-pool-logic-to-drf-sc"}[*Race freedom from ownership*]. *Source:* the race
freedom of concurrent separation logic: a valid, well-formed specification makes its program
race-free from every state that satisfies its precondition with the resource invariants, races
showing in the semantics as an abort, so every provable program is race-free (Brookes, 2007,
Theorem 28 and Corollary 29).

*Changed:* proved for the pool logic, whose one shared resource surrounds every atomic step: on
configurations, from a condition on the accesses each step logs
({name}`FVM.Concurrency.PSpec.race_free`); and on the graph of a run under RC11's happens-before,
which needs the guard discipline, since the logic reads the shared resource as a sequentially
consistent memory would ({name}`FVM.Concurrency.PSpec.race_free_graph_modes`).

# Memory products
%%%
tag := "credits-memory-products"
number := false
htmlSplit := .never
%%%

{ref "memory-products-one-lens-onto-two-memories"}[*One lens onto two memories*]. *Source:* the
lens sum of Foster, Zeyda and Woodcock (2016), which the pair of lenses
({name}`FVM.Memory.Lens.pair`) follows.

*Changed:* FVM states the pair over its own disjoint lenses ({name}`FVM.Memory.LensDisjoint`), with
commuting writes as a second hypothesis, and lifts local triples through it to the product model.

{ref "memory-products-the-product-model"}[*The product model*]. *Source:* the disjoint union of
heaps in separation logic, under which a memory made of two separate memories is owned and framed
apart (O'Hearn, Reynolds and Yang, 2001).

*Changed:* the two memories are two memory models of any kind, each with its own cells, records and
errors, and their product ({name}`FVM.Memory.MemModel.prod`) is a memory model whose laws hold when
they hold of both. A request runs on its own model's component and keeps the other, and each error
keeps the kind its own model gives it.

# Synchronisation objects
%%%
tag := "credits-synchronisation-objects"
number := false
htmlSplit := .never
%%%

The library {ref "sync-objects"}[Synchronisation objects] models each object as its specification
states it, except where *Changed* says.

{ref "sync-objects-the-mutex"}[*The mutex and the condition variable*] (see also
{ref "sync-objects-the-condition-variable"}[The condition variable]). *Source:* POSIX threads:
`pthread_mutex_t` of the types `PTHREAD_MUTEX_DEFAULT`, `PTHREAD_MUTEX_NORMAL` and
`PTHREAD_MUTEX_ERRORCHECK`, and `pthread_cond_t` (POSIX). Every edition since 2008 lets an
implementation map the default type to one of the other types (`pthread_mutexattr_settype`). Where
it maps to none, a relock and an unlock by a thread that does not hold the mutex are undefined; the
2024 edition says so in `pthread_mutex_lock`'s table, as the 2018 edition does. The same table
gives the normal type's deadlock at a relock and the error-checking type's returned errors, which
the ERRORS sections of `pthread_mutex_lock` and `pthread_mutex_unlock` name `EDEADLK` and `EPERM`.
A condition wait by a thread that does not hold the mutex returns `EPERM` for an error-checking
mutex, and is undefined for every mutex that is neither error-checking nor robust
(`pthread_cond_wait`). The language gives each mutex its type ({name}`FVM.SyncObjects.MutexKind`),
the default type unless it says otherwise. A signal unblocks "at least one" of the blocked threads
in POSIX (`pthread_cond_signal`), and one of them in C23 (`cnd_signal`), C++ (`notify_one`) and
Rust (`Condvar::notify_one`).

The kind that checks no owner ({name}`FVM.SyncObjects.MutexKind.unchecked`) is glibc's adaptive
type (`PTHREAD_MUTEX_ADAPTIVE_NP`), which POSIX's table of types does not name. Its source is glibc
2.35's code (glibc), with the accesses to the owner field and the count of holders in the order
that Ubuntu 22.04's build runs them. Its lock and unlock check no owner
(`nptl/pthread_mutex_lock.c:133-155`, `nptl/pthread_mutex_unlock.c:61-72, 92-94`). The library
keeps glibc's owner field, which a lock asserts clear and sets and a release clears
(`nptl/pthread_mutex_lock.c:155, 170`, `nptl/pthread_mutex_unlock.c:62`). It keeps glibc's count
of holders too, which a lock adds one to and a destruction reads
(`nptl/pthread_mutex_lock.c:171-172`, `nptl/pthread_mutex_destroy.c:31-34`). A condition wait's
release clears the owner field, and its retake asserts it clear and sets it, both leaving the count
(`nptl/pthread_cond_wait.c:419, 607`, `nptl/pthread_mutex_cond_lock.c:20`). glibc's normal type
runs the same unlock, trylock and wait (`nptl/pthread_mutex_unlock.c:57-72`,
`nptl/pthread_mutex_trylock.c:69-81`), its lock differing only by the adaptive type's spin
(`nptl/pthread_mutex_lock.c:136-153`).

*Changed:* each call is a protocol over the atomic operations that a language instance supplies,
each step at most one access ({name}`FVM.SyncObjects.Mutex.lock`,
{name}`FVM.SyncObjects.Cond.wait`). For POSIX's three types, what POSIX leaves undefined (locking
a mutex the thread holds, unlocking one it does not hold, waiting without holding the mutex, using
a destroyed object) is undefined behaviour of the run, the default type taking the undefined
reading, which covers each type the default may behave as.

The kind that checks no owner gives glibc 2.35's answers
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]), also where
POSIX leaves a call undefined and glibc answers it: a condition wait by a thread that does not hold
the mutex runs, where `pthread_cond_wait` leaves it undefined, and destroying a locked mutex, or one
that a condition wait of another thread uses, returns `EBUSY`, or `0` once its count of holders is
`0` (as after a wait by a thread that did not hold the mutex has retaken it). It deviates from
glibc in two places ({ref "sync-objects-limits-of-the-objects"}[Limits in Synchronisation
objects]): any use of a destroyed mutex is undefined behaviour, where glibc answers `EINVAL`, or
`0` to a second destruction; and a condition wait whose check of the binding finds another mutex's
name, or none yet, is outside the model (`unsupported`), where glibc checks no binding and runs it.
Under this kind a relock blocks until another thread releases the mutex, for good when none does,
and an unlock by a thread that does not hold the mutex releases it and returns `0`. A language that
gives glibc's normal type this kind replaces POSIX's undefined behaviour for that unlock of a
normal mutex with glibc's answer.

The threads blocked on a condition variable lie in a queue of the wait queue, which a wait enters
in the step that releases the mutex; a signal wakes one of them, which the signalling thread's
oracle picks, a broadcast every one, and a spurious wake-up is the waiter's choice before it enters
the queue. The counter that a signal changes has 32 bits and moves
by `2`, and a signal that wraps it is outside the model, so that signals alone never bring the
counter back to a waiter's record. A condition variable counts its waiters until each
returns, and keeps the counter at which its latest waiter's wait began: a destruction that finds
waiters counted is undefined when the counter still equals that record, the latest waiter being
blocked or about to block, and so is a wait with another mutex when the record equals the counter
that the wait read at its start; both are outside the model otherwise, where POSIX defines some of
these cases.

Initialising a free mutex that no wait uses, or a condition variable with no waiter, that is
initialised already is not undefined behaviour of the protocols; initialising a mutex that a thread
holds is, once the holder unlocks it without having locked it again (an error-checking mutex's
unlock, or condition wait, returns `EPERM` instead), and so is initialising an
object that a wait uses, once a waiter leaves its count, unless a destruction that found the count
zeroed came first, after which a waiter that a signal woke before the destruction, or that woke
spuriously, is outside the model when it leaves, and one in the queue stays blocked. Using an object
never initialised takes its words at face value, and a copy, whose locking, unlocking or destruction
POSIX leaves undefined (XSH 2.9.9), works as an object of its own. A language may keep a registry of
initialised objects, which reports most of these misuses at the call
({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects]).
Destroying a mutex that a blocked thread is locking, once its holder has released it, is undefined
only on the runs where that thread retries.

{ref "sync-objects-the-guard-of-a-one-time-initialisation"}[*The guard of a one-time
initialisation*]. *Source:* the 64-bit guard of the Itanium C++ ABI, §2.8, and its calls
`__cxa_guard_acquire`, `__cxa_guard_release` and `__cxa_guard_abort`, §3.3.3 (Itanium C++ ABI);
C++'s rule that an initialisation re-entered recursively is undefined behaviour, \[stmt.dcl\]
paragraph 4 of C++20 (C++20).

*Changed:* claiming the initialisation writes the initialising thread's owner word into the guard
({name}`FVM.SyncObjects.Guard.claim`), so a recursive initialisation is found and reported as
undefined behaviour.

{ref "sync-objects-the-wait-queue"}[*The wait queue*]. *Source:* WebAssembly's threads proposal:
`memory.atomic.wait32`, `wait64` and `notify`, whose waits are not woken spuriously, and the wait
queue of each location in its memory model, from whose head a notify wakes as many waiters as it
can, up to its count, and whose operations on one location are totally ordered by happens-before
(WebAssembly threads); in WebAssembly's web embedding a wait is ECMAScript's `Atomics.wait`, whose
DoWait reads the word inside the critical section of the address's waiter list and leaves it on
the not-equal path too, each entry into that critical section synchronising with the last leave
of it (ECMA-262); the futex's `FUTEX_WAIT`, whose load, comparison and start of sleep are
atomic and whose return of `0` may be a spurious wake-up, and `FUTEX_WAKE`, which gives no
guarantee about which waiters it wakes (futex); the atomic waits and notifications of C++20, whose
waits may be unblocked spuriously and whose `notify_one` unblocks at least one eligible wait, if
any (C++20).

*Changed:* the three are one object whose rules are parameters
({name}`FVM.SyncObjects.QueueParams`). A wait that finds another value is a queue event under
{name FVM.SyncObjects.QueueParams.syncOnMismatch}`syncOnMismatch`, which
{name}`FVM.SyncObjects.QueueParams.ordered` sets, as `Atomics.wait` orders it.
WebAssembly's happens-before between the queue events of a location is made of ghost updates,
updates of a word per location that the language makes around each queue event
({name}`FVM.SyncObjects.QueueOps.ghost`) and may prove placed where the rules say
({name}`FVM.SyncObjects.QueueOps.SyncSpec`). A timeout is the scheduler's choice of when a timed
wait's second step runs, its length ignored, and a woken thread returns at its own next step rather
than right after the notify, before any other queue event of its location. A C++20 notify of one may
wake any waiter, eligible or not: a waiter left queued may still leave as a spurious wake-up, so
every run of C++20 remains one.

{ref "sync-objects-the-allocators-synchronisation"}[*The allocator's synchronisation*]. *Source:*
C11's rule for the memory management functions, under which a call to `free` or `realloc` that
deallocates a region "synchronizes with any allocation call that allocates all or part of the
region", §7.22.3, paragraph 2 (C11); C++20's, under which each deallocation of a unit of storage
"shall happen before \[…\] the next allocation (if any)" of it, \[new.delete.dataraces\] (C++20).

*Changed:* the rule asks the run for a read of the freed block's end by the reusing allocation,
before the event that marks it, and leaves whether that read synchronises to the language's memory
model; it is judged on the graph of each prefix of a run, as a reuse rule of the judgement of
address reuse ({name}`FVM.SyncObjects.allocatorRule`).

# GPU kernel launches
%%%
tag := "credits-gpu-kernel-launches"
number := false
htmlSplit := .never
%%%

{ref "gpu-kit-the-arrival-key"}[*The dynamic instance of a barrier call*] (see also
{ref "gpu-kit-counting-iterations"}[Counting iterations]). *Source:* the barrier variables of the
interleaving semantics of GPU kernels of Collingbourne, Donaldson, Ketema and Qadeer (2013, §3.2):
each thread has a counter per loop, set to zero, incremented each time the thread reaches the loop's
header and reset to zero on exit from the loop, and a variable naming the barrier it is at; threads
at a barrier whose variables disagree are a barrier divergence.

*Changed:* the paper presents GPU kernels without procedures; here each activation keeps its own
counts, and the dynamic instance lists the thread's frames. A count is the number of loop-closing
jumps since the activation last entered the loop, reset on the way in rather than on exit. The
language chooses the layout of a frame, and {name}`FVM.GpuKit.flatKey` makes one arrival key of the
list, which the strict barrier compares at each arrival of a phase.

# Operating system
%%%
tag := "credits-operating-system"
number := false
htmlSplit := .never
%%%

{ref "os-objects-and-kernel-locations"}[*Kernel locations and how a call touches them*] (see also
{ref "os-kernel-critical-sections"}[Kernel critical sections]). *Source:* the kernel's objects of a
process, the locations at which its code orders the system calls of two threads, how and in which
order that code touches each, and its system calls, from Linux's code at version 6.18.66; the
classes of those accesses, from its memory model, `Documentation/atomic_t.txt` and
`Documentation/memory-barriers.txt` (Linux).

*Changed:* each location is one word, and each access one of four touches at one of C11's
orderings ({name}`FVM.OS.Touch`): a lock is an acquire read and a release write of its word, and a
value-returning atomic is a relaxed update between two sequentially consistent fences. A word that
some access reads relaxed inside an update is drawn, every access of it drawing its source; every
other word's stores follow its version ({name}`FVM.OS.Word.drawn`). A call runs as sections whose
touches read, update at most once, then write ({name}`FVM.OS.Spec`).

# Original to FVM
%%%
tag := "credits-original-to-fvm"
number := false
htmlSplit := .never
%%%

For the following nine ideas, no earlier source was found. They are listed so that a reader does
not search for one, and so that a reviewer sees where FVM departs from the work credited in this
chapter.

{ref "machine-layer-why-the-machine-equals-the-big-step"}[*One frame semantics, two equal
semantics*]. The big step {name}`FVM.callBig` and the machine {name}`FVM.runM` are both derived
from one frame semantics, and proved equal once for every frame semantics
({name}`FVM.runM_eq_denM`); over the trace base, when the primitives never diverge, the machine
is also the run of an event step ({name}`FVM.SemT.runM_run_eq`). CompCert defines the big step and
the machine of Clight separately, and relates them in one direction; the functional correspondence
derives one from the other by transforming a program.

{ref "logic-layer-jumps-as-exceptions"}[*A control-flow graph as one loop over jumps as
exceptions*]. {name}`FVM.runBM` runs a control-flow graph as {name}`FVM.iter` of a step that runs
one block, where a jump is an exception that carries its target and arguments. So the Floyd rules
for control-flow graphs are the rules for {name}`FVM.iter`, with the cut map as the postcondition
of the jumps.

{ref "machine-layer-time-travel"}[*A class of outcomes as any behaviour against the same outcomes as
exceptions*]. On every specification that excludes some behaviour, "every behaviour, with the
outcomes of the class read as any behaviour, meets the specification" is equivalent to "no run
reaches an outcome of the class, and every run meets the specification"
({name}`FVM.behAny_iff_exc`). So such a specification is proved with these outcomes as exceptions,
and a proof never meets time travel.

{ref "bases-the-trace-base-t"}[*The trace base, and one divergence postcondition on the whole
trace*] (see also {ref "bases-four-divergence-postconditions"}[Four divergence postconditions]). The
trace base {name}`FVM.T`, a run that halted with its finite trace or a run with a partial stream
that may have gaps, ordered index by index, is a base with every type class of the layers, whose
least fixpoint keeps the trace of a run that never ends. On traces without gaps, its order is that
of terminated lazy lists ({ref "credits-the-trace-layer"}[The trace layer]). One divergence
postcondition on that trace ({name}`FVM.DivPost`) chooses between partial correctness, total
correctness, eventful divergence and a predicate on every event.

{ref "trace-layer-the-per-activation-rule"}[*Silent divergence of the run and of one activation*]
(see also {ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps]).
The absence of silent divergence of the run is a weakest precondition, proved with a measure
({name}`FVM.TStep.not_reachesSilentDiv_iff_wp`). That of one activation is a property of the step
sequence, under either reading of the excuse, which the per-activation rule proves one activation at
a time ({name}`FVM.TStep.activation_ok`).

{ref "effects-layer-internal-choices-and-environment-answers"}[*Two oracles, read by index*] (see
also {ref "choice-layer-two-oracles-in-a-refinement"}[Two oracles in a refinement]). A semantics
reads its internal choices and the answers of the outside world from two oracles, each through a
counter in the state ({name}`FVM.Orc`, {name}`FVM.choose`). Proofs quantify over both, while a
refinement lets the source pick its own internal oracle and shares the environment oracle. The works
credited in {ref "credits-the-effects-layer"}[The effects layer] each use a single oracle, for a
single purpose.

{ref "choice-layer-decoders"}[*Decoders, with specifications over the allowed values*]. Every shape
of choice is one command that reads an oracle, followed by a decoder of the answer into its allowed
set, or by a branch on the answer ({name}`FVM.decode`). The specification of the choice asks the
postcondition of every allowed value. It is sound when the decoder lands in the set
({name}`FVM.decode_spec`); when the decoder is onto the set and the postcondition does not read the
oracles, it asks no more than correctness at every oracle ({name}`FVM.decode_complete_wp`).

{ref "choice-layer-refinement-through-calls"}[*Refinement through calls by the machine*]. Two frame
semantics whose primitives refine, those of the source relocatable, have calls that refine, at any
depth of recursion ({name}`FVM.SemM.refines_callBig`). The proof has no fixpoint argument of its
own: the machine equals the big step, and loop congruence applies to the two machines. Vellvm
proves call congruence through `interp_mrec`.

{ref "choice-layer-the-side-condition-on-the-source"}[*Relocation of the source*]. A program is
relocatable when its run depends on the internal oracle only through the answers at the indices it
consumes, and a run that halts ends with its internal counter at or after its start counter
({name}`FVM.SemM.Reloc`). It is the side condition, on the source, of congruence, reflexivity and
the converse of behaviour-set inclusion. In sampling semantics, each run consumes its random draws
from the start of a trace, so a run that consumes a prefix runs the same when more draws follow, by
construction (Borgström, Dal Lago, Gordon and Szymczak, 2016). FVM reads by a counter that a program
can also set, so relocation is a property to prove, closed under bind, loops and calls.

# References
%%%
tag := "credits-references"
number := false
htmlSplit := .never
%%%

The list is in alphabetical order of first author, or of name for software. Software is given
with the revision whose code was read. A few classic papers were not
available online: Park (1969), Bekić (1969), Elgot (1975), Hoare (1971), and Clint and Hoare
(1972). For those, only the bibliographic data and secondary accounts were checked, and so for
Lamport (1977) and Lehmann, Pnueli and Stavi (1981), which were not read.

- M. Abadi, L. Lamport. "The Existence of Refinement Mappings". Theor. Comput. Sci.
  82(2):253–284, 1991.
  [doi:10.1016/0304-3975(91)90224-P](https://doi.org/10.1016/0304-3975%2891%2990224-P). Machine
  closure, read in the version of 1988 on Lamport's page.
- S. V. Adve, M. D. Hill. "Weak Ordering—A New Definition". ISCA 1990, pp. 2–14.
  [doi:10.1145/325164.325100](https://doi.org/10.1145/325164.325100). Data-race-free-0,
  Definitions 2 and 3.
- M. S. Ager, D. Biernacki, O. Danvy, J. Midtgaard. "A Functional Correspondence between
  Evaluators and Abstract Machines". PPDP 2003, pp. 8–19.
  [doi:10.1145/888251.888254](https://doi.org/10.1145/888251.888254).
- A. V. Aho, M. S. Lam, R. Sethi, J. D. Ullman. Compilers: Principles, Techniques, and Tools,
  2nd edition. Addison-Wesley, 2006. Natural loops, §9.6.6.
- J. Alglave, L. Maranget, M. Tautschnig. "Herding Cats: Modelling, Simulation, Testing, and
  Data Mining for Weak Memory". ACM Trans. Program. Lang. Syst. 36(2), 2014, article 7.
  [doi:10.1145/2627752](https://doi.org/10.1145/2627752). Candidate executions, §3; SC per
  location, §4.
- B. Alpern, F. B. Schneider. "Defining Liveness". Inf. Process. Lett. 21(4):181–185, 1985.
  [doi:10.1016/0020-0190(85)90056-0](https://doi.org/10.1016/0020-0190%2885%2990056-0).
- J. W. de Bakker, D. S. Scott. "A Theory of Programs". Unpublished manuscript, IBM Seminar, Vienna,
  August 1969.
- A. Banerjee, D. A. Naumann, M. Nikouei. "A Logical Analysis of Framing for Specifications with
  Pure Method Calls". ACM Trans. Program. Lang. Syst. 40(2), 2018, article 6.
  [doi:10.1145/3174801](https://doi.org/10.1145/3174801). Read effects, p. 6:8. An earlier
  version, by Banerjee and Naumann, is in VSTTE 2014, LNCS 8471, pp. 3–20.
- M. Batty, A. F. Donaldson, J. Wickerson. "Overhauling SC Atomics in C11 and OpenCL". POPL
  2016, pp. 634–648. [doi:10.1145/2837614.2837637](https://doi.org/10.1145/2837614.2837637).
- M. Batty, S. Owens, S. Sarkar, P. Sewell, T. Weber. "Mathematizing C++ Concurrency". POPL 2011,
  pp. 55–66. [doi:10.1145/1926385.1926394](https://doi.org/10.1145/1926385.1926394).
- H. Bekić. "Definable Operations in General Algebras, and the Theory of Automata and Flowcharts".
  IBM Laboratory Vienna, 1969. Printed in C. B. Jones (ed.), Programming Languages and Their
  Definition, LNCS 177, Springer, 1984, pp. 30–55.
  [doi:10.1007/BFb0048939](https://doi.org/10.1007/BFb0048939).
- N. Benton, A. Kennedy, M. Hofmann, L. Beringer. "Reading, Writing and Relations: Towards
  Extensional Semantics for Effect Analyses". APLAS 2006, LNCS 4279, pp. 114–130.
  [doi:10.1007/11924661\_7](https://doi.org/10.1007/11924661_7). Lemma 9, "No reads".
- J. Berdine, C. Calcagno, P. W. O'Hearn. "Symbolic Execution with Separation Logic". APLAS 2005,
  LNCS 3780, pp. 52–68. [doi:10.1007/11575467\_5](https://doi.org/10.1007/11575467_5).
- A. Betts, N. Chong, A. F. Donaldson, S. Qadeer, P. Thomson. "GPUVerify: A Verifier for GPU
  Kernels". OOPSLA 2012, pp. 113–132.
  [doi:10.1145/2384616.2384625](https://doi.org/10.1145/2384616.2384625). Barrier divergence.
- S. L. Bloom, Z. Ésik. Iteration Theories. EATCS Monographs on Theoretical Computer Science,
  Springer, 1993. [doi:10.1007/978-3-642-78034-9](https://doi.org/10.1007/978-3-642-78034-9).
- H.-J. Boehm, S. V. Adve. "Foundations of the C++ Concurrency Memory Model". PLDI 2008,
  pp. 68–78. [doi:10.1145/1375581.1375591](https://doi.org/10.1145/1375581.1375591). Theorems 7.1
  and 8.1.
- H.-J. Boehm, O. Giroux, V. Vafeiadis. "Weaken Release Sequences". C++ standards committee
  paper P0982R1, 2018-11-06, at [wg21.link/p0982r1](https://wg21.link/p0982r1).
- J. Borgström, U. Dal Lago, A. D. Gordon, M. Szymczak. "A Lambda-Calculus Foundation for Universal
  Probabilistic Programming". ICFP 2016, 33–46. Long version arXiv:1512.08990 (v5), §3.1, Lemmas
  15–19: a run that consumes a prefix of the trace runs the same on a longer trace.
- R. Bornat, C. Calcagno, P. O'Hearn, M. Parkinson. "Permission Accounting in Separation Logic".
  POPL 2005, pp. 259–270. [doi:10.1145/1040305.1040327](https://doi.org/10.1145/1040305.1040327).
- S. Boutin. "Using Reflection to Build Efficient and Certified Decision Procedures". TACS 1997,
  LNCS 1281, pp. 515–529. [doi:10.1007/BFb0014565](https://doi.org/10.1007/BFb0014565).
- J. Boyland. "Checking Interference with Fractional Permissions". SAS 2003, LNCS 2694,
  pp. 55–72. [doi:10.1007/3-540-44898-5\_4](https://doi.org/10.1007/3-540-44898-5_4).
- R. P. Brent. "An Improved Monte Carlo Factorization Algorithm". BIT 20(2):176–184, 1980.
  [doi:10.1007/BF01933190](https://doi.org/10.1007/BF01933190).
- S. Brookes. "A Semantics for Concurrent Separation Logic". Theor. Comput. Sci.
  375(1–3):227–270, 2007.
  [doi:10.1016/j.tcs.2006.12.034](https://doi.org/10.1016/j.tcs.2006.12.034). Theorem 28 and
  Corollary 29: provable programs are race-free.
- C++. The working draft of the C++ standard, section 6.10.2.3, "Forward progress"
  (`[intro.progress]`), at [eel.is/c++draft](https://eel.is/c++draft/intro.progress), read on
  2026-11-04; and \[thread.condition.condvar\], paragraph 5: `notify_one` "unblocks one of those
  threads", at
  [eel.is/c++draft/thread.condition.condvar](https://eel.is/c++draft/thread.condition.condvar), read
  on 2026-11-24.
- C++ N5054. The working draft N5054 of the C++ standard, 2026-07-16, at
  [wg21.link/n5054](https://wg21.link/n5054): its memory model (the `cplusplus/draft` repository
  at `n5054`).
- C++20. The C++20 working draft N4861, \[stmt.dcl\] (8.8), paragraph 4: "If
  control re-enters the declaration recursively while the variable is being initialized, the
  behavior is undefined", for a block-scope variable with static storage duration. At
  [timsong-cpp.github.io/cppwp/n4861/stmt.dcl](https://timsong-cpp.github.io/cppwp/n4861/stmt.dcl),
  read on 2026-11-18. The sentence is paragraph 3 from C++23 (N4950) on. Also \[atomics.wait\]
  (31.6), which says when a wait is eligible to be unblocked by a notification, at
  [cppwp/n4861/atomics.wait](https://timsong-cpp.github.io/cppwp/n4861/atomics.wait), and
  \[atomics.types.operations\], the effects of `atomic`'s `wait`, `notify_one` and `notify_all`,
  at
  [atomics.types.operations](https://timsong-cpp.github.io/cppwp/n4861/atomics.types.operations),
  both read on 2026-11-22. And \[new.delete.dataraces\] (17.6.2.4), on the data races of the
  allocation and deallocation functions, at
  [cppwp/n4861/new.delete.dataraces](https://timsong-cpp.github.io/cppwp/n4861/new.delete.dataraces)
  (read on 2026-11-23).
- C11. ISO/IEC 9899:2011, the C standard, §6.8.5, "Iteration statements", paragraph 6: an
  iteration statement that may be assumed to terminate; §7.17.3, "Order and consistency": the
  memory orders;
  §7.22.3, "Memory management functions", paragraph 2: the synchronisation of a deallocation with
  the allocations of its region, read in the committee draft N1570 on 2026-11-23.
- C23. ISO/IEC 9899:2024, the C standard, §7.28.3.4, "The `cnd_signal` function": it "unblocks one
  of the threads that are blocked on the condition variable", read in the working draft N3220 on
  2026-11-24.
- CakeML. [CakeML/cakeml](https://github.com/CakeML/cakeml), revision `0f1aca39`: the oracle of
  the foreign-function interface, in `semantics/ffi/ffiScript.sml`.
- C. Calcagno, P. W. O'Hearn, H. Yang. "Local Action and Abstract Separation Logic". LICS 2007,
  pp. 366–378. [doi:10.1109/LICS.2007.30](https://doi.org/10.1109/LICS.2007.30). Abstract
  Separation Logic.
- G. Cantor. "Ein Beitrag zur Mannigfaltigkeitslehre". J. reine angew. Math. 84:242–258, 1878.
  [doi:10.1515/crelle-1878-18788413](https://doi.org/10.1515/crelle-1878-18788413). §8, read in
  English translation.
- Q. Carbonneaux, J. Hoffmann, T. Ramananandro, Z. Shao. "End-to-End Verification of Stack-Space
  Bounds for C Programs". PLDI 2014.
  [doi:10.1145/2594291.2594301](https://doi.org/10.1145/2594291.2594301). Quantitative CompCert.
- E. Clarke, D. Kroening, F. Lerda. "A Tool for Checking ANSI-C Programs". TACAS 2004, LNCS 2988,
  pp. 168–176.
  [doi:10.1007/978-3-540-24730-2\_15](https://doi.org/10.1007/978-3-540-24730-2_15). CBMC.
- M. Clint, C. A. R. Hoare. "Program Proving: Jumps and Functions". Acta Informatica
  1(3):214–224, 1972. [doi:10.1007/BF00288686](https://doi.org/10.1007/BF00288686).
- Coinductive. A. Lochbihler, with contributions from J. Hölzl. "Coinductive". Archive of Formal
  Proofs, 2010,
  [isa-afp.org/entries/Coinductive.html](https://www.isa-afp.org/entries/Coinductive.html). The
  theory `TLList_CCPO`, "Ccpo structure for terminated lazy lists", read in
  [isabelle-prover/mirror-afp-devel](https://github.com/isabelle-prover/mirror-afp-devel) at
  revision `92f4c4df`, under `thys/Coinductive/`.
- P. Collingbourne, A. F. Donaldson, J. Ketema, S. Qadeer. "Interleaving and Lock-Step Semantics
  for Analysis and Verification of GPU Kernels". ESOP 2013, LNCS 7792.
  [doi:10.1007/978-3-642-37036-6\_16](https://doi.org/10.1007/978-3-642-37036-6_16). Barrier
  variables, §3.2.
- CompCert. [AbsInt/CompCert](https://github.com/AbsInt/CompCert), version 3.18, revision
  `e276a3f8`: Clight's states in `cfrontend/Clight.v`, `eval_funcall_steps` in
  `cfrontend/ClightBigstep.v`; the behaviours of a program and the corollary
  `backward_simulation_same_safe_behavior` in `common/Behaviors.v`; `star`, `forever`,
  `forever_silent` and `forever_reactive` in `common/Smallstep.v`; the deterministic external
  world `world` in `common/Determinism.v`; and the assertions `massert`, with `m_invar`, and the
  rules `store_rule`, `alloc_rule` and `free_parallel_rule` in `common/Separation.v`.
- K. D. Cooper, T. J. Harvey, K. Kennedy. "A Simple, Fast Dominance Algorithm". Technical Report
  TR-06-33870, Department of Computer Science, Rice University, 2006.
  [hdl:1911/96345](https://hdl.handle.net/1911/96345).
- Dat3M. [hernanponcedeleon/Dat3M](https://github.com/hernanponcedeleon/Dat3M), revision
  `b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8` (2026-09-24): `cat/rc11.cat`, `cat/sc.cat`,
  `cat/c11.cat`, the C litmus front end (`VisitorLitmusC.java`, `VisitorC11.java`), whose events
  `scripts/litmus/litmus_c.py` gives each access, one sentence of `AssumeSolver.java`, quoted in
  `scripts/litmus/dat3m.py`, and its C11 litmus tests, under `litmus/C11/`. Its code and cat files
  are under the MIT licence, but for `cat/rc11.cat`, whose definitions are herdtools7's (below,
  under CeCILL-B); its litmus tests are under the CeCILL-B licence (`litmus/LICENSE`;
  `fvm/LICENSES/CeCILL-B.txt`).
- E. W. Dijkstra. "Guarded Commands, Nondeterminacy and Formal Derivation of Programs". Commun.
  ACM 18(8):453–457, 1975. [doi:10.1145/360933.360975](https://doi.org/10.1145/360933.360975).
- T. Dinsdale-Young, L. Birkedal, P. Gardner, M. Parkinson, H. Yang. "Views: Compositional
  Reasoning for Concurrent Programs". POPL 2013, pp. 287–300.
  [doi:10.1145/2429069.2429104](https://doi.org/10.1145/2429069.2429104). Views; Property G,
  "Axiom Soundness".
- ECMA-262. ECMAScript Language Specification, the living draft at
  [tc39.es/ecma262](https://tc39.es/ecma262/), read on 2026-11-24: §25.4.3.6
  EnterCriticalSection, §25.4.3.7 LeaveCriticalSection and §25.4.3.14 DoWait (`Atomics.wait`).
- C. C. Elgot. "Monadic Computation and Iterative Algebraic Theories". Logic Colloquium '73,
  Studies in Logic and the Foundations of Mathematics 80, North-Holland, 1975, pp. 175–230.
  [doi:10.1016/S0049-237X(08)71949-9](https://doi.org/10.1016/S0049-237X%2808%2971949-9).
- C. J. Fidge. "Timestamps in Message-Passing Systems That Preserve the Partial Ordering".
  Australian Computer Science Communications 10(1):56–66, 1988. Vector clocks.
- R. W. Floyd. "Assigning Meanings to Programs". Mathematical Aspects of Computer Science, Proc.
  Symposia in Applied Mathematics 19, AMS, 1967, pp. 19–32.
  [doi:10.1090/psapm/019/0235771](https://doi.org/10.1090/psapm/019/0235771).
- S. Flur, S. Sarkar, C. Pulte, K. Nienhuis, L. Maranget, K. E. Gray, A. Sezgin, M. Batty,
  P. Sewell. "Mixed-size Concurrency: ARM, POWER, C/C++11, and SC". POPL 2017, pp. 429–442.
  [doi:10.1145/3009837.3009839](https://doi.org/10.1145/3009837.3009839).
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce, A. Schmitt. "Combinators for
  Bidirectional Tree Transformations: A Linguistic Approach to the View-Update Problem". ACM Trans.
  Program. Lang. Syst. 29(3), 2007, article 17.
  [doi:10.1145/1232420.1232424](https://doi.org/10.1145/1232420.1232424). First at POPL 2005.
- S. Foster, F. Zeyda, J. Woodcock. "Unifying Heterogeneous State-Spaces with Lenses". ICTAC 2016,
  LNCS 9965. [doi:10.1007/978-3-319-46750-4\_17](https://doi.org/10.1007/978-3-319-46750-4_17).
- futex. The Linux man-pages, release 6.19:
  [`FUTEX_WAIT(2const)`](https://man7.org/linux/man-pages/man2/FUTEX_WAIT.2const.html) and
  [`FUTEX_WAKE(2const)`](https://man7.org/linux/man-pages/man2/FUTEX_WAKE.2const.html), read on
  2026-11-22.
- V. Gladshtein, G. Pîrlea, Q. Zhao, V. Kurin, I. Sergey. "Foundational Multi-Modal Program
  Verifiers". Proc. ACM Program. Lang. 10 (POPL), 2026, article 77.
  [doi:10.1145/3776719](https://doi.org/10.1145/3776719). Loom; code:
  [verse-lab/loom](https://github.com/verse-lab/loom), revision `78928ab`.
- glibc. The GNU C Library, release 2.35, tag `glibc-2.35`: `nptl/pthread_mutex_lock.c`,
  `nptl/pthread_mutex_unlock.c`, `nptl/pthread_mutex_trylock.c`, `nptl/pthread_mutex_destroy.c`,
  `nptl/pthread_mutex_init.c`, `nptl/pthread_mutex_cond_lock.c`, `nptl/pthread_cond_wait.c`,
  `sysdeps/nptl/lowlevellock.h` and `sysdeps/x86/nptl/bits/struct_mutex.h`; and the order of the
  accesses to the owner field and the count of holders in Ubuntu 22.04's build, `libc6`
  `2.35-0ubuntu3` (amd64).
- P. Godefroid. Partial-Order Methods for the Verification of Concurrent Systems: An Approach
  to the State-Explosion Problem. LNCS 1032, Springer, 1996.
  [doi:10.1007/3-540-60761-7](https://doi.org/10.1007/3-540-60761-7). A revised version of the
  author's thesis, Université de Liège, 1994–1995, read at
  [patricegodefroid.github.io](https://patricegodefroid.github.io/public_psfiles/thesis.pdf):
  Definition 3.1, the sufficient condition after it, and Theorem 3.10.
- S. Goncharov, L. Schröder, C. Rauch, M. Piróg. "Unifying Guarded and Unguarded Iteration".
  FoSSaCS 2017, LNCS 10203, pp. 517–533.
  [doi:10.1007/978-3-662-54458-7\_30](https://doi.org/10.1007/978-3-662-54458-7_30).
- A. Gupta, T. A. Henzinger, R. Majumdar, A. Rybalchenko, R.-G. Xu. "Proving Non-Termination".
  POPL 2008, pp. 147–158. [doi:10.1145/1328438.1328459](https://doi.org/10.1145/1328438.1328459).
  Lasso-shaped candidate paths, from the abstract.
- M. S. Hecht, J. D. Ullman. "Characterizations of Reducible Flow Graphs". J. ACM
  21(3):367–375, 1974. [doi:10.1145/321832.321835](https://doi.org/10.1145/321832.321835).
- herdtools7. [herd/herdtools7](https://github.com/herd/herdtools7), version 7.58: herd7 with
  its library's `rc11.cat`, `sc.cat`, `c11_simp.cat`, `riscv.cat`, `riscv-defs.cat`,
  `riscv-tso.cat`, `riscv-tso-defs.cat` and `x86tso.cat`, and diycross7; at revision
  `1ae595498c7a` (7.58+1), herd7 with `aarch64.cat` and its mixed-size variant, and the tests of
  `catalogue/aarch64-mixed/`. herdtools7 is copyright 2013-present Institut National de Recherche
  en Informatique et en Automatique and the authors (Jade Alglave, Luc Maranget), under the
  CeCILL-B licence (`fvm/LICENSES/CeCILL-B.txt`), but for files that name another holder, such as
  Arm's `aarch64.cat`, which is under the BSD-3-Clause licence.
- C. A. R. Hoare. "An Axiomatic Basis for Computer Programming". Commun. ACM 12(10):576–580, 1969.
  [doi:10.1145/363235.363259](https://doi.org/10.1145/363235.363259).
- C. A. R. Hoare. "Procedures and Parameters: An Axiomatic Approach". Symposium on Semantics of
  Algorithmic Languages, LNM 188, Springer, 1971, pp. 102–116.
  [doi:10.1007/BFb0059696](https://doi.org/10.1007/BFb0059696).
- A. Hobor, A. W. Appel, F. Zappa Nardelli. "Oracle Semantics for Concurrent Separation Logic".
  ESOP 2008, LNCS 4960, pp. 353–367.
  [doi:10.1007/978-3-540-78739-6\_27](https://doi.org/10.1007/978-3-540-78739-6_27).
- A. Hobor, C. Gherghina. "Barriers in Concurrent Separation Logic". ESOP 2011, LNCS 6602,
  pp. 276–296. [doi:10.1007/978-3-642-19718-5\_15](https://doi.org/10.1007/978-3-642-19718-5_15).
  Read in the journal version, "Barriers in Concurrent Separation Logic: Now With Tool Support!",
  Log. Methods Comput. Sci. 8(2:02), 2012, arXiv:1203.6412.
- IEEE. "IEEE Standard for Floating-Point Arithmetic". IEEE Std 754-2008, 2008.
  [doi:10.1109/IEEESTD.2008.4610935](https://doi.org/10.1109/IEEESTD.2008.4610935).
- IEEE. "IEEE Standard for Floating-Point Arithmetic". IEEE Std 754-2019, 2019.
  [doi:10.1109/IEEESTD.2019.8766229](https://doi.org/10.1109/IEEESTD.2019.8766229).
- Iris. [iris/iris](https://gitlab.mpi-sws.org/iris/iris), revision `017e6f70`: `join_handle`,
  `spawn` and `join` in `iris_heap_lang/lib/spawn.v`.
- Itanium C++ ABI. The Itanium C++ ABI, §2.8, "Initialization Guard Variables" (64 bits, the
  first byte `0` before the initialisation and `1` after it), and §3.3.3, "One-time Construction
  API": `__cxa_guard_acquire`, `__cxa_guard_release` and `__cxa_guard_abort`. At
  [itanium-cxx-abi.github.io/cxx-abi/abi.html](https://itanium-cxx-abi.github.io/cxx-abi/abi.html),
  which gives no revision number, read on 2026-11-18.
- C. B. Jones. "Tentative Steps Toward a Development Method for Interfering Programs". ACM Trans.
  Program. Lang. Syst. 5(4):596–619, 1983.
  [doi:10.1145/69575.69577](https://doi.org/10.1145/69575.69577).
- D. Kalamkar, D. Mudigere, N. Mellempudi, et al. "A Study of BFLOAT16 for Deep Learning
  Training". arXiv:1905.12322, 2019.
  [doi:10.48550/arXiv.1905.12322](https://doi.org/10.48550/arXiv.1905.12322).
- M. Kaminski, N. Francez. "Finite-Memory Automata". Theor. Comput. Sci. 134(2):329–363, 1994.
  [doi:10.1016/0304-3975(94)90242-9](https://doi.org/10.1016/0304-3975%2894%2990242-9).
- S. C. Kleene. Introduction to Metamathematics. 1952. The first recursion theorem.
- M. Kokologiannakis, O. Lahav, V. Vafeiadis. "Kater: Automating Weak Memory Model Metatheory and
  Consistency Checking". Proc. ACM Program. Lang. 7 (POPL), 2023, pp. 544–572.
  [doi:10.1145/3571212](https://doi.org/10.1145/3571212).
- M. Kokologiannakis, A. Raad, V. Vafeiadis. "Model Checking for Weakly Consistent Libraries".
  PLDI 2019, pp. 96–110. [doi:10.1145/3314221.3314609](https://doi.org/10.1145/3314221.3314609).
  GenMC; prefix-closedness, Definition 3.4, and extensibility, Definition 3.5.
- Kraken. [AeneasVerif/kraken](https://github.com/AeneasVerif/kraken), pull request 166, "Minimal
  vcgen support for x64", by Sebastian Graf, opened 2026-10-01; read at head `4989e1c`.
- A. Krauss. "Recursive Definitions of Monadic Functions". PAR 2010, EPTCS 43, pp. 1–13.
  [doi:10.4204/EPTCS.43.1](https://doi.org/10.4204/EPTCS.43.1).
- O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur, D. Dreyer. "Repairing Sequential Consistency in
  C/C++11". PLDI 2017, pp. 618–632.
  [doi:10.1145/3062341.3062352](https://doi.org/10.1145/3062341.3062352).
- L. Lamport. "How to Make a Multiprocessor Computer That Correctly Executes Multiprocess
  Programs". IEEE Trans. Comput. C-28(9):690–691, 1979.
  [doi:10.1109/TC.1979.1675439](https://doi.org/10.1109/TC.1979.1675439). Sequential consistency.
- L. Lamport. "Proving the Correctness of Multiprocess Programs". IEEE Trans. Softw. Eng.
  SE-3(2):125–143, 1977. [doi:10.1109/TSE.1977.229904](https://doi.org/10.1109/TSE.1977.229904).
- L. Lamport. "Time, Clocks, and the Ordering of Events in a Distributed System". Commun. ACM
  21(7):558–565, 1978. [doi:10.1145/359545.359563](https://doi.org/10.1145/359545.359563).
  The "happened before" relation.
- Lean. [leanprover/lean4](https://github.com/leanprover/lean4), version 4.35.0:
  `partial_fixpoint`, by Joachim Breitner; `Std.WP`, by Vladimir Gladshtein and Sebastian Graf,
  whose `src/Std/WP/Triple/SpecLemmas.lean` (`Spec.repeatM`, `Variant.ofMeasure`) Floyd's rules
  adapt; `vcgen`, by Sebastian Graf; `Float.Model`, the model of binary floating point, whose
  `src/Init/Data/Float/Model/Unpacked/` the IEEEFloat library adapts; the attribute `@[csimp]` in
  `Lean/Compiler/CSimpAttr.lean`; `Array.modifyMUnsafe` in `Init/Data/Array/Basic.lean`. The
  adapted files are Copyright (c) 2025 and 2026 Lean FRO, LLC, under the Apache License 2.0.
- D. Lehmann, A. Pnueli, J. Stavi. "Impartiality, Justice and Fairness: The Ethics of Concurrent
  Termination". ICALP 1981, LNCS 115, pp. 264–277.
  [doi:10.1007/3-540-10843-2\_22](https://doi.org/10.1007/3-540-10843-2_22).
- K. R. M. Leino, P. Müller, J. Smans. "Deadlock-Free Channels and Locks". ESOP 2010, LNCS 6012,
  pp. 407–426. [doi:10.1007/978-3-642-11957-6\_22](https://doi.org/10.1007/978-3-642-11957-6_22).
  The global wait order, §3.
- X. Leroy. "Formal Verification of a Realistic Compiler". Commun. ACM 52(7):107–115, 2009.
  [doi:10.1145/1538788.1538814](https://doi.org/10.1145/1538788.1538814).
- X. Leroy, H. Grall. "Coinductive Big-Step Operational Semantics". Inf. Comput.
  207(2):284–304, 2009. [doi:10.1016/j.ic.2007.12.004](https://doi.org/10.1016/j.ic.2007.12.004).
- S. Liang, P. Hudak, M. Jones. "Monad Transformers and Modular Interpreters". POPL 1995,
  pp. 333–343. [doi:10.1145/199448.199528](https://doi.org/10.1145/199448.199528).
- Linux. The Linux kernel's stable tree,
  [linux.git](https://git.kernel.org/pub/scm/linux/kernel/git/stable/linux.git), version 6.18.66,
  tag `v6.18.66`: its memory model, `tools/memory-model/`, and its classes of accesses,
  `Documentation/atomic_t.txt` and `Documentation/memory-barriers.txt`; the descriptor table and
  open file descriptions, `fs/file.c`; pipes, `fs/pipe.c`; the file-system context,
  `fs/fs_struct.c`; the futex queues, under `kernel/futex/`; credentials, `kernel/cred.c`; the
  objects that threads share, `kernel/fork.c`; and the system calls, under `fs/` (`read_write.c`,
  `open.c`, `stat.c`), `kernel/` (`exit.c`, `sys.c`, `time/posix-timers.c`),
  `drivers/char/random.c` and `arch/x86/entry/syscalls/syscall_64.tbl`.
- litmus-tests-riscv.
  [litmus-tests/litmus-tests-riscv](https://github.com/litmus-tests/litmus-tests-riscv), revision
  `08728edcd99c7e1819d2d4c6789df6d5299ccb69`: the tests of `tests/non-mixed-size/` and their
  recorded herd and Flat results. Copyright (c) 2017-2019 Shaked Flur, Luc Maranget (Inria), under
  the BSD-2-Clause licence (`fvm/LICENSES/litmus-tests-riscv-BSD-2-Clause.txt`).
- LLVM. The guide to undefined behaviour, `llvm/docs/UndefinedBehavior.rst`, section "Time
  Travel"; and the language reference, `llvm/docs/LangRef.md`, function attributes
  `mustprogress` and `willreturn` and the loop metadata `llvm.loop.mustprogress`; in
  [llvm/llvm-project](https://github.com/llvm/llvm-project) at tag `llvmorg-23.1.3`; the language
  reference's sections "Memory Model for Concurrent Operations" and "Atomic Memory Ordering
  Constraints" (the `unordered` ordering), at revision `c46feed9` (2026-11-12). Pull request
  [90510](https://github.com/llvm/llvm-project/pull/90510), "\[LangRef\] Try to clarify
  mustprogress wording", merged on 2024-04-30 as commit `600cae7d`.
  The language reference's section "Memory Model for Concurrent Operations", read at commit
  `a2f1d1aeb6` of the main branch (2026-11-20), whose definition of a data race and rule for a
  racing read's value the tag above does not yet have.
- A. Lochbihler, J. Hölzl. "Recursive Functions on Lazy Lists via Domains and Topologies". ITP
  2014, LNCS, pp. 341–357.
  [doi:10.1007/978-3-319-08970-6\_22](https://doi.org/10.1007/978-3-319-08970-6_22).
- A. Lööw, S. H. Park, D. Nantes-Sobrinho, S.-É. Ayoun, O. Sjöstedt, P. Gardner. "Compositional
  Symbolic Execution for the Next 700 Memory Models". Proc. ACM Program. Lang. 9 (OOPSLA2), 2025,
  article 373. [doi:10.1145/3763151](https://doi.org/10.1145/3763151). Extended version
  arXiv:2508.15576. Instance Property 2, the OX and UX frame properties of memory actions.
- N. P. Lopes, J. Lee, C.-K. Hur, Z. Liu, J. Regehr. "Alive2: Bounded Translation Validation for
  LLVM". PLDI 2021, pp. 65–79.
  [doi:10.1145/3453483.3454030](https://doi.org/10.1145/3453483.3454030). Alive2; code:
  [AliveToolkit/alive2](https://github.com/AliveToolkit/alive2), revision `defe4a4`,
  `check_refinement` in `tools/transform.cpp`.
- D. Lustig, S. Cooksey, O. Giroux. "Mixed-Proxy Extensions for the NVIDIA PTX Memory Consistency
  Model: Industrial Product". ISCA 2022, pp. 1058–1070.
  [doi:10.1145/3470496.3533045](https://doi.org/10.1145/3470496.3533045).
- D. Lustig, S. Sahasrabuddhe, O. Giroux. "A Formal Analysis of the NVIDIA PTX Memory Consistency
  Model". ASPLOS 2019, pp. 257–270.
  [doi:10.1145/3297858.3304043](https://doi.org/10.1145/3297858.3304043).
- Z. Manna, A. Pnueli. "Temporal Verification of Reactive Systems: Progress". Draft, 1996,
  [theory.stanford.edu/~zm/tvors3.html](https://theory.stanford.edu/~zm/tvors3.html). Chapter 1,
  "Response", §1.4, rule WELL-J (well-founded response under justice).
- Mathematics of Program Construction Group (Aarts, Backhouse, Boiten, Doornbos, van Gasteren,
  van Geldrop-van Eijk, Hoogendijk, Voermans, van der Woude). "Fixed-Point Calculus". Inf.
  Process. Lett. 53(3):131–136, 1995.
  [doi:10.1016/0020-0190(94)00195-5](https://doi.org/10.1016/0020-0190%2894%2900195-5).
- F. Mattern. "Virtual Time and Global States of Distributed Systems". In M. Cosnard et al.
  (eds.), Parallel and Distributed Algorithms, Proc. International Workshop on Parallel and
  Distributed Algorithms, Château de Bonas, October 1988, North-Holland, 1989.
  Vector time; read in the author's reprint, at
  [vs.inf.ethz.ch](https://vs.inf.ethz.ch/publ/papers/VirtTimeGlobStates.pdf).
- A. Mazurkiewicz. "Concurrent Program Schemes and their Interpretations". DAIMI Report Series
  6(78), Aarhus University, 1977.
  [doi:10.7146/dpb.v6i78.7691](https://doi.org/10.7146/dpb.v6i78.7691). Section "Traces and trace
  languages".
- E. Moggi. "Notions of Computation and Monads". Inf. Comput. 93(1):55–92, 1991.
  [doi:10.1016/0890-5401(91)90052-4](https://doi.org/10.1016/0890-5401%2891%2990052-4).
- musl. The C library [musl](https://musl.libc.org), release 1.2.5, tag `v1.2.5`, under the MIT
  licence: x86-64 Linux's system-call numbers, error numbers, named argument values and `stat`
  record, in `arch/x86_64/bits/syscall.h.in`, `arch/generic/bits/errno.h`,
  `arch/x86_64/bits/stat.h`, `include/time.h`, `include/unistd.h`, `include/sys/random.h`,
  `include/fcntl.h` and `include/sys/stat.h`; and how a system call's result is read,
  `src/internal/syscall_ret.c`.
- NIST. "Secure Hash Standard (SHS)". FIPS PUB 180-4, August 2015.
  [doi:10.6028/NIST.FIPS.180-4](https://doi.org/10.6028/NIST.FIPS.180-4).
- NVIDIA. Parallel Thread Execution ISA, version 9.5, chapter "Memory Consistency Model", at
  [docs.nvidia.com](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html), read on
  2026-11-22.
- P. W. O'Hearn. "Resources, Concurrency, and Local Reasoning". Theor. Comput. Sci.
  375(1–3):271–307, 2007.
  [doi:10.1016/j.tcs.2006.12.035](https://doi.org/10.1016/j.tcs.2006.12.035).
- P. O'Hearn, J. Reynolds, H. Yang. "Local Reasoning about Programs that Alter Data Structures".
  CSL 2001, LNCS 2142, pp. 1–19.
  [doi:10.1007/3-540-44802-0\_1](https://doi.org/10.1007/3-540-44802-0_1).
- S. Owens, S. Sarkar, P. Sewell. "A Better x86 Memory Model: x86-TSO". TPHOLs 2009, LNCS 5674,
  pp. 391–407.
  [doi:10.1007/978-3-642-03359-9\_27](https://doi.org/10.1007/978-3-642-03359-9_27).
- S. Owicki, D. Gries. "An Axiomatic Proof Technique for Parallel Programs I". Acta Inform.
  6(4):319–340, 1976. [doi:10.1007/BF00268134](https://doi.org/10.1007/BF00268134).
  Interference freedom.
- D. Park. "Fixpoint Induction and Proofs of Program Properties". In B. Meltzer, D. Michie (eds.),
  Machine Intelligence 5, Edinburgh University Press, 1969, pp. 59–78. Some sources date it 1970.
- G. D. Plotkin. "LCF Considered as a Programming Language". Theor. Comput. Sci.
  5(3):223–255, 1977.
  [doi:10.1016/0304-3975(77)90044-5](https://doi.org/10.1016/0304-3975%2877%2990044-5).
- POSIX. The Open Group Base Specifications Issue 8, IEEE Std 1003.1-2024, at
  [pubs.opengroup.org/onlinepubs/9799919799](https://pubs.opengroup.org/onlinepubs/9799919799/),
  read on 2026-11-18: `pthread_mutex_lock` (with `pthread_mutex_trylock` and
  `pthread_mutex_unlock`: the table of mutex types), `pthread_mutex_destroy`, `pthread_cond_wait`
  (spurious wake-ups; a wait by a thread that does not hold the mutex; the binding of a condition
  variable to one mutex while a thread is blocked on it), `pthread_cond_broadcast` (with
  `pthread_cond_signal`, which unblocks at least one thread), `pthread_cond_init` and
  `pthread_cond_destroy`, and XSH 2.9.9, "Synchronization Object Copies and Alternative Mappings"
  (a copy of an object; read on 2026-11-19). The default type's
  mapping is in `pthread_mutexattr_settype` of every edition since Issue 7, IEEE Std 1003.1-2008
  ([its 2008 edition](https://pubs.opengroup.org/onlinepubs/9699919799.2008edition/)), and the
  table of mutex types in `pthread_mutex_lock` of the 2018 edition, IEEE Std 1003.1-2017
  ([pubs.opengroup.org/onlinepubs/9699919799](https://pubs.opengroup.org/onlinepubs/9699919799/)).
- M. Raza, P. Gardner. "Footprints in Local Reasoning". Log. Methods Comput. Sci. 5(2:4), 2009.
  [doi:10.2168/LMCS-5(2:4)2009](https://doi.org/10.2168/LMCS-5%282%3A4%292009). Determinism
  constancy, Definition 6.3, in this journal version only; first at FoSSaCS 2008, LNCS 4962.
- read, write. The Linux man-pages:
  [`read(2)`](https://man7.org/linux/man-pages/man2/read.2.html) and
  [`write(2)`](https://man7.org/linux/man-pages/man2/write.2.html), section NOTES, the most bytes
  that one call moves, read on 2026-12-22.
- J. C. Reynolds. "Definitional Interpreters for Higher-Order Programming Languages". Proc. ACM
  Annual Conference 1972, vol. 2, pp. 717–740.
  [doi:10.1145/800194.805852](https://doi.org/10.1145/800194.805852). Reprinted in Higher-Order
  and Symbolic Computation 11:363–397, 1998.
- J. C. Reynolds. "Separation Logic: A Logic for Shared Mutable Data Structures". LICS 2002,
  pp. 55–74. [doi:10.1109/LICS.2002.1029817](https://doi.org/10.1109/LICS.2002.1029817).
- RISC-V. The RISC-V Instruction Set Manual, Volume I: Unprivileged Architecture, chapters "RVWMO
  Memory Consistency Model, Version 2.0" and "Ztso"; and Volume I: Unprivileged ISA, document
  version 20191213, eds. A. Waterman, K. Asanović, RISC-V Foundation, December 2019: chapter 11,
  the "F" standard extension for single-precision floating point, version 2.2, the file
  `riscv-spec-20191213.pdf` of the release
  [Ratified-IMAFDQC](https://github.com/riscv/riscv-isa-manual/releases/tag/Ratified-IMAFDQC).
  At [riscv/riscv-isa-manual](https://github.com/riscv/riscv-isa-manual), revision `3142f66fd71c`,
  eds. A. Waterman and K. Asanović, RISC-V International, under the Creative Commons Attribution
  4.0 International licence (`fvm/LICENSES/riscv-isa-manual-CC-BY-4.0.txt`): for mixed sizes,
  `src/unpriv/mm-explanatory.adoc`, the mixed-size `RSW` variants; for the Zalasr extension,
  `src/unpriv/zalasr.adoc`, whose load-acquire and store-release are always RCsc.
- Rust. The Rust standard library 1.100.0, `std::sync::Condvar::notify_one`: "Wakes up one blocked
  thread on this condvar", at
  [doc.rust-lang.org/1.100.0/std/sync/struct.Condvar.html](https://doc.rust-lang.org/1.100.0/std/sync/struct.Condvar.html),
  read on 2026-11-24.
- Sail. [rems-project/sail](https://github.com/rems-project/sail), revision `97aa617d`: the
  concurrency interface of instruction-set specifications, under `lib/concurrency_interface/`
  (`read_write_v2.sail`, with `mem_acc_is_explicit`, `mem_acc_is_ifetch` and `mem_acc_is_ttw`;
  `cache_op.sail`, `tlbi.sail` and `exception.sail`).
- sail-riscv. [riscv/sail-riscv](https://github.com/riscv/sail-riscv), revision `a2ad4b56`: the
  floating-point interface `model/core/softfloat_interface.sail`, and `fmin.s`, `fmax.s`, `fminm.s`
  and `fmaxm.s` in `model/extensions/FD/fext_insts.sail` and `zfa_insts.sail`. Copyright (c)
  2017-2025 the contributors its `LICENCE` names, under the BSD-2-Clause licence
  (`fvm/LICENSES/sail-riscv-BSD-2-Clause.txt`).
- J. Shirako, D. M. Peixotto, V. Sarkar, W. N. Scherer III. "Phasers: a Unified Deadlock-Free
  Construct for Collective and Point-to-Point Synchronization". ICS 2008, pp. 277–288.
  [doi:10.1145/1375527.1375568](https://doi.org/10.1145/1375527.1375568). Phasers.
- B. Simner, A. Armstrong, T. Bauereiss, B. Campbell, O. Kammar, J. Pichon-Pharabod, P. Sewell.
  "Precise Exceptions in Relaxed Architectures". ISCA 2025, pp. 211–224.
  [doi:10.1145/3695053.3731102](https://doi.org/10.1145/3695053.3731102).
- B. Simner, A. Armstrong, J. Pichon-Pharabod, C. Pulte, R. Grisenthwaite, P. Sewell. "Relaxed
  Virtual Memory in Armv8-A". ESOP 2022, LNCS 13240, pp. 143–173.
  [doi:10.1007/978-3-030-99336-8\_6](https://doi.org/10.1007/978-3-030-99336-8_6). Extended version
  arXiv:2203.00642.
- B. Simner, S. Flur, C. Pulte, A. Armstrong, J. Pichon-Pharabod, L. Maranget, P. Sewell. "ARMv8-A
  System Semantics: Instruction Fetch in Relaxed Architectures". ESOP 2020, LNCS 12075, pp. 626–655.
  [doi:10.1007/978-3-030-44914-8\_23](https://doi.org/10.1007/978-3-030-44914-8_23).
- A. Simpson, G. Plotkin. "Complete Axioms for Categorical Fixed-Point Operators". LICS 2000,
  pp. 30–41. [doi:10.1109/LICS.2000.855753](https://doi.org/10.1109/LICS.2000.855753).
- SoftFloat. Berkeley SoftFloat, release 3e, by J. R. Hauser.
  [ucb-bar/berkeley-softfloat-3](https://github.com/ucb-bar/berkeley-softfloat-3), revision
  `0a5ad290`: the RISC-V specialization, `source/RISCV/specialize.h`, `source/s_roundPackToF32.c`
  and `source/s_mulAddF32.c`. Copyright 2011-2018 The Regents of the University of California,
  under the BSD-3-Clause licence (`fvm/LICENSES/SoftFloat-BSD-3-Clause.txt`).
- T. Sorensen, H. Evrard, A. F. Donaldson. "GPU Schedulers: How Fair Is Fair Enough?". CONCUR
  2018, LIPIcs 118, article 23.
  [doi:10.4230/LIPIcs.CONCUR.2018.23](https://doi.org/10.4230/LIPIcs.CONCUR.2018.23).
  Semi-fairness, Eqs. (2) to (6).
- splitmix64. S. Vigna, `splitmix64.c`, 2015, at
  [prng.di.unimi.it/splitmix64.c](https://prng.di.unimi.it/splitmix64.c), read on 2026-11-16,
  dedicated to the public domain: a version of SplitMix with a fixed increment.
- G. L. Steele Jr., D. Lea, C. H. Flood. "Fast Splittable Pseudorandom Number Generators". OOPSLA
  2014, pp. 453–472. [doi:10.1145/2660193.2660195](https://doi.org/10.1145/2660193.2660195).
  SplitMix; `GOLDEN_GAMMA` and `mix64variant13` in Figure 16.
- S. Ullrich, L. de Moura. "Counting Immutable Beans: Reference Counting Optimized for Purely
  Functional Programming". IFL 2019.
  [arXiv:1908.05647](https://arxiv.org/abs/1908.05647). Updates in place of values held once.
- V. Vafeiadis, M. Parkinson. "A Marriage of Rely/Guarantee and Separation Logic". CONCUR 2007,
  LNCS 4703, pp. 256–271.
  [doi:10.1007/978-3-540-74407-8\_18](https://doi.org/10.1007/978-3-540-74407-8_18).
- VeIR. [opencompl/veir](https://github.com/opencompl/veir), revision `a714c9ef`:
  `Interp.isRefinedBy` in `Veir/Interpreter/Refinement/Basic.lean`.
- Velvet. [verse-lab/velvet](https://github.com/verse-lab/velvet), revision `f0519f0`: `WPPartial`
  in `Velvet/Core/Partial/Defs.lean`, its instances in `Partial/Instances.lean`, and
  `forInLoop_partial` in `Velvet/Core/Loop/Gadgets.lean`, under the Apache License 2.0. Cited as
  code: the published Velvet (CAV 2026) is an earlier design, built on Loom.
- C. Watt, A. Rossberg, J. Pichon-Pharabod. "Weakening WebAssembly". Proc. ACM Program. Lang. 3
  (OOPSLA), 2019, article 133. [doi:10.1145/3360559](https://doi.org/10.1145/3360559).
- WebAssembly. The WebAssembly specification,
  [WebAssembly/spec](https://github.com/WebAssembly/spec), revision `e22ec2272bfb`: Wasm 3.0's
  linear memory, in `specification/wasm-3.0/` and `document/core/`, under the
  [W3C Software and Document License](https://www.w3.org/copyright/software-license/).
- WebAssembly threads. [WebAssembly/threads](https://github.com/WebAssembly/threads), branch
  `main`, read on 2026-11-22: `proposals/threads/Overview.md` (`memory.atomic.wait32`, `wait64`
  and `notify`) and `document/core/exec/relaxed.rst` (the wait queues).
- W. E. Weihl. "Commutativity-Based Concurrency Control for Abstract Data Types". IEEE
  Transactions on Computers 37(12), 1988, pages 1488–1505.
  [doi:10.1109/12.9728](https://doi.org/10.1109/12.9728).
- L. Xia, Y. Zakowski, P. He, C.-K. Hur, G. Malecha, B. C. Pierce, S. Zdancewic. "Interaction
  Trees: Representing Recursive and Impure Programs in Coq". Proc. ACM Program. Lang. 4 (POPL),
  2020, article 51. [doi:10.1145/3371119](https://doi.org/10.1145/3371119). Interaction Trees;
  code: [DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees), revision
  `a2bc2c38`; the relation `rutt` in `theories/Eq/Rutt.v`.
- H. Yang, P. O'Hearn. "A Semantic Basis for Local Reasoning". FoSSaCS 2002, LNCS 2303,
  pp. 402–416. [doi:10.1007/3-540-45931-6\_28](https://doi.org/10.1007/3-540-45931-6_28).
- Y. Zakowski, C. Beck, I. Yoon, I. Zaichuk, V. Zaliva, S. Zdancewic. "Modular, Compositional, and
  Executable Formal Semantics for LLVM IR". Proc. ACM Program. Lang. 5 (ICFP), 2021.
  [doi:10.1145/3473572](https://doi.org/10.1145/3473572). Vellvm; code:
  [vellvm/vellvm](https://github.com/vellvm/vellvm), revision `8f8ca5ed`, under `src/rocq/`; the
  external calls re-emitted in `src/rocq/Semantics/InterpretationStack.v`; the lemmas
  `ruttc_bind`, `ruttc_iter` and `ruttc_interp_mrec` in `src/rocq/Utils/rutt_cutoff.v`; and
  `cutUB` in `src/rocq/Theory/I2F/Refinement.v`.
