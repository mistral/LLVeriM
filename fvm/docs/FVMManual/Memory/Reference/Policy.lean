import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Policy`" =>
%%%
tag := "memory-layer-fvmmemorypolicy"
%%%

Access policies ({ref "memory-layer-access-policies"}[Access policies]). It imports
`FVM.Core.Memory.Prog`.

- Policies: {name}`FVM.Memory.Policy`, {name}`FVM.Memory.Policy.Blind`,
  {name}`FVM.Memory.Policy.both`.
- The policy step: {name}`FVM.Memory.policyStep`, {name}`FVM.Memory.run_policyStep`,
  {name}`FVM.Memory.run_policyStep_error`, {name}`FVM.Memory.policyStep_both`,
  {name}`FVM.Memory.wp_policyStep`, {name}`FVM.Memory.memPres_policyStep`,
  {name}`FVM.Memory.policyStep_noDiv`.
- Unknown code: {name}`FVM.Memory.memBlind_policyStep`, {name}`FVM.Memory.ViaRun.ofPolicy`;
  through an observing request, {name}`FVM.Memory.policyStepAt`, {name}`FVM.Memory.policyStepObs`,
  {name}`FVM.Memory.run_policyStepAt`, {name}`FVM.Memory.run_policyStepAt_both`,
  {name}`FVM.Memory.memBlind_policyStepAt`, {name}`FVM.Memory.ViaRun.observePolicy`,
  {name}`FVM.Memory.observe_policyStepAt`, {name}`FVM.Memory.ViaRun.ofPolicyObs`.
- Rules: {name}`FVM.Memory.LTriple.policy`, {name}`FVM.Memory.LTriple.policy_eq`,
  {name}`FVM.Memory.LTriple.policyThen`, {name}`FVM.Memory.LTriple.policed`.

In more detail:

- One policy serves policy requests with different answer types; a family whose policy requests
  all have one answer type gives a policy with one answer type.
- {name FVM.Memory.policyStepAt}`policyStepAt` is the check at a given value;
  {name FVM.Memory.policyStepObs}`policyStepObs`, the observed step, makes the observing request
  `obs r` and runs the check at its answer.
- {name FVM.Memory.Policy.both}`Policy.both` judges a policy request by two checks at the same
  policy state and value read: the first gives an error or a change to the policy state, the
  second an error or a change and the answer. Both verdicts are taken before either change is
  written, so an error of either writes nothing, and two successes write the first change, then
  the second ({name FVM.Memory.policyStep_both}`policyStep_both` states it as a program).
- {name FVM.Memory.LTriple.policy}`LTriple.policy` asks the precondition's facts to give, after
  a grant, the postcondition at the new policy state and, after a refusal, the error assertion.
  {name FVM.Memory.LTriple.policy_eq}`LTriple.policy_eq` is its form for a precondition that
  names the policy state and fixes the verdict to a grant;
  {name FVM.Memory.LTriple.policyThen}`LTriple.policyThen` follows the step, from such a
  precondition, with any continuation, proved at the answer; and
  {name FVM.Memory.LTriple.policed}`LTriple.policed` is its case for the memory request that the
  answer selects, and needs a lawful memory model.
- The policy step is the observed step whose observing request never fails, answers the global part
  and leaves the memory as it is ({name FVM.Memory.observe_policyStepAt}`observe_policyStepAt`).
  The routes to unknown code ask the two lenses to be disjoint and their writes to commute, and
  {name FVM.Memory.ViaRun.ofPolicy}`ViaRun.ofPolicy` asks the policy to be blind to the value read
  ({name FVM.Memory.Policy.Blind}`Policy.Blind`).

Tests: `FVM.Tests.Core.Memory.Policy` puts the toy memory beside a budget of writes, with one policy
request, a write. It runs a policed store; shows that the budget policy is blind, so a policed store
is unknown code, and that a policy that reads the toy's capacity is not, nor is its step; makes the
observed step of a policy that judges a write by the cell's old value unknown code, through an
observing request, a load; checks that a refusal by the second check of
{name FVM.Memory.Policy.both}`Policy.both` spends no budget; and applies
{name FVM.Memory.LTriple.policy_eq}`LTriple.policy_eq` and
{name FVM.Memory.LTriple.policed}`LTriple.policed` to the budget.

{docstring FVM.Memory.Policy}

{docstring FVM.Memory.policyStep}

{docstring FVM.Memory.policyStepObs}

{docstring FVM.Memory.Policy.both}

{docstring FVM.Memory.LTriple.policy}

{docstring FVM.Memory.LTriple.policed}

{docstring FVM.Memory.ViaRun.observePolicy}
