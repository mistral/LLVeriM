import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Invariant`" =>
%%%
tag := "machine-layer-fvmmachineinvariant"
%%%

Invariants of a frame semantics, lifted to the big step and the machine
({ref "machine-layer-frame-invariants"}[Frame invariants]).

- {name}`FVM.FrameInv` `divOK G F E`: a structure with the assertions
  {name FVM.FrameInv.pre}`pre`, {name FVM.FrameInv.post}`post` and
  {name FVM.FrameInv.frame}`frame`, the pure fact {name FVM.FrameInv.susp}`susp`, the callee's
  ghost {name FVM.FrameInv.callee}`callee`, and the obligations {name FVM.FrameInv.init}`init`,
  {name FVM.FrameInv.fstep}`fstep`, {name FVM.FrameInv.resume}`resume`,
  {name FVM.FrameInv.divPre}`divPre` and {name FVM.FrameInv.divFrame}`divFrame`.
- The special case of a linked ghost: {name}`FVM.FrameInv.toLink` with
  {name}`FVM.FrameInv.toLink_pre`, {name}`FVM.FrameInv.toLink_post`,
  {name}`FVM.FrameInv.toLink_frame`, {name}`FVM.FrameInv.toLink_link` and
  {name}`FVM.triple_stepPost_link`. The theorems below are those of
  {ref "machine-layer-fvmmachineinvariantlink"}[`FVM.Core.Machine.InvariantLink`] through it, for
  the contract of every call and the frame loops. {name}`FVM.FrameInv.contBig`, which has no
  counterpart there, is proved from {name}`FVM.FrameInv.iter_local` and
  {name}`FVM.FrameInv.callBig`.
- The contract of every call: {name}`FVM.FrameInv.callBig` on the big step;
  {name}`FVM.FrameInv.runM_call_nil` on the machine from the empty stack;
  {name}`FVM.FrameInv.runM_call` above a stack, if the stack's big-step meaning keeps the property.
- Frame loops: {name}`FVM.FrameInv.iter_bigStep`, {name}`FVM.FrameInv.iter_local`, and
  {name}`FVM.FrameInv.contBig` for a suspended frame with its own frame assertion.
- The converse: {name}`FVM.FrameInvLink.toInv` and {name}`FVM.FrameInvLink.callBig_viaInv`.

Tests: `FVM.Tests.Core.Machine.Invariant` proves a frame invariant that rejects an outcome, and
applies it on the big step, on the machine from the empty stack, and above a stack.

{docstring FVM.FrameInv}

{docstring FVM.FrameInv.callBig}

{docstring FVM.FrameInv.iter_bigStep}

{docstring FVM.FrameInv.iter_local}

{docstring FVM.FrameInv.toLink}

{docstring FVM.FrameInvLink.toInv}

{docstring FVM.FrameInvLink.callBig_viaInv}
