import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.InvariantLink`" =>
%%%
tag := "machine-layer-fvmmachineinvariantlink"
%%%

Frame invariants whose callee's ghost is related to the caller's rather than computed from it
({ref "machine-layer-linked-ghosts"}[Linked ghosts]).

- {name}`FVM.FrameInvLink` `divOK G F E`: the assertions {name FVM.FrameInvLink.pre}`pre`,
  {name FVM.FrameInvLink.post}`post` and {name FVM.FrameInvLink.frame}`frame`, the link
  {name FVM.FrameInvLink.link}`link`, and the obligations {name FVM.FrameInvLink.init}`init`,
  {name FVM.FrameInvLink.fstep}`fstep`, {name FVM.FrameInvLink.resume}`resume`,
  {name FVM.FrameInvLink.divPre}`divPre` and {name FVM.FrameInvLink.divFrame}`divFrame`.
- Helpers: {name}`FVM.stepPost` and {name}`FVM.resumePost`, the postconditions of the
  obligations, and {name}`FVM.triple_ofProp_meet`.
- Suprema over ghosts: {name}`FVM.linkPre`, {name}`FVM.le_linkPre`, {name}`FVM.setSup`,
  {name}`FVM.linkPre_eq_setSup`, {name}`FVM.le_setSup`; their elimination in a precondition,
  {name}`FVM.triple_iSup`, {name}`FVM.triple_linkPre`, {name}`FVM.triple_setSup`.
- The contract of every call: {name}`FVM.FrameInvLink.callBig`,
  {name}`FVM.FrameInvLink.runM_call_nil`, {name}`FVM.FrameInvLink.runM_call`; frame loops:
  {name}`FVM.FrameInvLink.iter_local`, {name}`FVM.FrameInvLink.iter_bigStep`. A frame invariant
  gets them through {name}`FVM.FrameInv.toLink`, and the converse is
  {name}`FVM.FrameInvLink.toInv`, both in
  {ref "machine-layer-fvmmachineinvariant"}[`FVM.Core.Machine.Invariant`].

Tests: `FVM.Tests.Core.Machine.InvariantLink` proves the frame invariant of
`FVM.Tests.Core.Machine.Invariant` again through {name}`FVM.FrameInv.toLink`, and the contract that
a call gives back the stack kept in the state, one entry per live activation, with the stack at the
call's start as the ghost: on the big step, on the machine, and through
{name}`FVM.FrameInvLink.callBig_viaInv`.

{docstring FVM.FrameInvLink}

{docstring FVM.stepPost}

{docstring FVM.resumePost}

{docstring FVM.linkPre}

{docstring FVM.FrameInvLink.callBig}

{docstring FVM.triple_ofProp_meet}
