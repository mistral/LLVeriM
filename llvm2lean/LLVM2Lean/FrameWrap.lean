import LLVM2Lean.FrameWrap.Entry
import LLVM2Lean.FrameWrap.Jump
import LLVM2Lean.FrameWrap.JumpRecs
import LLVM2Lean.FrameWrap.StepConj

/-!
# FrameWrap

Wrappers of a frame semantics in FVM's terms, a staged library of this package, which FVM
can take in as a library (`CONTRIBUTING.md`, "Side libraries sit beside the layers"). It imports
only `Init`, `Std` and `FVM.Core`, and names no notion of a particular language
(`scripts/vocab.py`).

- `LLVM2Lean.FrameWrap.Entry`: `withEntry F I`, calls the environment pushes above a running
  frame and primitives run as frames of the wrapper's own, with transparency as an equation and
  refinement both ways on a quiet part;
- `LLVM2Lean.FrameWrap.Jump`: `withJump F H`, non-local jumps, with transparency as an equation,
  refinement both ways on a jump-free part and congruence;
- `LLVM2Lean.FrameWrap.JumpRecs`: the records layer, jumps through buffers compiled to the
  wrapper's hooks;
- `LLVM2Lean.FrameWrap.StepConj`: a step simulated through a map, also on the states of an
  invariant, and the wrapped machines' event steps.
-/
