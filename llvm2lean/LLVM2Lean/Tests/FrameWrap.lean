import LLVM2Lean.Tests.FrameWrap.EntryToy
import LLVM2Lean.Tests.FrameWrap.JumpToy
import LLVM2Lean.Tests.FrameWrap.JumpRecs

/-!
# FrameWrapTests

Tests of `FrameWrap`, on toy frame semantics of their own: FVM's tests are not API, so a toy is
copied, never imported. No module outside these tests imports them, since they move to FVM's
tests with the library.
-/
