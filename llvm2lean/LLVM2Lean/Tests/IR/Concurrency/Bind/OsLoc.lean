import LLVM2Lean.IR.Concurrency.Bind.OsLoc
import LLVM2Lean.IR.Concurrency.Bind.GuessFrame

/-!
# Tests of the OS's ghost words (`IR/Concurrency/Bind/OsLoc.lean`)

Two words' ghost words share no byte; a word's own does; the OS bytes are past the content and
liveness bytes. The guessing heap's OS requests are the plain ones.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.OsLoc

open LLVM2Lean FVM LLVM2Lean.IR

example : (osLoc .tableLock 8).overlaps (osLoc .tableSharers 8) = false :=
  osLoc_disjoint (by decide) (by decide) (by decide)
example : (osLoc (.referenceCount 3) 1).overlaps (osLoc (.offsetLock 3) 8) = false :=
  osLoc_disjoint (by decide) (by decide) (by decide)

#guard (osLoc .tableLock 8).overlaps (osLoc .tableLock 1)
#guard (osLoc (.slot 2) 8).off == 2 ^ 66 + 8 * FVM.OS.Word.index (.slot 2)
#guard decide (OsByte (0, 2 ^ 66))
#guard !decide (OsByte (0, 2 ^ 64))
#guard !decide (OsByte (recT 5))
#guard !decide (OsByte (recE 5))

example (c : ByteLoc) (h : (osLoc .umask 8).Has c) : OsByte c := osByte_of_has h

/-- The guessing heap's OS requests are the plain ones, through the logging heap's default. -/
example (pick : Pick) {β : Type} (w : Who) (r : OSReq β) :
    LHeap.osReq (H := GMem pick) w r = osReqPlain r := rfl

end LLVM2Lean.Tests.IR.Concurrency.Bind.OsLoc
