import LLVM2Lean.Tests.Frontend.Elab.Run

/-! Root of the `ll-elab` executable: `Tests.Frontend.Elab.Run.main`. -/

def main (args : List String) : IO UInt32 := Tests.Frontend.Elab.Run.main args
