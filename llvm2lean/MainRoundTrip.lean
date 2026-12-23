import LLVM2Lean.Tests.Frontend.RoundTrip

/-! Root of the `ll-roundtrip` executable: `Tests.Frontend.RoundTrip.main`. -/

def main (args : List String) : IO UInt32 := Tests.Frontend.RoundTrip.main args
