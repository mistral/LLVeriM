import SvComp.Check

/-! Root of the `svcomp-check` executable: `SvComp.main`. -/

def main (args : List String) : IO UInt32 := SvComp.main args
